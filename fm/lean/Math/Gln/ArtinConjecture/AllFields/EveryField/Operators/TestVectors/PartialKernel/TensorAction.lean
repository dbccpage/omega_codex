import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.FamilySums
import Gln.ArtinConjecture.AllFields.EveryField.Operators.WittRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Topology Function Filter
namespace ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
open Ch ArtinAllFields.Cx Lc
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {A A' : Type} [CommRing A] [Algebra Λ A] [CommRing A'] [Algebra Λ A']
  {ι : Type} {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L] (E : Model 𝔈 L)

theorem toWitt_coe₂ (x : Witt p) : toW (x : ℂ_[p]) = x := leftInverse_invFun Subtype.val_injective x

variable (Λ) in
theorem nul_algebraMap_witt_of_tendsto_zero {l : Filter ι} {x : ι → Witt p} (h : Tendsto (fun i => (x i : ℂ_[p])) l (𝓝 0)) : TendsToZeroInFinite Λ l fun i => algebraMap _ Λ (x i) := by
  refine ⟨⊤, Module.Finite.fg_top, fun n => ?_⟩
  filter_upwards [h.norm.eventually_le_const (u := ‖(p : ℂ_[p])‖ ^ n) (by rw [norm_zero]; exact pow_pos (norm_pos_iff.2 (NeZero.ne _)) _)] with i le
  obtain ⟨y, e⟩ := WittRing.pow_dvd_iff.2 le
  rw [e, map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ArtinSoluble.PComplete.mem_maximalIdeal p Λ) _) trivial

theorem fs_witt {x z : ι → Witt p} {y : Witt p} (h : HasSum (fun i => (z i : ℂ_[p]) * x i) y) :
    (fs Λ fun i => algebraMap _ Λ (x i) • algebraMap Λ A (algebraMap _ Λ (z i))) = algebraMap Λ A (algebraMap _ Λ y) :=
  fs_eq (((nul_algebraMap_witt_of_tendsto_zero Λ (l := atTop) (x := fun s => y - ∑ i ∈ s, z i * x i) (by simpa using Tendsto.const_sub (y : ℂ_[p]) h)).map (Algebra.linearMap Λ A)).of_eq
    (by simp [Algebra.smul_def, mul_comm]))

variable (Λ) in
def mx (g h : GL (Fin N) L) (α β : Pole p (E.Idx N)) : Λ := algebraMap (Witt p) Λ (algebraMap _ _ (𝔈.mat (E.mulMat g.1 h.1) α β))

theorem nul_cofinite_mx (g h : GL (Fin N) L) (α) : TendsToZeroInFinite Λ cofinite (mx Λ E g h α) :=
  nul_algebraMap_witt_of_tendsto_zero Λ ((ArtinSoluble.L.Loc.LocalModelAction.isEmbedding_toC.continuous.tendsto' 0 0 (map_zero _)).comp (𝔈.null_mat (E.isUnit_mulMat g h) α))

variable (Λ A) in
def operatorDatum (g h : GL (Fin N) L) : Module.End A (bdd Λ A (Pole p (E.Idx N))) where
  toFun D := ⟨fun α => fs Λ fun β => mx Λ E g h α β • D.1 β, Exists.imp (fun _ k => ⟨k.1, fun α => fs_smul_mem (nul_cofinite_mx E g h α) k.1 k.2⟩) D.2⟩
  map_add' D D' := Subtype.ext (funext fun α => by simpa using fs_add ((nul_cofinite_mx E g h α).smul_bdd D.2) ((nul_cofinite_mx E g h α).smul_bdd D'.2))
  map_smul' c D := Subtype.ext (funext fun α => by simpa using fs_mul ((nul_cofinite_mx E g h α).smul_bdd D.2) c)

theorem opr_apply_eq_fs_mx_smul (g h : GL (Fin N) L) (D α) : (operatorDatum Λ A E g h D).1 α = fs Λ fun β => mx Λ E g h α β • D.1 β := rfl

theorem opr_one_one : operatorDatum Λ A E (N := N) 1 1 = 1 := by
  ext D α
  have e (β : Pole p (E.Idx N)) : algebraMap (Z2 p) (Witt p) (𝔈.mat 1 α β) = if β = α then 1 else 0 := Subtype.ext <| by
    rw [WittRing.coe_alg, 𝔈.coe_mat isUnit_one, 𝔈.pull_one]; split_ifs with h <;> simp [h, ArtinSoluble.C.Rec.M.single_apply]
  simp only [opr_apply_eq_fs_mx_smul, mx, Units.val_one, E.mulMat_one, e]
  rw [fs_single α fun β n => by rw [if_neg n, map_zero, zero_smul], if_pos rfl, map_one, one_smul]; rfl

theorem opr_mul_mul (g h g' h' : GL (Fin N) L) : operatorDatum Λ A E (g * g') (h' * h) = operatorDatum Λ A E g h * operatorDatum Λ A E g' h' := by
  ext D α
  have a := fs_assoc ((nul_cofinite_mx E g h α).map (Algebra.linearMap Λ A)) (nul_cofinite_mx E g' h') D.2
  have b (γ) : (fs Λ fun β => mx Λ E g' h' β γ • algebraMap Λ A (mx Λ E g h α β)) = algebraMap Λ A (mx Λ E (g * g') (h' * h) α γ) := fs_witt <| by
    have := (ArtinSoluble.L.Loc.LocalModelAction.hasSum_mat 𝔈 (E.isUnit_mulMat g h) (E.isUnit_mulMat g' h') α γ).map _ ArtinSoluble.L.Loc.LocalModelAction.isEmbedding_toC.continuous
    simp only [comp_def, map_mul, E.mulMat_mul] at this; exact this.congr_fun fun _ => mul_comm _ _
  simp only [Algebra.linearMap_apply, b, ← Algebra.smul_def] at a
  exact a.symm

variable (Λ N) in
def rep (χ : Lˣ →* Aˣ) : Representation A (GL (Fin N) L × GL (Fin N) L) (bdd Λ A (Pole p (E.Idx N))) where
  toFun g := (χ (g.2 * g.1⁻¹).det).val • operatorDatum Λ A E g.2 g.1⁻¹
  map_one' := by simp [opr_one_one]
  map_mul' g h := by
    rw [smul_mul_smul_comm, ← opr_mul_mul, ← Units.val_mul, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev]; congr 2
    simp only [map_mul]; ac_rfl

theorem rep_apply (χ : Lˣ →* Aˣ) (g D) : rep N Λ E χ g D = (χ (g.2 * g.1⁻¹).det).val • operatorDatum Λ A E g.2 g.1⁻¹ D := rfl

variable (F N) in
def poles : Pole p (ArtinSoluble.L.Op.Idx F N) ≃ ∀ v, Pole p ((F v).Idx N) := ⟨fun α v => poleAt v α, fun α => ⟨fun i => (α i.1).e i.2, fun _ => (α _).pos _⟩, fun _ => rfl, fun _ => rfl⟩

variable (Λ) in
def tn (D : Dual F N) (w : ∀ v, Pole p ((F v).Idx N) → A) : A := fs Λ fun α => algebraMap _ Λ (D α) • ∏ v, w v (poleAt v α)

def del (a b : ι) : A := if b = a then 1 else 0

variable {w : ∀ v, Pole p ((F v).Idx N) → A} (hw : ∀ v, TendsToZeroInFinite Λ cofinite (w v))

theorem prod_update_poleAt (u x α) : ∏ v, update w u x v (poleAt v α) = x (poleAt u α) * ∏ v ∈ {u}ᶜ, w v (poleAt v α) := by
  rw [Fintype.prod_eq_mul_prod_compl u, update_self]
  exact congrArg _ (Finset.prod_congr rfl fun v m => by rw [update_of_ne (by simpa using m)])

include hw

theorem nul_cofinite_prod_poleAt : TendsToZeroInFinite Λ cofinite fun α => ∏ v, w v (poleAt v α) := (TendsToZeroInFinite.pi hw).comp (poles F N).injective.tendsto_cofinite
theorem nul_cofinite_update_del (u a) : ∀ v, TendsToZeroInFinite Λ cofinite (update w u (del a) v) := (forall_update_iff w fun _ => TendsToZeroInFinite Λ cofinite).2 ⟨nul_cofinite_ite_single a 1, fun v _ => hw v⟩

theorem tensorValue_add (D D') : tn Λ (D + D') w = tn Λ D w + tn Λ D' w := by
  simp only [tn, Pi.add_apply, map_add, add_smul]; exact fs_add ((nul_cofinite_prod_poleAt hw).smul _) ((nul_cofinite_prod_poleAt hw).smul _)

theorem map_tensorValue (f : A →ₐ[Λ] A') (D) : f (tn Λ D w) = tn Λ D fun v α => f (w v α) := (fs_map ((nul_cofinite_prod_poleAt hw).smul _) f.toLinearMap).symm.trans (by simp [tn])

theorem tn_update_eq_fs_mul_tn_del (D) {u x} (hx : TendsToZeroInFinite Λ cofinite x) : tn Λ D (update w u x) = fs Λ fun a => x a * tn Λ D (update w u (del a)) := by
  rw [tn, ← fs_fibre ((nul_cofinite_prod_poleAt ((forall_update_iff w fun _ => TendsToZeroInFinite Λ cofinite).2 ⟨hx, fun v _ => hw v⟩)).smul _) (poleAt u)]
  congr 1; ext a
  rw [tn, ← fs_mul ((nul_cofinite_prod_poleAt (nul_cofinite_update_del hw u a)).smul _)]
  congr 1; ext α
  split_ifs with h; simp [prod_update_poleAt, del, h]; simp [prod_update_poleAt, del, Ne.symm h]

theorem bdd_tn_update_del (D u) : Bdd Λ fun a => tn Λ D (update w u (del a)) := by
  have (s : Finset P) : Bdd Λ fun α => ∏ v ∈ s, w v (poleAt v α) := by
    induction s using Finset.cons_induction with
    | empty => simpa using bdd_alg (Λ := Λ) (A := A) 1
    | cons v s n ih =>
      obtain ⟨_, a, b, -⟩ := (hw v).both
      obtain ⟨_, c, d⟩ := ih
      simp only [Finset.prod_cons]; exact ⟨_, a.mul c, fun α => Submodule.mul_mem_mul (b _) (d α)⟩
  refine (this {u}ᶜ).imp fun B h => ⟨h.1, fun a => fs_closed ((nul_cofinite_prod_poleAt (nul_cofinite_update_del hw u a)).smul _) fun α => B.smul_mem _ ?_⟩
  rw [prod_update_poleAt, del]; split_ifs <;> simp [h.2 α]

theorem tensorValue_act (𝔰 : Stage Q K F) (γ D) : tn Λ (𝔰.act γ D) w =
    tn Λ D fun v b => fs Λ fun a => mx Λ (F v) ((rat γ.2).map (𝔰.X.π v)) ((rat γ.1⁻¹).map (𝔰.X.π v)) a b • w v a := by
  set g := fun v => GeneralLinearGroup.map (𝔰.X.π v) (rat γ.2)
  set h := fun v => GeneralLinearGroup.map (𝔰.X.π v) (rat γ.1⁻¹)
  refine (congrArg (fs Λ) (funext fun α => ?_)).trans ((fs_assoc (nul_cofinite_prod_poleAt hw) (fun α => nul_cofinite_prod_poleAt fun v => nul_cofinite_mx (F v) (g v) (h v) (poleAt v α))
    (bdd_alg fun β => algebraMap _ Λ (D β))).trans (congrArg (fs Λ) (funext fun β => ?_))) <;> rw [Algebra.smul_def, mul_comm] <;> congr 1
  · have U := 𝔰.X.isUnit_mulMat (F := F) (rat γ.2) (rat γ.1⁻¹)
    have e (β) : ∏ v, mx Λ (F v) (g v) (h v) (poleAt v α) (poleAt v β) = algebraMap (Witt p) Λ (algebraMap _ _ (𝔈.mat (𝔰.X.mulMat F (rat γ.2) (rat γ.1⁻¹)) α β)) := by
      simp only [mx, ← map_prod]; congr 2; exact (𝔈.mat_blockDiagonal (fun v => (F v).isUnit_mulMat (g v) (h v)) α β).symm
    simp only [e, Stage.act, ArtinSoluble.C.Rec.M.pair, ← 𝔈.coe_mat U, ← WittRing.coe_alg, Function.comp_apply]
    have key {x : Dual F N} (t : Tendsto (fun β => (x β : ℂ_[p])) cofinite (𝓝 0)) : HasSum (fun β => (D β : ℂ_[p]) * x β) (toW (p := p) (∑' β, (D β).1 * (x β).1)).1 := by
      obtain ⟨y, s⟩ : Summable fun β => D β * x β := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm
        (fun β => (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (WittRing.norm_le _))) ((tendsto_norm_zero (E := ℂ_[p])).comp t))
      replace s : HasSum (fun β => (D β : ℂ_[p]) * x β) y := s.map (Witt p).subtype continuous_subtype_val
      rwa [s.tsum_eq, toWitt_coe₂]
    exact (fs_witt (key ((ArtinSoluble.L.Loc.LocalModelAction.isEmbedding_toC.continuous.tendsto' 0 0 (map_zero _)).comp (𝔈.null_mat U α)))).symm
  · simp only [← Finset.prod_smul]
    refine .trans ?_ (fs_pi fun v => (hw v).smul _)
    rw [← fs_equiv (poles F N)]; rfl

end ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
