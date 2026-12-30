import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Module
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.PurePointDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open CategoryTheory MonoidalCategory Th
open ArtinAllFields.Cx (Af IsLev wild)
open Sh (Oper)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {A W R : Type} [CommRing A]
  [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [CommRing R] [IsCNL R] [PComplete p R] {𝔣 : Frame W n S} {θ : 𝔣.Ops 𝔫 → R} {g : 𝕋 (OO W) F n →+* R}

namespace OperatorDuality
theorem nullOn_iso {ι κ : Type} {𝒞 : Type*} [Category 𝒞] {Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx A} {T T' : Φ ⟶ Φ} {V V' : 𝒞} {U : ι → (V ⟶ V)} {U' : κ → (V' ⟶ V')}
    (h : NullOn T' V' U') (f : Φ.obj V ≅ Φ.obj V') (e : T.app V ≫ f.hom = f.hom ≫ T'.app V') (k : ∀ u, ∃ v, Φ.map (U u) ≫ f.hom = f.hom ≫ Φ.map (U' v)) : NullOn T V U := by
  obtain ⟨h, c⟩ := h
  refine ⟨(Homotopy.ofEq (by rw [← e]; simp)).trans (((h.compLeft f.hom).compRight f.inv).trans (.ofEq (by simp))), fun u i j => ?_⟩
  obtain ⟨v, a⟩ := k u
  have b : f.inv ≫ Φ.map (U u) = Φ.map (U' v) ≫ f.inv := by rw [f.inv_comp_eq, ← reassoc_of% a]; simp
  replace a := HomologicalComplex.congr_hom a i; replace b := HomologicalComplex.congr_hom b j
  simp only [HomologicalComplex.comp_f] at a b
  simp [reassoc_of% a, b, reassoc_of% c v i j]

theorem tensor {G : Type} [Group G] {P P' V V' : _root_.Rep.{0} A G} {σ : G → G} {a b c : G → A} (e : P ≃ₗ[A] P') (f : V ≃ₗ[A] V')
    (he : ∀ g v, e (P.ρ (σ g) v) = a g • P'.ρ g (e v)) (hf : ∀ g v, f (V.ρ (σ g) v) = b g • V'.ρ g (f v)) (m : ∀ g, a g * b g = c g) :
    ∃ t : ↑(P ⊗ V) ≃ₗ[A] ↑(P' ⊗ V'), (∀ g v, t ((P ⊗ V).ρ (σ g) v) = c g • (P' ⊗ V').ρ g (t v)) ∧
      ∀ (φ : V ⟶ V) (ψ : V' ⟶ V'), (∀ v, ψ.hom (f v) = f (φ.hom v)) → ∀ v, (P' ◁ ψ).hom (t v) = t ((P ◁ φ).hom v) := by
  refine ⟨TensorProduct.congr e f, fun g => ?_, fun φ ψ h => ?_⟩
  · have : (TensorProduct.congr e f).toLinearMap ∘ₗ TensorProduct.map (P.ρ (σ g)) (V.ρ (σ g)) = c g • TensorProduct.map (P'.ρ g) (V'.ρ g) ∘ₗ (TensorProduct.congr e f).toLinearMap :=
      TensorProduct.ext' fun x y => (congrArg₂ (TensorProduct.tmul A) (he g x) (hf g y)).trans (by rw [TensorProduct.smul_tmul_smul, m]; rfl)
    exact LinearMap.congr_fun this
  have : ψ.hom.toLinearMap.lTensor P' ∘ₗ (TensorProduct.congr e f).toLinearMap = (TensorProduct.congr e f).toLinearMap ∘ₗ φ.hom.toLinearMap.lTensor P :=
    TensorProduct.ext' fun x y => congrArg (TensorProduct.tmul A (e x)) (h y)
  exact LinearMap.congr_fun this

theorem dies_flip [Algebra ℤ_[p] A] {L} (lev : IsLev p L) (nil : IsNilpotent (p : A)) {δ : Fin (n + 1) → (Af 𝔫.K)ˣ →* Aˣ} {Z : Oper (n + 1) A 𝔫.X L}
    (h : VanishesAtPole (fun i => (δ i.rev)⁻¹) Z) : VanishesAtPole δ Z.flip := by
  refine ⟨?_, fun V m => ?_⟩
  · obtain ⟨f, k⟩ := exists_iso (X := 𝔫.X) (δ := δ) lev nil fun _ => rfl
    replace k := k Z
    rw [Oper.on, Oper.on, dif_pos Th.supp, dif_pos Th.supp] at k
    exact htpy_of_retract ⟨.ofEq f.hom_inv_id⟩ k h.1
  obtain ⟨e, he⟩ := exists_ps (X := 𝔫.X) (T := wild p _) (δ := δ) lev nil fun _ => rfl
  obtain ⟨V', f, m, hf, nat⟩ := exists_mod (X := 𝔫.X) lev nil m
  obtain ⟨t, ht, c⟩ := tensor (c := fun g => (OperatorDuality.tw A 𝔫.X .univ g).1) e f he hf fun g => by
    simp only [tw_eq, ← Units.val_mul, ← map_mul, ArtinAllFields.Cx.part_mul_compl, ArtinAllFields.Cx.Lc.part_univ]
  obtain ⟨i, a, b⟩ := exists_chains lev nil t ht
  exact nullOn_iso (h.2 V' m) i (a Z) fun φ => (nat φ).imp fun ψ h => b _ _ (c φ ψ h)

def ops {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] : 𝔫.Ops (n + 1) S R →+* 𝔫.Ops (n + 1) S R :=
  RingHom.pi fun i => Oper.flip.toRingHom.comp (Pi.evalRingHom _ i)

theorem vanishes_push_dual_of_inv_rev {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)]
    (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) (i : StageIndex₂) (nil : IsNilpotent (p : R i.1)) (Z : 𝔫.Ops (n + 1) S R) {δ : Fin (n + 1) → _ →* _}
    (h : VanishesAtPole (fun i => (δ i.rev)⁻¹) (𝔫.push S φ Z i)) : VanishesAtPole δ (𝔫.push S φ (ops Z) i) := by
  rw [show 𝔫.push S φ (ops Z) i = _ from (Z i).push_flip (𝔫.isLev S _) nil (φ i) (𝔫.isLev S _) le_rfl]
  exact dies_flip (𝔫.isLev S _) (by simpa using nil.map (φ i)) h

theorem pole_flip {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ] [Algebra (Witt p) Λ] {y : Sh.Datum (n + 1) Λ S} (sm : y.Small)
    (dp : S.IsDeep) (nu : ¬ IsUnit (p : Λ)) (l e : ℕ) : ∃ k, ∀ Z : 𝔫.Ops (n + 1) S (Sh.TruncatedStageRing Λ), (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Z i ∈ polar 𝔬 (Sh.TruncatedStageRing Λ i.1) n (𝔫.lev S i.2) e k) →
      ArtinAllFields.OperatorCalculus.Htpy (𝔫.sop ⊥ ((Ideal.Quotient.mk ((maximalIdeal Λ ^ l).map ((ultraLimitHom Λ).comp (Pi.constRingHom _ _)))).comp (Sh.lim Λ)) y.st (ops Z)) 0 := by
  have ok := sm.ok dp nu
  choose k z using fun j => exists_forall_polar_dies_of_isSt (n := n) 𝔬 (Sh.TruncatedStageRing Λ j) (ok.ring j) e
  refine ⟨k l, fun Z h => ?_⟩
  obtain ⟨μ, le, big⟩ : ∃ μ : ℕ → ℕ, (∀ j, μ j ≤ j) ∧ ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, μ i.1 = l := ⟨(min · l), fun _ => min_le_left _ _,
    Pat.eventually_stageUltrafilter_iff.2 (Nat.hyperfilter_le_atTop ((eventually_ge_atTop l).mono fun _ h => .of_forall fun _ => min_eq_right h))⟩
  obtain ⟨φ, x, al, ae, eq⟩ := exists_cut Λ le big
  have ok' : (y.st.map (Sh.sqMap (R' := fun j => Sh.TruncatedStageRing Λ (μ j)) φ)).Ok := ⟨dp, fun _ => ok.ring _, fun i =>
    ⟨fun t a u => (ok.small (μ i.1, i.2)).δ t a ((congrArg (fun z => IsUnit (z - 1)) (al i (y.δ t a))).mp u),
      fun v t u => (ok.small (μ i.1, i.2)).η v t ((congrArg IsUnit (al i (y.η v t))).mp u)⟩⟩
  rw [← eq]
  refine htpy_sop_zero_of_eventually_dies (R' := fun j => Sh.TruncatedStageRing Λ (μ j)) (by have := B.seven_le; omega) φ ok ok' ae _ ?_
  filter_upwards [h, big] with i h b
  refine OperatorDuality.vanishes_push_dual_of_inv_rev (R' := fun j => Sh.TruncatedStageRing Λ (μ j)) φ i (ok.ring _).nil Z ?_
  exact z (μ i.1) _ (fun t a => by rw [MonoidHom.inv_apply, ← map_inv]; exact 𝔫.isNilpotent_chrs_sub_one ok' i _ _) _ _
    (Th.push_mem_polar (R' := fun j => Sh.TruncatedStageRing Λ (μ j)) 𝔬 φ i (ok.ring _).nil (RingHom.ext fun w => al i (algebraMap _ _ w)) Z (by rwa [b]))

theorem ops_central {T : 𝔣.Ops 𝔫} (h : Central 𝔫 T) : Central 𝔫 (ops T) := fun v k =>
  ((Set.finite_le_nat (n + 1)).eventually_all.2 fun k _ => h v k).mono fun _ h => flip_central (𝔫.isLev S _) (Sh.isSt_st (Th.p_mem 𝔣) _).nil h k

theorem ops_apply {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] (T : 𝔫.Ops (n + 1) S R) (i) : ops T i = (T i).flip := rfl

theorem ops_const {D : Setting p} {S : D.K.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {T : 𝔣.Ops 𝔫} (h : 𝔣.IsConst T) : 𝔣.IsConst (ops T) := by
  unfold Frame.IsConst at h ⊢
  filter_upwards [h] with i h φ
  rw [ops_apply]
  exact Oper.Over.flip (𝔫.isLev S _) (Sh.isSt_st (Th.p_mem 𝔣) i.1).nil (h φ) (𝔫.isLev S _)

theorem exists_laws (dp : S.IsDeep) (v : IsOpChar 𝔣 𝔫 g θ) : ∃ H, Laws 𝔬 (fun Z : 𝔣.Ops 𝔫 => θ (ops Z)) H ∧ ∀ x : MatRep F.G (Fin (n + 1)) R, ∀ w ∉ S.primes,
    (eig 𝔣 g).hecke w = (x (frob w)).charpolyRev → H w = (dualRep x (frob w)).charpolyRev := by
  have l := laws 𝔬 dp v
  have big (w i) (lt : n + 1 < i) : θ (ops (𝔫.hecke _ S _ w i)) = 0 := by
    have : (𝔫.hecke _ S _ w i : 𝔣.Ops 𝔫) = 0 := funext fun a => if h : 𝔫.pl w a.2 ∈ 𝔫.lev S a.2 then if_pos h else hecke_big (𝔫.isLev S _) h lt
    rw [this, RingHom.map_zero]
    exact (Val.sum l (∅ : Finset Empty) (Z := Empty.elim) (r := Empty.elim) nofun).2
  have ex (w : F.Prime) : ∃ H : Polynomial R, ∀ i, θ (ops (𝔫.hecke _ S _ w i)) = H.coeff i :=
    ⟨(PowerSeries.mk fun i => θ (ops (𝔫.hecke _ S _ w i))).trunc (n + 2), fun i => by
      rw [PowerSeries.coeff_trunc, PowerSeries.coeff_mk]; split_ifs; exacts [rfl, big w i (by omega)]⟩
  choose H e using ex
  refine ⟨H, ⟨fun _ _ a b => (congrArg θ (ops.map_add _ _)).trans (v.add _ _ (ops_central a) (ops_central b)),
    fun _ _ a b => (congrArg θ (ops.map_mul _ _)).trans (v.mul _ _ (ops_central a) (ops_central b)),
    fun c => (congrArg θ (funext fun _ => Oper.flip.commutes _)).trans (l.scalar c), fun w _ => e w,
    fun e e' => let ⟨l, h⟩ := v.cont e; (pole_flip 𝔬 𝔣.small dp (Th.p_mem 𝔣) l e').imp fun _ k Z a b => h _ (ops_central a) (k Z b)⟩, fun x w o h => Polynomial.ext fun i => ?_⟩
  rw [← e, ← Matrix.reverse_charpoly]
  obtain lt | le := lt_or_ge (n + 1) i
  · rw [big w i lt, Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.reverse_natDegree_le _).trans_lt (by simpa using lt))]
  rw [show (dualRep x (frob w)).charpoly = _ from Matrix.charpoly_transpose (x (frob w)⁻¹), Matrix.reverse_charpoly]
  have rel := @rev_inv _ _ _ (x (frob w)⁻¹) (x (frob w)) (by rw [← map_mul]; simp)
  refine (IsUnit.of_mul_eq_one_right _ ((rel le_rfl).trans (by simp [Polynomial.coeff_zero_eq_eval_zero]))).mul_right_cancel ?_
  rw [rel le, ← h, ← l.hecke w o, ← l.hecke w o, ← v.mul _ _ (ops_central (Val.hecke l o i).1) (Val.hecke l o _).1]
  exact congrArg θ (funext fun _ => Oper.flip_hecke (𝔫.isLev S _) (Sh.isSt_st (Th.p_mem 𝔣) _).nil _ le)

theorem isSys_dual {𝔷 : OperatorMeasure 𝔫} {Θ} : 𝔷.dual.IsSys 𝔣 θ Θ ↔ 𝔷.IsSys 𝔣 (fun Z => θ (ops Z)) Θ := .rfl
theorem seq_dual (𝔷 : OperatorMeasure 𝔫) (c) : 𝔷.dual.seq 𝔣 c = ops (𝔷.seq 𝔣 c) := rfl
end OperatorDuality

namespace FieldChoices
theorem central_dual {c} (h : 𝔬.patchedTheta.IsSeq S c) : Central 𝔫 (𝔬.patchedTheta.dual.seq 𝔣 c) := by rw [OperatorDuality.seq_dual]; exact OperatorDuality.ops_central (𝔬.central h)

variable (dp : S.IsDeep) (v : IsOpChar 𝔣 𝔫 g θ)
include dp v

theorem exists_pole_dual : ∃ N : ℕ → ℕ, ∀ e c, 𝔬.patchedTheta.IsSeq S c → (∀ᶠ m in NatHyperfilter, (c m).k + N e < 0 ∧ ∀ a : (c m).S.LevelClassGroup, a ^ p ^ e ∈ (c m).U) →
    θ (𝔬.patchedTheta.dual.seq 𝔣 c) ∈ maximalIdeal R ^ e := by
  obtain ⟨H, l, -⟩ := OperatorDuality.exists_laws 𝔬 dp v
  choose k z using fun e => l.small e e
  simp only [OperatorDuality.seq_dual]
  exact ⟨fun e => (k e).natAbs, fun e c s h => z e _ (𝔬.central s) (Th.ae fun j => (h.and s).mono fun m ⟨⟨l, o⟩, a, b⟩ =>
    Th.op_polar 𝔬 (Th.nil_st 𝔣.Λ (Th.p_mem 𝔣) j) a (𝔫.isLev S m) b o (by beta_reduce at l; omega))⟩

theorem down_eq_dual {Θ} (h : 𝔬.patchedTheta.dual.IsSys 𝔣 θ Θ) {x : MatRep F.G (Fin (n + 1)) R} (hx : ∀ v ∉ S.primes, (eig 𝔣 g).hecke v = (x (frob v)).charpolyRev)
    {T T'} (m : 𝔬.X ⊔ S ≤ T) (l : T ≤ T') : down l (Θ T') = euler (dualRep x) T T' * Θ T :=
  let ⟨_, k, e⟩ := OperatorDuality.exists_laws 𝔬 dp v
  Th.down_of_steps _ Θ l fun _ _ l _ a _ => Th.step 𝔬 k (OperatorDuality.isSys_dual.1 h) (fun w o => e x w o (hx w o)) (m.trans a) l

theorem exists_sys_dual : ∃ Θ, 𝔬.patchedTheta.dual.IsSys 𝔣 θ Θ ∧ ∀ x : MatRep F.G (Fin (n + 1)) R, (∀ v ∉ S.primes, (eig 𝔣 g).hecke v = (x (frob v)).charpolyRev) →
    ∀ T ≥ 𝔬.X ⊔ S, ∀ T' (l : T ≤ T'), down l (Θ T') = euler (dualRep x) T T' * Θ T := by
  obtain ⟨H, l, -⟩ := OperatorDuality.exists_laws 𝔬 dp v
  choose! Θ h using Th.exists_co 𝔬 l
  have s := OperatorDuality.isSys_dual.2 ((Th.isSys_iff 𝔬 l).2 h)
  exact ⟨Θ, s, fun _ hx _ m _ => 𝔬.down_eq_dual dp v s hx m⟩
end FieldChoices

end ArtinAllFields.EF.MC
