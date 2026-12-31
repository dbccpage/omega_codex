import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.KoszulComplex
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.FaceChainMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.LocalCochainCalculus
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "𝔸" => MvPolynomial ι ℂ_[p]

section
variable {R : Type} [CommRing R] [Algebra ℂ_[p] R] {y : Pt p R} {N : AddSubgroup (AlexanderSpanierDeRhamCochain p R)}

structure IsIdeal (y : Pt p R) (N : AddSubgroup (AlexanderSpanierDeRhamCochain p R)) : Prop where
  null : ∀ {a}, a ∈ deRhamComplex.null y → a ∈ N
  mul : ∀ {a b}, a ∈ deRhamComplex.reg y → b ∈ N → a * b ∈ N

theorem ideal_null : IsIdeal y (deRhamComplex.null y) := ⟨id, fun _ => AlexanderSpanierDeRhamCochain.mul_null _⟩
theorem ideal_reg : IsIdeal y (deRhamComplex.reg y) := ⟨AlexanderSpanierDeRhamCochain.reg_of_null, AlexanderSpanierDeRhamCochain.reg_mul⟩
theorem ideal_bdd : IsIdeal y (AlexanderSpanierDeRhamCochain.bdd y 0) := ⟨fun h => AlexanderSpanierDeRhamCochain.bdd_of_small (AlexanderSpanierDeRhamCochain.small_of_null h) le_rfl, fun h k => (AlexanderSpanierDeRhamCochain.reg_mul_bdd h k).1⟩
theorem IsIdeal.smul (h : IsIdeal y N) (c : ℂ_[p]) {a} (k : a ∈ N) : c • a ∈ N := AlexanderSpanierDeRhamCochain.step_const_mul c a ▸ h.mul (AlexanderSpanierDeRhamCochain.reg_step _) k
def IsIdeal.mod (h : IsIdeal y N) : Submodule ℂ_[p] (AlexanderSpanierDeRhamCochain p R) := { N.toAddSubmonoid with smul_mem' := h.smul }
theorem mem_of_eq {a b : AlexanderSpanierDeRhamCochain p R} (h : a ∈ N) (e : b = a) : b ∈ N := e ▸ h

def ins (a : R) : AlexanderSpanierDeRhamCochain p R := AlexanderSpanierDeRhamCochain.ind {x | x a ≤ 1}

theorem ins_mem_null_of_one_lt {a : R} (h : 1 < y a) : ins a ∈ deRhamComplex.null y :=
  AlexanderSpanierDeRhamCochain.null_ind (((Pt.continuous_val a).tendsto y).eventually_const_lt h |>.mono fun _ => not_le_of_gt)
theorem ins_mem_reg (a : R) : ins a ∈ deRhamComplex.reg y := AlexanderSpanierDeRhamCochain.reg_step _
theorem faceCochain_mem_deg_zero (a : R) : (ins a : AlexanderSpanierDeRhamCochain p R) ∈ deRhamComplex.deg 0 := AlexanderSpanierDeRhamCochain.deg_ind _
theorem D_ins_mul (a : R) (b : AlexanderSpanierDeRhamCochain p R) : AlexanderSpanierDeRhamCochain.D (ins a * b) = AlexanderSpanierDeRhamCochain.D (ins a) * b + ins a * AlexanderSpanierDeRhamCochain.D b := by rw [AlexanderSpanierDeRhamCochain.D_mul (faceCochain_mem_deg_zero a), zpow_zero, one_smul]
theorem D_D_ins_mul (a : R) (b : AlexanderSpanierDeRhamCochain p R) : AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.D (ins a) * b) = -(AlexanderSpanierDeRhamCochain.D (ins a) * AlexanderSpanierDeRhamCochain.D b) := by
  rw [AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_D (faceCochain_mem_deg_zero a)), AlexanderSpanierDeRhamCochain.D_D, zero_mul, zero_add, zero_add, zpow_one]; module

theorem IsIdeal.differential_faceCochain_mul_mem (h : IsIdeal y N) (a : R) {b} (k : y a = 1 → b ∈ N) : AlexanderSpanierDeRhamCochain.D (ins a) * b ∈ N := by
  by_cases e : y a = 1
  exacts [h.mul (AlexanderSpanierDeRhamCochain.reg_D (ins_mem_reg a)) (k e), h.null (AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne e) _)]
theorem IsIdeal.inside (h : IsIdeal y N) (a : R) {b} (k : y a ≤ 1 → b ∈ N) : ins a * b ∈ N := by
  rcases le_or_gt (y a) 1 with e | e
  exacts [h.mul (ins_mem_reg a) (k e), h.null (AlexanderSpanierDeRhamCochain.null_mul (ins_mem_null_of_one_lt e) _)]
theorem IsIdeal.outside (h : IsIdeal y N) (a : R) {b} (k : 1 ≤ y a → b ∈ N) : ins a * b - b ∈ N := by
  rcases le_or_gt 1 (y a) with e | e
  · exact sub_mem (h.mul (ins_mem_reg a) (k e)) (k e)
  rw [← sub_one_mul, ins, AlexanderSpanierDeRhamCochain.ind, ← map_one AlexanderSpanierDeRhamCochain.step, ← map_sub]
  exact h.null (AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_step (((Pt.continuous_val a).tendsto y).eventually_lt_const e |>.mono fun _ h => by simp [h.le])) _)

theorem bdd_zero {G : CylinderFunction ℂ_[p] R} {H} (hG : y.IsAnalyticNear G) (hH : y.IsAnalyticNear H) (P : MvPolynomial R ℂ_[p]) (hP : MvPolynomial.aeval id P = 0)
    (e : ∀ᶠ u in y.near, G u = P.eval u * H u) : AlexanderSpanierDeRhamCochain.fn G ∈ AlexanderSpanierDeRhamCochain.bdd y 0 := by
  obtain ⟨r, h⟩ := hH.exists_tendsto
  have := (y.tendsto_eval P).mul h
  rw [hP, map_zero, zero_mul] at this
  exact AlexanderSpanierDeRhamCochain.bdd_fn hG (this.congr' (e.mono fun u e => by simp [e]))

theorem inv_near {ε : ℝ} {a : R} (h0 : 0 < ε) (h : ε < y a) : ∀ᶠ u in y.near, u a ≠ 0 ∧ (CylinderFunction.inv ε a : CylinderFunction ℂ_[p] R) u = (u a)⁻¹ :=
  ((y.tendsto_coord a).eventually_const_lt h).mono fun _ h => ⟨norm_pos_iff.1 (h0.trans h), if_pos ⟨h0, h⟩⟩

theorem symbol_near (z : ι → R) (e : ι → ℕ) : AlexanderSpanierDeRhamCochain.prod (fun i => AlexanderSpanierDeRhamCochain.D (ins (z i))) * AlexanderSpanierDeRhamCochain.fn (∏ i, CylinderFunction.inv (1 / 2) (z i) ^ (e i + 1)) -
    AlexanderSpanierDeRhamCochain.symbol (fun _ => 1) (fun i => z i ^ (e i + 1)) ∈ AlexanderSpanierDeRhamCochain.bdd y 0 := by
  have e1 (i) : (AlexanderSpanierDeRhamCochain.inv (1 / 2) (z i ^ (e i + 1)) * AlexanderSpanierDeRhamCochain.radialCocycle 1 (z i ^ (e i + 1)) : AlexanderSpanierDeRhamCochain p R) = AlexanderSpanierDeRhamCochain.D (ins (z i)) * AlexanderSpanierDeRhamCochain.fn (.inv (1 / 2) (z i ^ (e i + 1))) := by
    rw [AlexanderSpanierDeRhamCochain.inv, AlexanderSpanierDeRhamCochain.fn_comm, AlexanderSpanierDeRhamCochain.radialCocycle, ins]
    simp only [map_pow, pow_le_one_iff_of_nonneg (Pt.nonneg _ _) (Nat.succ_ne_zero _)]
  simp only [AlexanderSpanierDeRhamCochain.symbol, e1, AlexanderSpanierDeRhamCochain.prod, ← Finset.prod_map_toList]
  refine And.left (b := (Finset.univ.toList.map fun i => AlexanderSpanierDeRhamCochain.D (ins (z i)) * AlexanderSpanierDeRhamCochain.fn (.inv (1 / 2) (z i ^ (e i + 1)))).prod ∈ deRhamComplex.reg y) ?_
  induction Finset.univ.toList (α := ι) with
  | nil => exact ⟨by simp, mem_of_eq (AlexanderSpanierDeRhamCochain.reg_step 1) (map_one _).symm⟩
  | cons i l ih =>
    have l1 (h : y (z i) = 1) : 1 / 2 < y (z i) := by linarith
    have l2 (h : y (z i) = 1) : 1 / 2 < y (z i ^ (e i + 1)) := by norm_num [h]
    have a1 (h) : CylinderFunction.inv (1 / 2) (z i) ^ (e i + 1) ∈ Calc.analyticCylSubalgebra y := pow_mem (S := Calc.analyticCylSubalgebra y) (Pt.isAnalytic_cylinderInv (l1 h)) _
    have a2 (h) : _ ∈ Calc.analyticCylSubalgebra y := Pt.isAnalytic_cylinderInv (l2 h)
    have := ideal_bdd.differential_faceCochain_mul_mem (z i) fun h => bdd_zero (sub_mem (a1 h) (a2 h)) (Pt.IsAnalyticNear.mul (a1 h) (a2 h))
      (.X (z i ^ (e i + 1)) - .X (z i) ^ (e i + 1)) (by simp) (by
        filter_upwards [inv_near one_half_pos (l1 h), inv_near one_half_pos (l2 h)] with u ⟨_, a⟩ ⟨_, b⟩
        simp only [CylinderFunction.sub_apply, CylinderFunction.pow_apply, Pi.mul_apply, a, b, map_sub, map_pow, MvPolynomial.eval_X, inv_pow]; field_simp)
    simp only [List.map_cons, List.prod_cons]
    refine ⟨mem_of_eq (add_mem (ideal_bdd.mul (ideal_reg.differential_faceCochain_mul_mem (z i) fun h => AlexanderSpanierDeRhamCochain.reg_fn (a1 h)) ih.1) (AlexanderSpanierDeRhamCochain.reg_mul_bdd ih.2 this).2) ?_,
      AlexanderSpanierDeRhamCochain.reg_mul (ideal_reg.differential_faceCochain_mul_mem (z i) fun h => AlexanderSpanierDeRhamCochain.reg_fn (a2 h)) ih.2⟩
    rw [map_sub, mul_sub, mul_sub, sub_mul, sub_add_sub_cancel, map_mul, (AlexanderSpanierDeRhamCochain.fn_comm _ _).symm.mul_mul_mul_comm]
end

section
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M] (d : M →ₗ[ℂ_[p]] M) (π : ι → M →ₗ[ℂ_[p]] M) (σ : ℂ_[p])
  (e : M →ₗ[ℂ_[p]] AlexanderSpanierDeRhamCochain p (MvPolynomial ι ℂ_[p]))

def Θ : M →ₗ[ℂ_[p]] AlexanderSpanierDeRhamCochain p 𝔸 := faces AlexanderSpanierDeRhamCochain.D (fun i => ins (.X i)) d π σ e Finset.univ.toList

variable {d π σ e} {y : Pt p (MvPolynomial ι ℂ_[p])} {N : AddSubgroup (AlexanderSpanierDeRhamCochain p (MvPolynomial ι ℂ_[p]))} {P : List ι → Set M} {x : M}

theorem Θ_out {i} (h : 1 < y (.X i)) : Θ d π σ e x ∈ deRhamComplex.null y :=
  faces_out (D := AlexanderSpanierDeRhamCochain.D) (ρ := fun i => (ins (.X i) : AlexanderSpanierDeRhamCochain p 𝔸)) (ideal_null (y := y)).mod (fun _ _ h => ⟨AlexanderSpanierDeRhamCochain.mul_null _ h, AlexanderSpanierDeRhamCochain.mul_null _ h⟩) (j := i)
    (fun _ => ⟨AlexanderSpanierDeRhamCochain.null_mul (ins_mem_null_of_one_lt h) _, AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_D (ins_mem_null_of_one_lt h)) _⟩) (by simp) x

variable (hP : ∀ T i, ∀ x ∈ P T, x - π i x ∈ P T ∧ π i (d x) ∈ P (i :: T)) (hx : x ∈ P [])
include hP hx

theorem Θ_deg (he : ∀ T, ∀ x ∈ P T, e x ∈ deRhamComplex.deg (T.length - 1)) : Θ d π σ e x ∈ deRhamComplex.deg (Fintype.card ι - 1) := by
  rw [← Finset.card_univ, ← Finset.length_toList]
  exact faces_deg (D := AlexanderSpanierDeRhamCochain.D) (ρ := fun i => (ins (.X i) : AlexanderSpanierDeRhamCochain p 𝔸)) hP (AlexanderSpanierCochain₃.deg Form.deg) (fun k i b h => ⟨zero_add k ▸ AlexanderSpanierDeRhamCochain.deg_mul (faceCochain_mem_deg_zero _) h, AlexanderSpanierDeRhamCochain.deg_mul (k := 1) (l := k) (AlexanderSpanierDeRhamCochain.deg_D (k := 0) (faceCochain_mem_deg_zero (.X i : 𝔸))) h⟩) he _ hx

theorem Θ_mem (hN : IsIdeal y N) (he : (∀ i, y (.X i) ≤ 1) → ∀ T, (∀ i, y (.X i) < 1 → i ∈ T) → ∀ x ∈ P T, e x ∈ N) : Θ d π σ e x ∈ N := by
  by_cases! h : ∃ i, 1 < y (.X i)
  · exact hN.null (Θ_out h.choose_spec)
  exact faces_in hN.mod (fun _ _ h => ⟨hN.inside _ fun _ => h, hN.differential_faceCochain_mul_mem _ fun _ => h⟩) hP (S := {i | y (.X i) < 1})
    (fun i h _ => hN.differential_faceCochain_mul_mem _ fun k => absurd k (ne_of_lt h)) (he h) (by simp) hx

theorem D_Θ (hN : IsIdeal y N) (dd : ∀ x, d (d x) = 0) (hπ : ∀ i x, π i (d (π i x)) = d (π i x))
    (he : (∀ i, y (.X i) ≤ 1) → ∀ T, (∀ i, y (.X i) < 1 → i ∈ T) → ∀ x ∈ P T, AlexanderSpanierDeRhamCochain.D (e x) - e (d x) ∈ N) :
    AlexanderSpanierDeRhamCochain.D (Θ d π 1 e x) - (-1 : ℂ_[p]) ^ Fintype.card ι • Θ d π 1 e (d x) ∈ N := by
  rw [Θ, D_faces (fun _ => D_ins_mul _) (fun _ => D_D_ins_mul _) dd hπ, Finset.length_toList, Finset.card_univ, smul_add, add_sub_cancel_left]
  exact hN.smul _ (Θ_mem hP hx hN he)
end

variable (Δ : MvPolynomial ι ℂ_[p])

def d₀ : Module.End ℂ_[p] (TorusLaurentSeries p (Option ι) × TorusLaurentSeries p (Option ι)) := .inr _ _ _ ∘ₗ nab Δ none ∘ₗ .fst _ _ _
def π₀ (i : ι) : Module.End ℂ_[p] (TorusLaurentSeries p (Option ι) × TorusLaurentSeries p (Option ι)) := .prodMap (pr (some i)) (pr (some i))
def e₀ : TorusLaurentSeries p (Option ι) × TorusLaurentSeries p (Option ι) →ₗ[ℂ_[p]] AlexanderSpanierDeRhamCochain p 𝔸 := AlexanderSpanierDeRhamCochain.fn.toLinearMap ∘ₗ evalAtDelta Δ ∘ₗ .snd _ _ _
@[simp] theorem d₀_apply (x) : d₀ Δ x = (0, nab Δ none x.1) := rfl
@[simp] theorem π₀_apply (i : ι) (x) : π₀ (p := p) i x = (pr (some i) x.1, pr (some i) x.2) := rfl
theorem e₀_apply (x) : e₀ Δ x = AlexanderSpanierDeRhamCochain.fn (evalAtDelta Δ x.2) := rfl

def side₁ : TorusLaurentSeries p (Option ι) →ₗ[ℂ_[p]] AlexanderSpanierDeRhamCochain p 𝔸 := Θ (d₀ Δ) π₀ 1 (e₀ Δ) ∘ₗ .inl _ _ _
def torus : TorusLaurentSeries p (Option ι) →ₗ[ℂ_[p]] AlexanderSpanierDeRhamCochain p 𝔸 := Θ (d₀ Δ) π₀ 1 (e₀ Δ) ∘ₗ .inr _ _ _

theorem πd₀ (i : ι) (x) : π₀ i (d₀ Δ (π₀ i x)) = d₀ Δ (π₀ i x) := by simp [proj_eq_self_of_mem_support (nabla_mem_supported_Ici Δ (proj_mem₂ _ _) _)]

theorem torus_congr {a b} (h : ∀ m f, rd m f a = rd m f b) : torus Δ a = torus Δ b := by
  rw [← sub_eq_zero, ← map_sub]
  exact eq_zero_of_residue_eq_zero _ (fun i c => faces_kill (πd₀ Δ i) (fun _ _ => Prod.ext (nonnegPart_comm ..) (nonnegPart_comm ..)) (by simp) (by simp)) (by simp [h])

theorem evalSeries_dirac (b u) : evalAtDelta Δ (dirac b) u = mono (b none) (pc Δ u) * ∏ i, mono (b (some i)) (u (.X i)) := by
  simp [evalAtDelta, sumAt_apply, total, dirac, term, pc]

theorem mono_one (t : ℂ_[p]) : mono 0 t = 1 := by rw [mono_eq (by simp [mem_retainedExponents]), zpow_zero]

theorem torus_dirac (e : ι →₀ ℕ) (y) : torus Δ (dirac (ix 0 e)) - AlexanderSpanierDeRhamCochain.symbol (fun _ => 1) (fun i => .X i ^ (e i + 1)) ∈ AlexanderSpanierDeRhamCochain.bdd y 0 := by
  rw [torus, LinearMap.comp_apply, Θ, faces_top (fun i => Prod.ext (by simp) (TorusLaurentSeries.ext fun a => ?_)) (by simp), e₀_apply, LinearMap.inr_apply,
    show evalAtDelta Δ (dirac (ix 0 e)) = ∏ i, CylinderFunction.inv (1 / 2) (.X i) ^ (e i + 1) from CylinderFunction.ext fun u => ?_]
  · exact symbol_near _ _
  · rw [evalSeries_dirac, exponentIndex_none, mono_one, one_mul, ← CylinderFunction.ev_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [CylinderFunction.ev_apply, CylinderFunction.pow_apply, CylinderFunction.inv_apply, show ix 0 e (some i) = .negSucc (e i) by simp; omega]
    split_ifs with h
    · rw [mono_eq ⟨fun _ => h.2, by simp⟩, zpow_negSucc, inv_pow]
    · rw [mono_zero fun k => h ⟨one_half_pos, k.1 (by simp)⟩, zero_pow (by simp)]
  · simp [dirac]; rintro h rfl; rw [exponentIndex_some] at h; omega

theorem side_deg (a) : side₁ Δ a ∈ deRhamComplex.deg (Fintype.card ι - 1) := by
  refine Θ_deg (P := fun T => {x : TorusLaurentSeries p _ × TorusLaurentSeries p _ | (T ≠ [] → x.1 = 0) ∧ (T.length ≠ 1 → x.2 = 0)}) (fun T i x ⟨h, k⟩ => ?_) (by simp) fun T x h => ?_
  · simp +contextual [h, k]
  by_cases e : T.length = 1
  · rw [e]; exact AlexanderSpanierDeRhamCochain.deg_fn _
  · rw [e₀_apply, h.2 e, map_zero, map_zero]; exact zero_mem _

theorem side_loc {y : Pt p 𝔸} {a A} (h : a ∈ sup p none A) (hA : ∀ n ∈ A, n ∈ retainedExponents (y Δ) ∧ n + 1 ∈ retainedExponents (y Δ)) : side₁ Δ a ∈ deRhamComplex.reg y ∧
    AlexanderSpanierDeRhamCochain.D (side₁ Δ a) - (-1 : ℂ_[p]) ^ Fintype.card ι • torus Δ (nab Δ none a) ∈ AlexanderSpanierDeRhamCochain.bdd y 0 := by
  let P (T : List ι) := {x : TorusLaurentSeries p (Option ι) × TorusLaurentSeries p (Option ι) | x.1 ∈ sup p none A ∧ x.2 ∈ sup p none (retainedExponents (y Δ)) ∧
    ∀ i ∈ T, x.1 ∈ sup p (some i) (.Ici 0) ∧ x.2 ∈ sup p (some i) (.Ici 0)}
  have q {c : TorusLaurentSeries p (Option ι)} {j B} (h : c ∈ sup p j B) (i) := sub_mem h (nonnegPart_mem_supported h i)
  have hP (T i) : ∀ x ∈ P T, x - π₀ i x ∈ P T ∧ π₀ i (d₀ Δ x) ∈ P (i :: T) := fun x ⟨h1, h2, h3⟩ =>
    ⟨⟨q h1 _, q h2 _, fun j l => ⟨q (h3 j l).1 _, q (h3 j l).2 _⟩⟩, nonnegPart_mem_supported (zero_mem _) _,
      nonnegPart_mem_supported (sub_mem (sup_act' _ (sup_mono h1 fun n h => (hA n h).1)) (sup_shift h1 fun n h => by simpa using (hA n h).2)) _,
      List.forall_mem_cons.2 ⟨⟨proj_mem₂ _ _, proj_mem₂ _ _⟩, fun j l => ⟨nonnegPart_mem_supported (zero_mem _) _, nonnegPart_mem_supported (nabla_mem_supported_Ici Δ (h3 j l).1 none) _⟩⟩⟩
  have hx : (a, 0) ∈ P [] := ⟨h, zero_mem _, by simp⟩
  have an (le : ∀ i, y (.X i) ≤ 1) {T} (hT : ∀ i, y (.X i) < 1 → i ∈ T) {x} (h : x ∈ P T) : y.IsAnalyticNear (evalAtDelta Δ x.2) :=
    OnFace.isAnalytic_evalSeries_of_onFace (fun i => ⟨le i, fun l => (h.2.2 i (hT i l)).2⟩) h.2.1
  refine ⟨Θ_mem hP hx ideal_reg fun le T hT x h => AlexanderSpanierDeRhamCochain.reg_fn (an le hT h), D_Θ hP hx ideal_bdd (by simp) (πd₀ Δ) fun le T hT x h => ?_⟩
  rw [e₀_apply, e₀_apply]
  refine sub_mem (AlexanderSpanierDeRhamCochain.bdd_of_small (AlexanderSpanierDeRhamCochain.small_D_fn (an le hT h)) le_rfl) (ideal_bdd.null (AlexanderSpanierDeRhamCochain.null_fn ?_))
  filter_upwards [OnFace.eventually_evalSeries_act Δ (fun i => ⟨le i, fun l => (h.2.2 i (hT i l)).1⟩) Δ,
    eventually_evalSeries_shift Δ (y := y) none (.inr zero_le_one) (sup_mono h.1 hA)] with u a b
  simp [nab, a, b]

def Bounds (φ : AlexanderSpanierDeRhamCochain p 𝔸) : Prop := ∃ b ∈ deRhamComplex.deg (Fintype.card ι - 1), ∀ y : Pt p 𝔸,
  b ∈ deRhamComplex.reg y ∧ (∀ i, 1 < y (.X i) → b ∈ deRhamComplex.null y) ∧ φ - AlexanderSpanierDeRhamCochain.D b ∈ AlexanderSpanierDeRhamCochain.bdd y 0

theorem bounds_side {a r} (ha : ∀ m f, rd m f (nab Δ none a) = 0) (hr : ∀ m f, rd m f r = if m = 0 then rd (-1) f a else 0) :
    Bounds (AlexanderSpanierDeRhamCochain.D (ins Δ) * side₁ Δ a + (-1 : ℂ_[p]) ^ Fintype.card ι • torus Δ r) := by
  have t0 : torus Δ (nab Δ none a) = 0 := (torus_congr Δ (b := 0) (by simpa)).trans (map_zero _)
  have t1 : torus Δ (nab Δ none (pr none a)) = torus Δ r := torus_congr Δ fun m f => by
    simp only [nab, LinearMap.sub_apply, map_sub, residue_act₂, rd_shift_single, residue_nonnegPart, sub_eq_zero] at ha ⊢
    rw [hr, ha]; split_ifs <;> first | omega | simp [*]
  have dg (a) := zero_add (Fintype.card ι - 1 : ℤ) ▸ AlexanderSpanierDeRhamCochain.deg_mul (faceCochain_mem_deg_zero Δ) (side_deg Δ a)
  refine ⟨_, add_mem (dg (pr none a)) (sub_mem (dg (a - pr none a)) (side_deg Δ (a - pr none a))), fun y => ?_⟩
  have h1 (l : y Δ ≤ 1) := side_loc Δ (y := y) (proj_mem₂ none a) fun n (h : 0 ≤ n) =>
    ⟨⟨fun _ => by omega, fun _ => by linarith⟩, fun _ => by omega, fun _ => by linarith⟩
  have h2 (l : 1 ≤ y Δ) := side_loc Δ (y := y) (a := a - pr none a) (A := .Iio 0) (fun b h => by simp [not_lt.1 (mt Set.mem_Iio.2 h)])
    fun n (h : n < 0) => ⟨⟨fun _ => by linarith, fun _ => by omega⟩, fun _ => by linarith, fun _ => by omega⟩
  refine ⟨add_mem (ideal_reg.inside Δ (h1 · |>.1)) (ideal_reg.outside Δ (h2 · |>.1)),
    fun i h => add_mem (ideal_null.inside Δ fun _ => Θ_out h) (ideal_null.outside Δ fun _ => Θ_out h),
    mem_of_eq (neg_mem (add_mem (ideal_bdd.inside Δ (h1 · |>.2)) (ideal_bdd.outside Δ (h2 · |>.2)))) ?_⟩
  simp only [map_add, map_sub, D_ins_mul, t0, t1, mul_sub, mul_smul_comm, mul_zero]
  module

end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
