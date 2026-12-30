import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.Cocycles
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.NormalFrame

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.J
open Raw ThetaSystemData
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {z : Fin n → ℂ}

theorem partialDeriv_exp_mul_translate {f : (Fin g → ℂ) → ℂ} (h : AnalyticEverywhere f) (a u : Fin g → ℂ) (c : ℂ) (k b) :
    pd k (fun b => exp (a ⬝ᵥ b + c) * f (u + b)) b = exp (a ⬝ᵥ b + c) * (a k * f (u + b) + pd k f (u + b)) := by
  have p := ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasFDerivAt_apply (𝕜 := ℂ) j b).const_mul (a j)).add_const c).cexp
  have q : HasFDerivAt (fun b => exp (a ⬝ᵥ b + c) * f (u + b)) _ b := p.mul ((h.has (u + b)).comp b ((hasFDerivAt_id b).const_add u))
  rw [pd, q.fderiv]
  simp [pd, Pi.single_apply, dotProduct]
  ring
theorem p4 (P : Matrix (Fin g) (Fin (g + g)) ℂ) (m) : ((4 : ℂ) • P) *ᵥ zc m = P *ᵥ zc (4 • m) := by
  rw [smul_mulVec, ← mulVec_smul]; congr 1; ext; simp [zc]
theorem td (hF : Facts g) {Z c l} (s : Std Φ Z c) (h : Φ.Fam l) (t : z ∈ Φ.T) (H : ∀ i, Φ.θ i z ∈ Th Φ z 1) :
    ThetaSystemData ((4 : ℂ) • Φ.P z) (Φ.θ · z) := by
  obtain ⟨Θ, -, -, p, -, q⟩ := h.klein z t
  refine ⟨fun i => JointlyAnalyticOn.jets (h.an.2.2 i) t, fun i => ?_, fun v => by simpa only [q] using Θ.nz v, fun v => ?_,
    fun m v => ⟨_, exp_ne_zero _, fun i => by rw [p4]; exact (H i).2 m v⟩⟩
  · obtain ⟨β, hβ⟩ := s.th
    obtain ⟨ν, a, b⟩ := hβ z t
    obtain ⟨x, hx⟩ := hF.big _ (s.sieg z t).1
    refine ⟨_, right_ne_zero_of_mul ((b i (x - ch (β i))).trans_ne (mul_ne_zero a (norm_pos_iff.1 ?_)))⟩
    rw [X0, norm_translate_apply, sub_add_cancel]; linarith
  · obtain ⟨x, hx⟩ := Θ.onto ((4 : ℂ)⁻¹ • v)
    exact ⟨x, by rw [smul_mulVec, ← p, hx, smul_smul]; simp⟩
theorem exists_section_and_invertible_matrix (T : ThetaSystemData ((4 : ℂ) • Φ.P z) (Φ.θ · z)) (H : ∀ i, Φ.θ i z ∈ Th Φ z 1) (L : AH.Leg ((2 * Real.pi * I : ℂ) • Φ.per z)) :
    ∃ (s : (Fin g → ℂ) → Fin (g + g) → ℂ) (β : Mat ℂ g), (∀ v, Φ.P z *ᵥ s v = v) ∧ β.det ≠ 0 ∧
      ∀ i k, let ph := fun v => pd k (Φ.θ i z) v / Φ.θ i z v - (Φ.η z *ᵥ s v) k
        ph ∈ T.Pl i i ∧ ∀ l, ∀ v ∈ U (Φ.θ · z), dbar l ph v = β k l := by
  obtain ⟨e, he⟩ := exists_iso (P := Φ.P z) fun v => by
    obtain ⟨x, hx⟩ := T.onto ((4 : ℂ) • v)
    exact ⟨x, smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0) ((smul_mulVec _ _ _).symm.trans hx)⟩
  let M : Fin g → (Fin g → ℂ) →L[ℝ] ℂ := fun k => ∑ j, Φ.η z k j • (ofRealCLM.comp (ContinuousLinearMap.proj j)).comp e.symm.toContinuousLinearMap
  have hM : ∀ k v, (Φ.η z *ᵥ rc (e.symm v)) k = M k v := fun k v => by simp [M, mulVec, dotProduct, rc]
  refine ⟨fun v => rc (e.symm v), of fun k l => -((M k (Pi.single l 1) + I * M k (Pi.single l I)) / 2), fun v => by
    rw [← he, e.apply_symm_apply], fun d => ?_, fun i k => ?_⟩
  · obtain ⟨a, a0, ha⟩ := exists_vecMul_eq_zero_iff.2 d
    have q := lin_of (∑ k, a k • M k) fun l => by
      have := congrFun ha l
      simp only [vecMul, dotProduct, of_apply, mul_neg, Finset.sum_neg_distrib, Pi.zero_apply, neg_eq_zero] at this
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.sum_div, ← this]
      exact Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨c, hc⟩ : ∃ c : Fin g → ℂ, ∀ u, (∑ k, a k • M k) u = ∑ k, c k * u k := ⟨_, q⟩
    have y : Fin.append (-c) a ᵥ* ((2 * Real.pi * I : ℂ) • Φ.per z) = 0 := funext fun j => by
      have r : rc (Pi.single j 1 : Fin (g + g) → ℝ) = Pi.single j 1 := by ext i; by_cases h : i = j <;> simp [rc, h]
      have := hc (e (Pi.single j 1))
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, ← hM, e.symm_apply_apply] at this
      rw [he, r, ← (top_per Φ z).1, ← (top_per Φ z).2] at this
      generalize (2 * Real.pi * I : ℂ) • Φ.per z = O at this
      simp only [mulVec_single_one, col_apply, AH.top, AH.bot, submatrix_apply, id] at this
      simp only [vecMul, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right, this, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
        neg_add_cancel, Pi.zero_apply]
    have := eq_zero_of_vecMul_eq_zero ((isUnit_iff_isUnit_det _).1 L.isUnit).ne_zero y
    exact a0 (funext fun k => by simpa [-Fin.natAdd_eq_addNat] using congrFun this (Fin.natAdd g k))
  · simp only [hM]
    have a := T.an i
    refine ⟨⟨⟨1, _, ((T.cs i).mul (smooth_of_analyticEverywhere (a.pd k))).sub (((T.cs i).mul (T.cs i)).mul (M k).contDiff), fun v t => ?_⟩, fun m v t => ?_⟩, fun l v t => ?_⟩
    · have := t i
      field_simp
    · have b := partialDeriv_exp_mul_translate a 0 (Φ.P z *ᵥ zc (4 • m)) 0 k v
      have c := partialDeriv_exp_mul_translate a (Φ.η z *ᵥ zc (4 • m)) 0 ((Φ.η z *ᵥ zc (4 • m)) ⬝ᵥ Φ.P z *ᵥ zc (2 • m)) k v
      have d := (H i).2 m
      simp only [Nat.cast_one, one_mul, dotProduct_add] at d
      simp only [zero_dotProduct, add_zero, Complex.exp_zero, one_mul, Pi.zero_apply, zero_mul, zero_add, add_comm (Φ.P z *ᵥ _)] at b c
      have f : M k (Φ.P z *ᵥ zc (4 • m)) = (Φ.η z *ᵥ zc (4 • m)) k := by rw [← hM, ← realToComplexVec_intToRealVec, ← he, e.symm_apply_apply]
      have := t i
      beta_reduce
      rw [p4, ← b, funext d, c, d, map_add, f]
      field_simp
      ring
    · have b : AnalyticAt ℂ (fun v => pd k (Φ.θ i z) v / Φ.θ i z v) v := (a.pd k v).fun_div (a v) (t i)
      refine (dbar_sub₂ (b.contDiffAt.restrict_scalars ℝ) (M k).contDiff.contDiffAt).trans ?_
      rw [dbar_eq_zero_of_differentiableAt₃ b.differentiableAt, dbar, (M k).fderiv, zero_sub]; rfl

theorem psi_ne {i x} : Φ.Ψ i x z 0 ≠ 0 ↔ Φ.θ i z (Φ.P z *ᵥ x) ≠ 0 := by simp [Raw.Ψ]
theorem tot_u (w : Tot Φ {z}) : Φ.P z *ᵥ w.1.2 ∈ U (Φ.θ · z) := fun i => psi_ne.1 (by have h := w.2.2 i; rwa [show w.1.1 = z from w.2.1] at h)
variable {A : Subring (Tot Φ {z} → ℂ)} {X : Dat A 0 g Φ.ι} (M : Model Φ {z} Set.univ Fin.elim0 A X) (T : ThetaSystemData ((4 : ℂ) • Φ.P z) (Φ.θ · z))
def Gd (A : Subring (Tot Φ {z} → ℂ)) (i j : Φ.ι) : Subring A where
  carrier := {x | ∃ φ ∈ T.Pl i j, Hol (Φ.θ · z) φ ∧ ∀ w, x.1 w = φ (Φ.P z *ᵥ w.1.2)}
  mul_mem' := fun ⟨φ, a, b, c⟩ ⟨ψ, a', b', c'⟩ => ⟨_, mul_mem a a', fun v t k => by simp [dbar_mul₂ (ca a t) (ca a' t), b v t, b' v t],
    fun w => by simp [c, c']⟩
  add_mem' := fun ⟨φ, a, b, c⟩ ⟨ψ, a', b', c'⟩ => ⟨_, add_mem a a', fun v t k => by simp [dbar_add₃ (ca a t) (ca a' t), b v t, b' v t],
    fun w => by simp [c, c']⟩
  one_mem' := ⟨1, one_mem _, fun _ _ _ => dbar_eq_zero_of_differentiableAt₃ (differentiableAt_const _), fun _ => rfl⟩
  zero_mem' := ⟨0, zero_mem _, fun _ _ _ => dbar_eq_zero_of_differentiableAt₃ (differentiableAt_const _), fun _ => rfl⟩
  neg_mem' := fun ⟨φ, a, b, c⟩ => ⟨_, Subalgebra.smul_mem _ a (-1), fun v t k => by rw [dbar_smul₂ _ (ca a t), b v t, mul_zero], fun w => by simp [c]⟩
include M
theorem l_cst {x} (h : x ∈ X.L) : ∃ c, ∀ w, x.1 w = c := by
  have : x.1 ∈ X.L.map A.subtype := ⟨x, h, rfl⟩
  rw [M.L_eq] at this
  obtain ⟨c, hc⟩ := (Subring.closure_le (t := (Pi.constRingHom _ ℂ).range)).2 (by
    rintro _ (⟨c, -, rfl⟩ | ⟨f, -, rfl⟩)
    exacts [⟨c, rfl⟩, ⟨f z, funext fun w => congrArg f w.2.1.symm⟩]) this
  exact ⟨c, fun w => (congrFun hc w).symm⟩
theorem cst_l (c : ℂ) : ∃ x : X.L, ∀ w, x.1.1 w = c := by
  obtain ⟨x, h, e⟩ : (fun _ => c) ∈ X.L.map A.subtype := M.L_eq ▸ Subring.subset_closure (.inl ⟨c, trivial, rfl⟩)
  exact ⟨⟨x, h⟩, congrFun e⟩
theorem u_val (i j w) : (X.u i j).1 w = (Φ.θ i z (Φ.P z *ᵥ w.1.2))⁻¹ * Φ.θ j z (Φ.P z *ᵥ w.1.2) := by
  rw [(M.val w).1, w.2.1, Raw.Ψ, Raw.Ψ, mul_div_mul_left _ _ (exp_ne_zero _), add_zero, div_eq_inv_mul]
include T
theorem phi_apply_eq_partialDeriv_div_sub (i k w) : (X.ph i k).1 w = pd k (Φ.θ i z) (Φ.P z *ᵥ w.1.2) / Φ.θ i z (Φ.P z *ᵥ w.1.2) - (Φ.η z *ᵥ w.1.2) k := by
  have e : Φ.Ψ i w.1.2 z = fun b => exp ((-Φ.η z *ᵥ w.1.2) ⬝ᵥ b + -((Φ.η z *ᵥ w.1.2) ⬝ᵥ (1 / 2 : ℂ) • Φ.P z *ᵥ w.1.2)) *
      Φ.θ i z (Φ.P z *ᵥ w.1.2 + b) := funext fun b => by rw [Raw.Ψ, dotProduct_add, neg_add, add_comm (-_), neg_mulVec, neg_dotProduct]
  have := tot_u w i
  rw [(M.val w).2.1, w.2.1, e, partialDeriv_exp_mul_translate (T.an i), mul_div_mul_left _ _ (exp_ne_zero _), add_zero, neg_mulVec, Pi.neg_apply]
  field_simp
  ring
theorem b_le {s : Set Φ.ι} {i j} (h : s ⊆ {i, j}) : X.B s ≤ Gd T A i j := by
  rw [(M.gen.1 s).1]
  refine Subring.closure_le.2 ?_
  rintro x (hx | ⟨a, ha, b, rfl⟩)
  · obtain ⟨c, hc⟩ := l_cst M hx
    exact ⟨_, Subalgebra.algebraMap_mem _ c, fun _ _ _ => dbar_eq_zero_of_differentiableAt₃ (differentiableAt_const _), hc⟩
  · have p : (fun v => (Φ.θ a z v)⁻¹ * Φ.θ b z v) ∈ T.Pl a a := ⟨⟨1, _, (T.cs a).mul (T.cs b), fun v t => by
      have := t a; field_simp⟩, fun m v t => by
        obtain ⟨c, c0, e⟩ := T.fac m v
        simp only [e]; field_simp⟩
    refine ⟨_, ?_, fun v t k => dbar_eq_zero_of_differentiableAt₃ (((T.an a v).fun_inv (t a)).fun_mul (T.an b v)).differentiableAt, u_val M a b⟩
    rcases h ha with rfl | rfl
    exacts [(left p _).1, (left p _).2]
theorem b_of (H : ∀ i, Φ.θ i z ∈ Th Φ z 1) (S : ∀ r, Th Φ z (2 ^ r) = frm Φ z '' {F | F.IsHomogeneous (2 ^ r)}) {i φ} (a : φ ∈ T.Pl i i)
    (b : Hol (Φ.θ · z) φ) : ∃ x ∈ X.B {i}, ∀ w, x.1 w = φ (Φ.P z *ᵥ w.1.2) := by
  have ev : ∀ F : MP Φ.ι ℂ, ∃ x ∈ X.B {i}, ∀ w, x.1 w = MvPolynomial.eval (fun j => (X.u i j).1 w) F := fun F => by
    rw [(M.gen.1 _).1]
    induction F using MvPolynomial.induction_on with
    | C c => obtain ⟨x, hx⟩ := cst_l M c; exact ⟨x, Subring.subset_closure (.inl x.2), by simpa using hx⟩
    | add p q u v => obtain ⟨x, a, b⟩ := u; obtain ⟨y, c, d⟩ := v; exact ⟨_, add_mem a c, fun w => by simp [b, d]⟩
    | mul_X p j u => obtain ⟨x, a, b⟩ := u; exact ⟨_, mul_mem a (Subring.subset_closure (.inr ⟨i, rfl, j, rfl⟩)), fun w => by simp [b]⟩
  obtain ⟨e, he⟩ := up a
  obtain ⟨G, c, d⟩ := he (2 ^ e) e.lt_two_pow_self.le
  have d' : ∀ v ∈ U (Φ.θ · z), G v = Φ.θ i z v ^ 2 ^ (e + 1) * φ v := fun v t => by rw [← d v t]; ring
  have : G ∈ Th Φ z (2 ^ (e + 1)) := ⟨T.diff c fun v t k => by rw [← theta_pow_mul_dbar_eq a d t, b v t, mul_zero], fun m => by
    have := c.continuous
    refine congrFun (T.ext (by fun_prop) (by fun_prop) fun v t => ?_)
    have p := a.2 m v t
    have q := T.sh t m
    rw [p4] at p q
    beta_reduce
    rw [d' _ q, d' _ t, p, (H i).2, mul_pow, ← Complex.exp_nat_mul, Nat.cast_one, one_mul, mul_assoc]⟩
  obtain ⟨F, h1, h2⟩ := S (e + 1) ▸ this
  obtain ⟨x, p, q⟩ := ev F
  refine ⟨x, p, fun w => ?_⟩
  simp only [q, u_val M]
  rw [eval_mul h1, inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (tot_u w i)), ← d' _ (tot_u w), ← h2]; rfl

end MumfordTateTateForms.LG.LevelRing.J
