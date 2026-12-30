import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerSupport.BoundedDenominators
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.FiniteSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSupportGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem split (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (g : G k n) : ∃ p y : G k n, OnI S p ∧ Ofs S y ∧ glInfiniteComponent y = 1 ∧ g = p * y := by
  obtain ⟨p, p1, p2⟩ := hc.ex (glInfiniteComponent g) (fun v => if v ∈ S then gv v g else 1) (by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    rw [if_neg (by simpa using hv)]; exact one_mem _)
  obtain ⟨y, y1, y2⟩ := hc.ex 1 (fun v => if v ∈ S then 1 else gv v g) (by
    filter_upwards [hc.ae g] with v hv
    split_ifs
    · exact one_mem _
    · exact hv)
  refine ⟨p, y, fun u hu => by rw [p2, if_neg hu], fun u hu => by rw [y2, if_pos hu], y1, hc.ext _ _ (by rw [map_mul, p1, y1, mul_one]) fun v => ?_⟩
  rw [map_mul, p2, y2]
  split_ifs <;> simp

theorem comm (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {a b : G k n} (ha : OnI S a) (hb : Ofs S b) (hb' : glInfiniteComponent b = 1) : a * b = b * a :=
  hc.ext _ _ (by simp [hb']) fun v => by
    by_cases h : v ∈ S
    · simp [hb v h]
    · simp [ha v h]

theorem centreMirabolic_decomposition {R : Type} [CommRing R] (M : MatApi R (m + 1)) (p : GL (Fin (m + 1)) R) (hp : HasLastRowZeroOffDiagonal p) :
    ∃ (z : Rˣ) (y : GL (Fin (m + 1)) R) (a : GL (Fin m) R), IsUnipotentTrivialColumns₂ m y ∧ p = blockScalarDiagonal (m + 1) z * (y * up m.le_succ a) := by
  have h1 : p.val (Fin.last m) (Fin.last m) * p.inv (Fin.last m) (Fin.last m) = 1 := by
    have := congrFun (congrFun p.val_inv (Fin.last m)) (Fin.last m)
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last m), Matrix.one_apply_eq] at this
    · exact this
    · intro b _ hb
      rw [hp b (Fin.val_lt_last hb), zero_mul]
    · simp
  let z : Rˣ := Units.mkOfMulEqOne _ _ h1
  have q : IsUnipotentFromRow m ((blockScalarDiagonal (m + 1) z)⁻¹ * p) := fun a b ha hb => by
    have ea : a = Fin.last m := Fin.ext (by have := a.2; simp; omega)
    subst ea
    show ((diagonal fun a : Fin (m + 1) => if a.val < m + 1 then ((z⁻¹ : Rˣ) : R) else 1) * p.val) (Fin.last m) b = _
    rw [Matrix.diagonal_mul, if_pos (by simp)]
    split_ifs with e
    · rw [← e]; exact z.inv_mul
    · rw [hp b (Fin.val_lt_last (Ne.symm e)), mul_zero]
  obtain ⟨y, a, hy, e⟩ := (M.qz m m.le_succ _).1 q
  exact ⟨z, y, a, hy, by rw [← e, mul_inv_cancel_left]⟩

theorem centreMirabolic_adelic_of_components (A : AdeleComponentProperties k) {S : Finset (Pl k)} {p g : G k (m + 1)} (hg : g ∈ CentreMirabolicLocus S) (hp : OnI S p) (e1 : glInfiniteComponent p = glInfiniteComponent g) (e2 : ∀ u ∈ S, gv u p = gv u g) : HasLastRowZeroOffDiagonal p :=
  fun b hb => A.ext _ _ (by
    have := hg.1 b hb
    rw [← e1] at this
    rw [map_zero]; exact this) fun v => by
    by_cases h : v ∈ S
    · have := hg.2 v h b hb
      rw [← e2 v h] at this
      rw [map_zero]; exact this
    · have : (gv v p).val (Fin.last m) b = 0 := by
        rw [hp v h, Units.val_one, Matrix.one_apply_ne (fun e => by rw [← e] at hb; simp at hb)]
      rw [map_zero]; exact this

variable [AdeleTopologyProperties k]
theorem fact (A : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k (m + 1)) (hc' : AdelicGLComponentProperties k m) (hp : St_psi) (hC : EisensteinSums.MirabolicCoefficientProperties) (M : MatApi (Ad k) (m + 1)) (M' : MatApi (Ad k) m) {c : k}
    (h1 : CoefficientOperatorProperties k (m + 1) c) {F : G k (m + 1) → ℂ} (cF : Continuous F) (iF : IsInvariantRationalUnipotentFromRow (m + 1) F) (cen : ∀ z, ∃ w : ℂ, ∀ g, F (blockScalarDiagonal (m + 1) z * g) = w * F g)
    {S : Finset (Pl k)} {g : G k (m + 1)} (hg : g ∈ CentreMirabolicLocus S) :
    ∃ (w : ℂ) (h₁ : G k m) (y₀ : G k (m + 1)), OnI S h₁ ∧ Ofs S y₀ ∧ glInfiniteComponent y₀ = 1 ∧ ∀ hS hO, OnI S hS → Ofs S hO → glInfiniteComponent hO = 1 →
      ‖TranslatedWhittakerRestriction c F g (hS * hO)‖ = ‖w‖ * ‖co c 0 F (uh (hS * h₁) * (uh hO * y₀))‖ := by
  obtain ⟨p, y₀, p1, y1, y2, e⟩ := split hc S g
  obtain ⟨z, y, a, hy, ep⟩ := centreMirabolic_decomposition M p (centreMirabolic_adelic_of_components A hg p1 (by rw [e, map_mul, y2, mul_one]) fun u hu => by rw [e, map_mul, y1 u hu, mul_one])
  obtain ⟨aS, aO, a1, a2, a3, ea⟩ := split hc' S a
  obtain ⟨w, hw⟩ := cen z
  refine ⟨w, aS, uh aO * y₀, a1, fun u hu => by rw [map_mul, y1 u hu, localComponent_adelicBlockEmbed₂, a2 u hu]; simp, by rw [map_mul, y2, archComponent_adelicBlockEmbed, a3]; simp,
    fun hS hO s1 o1 o2 => ?_⟩
  have u : Uni (uh (hS * hO) * y * (uh (hS * hO))⁻¹) := by
    have := (M.nor m m (uh (hS * hO))⁻¹ y le_rfl (by
      rw [← map_inv]; exact ((M.up m m.le_succ _).2.1 m le_rfl).2 (M'.z0 _).2.2.2.2.1) hy).1.1
    rwa [inv_inv] at this
  have e3 : uh (hS * hO) * g = blockScalarDiagonal (m + 1) z * ((uh (hS * hO) * y * (uh (hS * hO))⁻¹) * (uh (hS * aS) * (uh hO * (uh aO * y₀)))) := by
    have c1 : hO * aS = aS * hO := (comm hc' a1 o1 o2).symm
    have c2 : uh (hS * aS) * (uh hO * (uh aO * y₀)) = uh (hS * hO) * uh a * y₀ := by
      rw [ea, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, mul_assoc hS aS, ← c1]
      simp only [mul_assoc]
    rw [c2, e, ep, ← mul_assoc, ← mul_assoc, ← scalarMatrix_commute_left]
    simp only [mul_assoc, inv_mul_cancel_left]
  show ‖co c 0 F (uh (hS * hO) * g)‖ = _
  rw [e3, h1.cen 0 F z w hw, norm_mul, co_ne hC M c cF iF _ _ u, norm_mul, (hp k).2.1, one_mul]

end GeneralLinearForms.Proofs₂.WhittakerSupportGauge
