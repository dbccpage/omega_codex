import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeveralPlaceOperators
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.FiniteSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTwoPlaces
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

theorem exists_scalar_column_block_of_centreMirabolic {R : Type} [CommRing R] (M : MatApi R (m + 1)) (p : GL (Fin (m + 1)) R) (hp : HasLastRowZeroOffDiagonal p) :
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

theorem centreMirabolic_of_components_eq (A : AdeleComponentProperties k) {S : Finset (Pl k)} {p g : G k (m + 1)} (hg : g ∈ CentreMirabolicLocus S) (hp : OnI S p) (e1 : glInfiniteComponent p = glInfiniteComponent g) (e2 : ∀ u ∈ S, gv u p = gv u g) : HasLastRowZeroOffDiagonal p :=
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

theorem dec_entries {R : Type} [CommRing R] (M : MatApi R (m + 1)) (z : Rˣ) (y : GL (Fin (m + 1)) R) (a : GL (Fin m) R) (hy : IsUnipotentTrivialColumns₂ m y) :
    (∀ i j : Fin m, (blockScalarDiagonal (m + 1) z * (y * up m.le_succ a)).val i.castSucc j.castSucc = z * a.val i j) ∧
      (blockScalarDiagonal (m + 1) z * (y * up m.le_succ a)).val (Fin.last m) (Fin.last m) = (z : R) := by
  have hd : ∀ (X : GL (Fin (m + 1)) R) i j, (blockScalarDiagonal (m + 1) z * X).val i j = z * X.val i j := by
    intro X i j
    show ((diagonal fun a : Fin (m + 1) => if a.val < m + 1 then (z : R) else 1) * X.val) i j = _
    rw [Matrix.diagonal_mul, if_pos i.2]
  have hq : IsUnipotentFromRow 0 y := (M.z0 y).1.1 hy.1
  have dg1 : ∀ i, y.val i i = 1 := fun i => by have := hq i i (Nat.zero_le _) le_rfl; simpa using this
  have hup := (M.up m m.le_succ a).2.2.2.2
  refine ⟨fun i j => ?_, ?_⟩
  · rw [hd, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i.castSucc]
    · rw [dg1, one_mul, hup, dif_pos ⟨i.2, j.2⟩]; rfl
    · intro c _ hc
      by_cases hcm : c.val < m
      · rw [hy.2 i.castSucc c hcm hc.symm, zero_mul]
      · rw [hup, dif_neg (fun e => hcm e.1), if_neg (fun e => hcm (by rw [e]; exact j.2)), mul_zero]
    · simp
  · rw [hd, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
    · rw [dg1, one_mul, hup, dif_neg (fun e => by simp at e), if_pos rfl, mul_one]
    · intro c _ hc
      rw [hup, dif_neg (fun e => by simp at e), if_neg hc, mul_zero]
    · simp

variable [AdeleTopologyProperties k]

theorem co_ne (hC : EisensteinSums.MirabolicCoefficientProperties) (M : MatApi (Ad k) n) (c : k) {F : G k n → ℂ} (cF : Continuous F) (iF : IsInvariantRationalUnipotentFromRow n F) (y g : G k n) (hy : Uni y) :
    co c 0 F (y * g) = psi (algebraMap k _ c * sup 0 y) * co c 0 F g :=
  (hC k n c F n cF iF 0 (Nat.zero_le _)).2.2.1 y g ((M.z0 y).2.2.1.1 hy)

theorem fact (A : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k (m + 1)) (hc' : AdelicGLComponentProperties k m) (hp : St_psi) (hC : EisensteinSums.MirabolicCoefficientProperties) (M : MatApi (Ad k) (m + 1)) (M' : MatApi (Ad k) m) {c : k}
    (h1 : CoefficientOperatorProperties k (m + 1) c) {F : G k (m + 1) → ℂ} (cF : Continuous F) (iF : IsInvariantRationalUnipotentFromRow (m + 1) F) (cen : ∀ z, ∃ w : ℂ, ∀ g, F (blockScalarDiagonal (m + 1) z * g) = w * F g)
    {S : Finset (Pl k)} {g : G k (m + 1)} (hg : g ∈ CentreMirabolicLocus S) :
    ∃ (w : ℂ) (h₁ : G k m) (y₀ : G k (m + 1)), OnI S h₁ ∧ Ofs S y₀ ∧ glInfiniteComponent y₀ = 1 ∧ (∀ v ∈ S, gv v g = 1 → gv v h₁ = 1) ∧ ∀ hS, OnI S hS →
      ‖co c 0 F (uh hS * g)‖ = ‖w‖ * ‖co c 0 F (uh (hS * h₁) * y₀)‖ := by
  obtain ⟨p, y₀, p1, y1, y2, e⟩ := split hc S g
  obtain ⟨z, y, a, hy, ep⟩ := exists_scalar_column_block_of_centreMirabolic M p (centreMirabolic_of_components_eq A hg p1 (by rw [e, map_mul, y2, mul_one]) fun u hu => by rw [e, map_mul, y1 u hu, mul_one])
  obtain ⟨aS, aO, a1, a2, a3, ea⟩ := split hc' S a
  obtain ⟨w, hw⟩ := cen z
  refine ⟨w, aS, uh aO * y₀, a1, fun u hu => by rw [map_mul, y1 u hu, localComponent_adelicBlockEmbed₂, a2 u hu]; simp, by rw [map_mul, y2, archComponent_adelicBlockEmbed, a3]; simp, fun v hv hgv => ?_,
    fun hS s1 => ?_⟩
  · have hpv : gv v p = 1 := by rw [e, map_mul, y1 v hv, mul_one] at hgv; exact hgv
    have hav : gv v a = gv v aS := by rw [ea, map_mul, a2 v hv, mul_one]
    rw [← hav]
    obtain ⟨d1, d2⟩ := dec_entries M z y a hy
    rw [← ep] at d1 d2
    have z1 : pv v (z : Ad k) = 1 := by
      have : (gv v p).val (Fin.last m) (Fin.last m) = 1 := by rw [hpv]; simp
      rw [← d2]; exact this
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    have : (gv v p).val i.castSucc j.castSucc = (1 : Matrix (Fin m) (Fin m) (v.adicCompletion k)) i j := by
      rw [hpv, Units.val_one, Matrix.one_apply, Matrix.one_apply]; simp
    have h2 : pv v (p.val i.castSucc j.castSucc) = pv v (a.val i j) := by rw [d1, map_mul, z1, one_mul]
    exact h2.symm.trans this
  · have u : Uni (uh hS * y * (uh hS)⁻¹) := by
      have := (M.nor m m (uh hS)⁻¹ y le_rfl (by
        rw [← map_inv]; exact ((M.up m m.le_succ _).2.1 m le_rfl).2 (M'.z0 _).2.2.2.2.1) hy).1.1
      rwa [inv_inv] at this
    have hz := scalarMatrix_commute_left z (uh hS)
    have e3 : uh hS * g = blockScalarDiagonal (m + 1) z * ((uh hS * y * (uh hS)⁻¹) * (uh (hS * aS) * (uh aO * y₀))) := by
      rw [e, ep, ea]
      simp only [map_mul, mul_assoc, inv_mul_cancel_left]
      rw [← mul_assoc, ← hz, mul_assoc]
    rw [e3, h1.cen 0 F z w hw, norm_mul, co_ne hC M c cF iF _ _ u, norm_mul, (hp k).2.1, one_mul]

end GeneralLinearForms.Proofs₂.WhittakerTwoPlaces
