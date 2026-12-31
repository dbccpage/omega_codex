import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.RelatorDerivativeStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.InverseCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.CosetMean

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {h : ℕ} {x : Fin h ⊕ Fin h → V} {δ : Fin h ⊕ Fin h → V →₀ ℤ} {ω ψ χ ψ' χ' : Pt p V} {g g' c c' : V → ℂ_[p]}
theorem exists_values_iff_mu_add_pi_and_mu_eq_zero (fd : IsRelatorDerivative p x δ) (k : Continuous χ) (k' : Continuous χ') (l : Continuous ω) (e : ψ * χ = ω) (e' : ψ' * χ' = ω) (m : g ∈ ContinuousTwistedCocycles ψ) (m' : g' ∈ ContinuousTwistedCocycles ψ') (w : _ → ℂ_[p]) :
    (∃ b d d' : V → ℂ_[p], Continuous b ∧ (∀ u v, b (u * v) = b u + ω u * b v + g u * χ u * d v + g' u * χ' u * d' v) ∧ d ∈ ContinuousTwistedCocycles χ ∧ d' ∈ ContinuousTwistedCocycles χ' ∧ b ∘ x = w ∧ d ∘ x = c ∘ x ∧ d' ∘ x = c' ∘ x) ↔
      mu (ω ∘ x - 1) w + pi x δ χ g c + pi x δ χ' g' c' = 0 ∧ mu (χ ∘ x - 1) (c ∘ x) = 0 ∧ mu (χ' ∘ x - 1) (c' ∘ x) = 0 := by
  obtain ⟨a, m⟩ := mem_Zc_iff_continuous_cocycle.1 m
  obtain ⟨a', m'⟩ := mem_Zc_iff_continuous_cocycle.1 m'
  replace e u : ψ u * χ u = ω u := DFunLike.congr_fun e u
  replace e' u : ψ' u * χ' u = ω u := DFunLike.congr_fun e' u
  have := fd.1 (Fin 3) (fun u => !![ω u, χ u * g u, χ' u * g' u; 0, χ u, 0; 0, 0, χ' u]) (fun j => ![w j, c (x j), c' (x j)]) ⟨continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop,
    Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [twistedCocycle_one m, twistedCocycle_one m'], fun u v => Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, m, m']
      · rw [← e]; ring
      · rw [← e']; ring⟩
  refine (Iff.trans ⟨?_, ?_⟩ this).trans ?_
  · rintro ⟨b, d, d', s, t, n, n', rfl, o, o'⟩
    obtain ⟨r, n⟩ := mem_Zc_iff_continuous_cocycle.1 n
    obtain ⟨r', n'⟩ := mem_Zc_iff_continuous_cocycle.1 n'
    refine ⟨fun u => ![b u, d u, d' u], mem_matrixCocycles_iff.2 ⟨continuous_pi fun i => by fin_cases i <;> simpa, fun u v => funext fun i => ?_⟩, funext fun j => by simp [show d (x j) = _ from congrFun o j, show d' (x j) = _ from congrFun o' j]⟩
    fin_cases i <;> simp [t, n, n'] <;> ring
  · rintro ⟨B, n, o⟩
    obtain ⟨r, n⟩ := mem_matrixCocycles_iff.1 n
    refine ⟨(B · 0), (B · 1), (B · 2), by fun_prop, fun u v => ?_, mem_Zc_iff_continuous_cocycle.2 ⟨by fun_prop, fun u v => ?_⟩, mem_Zc_iff_continuous_cocycle.2 ⟨by fun_prop, fun u v => ?_⟩, funext fun j => congrFun (congrFun o j) 0, funext fun j => congrFun (congrFun o j) 1, funext fun j => congrFun (congrFun o j) 2⟩
    all_goals simp [n, dotProduct, Fin.sum_univ_three]
    ring
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two, ← fd.2, ← fd.2, ← fd.2, pi, pi, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp [mulVec, dotProduct, Fin.sum_univ_three, Finsupp.sum, Matrix.sum_apply, Finset.sum_apply, -Fintype.sum_sum_type]
theorem pi_zero_left : pi x δ χ 0 c = 0 := by simp [pi, Finsupp.sum]
theorem pi_add_right : pi x δ χ g (c + c') = pi x δ χ g c + pi x δ χ g c' := by simp only [pi, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem pi_smul_right (a : ℂ_[p]) : pi x δ χ g (a • c) = a * pi x δ χ g c := by simp only [pi, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm a]
variable [IsTopologicalGroup V] {χ₀ : V →* SurfacePowerSeriesRing p h}
theorem cocycle_mem_of_generators_mem_closed (u : IsUniversalCharacterBasis x χ₀) (A : AddSubgroup ℂ_[p]) (k : IsClosed (A : Set ℂ_[p])) (s : ∀ y, ∀ a ∈ A, χ y * a ∈ A) (m : c ∈ ContinuousTwistedCocycles χ) (o : ∀ i, c (x i) ∈ A) (y) : c y ∈ A := by
  obtain ⟨r, m⟩ := mem_Zc_iff_continuous_cocycle.1 m
  exact mem_closed_subgroup_of_generators_mem₄ u ⟨⟨⟨c ⁻¹' A, fun {a b} i j => show c _ ∈ A from m a b ▸ add_mem i (s _ _ j)⟩, show c _ ∈ A from twistedCocycle_one m ▸ zero_mem A⟩, fun {a} i => show c _ ∈ A from twistedCocycle_inv m a ▸ neg_mem (s _ _ i)⟩ (k.preimage r) o y
theorem cocycle_ext_on_generators (u : IsUniversalCharacterBasis x χ₀) (m : c ∈ ContinuousTwistedCocycles χ) (m' : c' ∈ ContinuousTwistedCocycles χ) (o : c ∘ x = c' ∘ x) : c = c' :=
  funext fun y => sub_eq_zero.1 (cocycle_mem_of_generators_mem_closed u ⊥ isClosed_singleton (by simp) (sub_mem m m') (fun i => sub_eq_zero.2 (congrFun o i)) y)
theorem exists_primitive_iff_mu_add_pi_add_pi_eq_zero (u : IsUniversalCharacterBasis x χ₀) (fd : IsRelatorDerivative p x δ) (k : Continuous χ) (k' : Continuous χ') (l : Continuous ω) (e : ψ * χ = ω) (e' : ψ' * χ' = ω) (m : g ∈ ContinuousTwistedCocycles ψ) (m' : g' ∈ ContinuousTwistedCocycles ψ') (n : c ∈ ContinuousTwistedCocycles χ) (n' : c' ∈ ContinuousTwistedCocycles χ') (w : _ → ℂ_[p]) :
    (∃ b : V → ℂ_[p], Continuous b ∧ (∀ u v, b (u * v) = b u + ω u * b v + g u * χ u * c v + g' u * χ' u * c' v) ∧ b ∘ x = w) ↔ mu (ω ∘ x - 1) w + pi x δ χ g c + pi x δ χ' g' c' = 0 := by
  refine ⟨fun ⟨b, r, s, t⟩ => ((exists_values_iff_mu_add_pi_and_mu_eq_zero fd k k' l e e' m m' w).1 ⟨b, c, c', r, s, n, n', t, rfl, rfl⟩).1, fun o => ?_⟩
  obtain ⟨b, d, d', r, s, i, i', t, j, j'⟩ := (exists_values_iff_mu_add_pi_and_mu_eq_zero fd k k' l e e' m m' w).2 ⟨o, ((exists_values_iff_mu_add_pi_and_mu_eq_zero fd k k' l e e' (zero_mem _) (zero_mem _) 0).1 ⟨0, c, c', continuous_const, by simp, n, n', rfl, rfl, rfl⟩).2⟩
  exact ⟨b, r, cocycle_ext_on_generators u i n j ▸ cocycle_ext_on_generators u i' n' j' ▸ s, t⟩
theorem exists_pairing_cochain_iff_relator_eq_zero (u : IsUniversalCharacterBasis x χ₀) (fd : IsRelatorDerivative p x δ) (k : Continuous χ) (l : Continuous ψ) (m : g ∈ ContinuousTwistedCocycles ψ) (n : c ∈ ContinuousTwistedCocycles χ) (w : _ → ℂ_[p]) :
    (∃ b, IsCupProductPrimitive₂ ψ χ g c b ∧ b ∘ x = w) ↔ mu ((ψ * χ) ∘ x - 1) w + pi x δ χ g c = 0 := by
  simpa [pi_zero_left, IsCupProductPrimitive₂, and_assoc] using exists_primitive_iff_mu_add_pi_add_pi_eq_zero u fd k k (l.mul k) rfl rfl m (zero_mem _) n n w
theorem mu_one_sub_one_eq_zero (w : _ → ℂ_[p]) : mu ((1 : Pt p V) ∘ x - 1) w = 0 := by simp [mu]
theorem pi_eq_zero_iff_exists_pr (u : IsUniversalCharacterBasis x χ₀) (fd : IsRelatorDerivative p x δ) (l : Continuous ψ) (e : χ * ψ = 1) (m : g ∈ ContinuousTwistedCocycles ψ) (n : c ∈ ContinuousTwistedCocycles χ) : pi x δ χ g c = 0 ↔ ∃ b, IsCupProductPrimitive₂ ψ χ g c b := by
  have := exists_pairing_cochain_iff_relator_eq_zero u fd (continuous_of_mul_eq_one e l) l m n
  simp only [mul_comm ψ, e, mu_one_sub_one_eq_zero, zero_add] at this
  exact ⟨fun o => ((this 0).2 o).imp fun _ => And.left, fun ⟨b, o⟩ => (this _).1 ⟨b, o, rfl⟩⟩
theorem exists_pr_of_mul_ne_one (u : IsUniversalCharacterBasis x χ₀) (fd : IsRelatorDerivative p x δ) (k : Continuous χ) (l : Continuous ψ) (e : ψ * χ ≠ 1) (m : g ∈ ContinuousTwistedCocycles ψ) (n : c ∈ ContinuousTwistedCocycles χ) : ∃ b, IsCupProductPrimitive₂ ψ χ g c b := by
  obtain ⟨i, o⟩ : ∃ i, (ψ * χ) (x i) - 1 ≠ 0 := not_forall.1 fun o => e (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun (cocycle_ext_on_generators u (character_sub_one_mem_Zc (ψ := ψ * χ) (l.mul k)) (zero_mem _) (funext o)) y))
  have : ∀ t, ∃ w, mu ((ψ * χ) ∘ x - 1) w + t = 0 := fun t => by
    generalize ψ * χ = ω at o
    obtain i | i := i
    · exact ⟨Pi.single (.inr i) (-t / (ω (x (.inl i)) - 1)), by simp [mu, Pi.single_apply, mul_div_cancel₀ _ o]⟩
    · exact ⟨Pi.single (.inl i) (t / (ω (x (.inr i)) - 1)), by simp [mu, Pi.single_apply, mul_div_cancel₀ _ o]⟩
  exact (this _).elim fun w o => ((exists_pairing_cochain_iff_relator_eq_zero u fd k l m n w).2 o).imp fun _ => And.left
theorem exists_cocycle_comp_eq_single_ag (u : IsUniversalCharacterBasis x χ₀) (fd : IsRelatorDerivative p x δ) (i) : ∃ c ∈ ContinuousTwistedCocycles (1 : Pt p V), c ∘ x = Pi.single i 1 ∧ IsAlgebraicValued c := by
  obtain ⟨b, ⟨r, s⟩, t⟩ := (exists_pairing_cochain_iff_relator_eq_zero u fd (χ := 1) (ψ := 1) continuous_const continuous_const (zero_mem _) (zero_mem _) (Pi.single i 1)).2 (by rw [mul_one, mu_one_sub_one_eq_zero, pi_zero_left, add_zero])
  have m : b ∈ ContinuousTwistedCocycles (1 : Pt p V) := mem_Zc_iff_continuous_cocycle.2 ⟨r, by simpa using s⟩
  refine ⟨b, m, t, fun y => ?_⟩
  obtain ⟨a, o⟩ := cocycle_mem_of_generators_mem_closed u (zC p).range.toAddSubgroup (isCompact_range continuous_padicInt_to_padicComplex₃).isClosed (by simp) m (fun j => by
    rw [show b (x j) = _ from congrFun t j, Pi.single_apply]; split_ifs; exacts [(zC p).range.one_mem, zero_mem _]) y
  exact ⟨_, (IsScalarTower.algebraMap_apply ℚ_[p] _ _ a.1).symm.trans o⟩
omit [TopologicalSpace V] [IsTopologicalGroup V] in
theorem pi_mem_padicAlgCl_fieldRange (m : IsAlgebraicValued g) (n : IsAlgebraicValued c) : pi x δ 1 g c ∈ (algebraMap (PadicAlgCl p) ℂ_[p]).fieldRange :=
  sum_mem fun _ _ => mul_mem (sum_mem fun u _ => zsmul_mem (mul_mem (one_mem _) (m u)) _) (n _)
omit [IsTopologicalGroup V] in
theorem cocycle_conj_of_mem_commutator (m : c ∈ ContinuousTwistedCocycles χ) {k} (o : k ∈ commutator V) (q) : χ k = 1 ∧ c (q * k * q⁻¹) = χ q * c k := by
  have t : χ k = 1 := congrArg Units.val (show χ.toHomUnits k = 1 from Abelianization.commutator_subset_ker _ o)
  have m := (mem_Zc_iff_continuous_cocycle.1 m).2
  have := m q q⁻¹
  rw [mul_inv_cancel, twistedCocycle_one m] at this
  exact ⟨t, by rw [m, m, map_mul, t]; linear_combination -this⟩
end
end ProPGrothendieck.SO.X
