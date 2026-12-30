import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.CharacterOfDeterminant
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.PairingIntegrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem kl_closed (hb : AdeleComponentProperties k) (u : Pl k) (t : u.adicCompletion k) : IsClosed (PrincipalCongruenceSubgroup₉ u n t : Set (GL (Fin n) (u.adicCompletion k))) := by
  have e : (PrincipalCongruenceSubgroup₉ u n t : Set (GL (Fin n) (u.adicCompletion k))) = (⋂ a, ⋂ b, ({g | ‖g.val a b‖ ≤ 1} ∩ {g | ‖g⁻¹.val a b‖ ≤ 1})) ∩ ⋂ a, ⋂ b, {g | ‖g.val a b - (1 : Matrix (Fin n) (Fin n) (u.adicCompletion k)) a b‖ ≤ ‖t‖} := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact and_congr (GeneralLinearForms.Proofs₂.AdelicGroupComponents.mem_integralGL_iff_norm_entries_le_one₂ hb u g) Iff.rfl
  rw [e]
  have c1 : ∀ a b, Continuous fun g : GL (Fin n) (u.adicCompletion k) => g.val a b := fun a b => Units.continuous_val.matrix_elem a b
  have c2 : ∀ a b, Continuous fun g : GL (Fin n) (u.adicCompletion k) => g⁻¹.val a b := fun a b => Units.continuous_coe_inv.matrix_elem a b
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun a => isClosed_iInter fun b => (isClosed_le (c1 a b).norm continuous_const).inter (isClosed_le (c2 a b).norm continuous_const)
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le ((c1 a b).sub continuous_const).norm continuous_const

theorem maximalCompact_isClosed (hb : AdeleComponentProperties k) (u : Pl k) : IsClosed (KO u n : Set (GL (Fin n) (u.adicCompletion k))) := by
  have e : (KO u n : Set (GL (Fin n) (u.adicCompletion k))) = PrincipalCongruenceSubgroup₉ u n 1 := by
    ext g
    exact ⟨fun h => maximalCompact_le_congruenceSubgroup_of_norm_eq_one hb u 1 norm_one g h, fun h => h.1⟩
  rw [e]; exact kl_closed hb u 1

theorem integrationDomain_measurableSet (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (P : Finset (Pl k)) : MeasurableSet (IntegralAwayFrom P : Set (G k n)) := by
  have e : (IntegralAwayFrom P : Set (G k n)) = ⋂ u, ⋂ (_ : u ∉ P), gv u ⁻¹' (KO u n : Set _) := by ext y; simp [IntegralAwayFrom]
  rw [e]
  exact (isClosed_iInter fun u => isClosed_iInter fun _ => (maximalCompact_isClosed hb u).preimage (hc.cont.2.2 u)).measurableSet

theorem d1_meas (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (T : Finset (Pl k)) (M N : (Ad k)ˣ) :
    MeasurableSet {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)} := by
  have e : {y : G k n | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)} =
      (⋂ u, gv u ⁻¹' (PrincipalCongruenceSubgroup₉ u n (pv u M.val))) ∩ ⋂ l, ⋂ (_ : l ∈ T), gv l ⁻¹' (PrincipalCongruenceSubgroup₉ l n (pv l N.val)) := by ext y; simp [AdelicPrincipalCongruenceSet]
  rw [e]
  exact ((isClosed_iInter fun u => (kl_closed hb u _).preimage (hc.cont.2.2 u)).inter
    (isClosed_iInter fun u => isClosed_iInter fun _ => (kl_closed hb u _).preimage (hc.cont.2.2 u))).measurableSet

theorem measurableSet_congruenceAtPlace (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (v : Pl k) (t : v.adicCompletion k) : MeasurableSet (CongruenceSetAt v n t : Set (G k n)) :=
  ((kl_closed hb v t).preimage (hc.cont.2.2 v)).measurableSet

open scoped Matrix.Norms.Operator in
theorem near_j (hc : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (l : Pl k) (x : GL (Fin n) (l.adicCompletion k)) (hx : x ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val)) : Near Set.univ 0 M (finitePlaceEmbedding l x : G k n) := by
  refine ⟨by rw [(hc.jF l x).1]; simp, fun u hu => absurd (Set.mem_univ u) hu, fun u => ?_⟩
  by_cases h : u = l
  · subst h; rw [(hc.jF u x).2.1]; exact hx
  · rw [(hc.jF l x).2.2 u h]
    exact ⟨one_mem _, fun a b => by simp⟩

theorem integrand_invariant_congruenceSubgroup (hb : AdeleComponentProperties k) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (M : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℂ) (Pj : G k n → ℂ) (hPj : Lev Set.univ M Pj) (w : ℂ) (l : Pl k)
    (x : GL (Fin n) (l.adicCompletion k)) (hx : x ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val)) (y : G k n) :
    b (MatrixZetaIntegrals.vec (glInfiniteComponent (y * finitePlaceEmbedding l x)).val) * Pj (y * finitePlaceEmbedding l x) * exp (w * lnd (y * finitePlaceEmbedding l x)) = b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * Pj y * exp (w * lnd y) := by
  rw [hPj _ y (near_j (hc k n) M l x hx), map_mul, ((hc k n).jF l x).1, mul_one, GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_mul₄ hl, GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_localEmbed hc hl,
    GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ hb l x hx.1, Real.log_one, add_zero]

theorem h0_inv (hc : AdelicGLComponentProperties k n) (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (u : Pl k) (hu : u ∉ P)
    (x : GL (Fin n) (u.adicCompletion k)) (y : G k n) :
    b (MatrixZetaIntegrals.vec (glInfiniteComponent (finitePlaceEmbedding u x * y)).val) * ∏ u' ∈ P, Ψ u' (mg u' (finitePlaceEmbedding u x * y)) = b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * ∏ u' ∈ P, Ψ u' (mg u' y) := by
  rw [map_mul, (hc.jF u x).1, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun u' hu' => ?_
  have : gv u' (finitePlaceEmbedding u x * y) = gv u' y := by rw [map_mul, (hc.jF u x).2.2 u' (fun e => hu (e ▸ hu')), one_mul]
  unfold mg
  rw [this]

end GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions
