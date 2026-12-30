import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.SmoothingProduct
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Shintani.LocalFactor
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.UnipotentInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem jFin_cont (B : AdeleComponentProperties k) (v : Pl k) : Continuous (finitePlaceEmbedding (n := m) v) := by
  have hc : Continuous fun x : GL (Fin m) (v.adicCompletion k) => ((finitePlaceEmbedding v x).val : Matrix _ _ (Ad k)) := by
    refine continuous_matrix fun a b => ?_
    have : ∀ x : GL (Fin m) (v.adicCompletion k),
        (finitePlaceEmbedding v x).val a b = (1 : Matrix _ _ (Ad k)) a b + ev v (x.val a b - (1 : Matrix _ _ _) a b) := fun x => rfl
    simp only [this]
    refine continuous_const.add (((B.cont.2.2 v).2).comp ?_)
    exact (Units.continuous_val.matrix_elem a b).sub continuous_const
  refine Units.continuous_iff.2 ⟨hc, ?_⟩
  have : (fun x : GL (Fin m) (v.adicCompletion k) => ((finitePlaceEmbedding v x)⁻¹ : G k m).val) = fun x => (finitePlaceEmbedding v x⁻¹ : G k m).val := by
    ext1 x; rw [map_inv]
  rw [this]
  exact hc.comp continuous_inv

theorem unipotent_localComponent₅ (hm : St_mat) (u : Pl k) {y : G k n} (hy : Uni y) : Uni (gv u y) :=
  (((hm _ n).z0 _).2.1).2 ((((hm (Ad k) n).map _ (pv u)).2.2.2 y).2.2.2 0 ((((hm _ n).z0 y).2.1).1 hy))

theorem mv (hc : St_cmp) (P : Finset (Pl k)) (g : G k n) (x : ∀ u : Pl k, GL (Fin n) (u.adicCompletion k)) :
    ∃ z : G k n, (∀ u ∈ P, gv u (g * z) = x u) ∧ (∀ v ∉ P, gv v z = 1) ∧ glInfiniteComponent z = 1 ∧
      ∀ κ : G k n → ℂ, (∀ u ∈ P, ∀ x h, κ (h * finitePlaceEmbedding u x) = κ h) → ∀ g', κ (g' * z) = κ g' := by
  have C := hc k n
  induction P using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, map_one _, fun κ _ g' => by rw [mul_one]⟩
  | insert u P hu ih =>
    obtain ⟨z, h1, h2, h3, h4⟩ := ih
    refine ⟨z * finitePlaceEmbedding u ((gv u (g * z))⁻¹ * x u), ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [← mul_assoc, map_mul]
      by_cases e : w = u
      · subst e; rw [(C.jF _ _).2.1, mul_inv_cancel_left]
      · rw [(C.jF u _).2.2 w e, mul_one]; exact h1 w ((Finset.mem_insert.1 hw).resolve_left e)
    · intro v hv
      rw [Finset.mem_insert, not_or] at hv
      rw [map_mul, h2 v hv.2, (C.jF u _).2.2 v hv.1, mul_one]
    · rw [map_mul, h3, (C.jF u _).1, mul_one]
    · intro κ hκ g'
      rw [← mul_assoc, hκ u (Finset.mem_insert_self _ _), h4 κ (fun w hw => hκ w (Finset.mem_insert_of_mem hw))]

theorem kz (hc : St_cmp) {P : Finset (Pl k)} {A κ : G k n → ℂ} {w} (hF : FactorsOverPlaces P A w κ) (hx : ∀ u ∈ P, ∃ x, w u x ≠ 0)
    (h0 : ∀ g, A g = 0) (g : G k n) : κ g = 0 := by
  obtain ⟨z, h1, -, -, h4⟩ := mv hc P g fun u => if h : u ∈ P then (hx u h).choose else 1
  have e := hF.1 (g * z)
  rw [h0, h4 κ hF.2] at e
  refine (mul_eq_zero.1 e.symm).resolve_left (Finset.prod_ne_zero_iff.2 fun u hu => ?_)
  rw [h1 u hu, dif_pos hu]; exact (hx u hu).choose_spec

theorem eqv (hc : St_cmp) (hm : St_mat) {c : k} {P : Finset (Pl k)} {A κ : G k n → ℂ} {w} (hF : FactorsOverPlaces P A w κ) (hA : IsUnipotentEquivariant₃ c A)
    (hw : ∀ u ∈ P, IsLocalWhittakerType u c (w u)) (hx : ∀ u ∈ P, ∃ x, w u x ≠ 0) (y g : G k n) (hy : Uni y) :
    (∏ u ∈ P, psi (algebraMap k _ c * ev u (sup 0 (gv u y)))) * κ (y * g) = psi (algebraMap k _ c * sup 0 y) * κ g := by
  obtain ⟨z, h1, -, -, h4⟩ := mv hc P g fun u => if h : u ∈ P then (hx u h).choose else 1
  have e := hF.1 (y * (g * z))
  rw [hA y _ hy, hF.1 (g * z), ← mul_assoc y, h4 κ hF.2, h4 κ hF.2] at e
  have p1 : ∏ u ∈ P, w u (gv u (y * g * z)) = (∏ u ∈ P, psi (algebraMap k _ c * ev u (sup 0 (gv u y)))) * ∏ u ∈ P, w u (gv u (g * z)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [mul_assoc, map_mul, hw u hu _ _ (unipotent_localComponent₅ hm u hy)]
  have p2 : ∏ u ∈ P, w u (gv u (g * z)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => by
    rw [h1 u hu, dif_pos hu]; exact (hx u hu).choose_spec
  rw [p1] at e
  apply mul_left_cancel₀ p2
  linear_combination -e

theorem continuous_cofactor_of_factorisation (hc : St_cmp) (hb : St_bas) (P : Finset (Pl k)) : ∀ (A κ : G k n → ℂ) w, Continuous A → FactorsOverPlaces P A w κ →
    (∀ u ∈ P, ∃ x, w u x ≠ 0) → Continuous κ := by
  have C := hc k n
  induction P using Finset.induction_on with
  | empty =>
    intro A κ w hA hF _
    have : κ = A := by funext g; rw [hF.1 g]; simp
    rw [this]; exact hA
  | insert u P hu ih =>
    intro A κ w hA hF hx
    have h1 : Continuous fun g => w u (gv u g) * κ g := by
      refine ih A _ w hA ⟨fun h => ?_, fun u' hu' x h => ?_⟩ fun u' hu' => hx u' (Finset.mem_insert_of_mem hu')
      · rw [hF.1 h, Finset.prod_insert hu]; ring
      · have ne : u ≠ u' := fun e => hu (e ▸ hu')
        show w u (gv u (h * finitePlaceEmbedding u' x)) * κ (h * finitePlaceEmbedding u' x) = w u (gv u h) * κ h
        rw [map_mul, (C.jF u' x).2.2 u ne, mul_one, hF.2 u' (Finset.mem_insert_of_mem hu')]
    obtain ⟨x0, hx0⟩ := hx u (Finset.mem_insert_self _ _)
    have e : κ = fun g => (w u x0)⁻¹ * (w u (gv u (g * finitePlaceEmbedding u ((gv u g)⁻¹ * x0))) * κ (g * finitePlaceEmbedding u ((gv u g)⁻¹ * x0))) := by
      funext g
      rw [hF.2 u (Finset.mem_insert_self _ _), map_mul, (C.jF u _).2.1, mul_inv_cancel_left, inv_mul_cancel_left₀ hx0]
    rw [e]
    refine continuous_const.mul (h1.comp ?_)
    exact continuous_id.mul ((jFin_cont (hb k) u).comp (((C.cont.2.2 u).inv).mul continuous_const))

end GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
