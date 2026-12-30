import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open NumberField IsDedekindDomain Filter Complex Set Metric RamanujanSelberg
open scoped ComplexConjugate Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiEulerProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.EulerProductPoles

lemma eul_add (b b' : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (b + b') X = eulerFactorPolynomial b X * eulerFactorPolynomial b' X := by
  simp [eulerFactorPolynomial, Multiset.map_add, Multiset.prod_add]

lemma eul_mul (b : Multiset ℂ) (c X : ℂ) : eulerFactorPolynomial (b.map (· * c)) X = eulerFactorPolynomial b (c * X) := by
  simp only [eulerFactorPolynomial, Multiset.map_map, Function.comp_def]
  congr 1
  exact Multiset.map_congr rfl fun z _ => by ring

lemma eulerFactor_mul_eulerFactor_neg (b : Multiset ℂ) (x y X : ℂ) (hy : y = -x) :
    eulerFactorPolynomial (b.map (· * x)) X * eulerFactorPolynomial (b.map (· * y)) X = eulerFactorPolynomial (b.map (· ^ 2)) ((x * X) ^ 2) := by
  subst hy
  simp only [eulerFactorPolynomial, Multiset.map_map, Function.comp_def, ← Multiset.prod_map_mul]
  congr 1
  exact Multiset.map_congr rfl fun z _ => by ring

lemma prod_sq (t : Multiset ℂ) : (t.map (· ^ 2)).prod = t.prod ^ 2 :=
  Multiset.induction_on t (by simp) (fun x t ih => by simp [ih, mul_pow])

lemma exteriorSquare_map_sq (a : Multiset ℂ) : exteriorSquareParameters (a.map (· ^ 2)) = (exteriorSquareParameters a).map (· ^ 2) := by
  simp only [exteriorSquareParameters, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def, prod_sq]

lemma split_eq (ps : PowerSumTensorRules) (a : Multiset ℂ) (l X : ℂ) : eulerFactorPolynomial (asP a l l) X = eulerFactorPolynomial (ten a a) (l * X) := by
  unfold asP
  rw [← Multiset.map_add, ← ps.sq, eul_mul]

lemma inert_eq (a : Multiset ℂ) (x y X X1 X2 : ℂ) (hy : y = -x) (h1 : X1 = x * X) (h2 : X2 = (x * X) ^ 2) :
    eulerFactorPolynomial (asP a x y) X = eulerFactorPolynomial (a.map (· ^ 2)) X1 * eulerFactorPolynomial (((a.map (· ^ 2)).powersetCard 2).map Multiset.prod) X2 := by
  have e : ((a.map (· ^ 2)).powersetCard 2).map Multiset.prod = (exteriorSquareParameters a).map (· ^ 2) := exteriorSquare_map_sq a
  rw [e, h1, h2, ← eulerFactor_mul_eulerFactor_neg (exteriorSquareParameters a) x y X hy]
  unfold asP SatakeSystemBackground.sym2
  rw [Multiset.map_add, eul_add, eul_add, eul_mul, mul_assoc]

theorem main : St_ps → St_asai := by
  intro ps k k' _ _ _ _ _ κ T a l hQ v hv
  rcases hQ v hv with ⟨hκ, w0, w0', hne0, hiff, hd0, hd0'⟩ | ⟨hκ, w0, hiff, hd0⟩
  · have hdeg : ∀ w : Pl k', w.under (𝓞 k) = v → w.asIdeal.inertiaDeg (𝓞 k) = 1 := by
      intro w hw
      rcases (hiff w).1 hw with rfl | rfl
      exacts [hd0, hd0']
    have hA : ∀ w : Pl k', w.under (𝓞 k) = v → res k' a w = a v := by
      intro w hw
      simp only [res, hw, hdeg w hw, pow_one, Multiset.map_id']
    rw [hκ, mul_one]
    refine ⟨⟨fun w w' _ hw hw' X => ?_, fun w hw h2 => ?_⟩, ⟨fun w w' _ hw hw' X => ?_, fun w hw h2 => ?_⟩⟩
    · rw [hA w hw, hA w' hw']; exact split_eq ps (a v) l X
    · rw [hdeg w hw] at h2; exact absurd h2 (by norm_num)
    · rw [hA w hw, hA w' hw']; exact split_eq ps (a v) l X
    · rw [hdeg w hw] at h2; exact absurd h2 (by norm_num)
  · have hA : ∀ w : Pl k', w.under (𝓞 k) = v → res k' a w = (a v).map (· ^ 2) := by
      intro w hw
      obtain rfl := (hiff w).1 hw
      simp only [res, hw, hd0]
    rw [hκ]
    refine ⟨⟨fun w w' hne hw hw' X => ?_, fun w hw _ X => ?_⟩, ⟨fun w w' hne hw hw' X => ?_, fun w hw _ X => ?_⟩⟩
    · exact absurd (((hiff w).1 hw).trans ((hiff w').1 hw').symm) hne
    · rw [hA w hw]; exact inert_eq (a v) l (l * -1) X _ _ (by ring) (by ring) (by ring)
    · exact absurd (((hiff w).1 hw).trans ((hiff w').1 hw').symm) hne
    · rw [hA w hw]; exact inert_eq (a v) (l * -1) l X _ _ (by ring) (by ring) (by ring)

end GeneralLinearForms.Proofs₂.AsaiEulerProduct
