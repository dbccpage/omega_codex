import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegralsDefs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

def WhittakerFactorisationExtends : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (v : Pl k) (S T : Finset (Pl k)) (Φ : G k n → ℂ) w κ, v ∈ S → Disjoint S T → IsUnramifiedCharacterOff c (S : Set (Pl k)) → Continuous Φ → IsInvariantRationalUnipotentFromRow n Φ →
  (∀ u ∈ T, ∃ a, Sat u Φ a ∧ (0 : ℂ) ∉ a) → WhittakerFactorsAtPlace₂ v c Φ w κ → ∃ W κP, W v = w ∧ (∀ u ∈ T, IsLocalWhittakerType u c (W u) ∧ Sph u (W u) ∧ W u 1 = 1) ∧ FactorsOverPlaces (insert v T) (co c 0 Φ) W κP ∧
    ∀ h, κP h = κP (T.toList.foldr (fun u g => off u g) h) ∧ ((∀ u ∈ T, gv u h = 1) → κP h = κ h)
def UnramifiedPlacesFactoredIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (v : Pl k) (S T : Finset (Pl k)) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) w w' κ κ' κP κP', v ∈ S → Disjoint S T → Continuous Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → Continuous Ξ → IsInvariantRationalUnipotentFromRow m Ξ →
  (∀ u ∈ T, (∃ a, Sat u Φ a) ∧ ∃ b, Sat u Ξ b) → WhittakerFactorsAtPlace₂ v c Φ w κ → WhittakerFactorsAtPlace₂ v (-c) Ξ w' κ' → w 1 ≠ 0 → w' 1 ≠ 0 →
  (∀ h, κP h = κP (T.toList.foldr (fun u g => off u g) h) ∧ ((∀ u ∈ T, gv u h = 1) → κP h = κ h)) → (∀ h, κP' h = κP' (T.toList.foldr (fun u g => off u g) h) ∧ ((∀ u ∈ T, gv u h = 1) → κP' h = κ' h)) →
  ∀ s, RamifiedPartIntegral (S.erase v) κP κP' s = RamifiedPartIntegral (S.erase v) κ κ' s ∧ RamifiedPartIntegral (S.erase v) (κP ∘ th) (κP' ∘ th) s = RamifiedPartIntegral (S.erase v) (κ ∘ th) (κ' ∘ th) s
def ExistsPreparedData : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k) ϖ (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) w w' κ κ' (t₀ : v.adicCompletion k), 0 < m → v ∈ S → IsUnramifiedCharacterOff c (S : Set (Pl k)) → (∀ u, Unif u (ϖ u)) →
  AA c S a Φ → AA (-c) S b Ξ → WhittakerFactorsAtPlace₂ v c Φ w κ → WhittakerFactorsAtPlace₂ v (-c) Ξ w' κ' → (t₀ ≠ 0 ∧ ‖t₀‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c * ev v x) = 1) → IsCongruenceRightInvariant v t₀ w → IsCongruenceRightInvariant v t₀ w' →
  ∃ r Φ₁ κ₁, IsPreparedPair v c S a b r ϖ Φ₁ Ξ w w' κ₁ κ' t₀
def St_eval : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k) r ϖ (Φ₁ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) w w' κ κ' (t₀ : v.adicCompletion k) N T χ e ζ (u₁ : Pl k)
  (μ₁ : GL (Fin m) (u₁.adicCompletion k) →₀ ℂ) (op : ℂ → ℂ) W W' κP κP' (ν : ∀ u : Pl k, GL (Fin (m + 1)) (u.adicCompletion k) →₀ ℂ) (ν' : ∀ u : Pl k, GL (Fin m) (u.adicCompletion k) →₀ ℂ),
  IsPreparedPair v c S a b r ϖ Φ₁ Ξ w w' κ κ' t₀ → IsTwistingIdeleClassCharacter v S T N χ e ζ → u₁ ∉ S ∪ T →
  (∀ Φ : G k (m + 1) → ℂ, Continuous Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → Sat u₁ Φ (a u₁) → ColumnMeansVanishOn c {g | IsUnipotentFromRow m (gv u₁ g)} (act (μ₁.mapDomain fun y => up m.le_succ (finitePlaceEmbedding u₁ y)) Φ) ∧
    ColumnMeansVanishOn c {g | IsUnipotentFromRow m (gv u₁ g)} (act (μ₁.mapDomain fun y => up m.le_succ (finitePlaceEmbedding u₁ y)) Φ ∘ transposeInverse₃)) →
  (∀ s h, (μ₁.sum fun y x => x * (tw Ξ χ (h * (finitePlaceEmbedding u₁ y)⁻¹) * exp ((s - 1 / 2) * lnd (h * (finitePlaceEmbedding u₁ y)⁻¹)))) = op s * (tw Ξ χ h * exp ((s - 1 / 2) * lnd h))) →
  FactorsOverPlaces (insert v T) (co c 0 Φ₁) W κP → FactorsOverPlaces (insert v T) (co (-c) 0 Ξ) W' κP' → (∀ u ∈ insert v T, IsLocalWhittakerType u c (W u) ∧ IsLocalWhittakerType u (-c) (W' u) ∧ ∃ t : u.adicCompletion k, t ≠ 0 ∧ IsCongruenceRightInvariant u t (W u) ∧ IsCongruenceRightInvariant u t (W' u)) →
  ∃ (E : ℂ → ℂ) (σ : ℝ), Differentiable ℂ E ∧ ∀ s : ℂ, σ < s.re → ∀ L L', LR (S ∪ T) (tn a b) e s L → LR (S ∪ T) (iv (tn a b)) (fun u => (e u)⁻¹) s L' →
    E s = op s * (∏ u ∈ insert v T, LocalTorusSeries u (ϖ u) (lf u (act (ν u) (W u)) (act (ν' u) (W' u)) (cu χ u) s)) * L * RamifiedPartIntegral (S.erase v) κP κP' s ∧
    E (1 - s) = op (1 - s) * (∏ u ∈ insert v T, LocalTorusSeries u (ϖ u) (lf u (act (ν u) (W u) ∘ th) (act (ν' u) (W' u) ∘ th) (cu (ci χ) u) s)) * L' * RamifiedPartIntegral (S.erase v) (κP ∘ th) (κP' ∘ th) s

end GeneralLinearForms.GammaMultiplicativity
