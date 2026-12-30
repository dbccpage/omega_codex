import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerTwoPlaces.TorusVanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTwoPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def Cls (u u' : Pl k) (F : G k (m + 1) → ℂ) : Prop := Continuous F ∧ IsInvariantRationalUnipotentFromRow (m + 1) F ∧ IsSmallerCompactInvariant u F ∧ IsSmallerCompactInvariant u' F

theorem elementaryHecke_preserves_invariance (hcm : St_cmp) (hepR : HeckeSumsFiniteRepresentatives) {u u' : Pl k} (hne : u ≠ u') (ϖ : (u.adicCompletion k)ˣ) (hϖ : Unif u ϖ) (i : ℕ) (hi : i ≤ m) (F : G k (m + 1) → ℂ)
    (hc : Continuous F) (hI : IsInvariantRationalUnipotentFromRow (m + 1) F) (h1 : IsSmallerCompactInvariant u F) (h2 : IsSmallerCompactInvariant u' F) :
    Continuous (ep u ϖ i F) ∧ IsInvariantRationalUnipotentFromRow (m + 1) (ep u ϖ i F) ∧ IsSmallerCompactInvariant u (ep u ϖ i F) ∧ IsSmallerCompactInvariant u' (ep u ϖ i F) := by
  obtain ⟨s, s', -, -, H⟩ := hepR k m u ϖ i hϖ hi
  have e : ep u ϖ i F = fun g => ((√(q u) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ * ∑ x ∈ s, F (g * uh (finitePlaceEmbedding u x)) :=
    funext fun g => by unfold ep; rw [((H F h1).2.2 g).1]
  refine ⟨?_, ?_, (H F h1).1, ?_⟩
  · rw [e]; exact continuous_const.mul (continuous_finsetSum _ fun x _ => hc.comp (continuous_id.mul continuous_const))
  · rw [e]; intro γ g hγ
    simp only [mul_assoc, hI γ _ hγ]
  · rw [e]; intro κ hκ g
    simp only
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, ← map_mul, ← comm_ne hcm hne, map_mul, ← mul_assoc, h2 κ hκ]

def pz (v : Pl k) (l : Fin m → ℤ) : ℂ := (√(q v) : ℂ) ^ (∑ i, ((m : ℤ) - 2 * i.val) * l i)

theorem uniformiserPower_zero_eq_one (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) : (pw v ϖ (0 : Fin m → ℤ)) = 1 := by
  unfold pw
  have : (dg fun j : Fin m => ϖ ^ ((0 : Fin m → ℤ) j)) = 1 := by simpa using GeneralLinearForms.Proofs₂.EulerProductOnePlace.diagonalGL_fun_one₂
  rw [this, map_one, map_one]

theorem uniformiserPower_comm (hcm : St_cmp) {u u' : Pl k} (hne : u ≠ u') (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ) (l l' : Fin m → ℤ) :
    pw u ϖ l * pw u' ϖ' l' = pw u' ϖ' l' * pw u ϖ l := by
  unfold pw; rw [← map_mul, comm_ne hcm hne, map_mul]

theorem localComponent_pw_eq_one_of_ne (hcm : St_cmp) {u w : Pl k} (hne : w ≠ u) (ϖ : (u.adicCompletion k)ˣ) (l : Fin m → ℤ) : gv w (pw u ϖ l) = 1 := by
  unfold pw; rw [localComponent_adelicBlockEmbed₂, ((hcm k m).jF u _).2.2 w hne, map_one]

theorem polynomialOperator_monomial_eq_foldr {X ι : Type} (L : List ι) (e : ι → (X → ℂ) → X → ℂ) (n : ι →₀ ℕ) (F : X → ℂ) :
    peL L e (MvPolynomial.monomial n 1) F = L.foldr (fun i G => (e i)^[n i] G) F := by
  funext g
  unfold peL
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl, one_mul]

variable [AdeleTopologyProperties k]

def TT (c : k) (u u' : Pl k) (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ) (y₀ : G k (m + 1)) (F : G k (m + 1) → ℂ) : (Fin m → ℤ) × (Fin m → ℤ) → ℂ :=
  fun l => co c 0 F (y₀ * pw u' ϖ' l.2 * pw u ϖ l.1) * pz u l.1 * pz u' l.2

theorem TT_L (c : k) (u u' : Pl k) (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ) (y₀ : G k (m + 1)) (F : G k (m + 1) → ℂ) (l) :
    TT c u u' ϖ ϖ' y₀ F l = sq u ϖ c F (y₀ * pw u' ϖ' l.2) l.1 * pz u' l.2 := rfl

theorem TT_R (hcm : St_cmp) {u u' : Pl k} (hne : u ≠ u') (c : k) (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ) (y₀ : G k (m + 1)) (F : G k (m + 1) → ℂ) (l) :
    TT c u u' ϖ ϖ' y₀ F l = sq u' ϖ' c F (y₀ * pw u ϖ l.1) l.2 * pz u l.1 := by
  unfold TT EigenvectorFromZeros.sq
  rw [mul_assoc y₀, ← uniformiserPower_comm hcm hne, ← mul_assoc y₀]
  unfold pz; ring

theorem twoPlaceTorusValues_elementaryHecke [IsTotallyReal k] (hcm : St_cmp) (hepR : HeckeSumsFiniteRepresentatives) (hepW : HeckeSumOnWhittakerFunction) {u u' : Pl k} (hne : u ≠ u') (c : k) (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ)
    (hϖ : Unif u ϖ) (hϖ' : Unif u' ϖ') (hu : IsUnramifiedCharacterOff c {u}ᶜ) (hu' : IsUnramifiedCharacterOff c {u'}ᶜ) (y₀ : G k (m + 1)) (h0 : gv u y₀ = 1) (h0' : gv u' y₀ = 1)
    (i : Fin m ⊕ Fin m) (F : G k (m + 1) → ℂ) (hF : Cls u u' F) :
    Cls u u' (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) (fun i : Fin m => ep u' ϖ' (i.val + 1)) i F) ∧
      TT c u u' ϖ ϖ' y₀ (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) (fun i : Fin m => ep u' ϖ' (i.val + 1)) i F) =
        Sum.elim (fun i : Fin m => EsL (i.val + 1)) (fun i : Fin m => EsR (i.val + 1)) i (TT c u u' ϖ ϖ' y₀ F) := by
  obtain ⟨f1, f2, f3, f4⟩ := hF
  rcases i with i | i
  · refine ⟨elementaryHecke_preserves_invariance hcm hepR hne ϖ hϖ _ i.2 F f1 f2 f3 f4, funext fun l => ?_⟩
    simp only [Sum.elim_inl]
    rw [TT_L, (hepW k m u ϖ c F (y₀ * pw u' ϖ' l.2) hϖ hu f1 f2 f3 (by rw [map_mul, h0, localComponent_pw_eq_one_of_ne hcm hne, mul_one])).2 _ i.2, ← Es_mul_const]
    have e : (fun x => TT c u u' ϖ ϖ' y₀ F (x, l.2)) = fun x => EigenvectorFromZeros.sq u ϖ c F (y₀ * pw u' ϖ' l.2) x * pz u' l.2 := funext fun x => TT_L c u u' ϖ ϖ' y₀ F (x, l.2)
    unfold EsL
    rw [e]
  · obtain ⟨a1, a2, a3, a4⟩ := elementaryHecke_preserves_invariance hcm hepR hne.symm ϖ' hϖ' _ i.2 F f1 f2 f4 f3
    refine ⟨⟨a1, a2, a4, a3⟩, funext fun l => ?_⟩
    simp only [Sum.elim_inr]
    rw [TT_R hcm hne, (hepW k m u' ϖ' c F (y₀ * pw u ϖ l.1) hϖ' hu' f1 f2 f4 (by rw [map_mul, h0', localComponent_pw_eq_one_of_ne hcm hne.symm, mul_one])).2 _ i.2, ← Es_mul_const]
    have e : (fun x => TT c u u' ϖ ϖ' y₀ F (l.1, x)) = fun x => EigenvectorFromZeros.sq u' ϖ' c F (y₀ * pw u ϖ l.1) x * pz u l.1 := funext fun x => TT_R hcm hne c ϖ ϖ' y₀ F (l.1, x)
    unfold EsR
    rw [e]

theorem E_mul (C : ℂ) (i : Fin m ⊕ Fin m) (s : (Fin m → ℤ) × (Fin m → ℤ) → ℂ) :
    (fun x => Sum.elim (fun i : Fin m => EsL (i.val + 1)) (fun i : Fin m => EsR (i.val + 1)) i s x * C) =
      Sum.elim (fun i : Fin m => EsL (i.val + 1)) (fun i : Fin m => EsR (i.val + 1)) i (fun x => s x * C) := by
  funext l
  rcases i with i | i
  · simp only [Sum.elim_inl]; unfold EsL; rw [← Es_mul_const]
  · simp only [Sum.elim_inr]; unfold EsR; rw [← Es_mul_const]

end GeneralLinearForms.Proofs₂.WhittakerTwoPlaces
