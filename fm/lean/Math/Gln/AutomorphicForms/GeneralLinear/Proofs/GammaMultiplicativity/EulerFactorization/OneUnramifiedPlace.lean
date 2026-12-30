import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.UnipotentCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedPlacesFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1 uni_jFin sup_jFin dif_iff)
open GeneralLinearForms.Proofs₂.EisensteinShintaniFormula (diagonal_const_one base_one)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (ev_add)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (uni_mul)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

open GeneralLinearForms.GammaMultiplicativity (off)

theorem unif_ex (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h : Valued.v (π : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have ne : (π : v.adicCompletion k) ≠ 0 := fun e => by rw [e, map_zero] at h; exact WithZero.exp_ne_zero.symm h
  exact ⟨Units.mk0 _ ne, h⟩

theorem localComponent_off_eq_one (hc : St_cmp) (u : Pl k) (h : G k n) : gv u (off u h) = 1 := by
  rw [off, map_mul, map_inv, ((hc k n).jF u _).2.1, mul_inv_cancel]

theorem off_mul (u : Pl k) (h : G k n) : off u h * finitePlaceEmbedding u (gv u h) = h := by
  rw [off, inv_mul_cancel_right]

theorem left [AdeleTopologyProperties k] (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hC : MirabolicCoefficientProperties) {c : k} {Φ : G k n → ℂ} (cΦ : Continuous Φ) (iΦ : IsInvariantRationalUnipotentFromRow n Φ)
    (u : Pl k) {y : GL (Fin n) (u.adicCompletion k)} (hy : Uni y) (g : G k n) :
    co c 0 Φ (finitePlaceEmbedding u y * g) = pc u c y * co c 0 Φ g := by
  rw [(hC k n c Φ n cΦ iΦ 0 (Nat.zero_le _)).2.2.1 _ _ (((hm (Ad k) n).z0 _).2.2.1.1 (uni_jFin hb hc u hy)), sup_jFin hb hc hm]
  rfl

theorem one [AdeleTopologyProperties k] (hb : St_bas) (hc : St_cmp) (hp : St_psi) (hd : St_dif) (hm : St_mat) (hi : LocalIwasawaDecomposition₃) (hC : MirabolicCoefficientProperties) (h5 : FourierCoefficientKeepsSatake) (hf : WhittakerFactorisationAtPlace)
    {c : k} {S : Finset (Pl k)} (hU : IsUnramifiedCharacterOff c (S : Set (Pl k))) {Φ : G k n → ℂ} (cΦ : Continuous Φ) (iΦ : IsInvariantRationalUnipotentFromRow n Φ)
    {u : Pl k} (hu : u ∉ S) {a : Multiset ℂ} (sat : Sat u Φ a) (ne : (0 : ℂ) ∉ a) :
    ∃ W, GeneralLinearForms.GammaMultiplicativity.IsLocalWhittakerType u c W ∧ GeneralLinearForms.GammaMultiplicativity.Sph u W ∧ W 1 = 1 ∧ ∀ h, co c 0 Φ h = W (gv u h) * co c 0 Φ (off u h) := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex u
  obtain ⟨D, hD⟩ := hd k
  obtain ⟨s, hs⟩ := hf k n c D u ϖ a hD hϖ (Multiset.prod_ne_zero ne)
  have kin : ∀ x ∈ KO u n, ∀ g, co c 0 Φ (g * finitePlaceEmbedding u x) = co c 0 Φ g := (h5 k n c Φ 0 u a cΦ sat).2.1
  have key : ∀ g : G k n, gv u g = 1 → ∀ y l x, Uni y → x ∈ KO u n →
      co c 0 Φ (g * finitePlaceEmbedding u (y * dg (fun j => ϖ ^ l j) * x)) = pc u c y * (s l / (√(q u) : ℂ) ^ twoRhoPairing l) * co c 0 Φ g := by
    intro g hg y l x hy hx
    have H := (hs Φ S (fun _ => 1) g cΦ iΦ sat (by simpa using hu) (base_one hU hD) (by rw [hg]; exact (KO u n).one_mem)).2 l
    rw [diagonal_const_one, one_mul, one_mul] at H
    rw [map_mul, ← mul_assoc, kin x hx, comm1 hc hg, map_mul, mul_assoc, left hb hc hm hC cΦ iΦ u hy, H, mul_assoc]
  have dec : ∀ g : GL (Fin n) (u.adicCompletion k), ∃ (l : Fin n → ℤ) (y x : _), Uni y ∧ x ∈ KO u n ∧ g = y * dg (fun j => ϖ ^ l j) * x :=
    fun g => (hi k u n ϖ hϖ g).exists
  by_cases h0 : ∃ g0 : G k n, gv u g0 = 1 ∧ co c 0 Φ g0 ≠ 0
  · obtain ⟨g0, hg0, n0⟩ := h0
    refine ⟨fun g => co c 0 Φ (g0 * finitePlaceEmbedding u g) / co c 0 Φ g0, fun y g hy => ?_, fun x hx g => ?_, ?_, fun h => ?_⟩
    · show co c 0 Φ (g0 * finitePlaceEmbedding u (y * g)) / co c 0 Φ g0 = pc u c y * (co c 0 Φ (g0 * finitePlaceEmbedding u g) / co c 0 Φ g0)
      rw [map_mul, ← mul_assoc, comm1 hc hg0, mul_assoc, left hb hc hm hC cΦ iΦ u hy, mul_div_assoc]
    · show co c 0 Φ (g0 * finitePlaceEmbedding u (g * x)) / co c 0 Φ g0 = co c 0 Φ (g0 * finitePlaceEmbedding u g) / co c 0 Φ g0
      rw [map_mul, ← mul_assoc, kin x hx]
    · show co c 0 Φ (g0 * finitePlaceEmbedding u 1) / co c 0 Φ g0 = 1
      rw [map_one, mul_one, div_self n0]
    · obtain ⟨l, y, x, hy, hx, e⟩ := dec (gv u h)
      show co c 0 Φ h = co c 0 Φ (g0 * finitePlaceEmbedding u (gv u h)) / co c 0 Φ g0 * co c 0 Φ (off u h)
      conv_lhs => rw [← off_mul u h]
      rw [e, key _ (localComponent_off_eq_one hc u h) y l x hy hx, key _ hg0 y l x hy hx, mul_div_assoc, div_self n0, mul_one]
  · have z : ∀ g : G k n, gv u g = 1 → co c 0 Φ g = 0 := fun g hg => by
      by_contra h; exact h0 ⟨g, hg, h⟩
    obtain ⟨w1, w2, w3⟩ := W0_props (n := n) hb hp hd hm hU (by simpa using hu : u ∉ (S : Set (Pl k)))
    refine ⟨W0 u c, w1, w2, w3, fun h => ?_⟩
    obtain ⟨l, y, x, hy, hx, e⟩ := dec (gv u h)
    conv_lhs => rw [← off_mul u h]
    rw [e, key _ (localComponent_off_eq_one hc u h) y l x hy hx, z _ (localComponent_off_eq_one hc u h), mul_zero, mul_zero]

end GeneralLinearForms.Proofs₂.UnramifiedPlacesFactorisation
