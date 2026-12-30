import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z ArtinGaloisProofs.z6quo
open scoped ComplexOrder Classical

namespace ArtinGaloisProofs.PosDefFormDomain
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def PositiveMultiples (C : Set X.H) : Set X.H := {y | ∃ r : ℝ, 0 < r ∧ ∃ x₀ ∈ C, y = r • x₀}

theorem sc_meas {C : Set X.H} (hC : IsCompact C) : MeasurableSet (PositiveMultiples X C) := by
  have e : PositiveMultiples X C = ⋃ m : ℕ, (fun p : ℝ × X.H => p.1 • p.2) '' (Set.Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) ×ˢ C) := by
    ext y
    simp only [PositiveMultiples, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨r, hr, x₀, hx₀, rfl⟩
      refine ⟨⌈max r r⁻¹⌉₊, r, x₀, ⟨⟨?_, ?_⟩, hx₀⟩, rfl⟩
      · have h1 : r⁻¹ ≤ (⌈max r r⁻¹⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left h1 hr.le
        rw [mul_inv_cancel₀ hr.ne'] at this
        nlinarith
      · have h1 : r ≤ (⌈max r r⁻¹⌉₊ : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
        linarith
    · rintro ⟨m, r, x₀, ⟨⟨h1, _⟩, hx₀⟩, rfl⟩
      exact ⟨r, lt_of_lt_of_le (by positivity) h1, x₀, hx₀, rfl⟩
  rw [e]
  exact MeasurableSet.iUnion fun m =>
    ((isCompact_Icc.prod hC).image (continuous_fst.smul continuous_snd)).isClosed.measurableSet

theorem sc_cone {C : Set X.H} (hC0 : C ⊆ X.cone) : PositiveMultiples X C ⊆ X.cone := by
  rintro _ ⟨r, hr, x₀, hx₀, rfl⟩
  exact smul_cone X hr (hC0 hx₀)

def ModifiedDomainPiece (D₀ E : Set X.Z) (e : ℕ → GL (Fin N) K) (n : ℕ) : Set X.Z :=
  T X (e n)⁻¹ ⁻¹' D₀ ∩ E ∩ ⋂ k, ⋂ (_ : k < n), {w | T X (e k) (T X (e n)⁻¹ w) ∉ E}

def ModifiedFundamentalDomain (D₀ E : Set X.Z) (e : ℕ → GL (Fin N) K) : Set X.Z :=
  (D₀ \ ⋃ g, T X g ⁻¹' E) ∪ ⋃ n, ModifiedDomainPiece X D₀ E e n

theorem sat_T (E : Set X.Z) (g : GL (Fin N) K) (z : X.Z) :
    T X g z ∈ (⋃ h, T X h ⁻¹' E) ↔ z ∈ ⋃ h, T X h ⁻¹' E := by
  simp only [Set.mem_iUnion, Set.mem_preimage]
  constructor
  · rintro ⟨h, hh⟩; exact ⟨h * g, by rw [T_mul]; exact hh⟩
  · rintro ⟨h, hh⟩; exact ⟨h * g⁻¹, by rw [T_mul, T_inv]; exact hh⟩

theorem E_sat (E : Set X.Z) {w : X.Z} (hw : w ∈ E) : w ∈ ⋃ h, T X h ⁻¹' E :=
  Set.mem_iUnion.2 ⟨1, by show T X 1 w ∈ E; rw [T_one]; exact hw⟩

theorem existsUnique_mem_modifiedDomain {D₀ E : Set X.Z} {e : ℕ → GL (Fin N) K} (hD₀ : X.IsStrictFundamentalDomain D₀) (he : Function.Surjective e)
    {z : X.Z} (hz : z.1 ∈ X.cone) : ∃! g, T X g z ∈ ModifiedFundamentalDomain X D₀ E e := by
  obtain ⟨g₀, hg₀, hu⟩ := hD₀.2.2 z hz
  change T X g₀ z ∈ D₀ at hg₀
  have hu' : ∀ y, T X y z ∈ D₀ → y = g₀ := fun y hy => hu y hy
  by_cases hs : z ∈ ⋃ h, T X h ⁻¹' E
  · have hex : ∃ n, T X (e n) (T X g₀ z) ∈ E := by
      obtain ⟨h, hh⟩ := Set.mem_iUnion.1 hs
      obtain ⟨n, hn⟩ := he (h * g₀⁻¹)
      exact ⟨n, by rw [hn, ← T_mul, mul_assoc, inv_mul_cancel, mul_one]; exact hh⟩
    refine ⟨e (Nat.find hex) * g₀, ?_, fun g' hg' => ?_⟩
    · refine Or.inr (Set.mem_iUnion.2 ⟨Nat.find hex, ?_⟩)
      simp only [ModifiedDomainPiece, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq]
      rw [T_mul, T_inv]
      exact ⟨⟨hg₀, Nat.find_spec hex⟩, fun k hk => Nat.find_min hex hk⟩
    · rcases hg' with hg' | hg'
      · exact absurd ((sat_T X E g' z).2 hs) hg'.2
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hg'
        simp only [ModifiedDomainPiece, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq] at hn
        obtain ⟨⟨h1, h2⟩, h3⟩ := hn
        rw [← T_mul] at h1
        have hg1 : (e n)⁻¹ * g' = g₀ := hu' _ h1
        have hg2 : g' = e n * g₀ := by rw [← hg1, mul_inv_cancel_left]
        subst hg2
        have hb : T X (e n)⁻¹ (T X (e n * g₀) z) = T X g₀ z := by rw [T_mul, T_inv]
        have h2' : T X (e n) (T X g₀ z) ∈ E := by rw [← T_mul]; exact h2
        have le1 : Nat.find hex ≤ n := Nat.find_min' hex h2'
        have le2 : n ≤ Nat.find hex := by
          by_contra hlt
          push_neg at hlt
          exact h3 _ hlt (by rw [hb]; exact Nat.find_spec hex)
        rw [le_antisymm le1 le2]
  · refine ⟨g₀, Or.inl ⟨hg₀, fun h => hs ((sat_T X E g₀ z).1 h)⟩, fun g' hg' => ?_⟩
    rcases hg' with hg' | hg'
    · exact hu' g' hg'.1
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hg'
      exact absurd ((sat_T X E g' z).1 (E_sat X E hn.1.2)) hs

theorem isFundamentalDomain_modifiedDomain {D₀ E : Set X.Z} {e : ℕ → GL (Fin N) K} (hD₀ : X.IsStrictFundamentalDomain D₀) (hE : MeasurableSet E)
    (hEc : ∀ z ∈ E, z.1 ∈ X.cone) (he : Function.Surjective e) : X.IsStrictFundamentalDomain (ModifiedFundamentalDomain X D₀ E e) := by
  refine ⟨?_, ?_, fun z hz => existsUnique_mem_modifiedDomain X hD₀ he hz⟩
  · exact (hD₀.1.diff (MeasurableSet.iUnion fun g => T_meas X g hE)).union (MeasurableSet.iUnion fun n =>
      ((T_meas X _ hD₀.1).inter hE).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        (T_meas X (e k)).comp (T_meas X _) hE.compl))
  · rintro z (hz | hz)
    · exact hD₀.2.1 z hz.1
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz
      exact hEc z hn.1.2

theorem mem_of_mem_modifiedDomain {D₀ E : Set X.Z} {e : ℕ → GL (Fin N) K} {z : X.Z} (hz : z ∈ ModifiedFundamentalDomain X D₀ E e)
    (hs : ∃ h, T X h z ∈ E) : z ∈ E := by
  rcases hz with hz | hz
  · exact absurd (Set.mem_iUnion.2 hs) hz.2
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz
    exact hn.1.2

end ArtinGaloisProofs.PosDefFormDomain
