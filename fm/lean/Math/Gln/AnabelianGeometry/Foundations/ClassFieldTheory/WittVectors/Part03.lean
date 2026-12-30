import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.Characteristic
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.InfiniteResidueField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Cusps.Conjugacy
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.FrobeniusFixedSubfield
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p] (s : ValuationSubring Ω)
omit hp in
theorem valuationSubring_charP : CharP s p := s.subtype.charP Subtype.val_injective p
theorem charP_residueField_valuationSubring : CharP (IsLocalRing.ResidueField s) p :=
  have := valuationSubring_charP (p := p) s
  CharP.of_ringHom_of_ne_zero (IsLocalRing.residue s) p hp.out.ne_zero
omit [CharP Ω p] in
theorem mem_of_pow_sub_self_mem₂ (z : Ω) (h : z ^ p - z ∈ s) : z ∈ s := by
  rw [← s.valuation_le_one_iff] at h ⊢
  by_contra h1
  rw [not_le] at h1
  have h2 : s.valuation z < s.valuation (z ^ p) := by
    rw [map_pow]; exact lt_self_pow₀ h1 hp.out.one_lt
  rw [Valuation.map_sub_eq_of_lt_left _ h2] at h
  exact absurd (h1.trans h2) (not_lt.2 h)
omit hp [CharP Ω p] in
theorem residue_eq_iff_valuation_sub_lt_one₆ (a b : s) : IsLocalRing.residue s a = IsLocalRing.residue s b ↔ s.valuation ((a : Ω) - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, s.valuation_lt_one_iff]; rfl
theorem witt_frobenius_sum_residue_congr [IsAlgClosed Ω] (σ : Ω →+* Ω) (hσ : ∀ a ∈ s, σ a ∈ s) (n : ℕ)
    (hn : ∀ a ∈ s, s.valuation (σ a - a ^ p ^ n) < 1) (j : ℕ) (y : WittVector p Ω) (b : WittVector p s)
    (hy : Ej j (WittVector.frobenius y - y) (WittVector.map s.subtype b)) (t : ℕ)
    (ht : Ej j (WittVector.map σ y - y) t) :
    Ej j (∑ k ∈ Finset.range n, WittVector.frobenius^[k] (WittVector.map (IsLocalRing.residue s) b)) t := by
  have := valuationSubring_charP (p := p) s
  have := charP_residueField_valuationSubring (p := p) s
  have := FunctionFieldLFunctionRoots₂.isAlgClosed_residueField_valuationSubring₅ s
  have : PerfectRing s p := PerfectRing.ofSurjective s p fun a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : Ω) hp.out.pos
    exact ⟨⟨z, (ConjugatePlacesOfClosure.powMem s z hp.out.ne_zero).1 (hz ▸ a.2)⟩, Subtype.ext hz⟩
  obtain ⟨u, hu⟩ := exists_pow_dvd_frobenius_sub_self_sub (p := p) (R := s) (fun c => by
    obtain ⟨z, hz⟩ := exists_artinSchreier_root₃ hp.out (c : Ω)
    exact ⟨⟨z, mem_of_pow_sub_self_mem₂ (p := p) s z (hz ▸ c.2)⟩, Subtype.ext hz⟩) b j
  let σ' : s →+* s := (σ.comp s.subtype).codRestrict s fun a => hσ a a.2
  have h1 := map_dvd (WittVector.map (p := p) s.subtype) hu
  simp only [map_pow, map_natCast, map_sub, wittVector_map_frobenius] at h1
  obtain ⟨m, hm⟩ := exists_pow_dvd_sub_natCast_of_frobenius (y - WittVector.map s.subtype u) j (by
    have := dvd_sub (wittVector_congr_iff_pow_dvd_sub.1 hy) h1
    rw [map_sub]; convert this using 1; ring)
  have h2 := map_dvd (WittVector.map (p := p) σ) hm
  simp only [map_pow, map_natCast, map_sub] at h2
  have h3 : Ej j (WittVector.map σ' u - u) t := by
    apply wittVector_congr_of_map_injective s.subtype Subtype.val_injective
    have e : WittVector.map s.subtype (WittVector.map σ' u) = WittVector.map σ (WittVector.map s.subtype u) := by
      ext i; simp only [WittVector.map_coeff]; rfl
    rw [map_sub, e, map_natCast, wittVector_congr_iff_pow_dvd_sub]
    have := dvd_add (dvd_sub (wittVector_congr_iff_pow_dvd_sub.1 ht) h2) hm
    convert this using 1; ring
  have h4 := wittVector_congr_iff_pow_dvd_sub.1 (wittVector_congr_map (IsLocalRing.residue s) h3)
  have e : WittVector.map (IsLocalRing.residue s) (WittVector.map σ' u) =
      WittVector.frobenius^[n] (WittVector.map (IsLocalRing.residue s) u) := by
    rw [wittVector_frobenius_iterate_eq_map]
    ext i
    simp only [WittVector.map_coeff, iterateFrobenius_def, ← map_pow]
    exact (residue_eq_iff_valuation_sub_lt_one₆ s _ _).2 (hn _ (u.coeff i).2)
  rw [map_sub, e, wittVector_frobenius_iterate_sub_eq_sum, map_natCast] at h4
  have h5 := map_dvd (WittVector.map (p := p) (IsLocalRing.residue s)) hu
  simp only [map_pow, map_natCast, map_sub, wittVector_map_frobenius] at h5
  rw [wittVector_congr_iff_pow_dvd_sub]
  have h6 := Finset.dvd_sum (s := Finset.range n) fun k _ =>
    (show (p : WittVector p (IsLocalRing.ResidueField s)) ^ j ∣ _ from by
      simpa only [map_pow, map_natCast] using map_dvd (WittVector.map (p := p) (iterateFrobenius _ p k)) h5)
  have := dvd_sub h4 h6
  simp only [wittVector_frobenius_iterate_eq_map, map_sub, Finset.sum_sub_distrib] at this ⊢
  convert this using 1; ring
end
theorem wittVector_map_sum_frobenius_iterate {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] [CharP R p] [CharP S p] (φ : R →+* S)
    (c : WittVector p R) (n : ℕ) : WittVector.map φ (∑ k ∈ Finset.range n, WittVector.frobenius^[k] c) =
      ∑ k ∈ Finset.range n, WittVector.frobenius^[k] (WittVector.map φ c) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext i; simp [wittVector_frobenius_iterate_eq_map, WittVector.map_coeff, iterateFrobenius_def]
theorem sum_frobenius_iterate_congr {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p] [PerfectRing R p] {j : ℕ}
    {c c' : WittVector p R} (h : Ej j c c') (n : ℕ) : Ej j (∑ k ∈ Finset.range n, WittVector.frobenius^[k] c)
      (∑ k ∈ Finset.range n, WittVector.frobenius^[k] c') := by
  rw [wittVector_congr_iff_pow_dvd_sub, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => wittVector_congr_iff_pow_dvd_sub.1 ?_
  rw [wittVector_frobenius_iterate_eq_map, wittVector_frobenius_iterate_eq_map]
  exact wittVector_congr_map _ h
theorem wittVector_lemma_three_holds : W3 := by
  intro l p _ hp ka K _ _ _ hB j w y ζ et s hW hw
  obtain ⟨_, _⟩ := charP_and_charP_closure hB
  obtain ⟨hζ, hy, het⟩ := hW
  have := charP_residueField_valuationSubring (p := p) s
  have := FunctionFieldLFunctionRoots₂.isAlgClosed_residueField_valuationSubring₅ s
  let b : WittVector p s := WittVector.mk p fun i => if h : i < j then ⟨algebraMap K _ (w.coeff i), hw i h⟩ else 0
  have hb : Ej j (WittVector.frobenius y - y) (WittVector.map s.subtype b) := fun i hi => by
    rw [hy i hi]; simp [b, WittVector.map_coeff, hi]
  refine ⟨fun g hg => ?_, fun g n c hg hc => ?_⟩
  · obtain ⟨t, ht, e⟩ := het g
    have := witt_frobenius_sum_residue_congr s g (fun a ha => (hg.1 a).2 ha) 0 (by simpa using hg.2) j y b hb t ht
    rw [e, ← pow_zero ζ]
    exact (pow_eq_pow_of_wittVector_pow_dvd_sub (k := IsLocalRing.ResidueField s) hζ 0 t (by simpa using wittVector_congr_iff_pow_dvd_sub.1 this)).symm
  · obtain ⟨t, ht, e⟩ := het g
    refine ⟨t, ?_, e⟩
    have h1 := witt_frobenius_sum_residue_congr s g (fun a ha => (hg.2.1 a).2 ha) n hg.2.2 j y b hb t ht
    choose! m hm1 hm using fun i hi => (hc i hi).1
    let N := ∏ i ∈ Finset.range j, m i
    have hN : 1 ≤ N := Finset.one_le_prod' fun i hi => hm1 i (Finset.mem_range.1 hi)
    let k0 := ArcFiniteSubfield.sub (Cl K) p N
    have hck : ∀ i < j, c.coeff i ∈ k0 := fun i hi => by
      obtain ⟨u, hu⟩ : m i ∣ N := Finset.dvd_prod_of_mem m (Finset.mem_range.2 hi)
      rw [ArcFiniteSubfield.mem_sub, hu]; exact FunctionFieldLFunctionRoots.pow_pow_mul_eq_self_of_pow_pow_eq_self₉ (hm i hi) u
    let ι : k0 →+* s := k0.subtype.codRestrict s fun a =>
      FunctionFieldLFunctionRoots.mem_valuationSubring_of_pow_prime_pow_eq_self hp.out s hN ((ArcFiniteSubfield.mem_sub p N _).1 a.2)
    let c0 : WittVector p k0 := WittVector.mk p fun i => if h : i < j then ⟨c.coeff i, hck i h⟩ else 0
    have h2 : Ej j (WittVector.map ((IsLocalRing.residue s).comp ι) c0) (WittVector.map (IsLocalRing.residue s) b) :=
      fun i hi => by
        simp only [WittVector.map_coeff, c0, b, WittVector.coeff_mk, dif_pos hi, RingHom.comp_apply]
        exact ((residue_eq_iff_valuation_sub_lt_one₆ s _ _).2 (hc i hi).2).symm
    have h3 : Ej j (∑ k ∈ Finset.range n, WittVector.frobenius^[k] c0) t := by
      apply wittVector_congr_of_map_injective ((IsLocalRing.residue s).comp ι) (RingHom.injective _)
      rw [wittVector_map_sum_frobenius_iterate, map_natCast]
      exact fun i hi => (sum_frobenius_iterate_congr h2 n i hi).trans (h1 i hi)
    have h4 := wittVector_congr_map k0.subtype h3
    rw [wittVector_map_sum_frobenius_iterate, map_natCast] at h4
    have h5 : Ej j c (WittVector.map k0.subtype c0) := fun i hi => by
      simp [WittVector.map_coeff, c0, hi]
    exact fun i hi => (sum_frobenius_iterate_congr h5 n i hi).trans (h4 i hi)

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
