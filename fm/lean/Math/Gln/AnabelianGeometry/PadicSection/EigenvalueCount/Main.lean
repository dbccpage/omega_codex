import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Comparison
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Determinant
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Discs
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Monodromy
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.ProPrimeElements
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Tame

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection
open SectionsAndComplements.FunctionField₂ Filter Topology Curve MainClauses.AnabelianReciprocity.PadicSection.Count
open scoped Pointwise

theorem Count.exists_auxiliary_prime {p : ℕ} (hp : p.Prime) :
    ∃ l, l.Prime ∧ p < l ∧ l ≡ 1 [MOD p] ∧ ¬ l ≡ 1 [MOD p ^ 2] := by
  obtain ⟨l, hpl, hl, h⟩ := Nat.forall_exists_prime_gt_and_modEq p (q := p ^ 2) (a := p + 1)
    (pow_ne_zero 2 hp.ne_zero) (Nat.Coprime.pow_right 2 (by simp))
  refine ⟨l, hl, hpl, (h.of_dvd (dvd_pow_self p two_ne_zero)).trans Nat.add_modEq_left, fun h' => ?_⟩
  have : p ^ 2 ∣ p := by simpa using (h'.symm.trans h).dvd'
  nlinarith [Nat.le_of_dvd hp.pos this, hp.two_le]

theorem countStep : CountStep := by
  rintro p hp X S Z₀ z y h5 hζ hS hz hE hN hZ₀ hc ⟨z₀, hz₀⟩ hy
  by_contra hk
  obtain ⟨l, hl, hpl, hl₁, hl₂⟩ := exists_auxiliary_prime hp.out
  have := Fact.mk hl
  obtain ⟨δ, hδS, hδl, hδn, hδ⟩ :=
    approximatesByPoints X (hasFrobenius X) l S hl hpl.ne' hS (hN l hl (by omega) hpl.ne')
  obtain ⟨c, T, hT, hsplit⟩ := hasTwoDiscs X Z₀ z₀ hZ₀ hc hz₀
  obtain ⟨i, hi⟩ : ∃ i, δ ∈ closure (proLApproximants l {η | SplitsOver X Z₀ (T i) (y η)} δ) := by
    rw [← Set.mem_iUnion, ← closure_iUnion_of_finite]
    refine closure_mono ?_ hδ
    rintro γ ⟨hγl, hγδ, η, hη, hγη⟩
    obtain ⟨i, hi⟩ := hsplit η (y η) hη (hy.pow_mem η hη) (hy.divisor η hη)
    exact Set.mem_iUnion.2 ⟨i, hγl, hγδ, η, hi, hη, hγη⟩
  obtain ⟨Z, Z', v, h₀, hZ, hZ', hK', hdeg, hv, hTv, hfix, hE⟩ :=
    hE Z₀ (c i) (T i) hZ₀ hc (hT i).1 (hT i).2
  generalize hK : Z ⊓ X.geometric = K at hK' hdeg
  have hKg : K ≤ X.geometric := hK ▸ inf_le_right
  have hKf := (hZ'.of_le (hK' ▸ inf_le_left : K ≤ Z')).finite
  let ι := Subgroup.inclusion (IntermediateField.fixingSubgroup_antitone (le_sup_right : K ≤ S ⊔ K))
  have : CompactSpace (S ⊔ K).fixingSubgroup :=
    isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed _).isCompact
  have hR (R : X.TwistedLocalSystem l K z) :
      ∀ᶠ ε in map ι (𝓝 1), p ∣ (R.ρ ε).charpoly.rootMultiplicity 1 :=
    multiplicitiesDivisible hp.out hpl.ne' _ _ (alongSection R S)
      (R.continuous.comp (continuous_subtype_val.subtype_mk _))
      (sectionsAreTame X l S K z R hS hz hKg hKf)
      (chernClassObstructs X l S K z R hl₁ hl₂ hζ hS hz hKg hdeg hk)
  obtain ⟨Q, hQ, hd⟩ := exists_isConvolutionCharpoly hy hl₁ h₀ (hZ'.of_le hZ) hK hR
  obtain ⟨Q', hQ', hd'⟩ := exists_isConvolutionCharpoly hy hl₁ (h₀.trans hZ) hZ' hK' hR
  have near := hd.and hd'
  rw [eventually_map, nhds_subtype, eventually_comap] at near
  obtain ⟨n, hn, hnK⟩ :=
    (Tendsto.eventually hδl (near.and (K.fixingSubgroup_isOpen.mem_nhds (one_mem _)))).exists
  obtain ⟨hm, hm'⟩ := hn ⟨δ ^ l ^ n, mem_fixingSubgroup_sup.2 ⟨pow_mem hδS _, hnK⟩⟩ rfl
  obtain ⟨γ, hγ, hγl, hγδ, hγv⟩ :=
    liftsProElements X l Z' v hl hfix (δ ^ l ^ n) (hK' ▸ hnK) (isProElement_galois_pow hδl _)
  rw [rootMultiplicity_of_mem_closure (δ := ι ⟨δ ^ l ^ n, _⟩) hy hl₁ h₀ hZ hZ' hKg hv.isPadic hTv hE
    hQ hQ' hγ hγl hγδ hγv (hδn n) (pow_mem_closure_proLApproximants hi _)] at hm'
  have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_left (hm.mul_left 2)).1 hm')
  omega

end MainClauses.AnabelianReciprocity.PadicSection
