import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.Basic
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinGaloisProofs.AdicCompletionFacts
open IsLocalRing ArtinGalois.ReciprocityTheoremAssembly

variable {S T : Type} [CommRing S] [CommRing T] [IsNoetherianRing S] [IsNoetherianRing T] [Algebra S T]
  [Module.Finite S T] {𝔮 : Ideal S} [𝔮.IsPrime] {𝔭 : Ideal T} [𝔭.IsPrime]

theorem span_eq_top (F : Hat 𝔮 →+* Hat 𝔭) (hF : IsHatMap (algebraMap S T) 𝔮 𝔭 F) :
    letI := F.toAlgebra; Submodule.span (Hat 𝔮) (Set.range (toHat 𝔭)) = ⊤ := by
  classical
  letI := F.toAlgebra
  set N := Submodule.span (Hat 𝔮) (Set.range (toHat 𝔭)) with hNdef
  have smul_def : ∀ (r : Hat 𝔮) (b : Hat 𝔭), r • b = F r * b := fun _ _ => rfl
  have hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨b, rfl⟩ := hy; exact Submodule.subset_span ⟨a * b, map_mul _ _ _⟩
      | zero => simp
      | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul r y _ h => rw [smul_def, mul_left_comm, ← smul_def]; exact N.smul_mem r h
    | zero => simp
    | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul r x _ h => rw [smul_def, mul_assoc, ← smul_def]; exact N.smul_mem r h
  have hc := comap_eq 𝔮 𝔭 F hF
  have h1 : ∀ b : Hat 𝔭, ∃ ν ∈ N, b - ν ∈ maximalIdeal (Hat 𝔭) := by
    intro b
    obtain ⟨a, ha⟩ := (AdicCompletion.residueField_map_bijective (Localization.AtPrime 𝔭)).2 (residue _ b)
    obtain ⟨a, rfl⟩ := residue_surjective a
    rw [ResidueField.map_residue] at ha
    have ha' : algebraMap _ (Hat 𝔭) a - b ∈ maximalIdeal (Hat 𝔭) := Ideal.Quotient.eq.1 ha
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl a
    obtain ⟨u, hu, t', ht'⟩ := exists_inv 𝔮 𝔭 hc s s.2
    have hw : IsUnit (toHat 𝔮 u) := (isUnit_toHat_iff 𝔮 u).2 hu
    have hv : IsUnit (toHat 𝔭 (s : T)) := (isUnit_toHat_iff 𝔭 s).2 s.2
    set x := algebraMap (Localization.AtPrime 𝔭) (Hat 𝔭) (IsLocalization.mk' _ t s)
    have hxv : x * toHat 𝔭 (s : T) = toHat 𝔭 t := by
      rw [toHat_eq, toHat_eq, ← map_mul, IsLocalization.mk'_spec]
    have hFw : F (toHat 𝔮 u) = toHat 𝔭 (algebraMap S T u) := hF.2 u
    set Fi := F (↑hw.unit⁻¹)
    have hinv : Fi * F (toHat 𝔮 u) = 1 := by
      rw [← map_mul]; simp
    refine ⟨(↑hw.unit⁻¹ : Hat 𝔮) • toHat 𝔭 (t * t'), N.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩), ?_⟩
    have hD : x - Fi * toHat 𝔭 (t * t') ∈ maximalIdeal (Hat 𝔭) := by
      have hu2 : IsUnit (toHat 𝔭 (s : T) * F (toHat 𝔮 u)) := hv.mul (hw.map F)
      refine (Ideal.mul_unit_mem_iff_mem _ hu2).1 ?_
      have key : (x - Fi * toHat 𝔭 (t * t')) * (toHat 𝔭 (s : T) * F (toHat 𝔮 u)) =
          toHat 𝔭 t * toHat 𝔭 (algebraMap S T u - s * t') := by
        simp only [map_mul, map_sub]
        linear_combination F (toHat 𝔮 u) * hxv - (toHat 𝔭 t * toHat 𝔭 t' * toHat 𝔭 (s : T)) * hinv +
          toHat 𝔭 t * hFw
      rw [key]
      exact Ideal.mul_mem_left _ _ ((toHat_mem_iff 𝔭 _).2 ht')
    rw [smul_def]
    convert sub_mem hD ha' using 1
    ring
  have hn : ∀ n : ℕ, ∀ b, ∃ ν ∈ N, b - ν ∈ maximalIdeal (Hat 𝔭) ^ n := by
    intro n
    induction n with
    | zero => intro b; exact ⟨0, N.zero_mem, by simp⟩
    | succ n ih =>
      intro b
      obtain ⟨ν, hν, hb⟩ := ih b
      have hmn : (𝔭 ^ n).map (toHat 𝔭) = maximalIdeal (Hat 𝔭) ^ n := by
        rw [Ideal.map_pow, ← maxHat_eq]
      have key : ∀ y ∈ (𝔭 ^ n).map (toHat 𝔭), ∃ ν ∈ N, y - ν ∈ maximalIdeal (Hat 𝔭) ^ (n + 1) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨p, _, rfl⟩ := hy
          exact ⟨toHat 𝔭 p, Submodule.subset_span ⟨p, rfl⟩, by simp⟩
        | zero => exact ⟨0, N.zero_mem, by simp⟩
        | add y z _ _ h1 h2 =>
          obtain ⟨a, ha, ha'⟩ := h1
          obtain ⟨c, hc, hc'⟩ := h2
          exact ⟨a + c, add_mem ha hc, by convert add_mem ha' hc' using 1; ring⟩
        | smul c y hy h =>
          obtain ⟨a, ha, ha'⟩ := h
          obtain ⟨d, hd, hd'⟩ := h1 c
          refine ⟨d * a, hmul d hd a ha, ?_⟩
          have e : c • y - d * a = (c - d) * y + d * (y - a) := by rw [smul_eq_mul]; ring
          rw [e]
          refine add_mem ?_ (Ideal.mul_mem_left _ _ ha')
          rw [pow_succ']
          exact Ideal.mul_mem_mul hd' (hmn ▸ hy)
      obtain ⟨ν', hν', h'⟩ := key _ (hmn ▸ hb)
      exact ⟨ν + ν', add_mem hν hν', by convert h' using 1; ring⟩
  obtain ⟨k, hk⟩ := maxHat_pow_le F hF
  have htop : N ⊔ maximalIdeal (Hat 𝔮) • (⊤ : Submodule (Hat 𝔮) (Hat 𝔭)) = ⊤ := by
    rw [eq_top_iff]
    intro b _
    obtain ⟨ν, hν, h⟩ := hn k b
    rw [Ideal.smul_top_eq_map]
    exact Submodule.mem_sup.2 ⟨ν, hν, b - ν, (Submodule.restrictScalars_mem _ _ _).2 (hk h), by ring⟩
  have hFG : N.FG := by
    obtain ⟨g, hg⟩ := Module.Finite.fg_top (R := S) (M := T)
    refine ⟨g.image (toHat 𝔭), le_antisymm ?_ ?_⟩
    · rw [Finset.coe_image]
      exact Submodule.span_mono (Set.image_subset_range _ _)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      have ht : t ∈ Submodule.span S (g : Set T) := hg ▸ trivial
      induction ht using Submodule.span_induction with
      | mem t ht => exact Submodule.subset_span (by rw [Finset.coe_image]; exact Set.mem_image_of_mem _ ht)
      | zero => simp
      | add x z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
      | smul r x _ h =>
        rw [Algebra.smul_def, map_mul, ← hF.2, ← smul_def]
        exact Submodule.smul_mem _ _ h
  haveI : IsLocalHom F := hF.1
  haveI : IsHausdorff (maximalIdeal (Hat 𝔮)) (Hat 𝔭) :=
    IsHausdorff.of_map (S := Hat 𝔭) (J := maximalIdeal (Hat 𝔭)) (((local_hom_TFAE F).out 1 3).1 hF.1)
  exact eq_top_of_complete _ hFG htop

theorem part_finite (F : Hat 𝔮 →+* Hat 𝔭) (hF : IsHatMap (algebraMap S T) 𝔮 𝔭 F) : F.Finite := by
  classical
  letI := F.toAlgebra
  have h := span_eq_top F hF
  have hFG : (⊤ : Submodule (Hat 𝔮) (Hat 𝔭)).FG := by
    rw [← h]
    obtain ⟨g, hg⟩ := Module.Finite.fg_top (R := S) (M := T)
    refine ⟨g.image (toHat 𝔭), le_antisymm ?_ ?_⟩
    · rw [Finset.coe_image]
      exact Submodule.span_mono (Set.image_subset_range _ _)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      have ht : t ∈ Submodule.span S (g : Set T) := hg ▸ trivial
      induction ht using Submodule.span_induction with
      | mem t ht => exact Submodule.subset_span (by rw [Finset.coe_image]; exact Set.mem_image_of_mem _ ht)
      | zero => simp
      | add x z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
      | smul r x _ h =>
        rw [Algebra.smul_def, map_mul, ← hF.2]
        exact Submodule.smul_mem _ (toHat 𝔮 r) h
  exact ⟨hFG⟩

theorem part_closure (F : Hat 𝔮 →+* Hat 𝔭) (hF : IsHatMap (algebraMap S T) 𝔮 𝔭 F) :
    Subring.closure (Set.range F ∪ Set.range (toHat 𝔭)) = ⊤ := by
  letI := F.toAlgebra
  have h := span_eq_top F hF
  rw [eq_top_iff]
  rintro b -
  have hb : b ∈ Submodule.span (Hat 𝔮) (Set.range (toHat 𝔭)) := h ▸ trivial
  induction hb using Submodule.span_induction with
  | mem x hx => exact Subring.subset_closure (Or.inr hx)
  | zero => exact zero_mem _
  | add x z _ _ h1 h2 => exact add_mem h1 h2
  | smul r x _ h => exact mul_mem (Subring.subset_closure (Or.inl ⟨r, rfl⟩)) h

end ArtinGaloisProofs.AdicCompletionFacts
