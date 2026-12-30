import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.FrobeniusAgreement
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.IwasawaMapLimit
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.SliceCompleteLocal
open ArtinGalois.Fam IsLocalRing ArtinSoluble ArtinSoluble.Iwasawa
variable {p : ℕ} [Fact p.Prime] {A A' G H : Type} [CommRing A] [CommRing A'] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] [PComplete p A']
  [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A]
  [IsDomain A'] [IsDiscreteValuationRing A'] [IsAdicComplete (maximalIdeal A') A']

theorem max_eq_span : maximalIdeal (Iwasawa A H) =
    Ideal.span (algebraMap A (Iwasawa A H) '' (maximalIdeal A : Set A) ∪ Set.range fun h => of A h - 1) := by
  rw [maximalIdeal_eq, Ideal.span_union]
  simp [adicIdeal, augIdeal, Ideal.map, Set.image_univ]

theorem le_radical {J : Ideal (Iwasawa A' H)}
    (hp : (p : Iwasawa A' H) ∈ J) (ha : ∀ Q : Ideal (Iwasawa A' H), Q.IsPrime → J ≤ Q →
      ∀ a ∈ maximalIdeal A', algebraMap A' _ a ∈ Q)
    (hg : ∀ h : H, ∃ m : ℕ, of A' (h ^ p ^ m) - 1 ∈ J) : maximalIdeal (Iwasawa A' H) ≤ J.radical := by
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun Q ⟨hJ, hQ⟩ => ?_
  rw [max_eq_span, Ideal.span_le]
  rintro x (⟨a, hm, rfl⟩ | ⟨h, rfl⟩)
  · exact ha Q hQ hJ a hm
  · obtain ⟨m, hm⟩ := hg h
    exact sub_one_mem (m := m) (hJ hp) (by rw [← map_pow]; exact hJ hm)

theorem residue_surj : Function.Surjective ((residue (Iwasawa A' H)).comp (algebraMap A' (Iwasawa A' H))) := fun z => by
  obtain ⟨x, rfl⟩ := residue_surjective z
  refine ⟨aug A' H x, ?_⟩
  rw [RingHom.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, maximalIdeal_eq, mem_adicIdeal]
  simp

theorem natCast_mem_max : (p : Iwasawa A H) ∈ maximalIdeal (Iwasawa A H) := PComplete.mem_maximalIdeal p _

theorem max_le_rad_push {j : G →* H} (hj : Continuous j) {m : ℕ} (hm : ∀ h, h ^ p ^ m ∈ j.range) :
    maximalIdeal (Iwasawa A H) ≤ ((maximalIdeal (Iwasawa A G)).map (iwasawaAlgebraMap (RingHom.id A) j hj)).radical := by
  refine le_radical (p := p) ?_ (fun Q _ hQ a ha => hQ ?_) (fun h => ⟨m, ?_⟩)
  · rw [← map_natCast (iwasawaAlgebraMap (RingHom.id A) j hj)]
    exact Ideal.mem_map_of_mem _ natCast_mem_max
  · rw [← ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_alg j hj]
    exact Ideal.mem_map_of_mem _ (by rw [max_eq_span]; exact Ideal.subset_span (.inl ⟨a, ha, rfl⟩))
  · obtain ⟨g, hg⟩ := hm h
    rw [← hg, ← ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_of₄ j hj, ← map_one (iwasawaAlgebraMap (RingHom.id A) j hj), ← map_sub]
    exact Ideal.mem_map_of_mem _ (by rw [max_eq_span]; exact Ideal.subset_span (.inr ⟨g, rfl⟩))

theorem push_finite {j : G →* H} (hj : Continuous j) {m : ℕ} (hm : ∀ h, h ^ p ^ m ∈ j.range) :
    (iwasawaAlgebraMap (RingHom.id A) j hj).Finite := by
  refine CA.finite_of_radical (maximalIdeal (Iwasawa A G)) _
    (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 ?_) (max_le_rad_push hj hm)) fun z => ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [maximalIdeal_eq, mem_adicIdeal] at hx
    rw [Ideal.mem_comap, maximalIdeal_eq, mem_adicIdeal]
    simpa [iwasawaAlgebraMap] using hx
  · obtain ⟨a, rfl⟩ := residue_surj z
    exact ⟨algebraMap A _ a, congrArg _ (ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_alg j hj a)⟩

theorem push_frob {j : G →* H} (hj : Continuous j) {m : ℕ} (hm : ∀ h, h ^ p ^ m ∈ j.range) (x : Iwasawa A H) :
    ∃ y, x ^ p ^ m - iwasawaAlgebraMap (RingHom.id A) j hj y ∈ (Ideal.span {(p : Iwasawa A H)}).radical := by
  let N := (Ideal.span {(p : Iwasawa A H)}).radical
  have hpN : (p : Iwasawa A H) ∈ N := Ideal.le_radical (Ideal.mem_span_singleton_self _)
  have hNm : N ≤ maximalIdeal (Iwasawa A H) :=
    (Ideal.IsPrime.radical_le_iff inferInstance).2 ((Ideal.span_singleton_le_iff_mem _).2 natCast_mem_max)
  have : Nontrivial (Iwasawa A H ⧸ N) := Ideal.Quotient.nontrivial_iff.2 fun h =>
    (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 (h.ge.trans hNm))
  have : CharP (Iwasawa A H ⧸ N) p := (CharP.charP_iff_prime_eq_zero Fact.out).2
    ((map_natCast (Ideal.Quotient.mk N) p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hpN))
  let f := (Ideal.Quotient.mk N).comp (iwasawaAlgebraMap (RingHom.id A) j hj)
  have hf : f.Finite := (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp (push_finite hj hm)
  have halg : ∀ a : A, (Ideal.Quotient.mk N (algebraMap A _ a)) ^ p ^ m ∈ f.range := fun a =>
    ⟨algebraMap A _ (a ^ p ^ m), by simp [f, ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_alg]⟩
  obtain ⟨y, hy⟩ := frob_range p f hf (I := (maximalIdeal (Iwasawa A H)).map (Ideal.Quotient.mk N))
    (X := Ideal.Quotient.mk N '' (algebraMap A (Iwasawa A H) '' (maximalIdeal A : Set A) ∪ Set.range fun h => of A h - 1))
    (by rw [max_eq_span, Ideal.map_span]) ((Ideal.map_mono (max_le_rad_push hj hm)).trans (by
      rw [← Ideal.map_map]; exact Ideal.map_radical_le _)) m
    (by
      rintro _ ⟨x, ⟨a, -, rfl⟩ | ⟨h, rfl⟩, rfl⟩
      · exact halg a
      · obtain ⟨g, hg⟩ := hm h
        refine ⟨of A g - 1, ?_⟩
        simp only [f, RingHom.comp_apply, map_sub, map_one, ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_of₄, hg, sub_pow_char_pow, one_pow]
        rw [map_pow, map_pow])
    (fun r => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      refine ⟨Ideal.Quotient.mk N (algebraMap A _ (aug A H x)), halg _, ?_⟩
      rw [← map_sub]
      refine Ideal.mem_map_of_mem _ ?_
      rw [maximalIdeal_eq, mem_adicIdeal]
      simp)
    (Ideal.Quotient.mk N x)
  exact ⟨y, Ideal.Quotient.eq.1 ((map_pow _ _ _).trans hy.symm)⟩

theorem coeff_finite (i : A →+* A') (hi : ∀ a ∈ maximalIdeal A, i a ∈ maximalIdeal A')
    (hres : ∀ a' : A', ∃ a, a' - i a ∈ maximalIdeal A') (hp : (p : A') ≠ 0) : (mapCoeff H i).Finite := by
  refine CA.finite_of_radical (maximalIdeal (Iwasawa A H)) _
    (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 ?_) ?_) fun z => ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [maximalIdeal_eq, mem_adicIdeal] at hx
    rw [Ideal.mem_comap, maximalIdeal_eq, mem_adicIdeal]
    simpa using hi _ hx
  · refine le_radical (p := p) ?_ (fun Q hQ hJ a ha => ?_) (fun h => ⟨0, ?_⟩)
    · rw [← map_natCast (mapCoeff H i)]
      exact Ideal.mem_map_of_mem _ natCast_mem_max
    · have hpQ : (p : A') ∈ Q.comap (algebraMap A' (Iwasawa A' H)) := by
        rw [Ideal.mem_comap, map_natCast]
        exact hJ (by rw [← map_natCast (mapCoeff H i)]; exact Ideal.mem_map_of_mem _ natCast_mem_max)
      have : (Q.comap (algebraMap A' (Iwasawa A' H))).IsMaximal :=
        Ideal.IsPrime.isMaximal inferInstance fun h => hp (by simpa [h] using hpQ)
      exact (eq_maximalIdeal this).ge ha
    · rw [pow_zero, pow_one, ← mapCoeff_of i, ← map_one (mapCoeff H i), ← map_sub]
      exact Ideal.mem_map_of_mem _ (by rw [max_eq_span]; exact Ideal.subset_span (.inr ⟨h, rfl⟩))
  · obtain ⟨a', rfl⟩ := residue_surj z
    obtain ⟨a, ha⟩ := hres a'
    refine ⟨algebraMap A _ a, ?_⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, mapCoeff_algebraMap, eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub,
      residue_eq_zero_iff, maximalIdeal_eq, mem_adicIdeal]
    simpa using ha

theorem resid_alg [IsAlgClosed (ResidueField A')] {R : Type} [CommRing R] [IsLocalRing R] (al : Iwasawa A' H →+* R)
    (hint : al.IsIntegral) (hal : ∀ y, al y ∈ maximalIdeal R ↔ y ∈ maximalIdeal (Iwasawa A' H)) (x : R) :
    ∃ a, x - al (algebraMap A' _ a) ∈ maximalIdeal R := by
  let ψ : A' →+* ResidueField R := (residue R).comp (al.comp (algebraMap _ _))
  have hψ : ∀ o ∈ maximalIdeal A', ψ o = 0 := fun o ho => (residue_eq_zero_iff _).2 ((hal _).2 (by
    rw [maximalIdeal_eq, mem_adicIdeal]; simpa using ho))
  let φ : ResidueField A' →+* ResidueField R := Ideal.Quotient.lift _ ψ hψ
  have hφ : φ.IsIntegral := by
    refine RingHom.IsIntegral.tower_top ((residue A').comp (aug A' H).toRingHom) φ ?_
    rw [show φ.comp ((residue A').comp (aug A' H).toRingHom) = (residue R).comp al from RingHom.ext fun y => ?_]
    · exact hint.trans _ _ (RingHom.isIntegral_of_surjective _ residue_surjective)
    · show residue R (al (algebraMap _ _ (aug A' H y))) = residue R (al y)
      rw [eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← map_sub, hal, maximalIdeal_eq, mem_adicIdeal]
      simp
  obtain ⟨z, hz⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral φ hφ).2 (residue R x)
  obtain ⟨a, rfl⟩ := residue_surjective z
  refine ⟨a, ?_⟩
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, ← hz]
  rfl

end ArtinGaloisProofs.SliceCompleteLocal
