import Gln.ArtinConjecture.GaloisFields.Families.SliceDensity.SeparatingMeasures
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble ArtinGalois.Fam ArtinGaloisProofs.F8R_O
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.SliceExistenceAndDensity
variable {B : Base}

theorem mem_Obr_of_T {O : Subring (Ql B.p)} {t : ℂ_[B.p]} (h : IsTeichmuellerElement B.p t) : t ∈ ArtinGalois.Fam.Obr O := by
  rcases h with rfl | h
  · exact zero_mem _
  · exact Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inr h))

theorem lt_one_coe {p : ℕ} [Fact p.Prime] {O : Subring (PadicAlgCl p)} {π : ℂ_[p]} (hQ : Good (Obr O) π) {a : ℕ → ℂ_[p]} {z : PadicComplexUltrapower p}
    (ha : ∀ m, a m ∈ Obr O) (h1 : ∀ m, ‖a m‖ < 1) (hl : ArtinSoluble.Ultra.HasLim a z) : ‖z‖ < 1 :=
  lt_of_le_of_lt (hl.norm_le (.of_forall fun m => hQ.le_pi (ha m) (h1 m))) hQ.lt_one

theorem wittVectorRingInclusion_residue (c c' : Coef B) (z : c'.WW) :
    ∃ w : c.WW, ‖(z : PadicComplexUltrapower B.p) - (w : PadicComplexUltrapower B.p)‖ < 1 := by
  have := c.fin
  have := c'.fin
  obtain ⟨π, hπ⟩ := exists_good c'.Ep
  obtain ⟨a, ha, hl⟩ := z.2
  have hQ := Obr_good hπ
  choose t ht hd using fun m => ball_teich (hQ.le_one _ (ha m))
  have hb : ∀ m, ‖t m‖ ≤ 1 := fun m => hQ.le_one _ (mem_Obr_of_T (ht m))
  obtain ⟨w, hw⟩ := ArtinSoluble.Ultra.exists_hasLim (a := t) (C := 1) (.of_forall hb)
  refine ⟨⟨w, t, fun m => mem_Obr_of_T (ht m), hw⟩, ?_⟩
  exact lt_one_coe hQ (fun m => sub_mem (ha m) (mem_Obr_of_T (ht m))) hd (hl.sub hw)

section
variable {p : ℕ} {A A' G H : Type} [CommRing A] [CommRing A'] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H]

theorem finite_phi [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] [PComplete p A'] [IsDomain A]
    [IsDiscreteValuationRing A] [IsDomain A'] [IsDiscreteValuationRing A'] [CharZero A']
    [IsNoetherianRing (Iwasawa A' H)] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (f : A →+* A')
    [IsLocalHom f] (hres : ∀ z : A', ∃ a : A, z - f a ∈ IsLocalRing.maximalIdeal A')
    (φ : Iwasawa A G →+* Iwasawa A' H) (hA : ∀ a, φ (algebraMap A _ a) = algebraMap A' _ (f a))
    (hG : ∀ g, Iwasawa.aug A' H (φ (Iwasawa.of A g)) - 1 ∈ IsLocalRing.maximalIdeal A')
    (N : OpenSubgroup H) (hN : ∀ h ∈ N, ∃ g, φ (Iwasawa.of A g) = Iwasawa.of A' h) : φ.Finite := by
  have hp : p.Prime := IsFiniteZpModule.prime G
  have hpA : (p : A) ∈ IsLocalRing.maximalIdeal A := PComplete.mem_maximalIdeal p A
  have hpA' : (p : A') ∈ IsLocalRing.maximalIdeal A' := PComplete.mem_maximalIdeal p A'
  let J := ((IsLocalRing.maximalIdeal (Iwasawa A G)).map φ).radical
  have hpJ : (p : Iwasawa A' H) ∈ J := Ideal.le_radical (by
    rw [← map_natCast φ]; exact Ideal.mem_map_of_mem _ (PComplete.mem_maximalIdeal p _))
  have hA'J : ∀ x ∈ IsLocalRing.maximalIdeal A', algebraMap A' (Iwasawa A' H) x ∈ J := fun x hx => by
    by_cases hx0 : x = 0
    · subst hx0; simp
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A'
    obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (Nat.cast_ne_zero.2 hp.ne_zero : (p : A') ≠ 0) hϖ
    have hxϖ : ϖ ∣ x := by
      rw [IsDiscreteValuationRing.irreducible_iff_uniformizer _|>.1 hϖ, Ideal.mem_span_singleton] at hx
      exact hx
    have hd : (p : A') ∣ x ^ n := by
      rw [hn, Units.mul_left_dvd]
      exact pow_dvd_pow_of_dvd hxϖ n
    obtain ⟨y, hy⟩ := hd
    exact (Ideal.radical_isRadical _) ⟨n, by
      rw [← map_pow, hy, map_mul, map_natCast]; exact J.mul_mem_right _ hpJ⟩
  have hofJ : ∀ h, Iwasawa.of A' h - 1 ∈ J := fun h => by
    obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem (p := p) N
    obtain ⟨g, hg⟩ := hN _ (hn h)
    have h1 : Iwasawa.of A' (h ^ p ^ n) - 1 ∈ J := Ideal.le_radical (by
      rw [← hg, ← map_one φ, ← map_sub]
      refine Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_)
      have := (Iwasawa.isUnit_iff (p := p) _).1 hu
      simp at this)
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (Iwasawa.of A' h - 1) 1 n
    rw [sub_add_cancel, ← map_pow, one_pow, mul_one] at hr
    refine (Ideal.radical_isRadical _) ⟨p ^ n, ?_⟩
    have e : (Iwasawa.of A' h - 1) ^ p ^ n = (Iwasawa.of A' (h ^ p ^ n) - 1) -
        (p : Iwasawa A' H) * (Iwasawa.of A' h - 1) * r := by rw [hr]; ring
    rw [e]
    exact J.sub_mem h1 (J.mul_mem_right _ (J.mul_mem_right _ hpJ))
  refine ArtinSoluble.CA.finite_of_radical (IsLocalRing.maximalIdeal (Iwasawa A G)) φ (le_antisymm ?_ fun x hx => ?_) fun z => ?_
  · refine IsLocalRing.le_maximalIdeal fun htop => ?_
    rw [Ideal.radical_eq_top] at htop
    have hle : (IsLocalRing.maximalIdeal (Iwasawa A G)).map φ ≤ IsLocalRing.maximalIdeal (Iwasawa A' H) := by
      refine Ideal.map_le_iff_le_comap.2 fun y hy => ?_
      rw [Iwasawa.maximalIdeal_eq, Iwasawa.mem_adicIdeal] at hy
      have hy2 : y - algebraMap A _ (Iwasawa.aug A G y) ∈ Iwasawa.augIdeal A (Set.univ : Set G) := by
        rw [← Iwasawa.ker_aug (p := p), RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
      have k1 : Iwasawa.augIdeal A (Set.univ : Set G) ≤ (IsLocalRing.maximalIdeal (Iwasawa A' H)).comap φ :=
        Iwasawa.augIdeal_le.2 fun g _ => (IsLocalRing.mem_maximalIdeal _).2 fun hu => by
          rw [map_sub, map_one] at hu
          have := (Iwasawa.isUnit_iff (p := p) _).1 hu
          rw [map_sub, map_one] at this
          exact (IsLocalRing.mem_maximalIdeal _).1 (hG g) this
      rw [← sub_add_cancel y (algebraMap A _ (Iwasawa.aug A G y))]
      refine Ideal.add_mem _ (k1 hy2) ((IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_)
      rw [hA] at hu
      have := (Iwasawa.isUnit_iff (p := p) _).1 hu
      rw [AlgHom.commutes, Algebra.algebraMap_self_apply] at this
      exact (IsLocalRing.mem_maximalIdeal _).1 hy (isUnit_of_map_unit f _ this)
    exact IsLocalRing.maximalIdeal.isMaximal _ |>.ne_top (top_le_iff.1 (htop ▸ hle))
  · rw [Iwasawa.maximalIdeal_eq, Iwasawa.mem_adicIdeal] at hx
    have hx2 : x - algebraMap A' _ (Iwasawa.aug A' H x) ∈ Iwasawa.augIdeal A' (Set.univ : Set H) := by
      rw [← Iwasawa.ker_aug (p := p), RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
    rw [← sub_add_cancel x (algebraMap A' _ (Iwasawa.aug A' H x))]
    exact J.add_mem (Iwasawa.augIdeal_le.2 (fun h _ => hofJ h) hx2) (hA'J _ hx)
  · obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨a, ha⟩ := hres (Iwasawa.aug A' H y)
    refine ⟨algebraMap A _ a, ?_⟩
    rw [RingHom.comp_apply, hA]
    refine Ideal.Quotient.eq.2 ?_
    rw [Iwasawa.maximalIdeal_eq, Iwasawa.mem_adicIdeal, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
      ← neg_sub, neg_mem_iff]
    exact ha

end
end ArtinGaloisProofs.SliceExistenceAndDensity
