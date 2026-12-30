import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.AssociatedPrimes
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Shear
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.PowerSeries
namespace ArtinSoluble.R.Divides
open IsLocalRing Iwasawa
variable {R A B C G Γ : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommGroup G]
  [TopologicalSpace G] [CommGroup Γ] [TopologicalSpace Γ] {p : ℕ} [Fact p.Prime] [IsFiniteZpModule p G]

def Approx [Algebra R C] (n y : Ideal R) (u : R) (θ D : Iwasawa R G) (Ξ : Iwasawa C G) : Prop :=
  ∀ (m : ℕ) (U : OpenSubgroup G), 0 < m → ∃ f : Level C U, proj U Ξ - f ∈ (n ^ m).map (algebraMap R _) ∧
    ∃ t ∉ y, algebraMap R _ t * (proj U (mapCoeff G (algebraMap R C) D) * f) ∈
      Ideal.span {proj U (mapCoeff G (algebraMap R C) θ), algebraMap R _ (u ^ m)}

include p in
theorem Approx.dvd [Algebra R C] [IsNoetherianRing R] [IsLocalRing R] [PComplete p R] {n y : Ideal R}
    [y.IsPrime] {u : R} {θ D : Iwasawa R G} {Ξ : Iwasawa C G} (h : Approx n y u θ D Ξ) (hn : n ≠ ⊤)
    (hu : u ∈ y) (hp : (p : R) ∈ y) (ℓ : C →ₗ[R] R) :
    ∃ t, aug R G t ∉ y ∧ θ ∣ t * (D * mapAdd G ℓ.toAddMonoidHom Ξ) := by
  have hℓ := mapAdd_mapCoeff_mul (G := G) (algebraMap R C) ℓ.toAddMonoidHom fun a b => by
    simp [← Algebra.smul_def]
  refine limit (y := y.comap (aug R G)) (n := n.comap (aug R G)) (Ideal.comap_ne_top _ hn) fun k m => ?_
  obtain ⟨U, hU⟩ := AdicCont.of_sub_one_mem (p := p) (J := y.comap (aug R G)) (χ := univChar R G)
    (by simpa) (by simp) k
  let φ := (proj U).toRingHom.comp (mapCoeff G (algebraMap R C))
  have hφ : ∀ a, proj U (mapCoeff G (algebraMap R C) (algebraMap R _ a)) = algebraMap R _ a := fun a => by
    rw [mapCoeff_algebraMap, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have key : ∀ (I : Ideal (Iwasawa R G)) (c : Iwasawa C G), y.comap (aug R G) ^ k ≤ I →
      proj U c ∈ I.map φ → mapAdd G ℓ.toAddMonoidHom c ∈ I := by
    intro I c hI hc
    rw [← Ideal.map_map] at hc
    obtain ⟨c', hc', he⟩ := (Ideal.mem_map_iff_of_surjective (proj U).toRingHom (proj_surjective U)).1 hc
    have h1 : mapAdd G ℓ.toAddMonoidHom c' ∈ I :=
      let _ := (mapCoeff G (algebraMap R C)).toAlgebra
      linear_mem_of_mem_map ⟨(mapAdd G ℓ.toAddMonoidHom).toAddHom, hℓ⟩ hc'
    have h2 : RingHom.ker (proj (A := R) U) ≤ I := by
      rw [ker_proj (p := p), augIdeal, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      exact hI (hU g hg)
    refine (I.sub_mem_iff_left h1).1 (h2 ?_)
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    ext g
    simp [← he]
  obtain ⟨f, h1, t, ht, h2⟩ := h (k + m + 1) U (by omega)
  obtain ⟨f, rfl⟩ := proj_surjective U f
  refine ⟨mapAdd G ℓ.toAddMonoidHom f, ?_, algebraMap R _ t, by simpa, ?_⟩
  · rw [← map_sub] at h1 ⊢
    refine key _ _ le_sup_left (Ideal.map_le_iff_le_comap.2 (fun a ha => ?_) h1)
    rw [Ideal.mem_comap, ← hφ]
    have h3 := Ideal.mem_map_of_mem (algebraMap R (Iwasawa R G))
      (Ideal.pow_le_pow_right (show m ≤ k + m + 1 by omega) ha)
    rw [Ideal.map_pow] at h3
    exact Ideal.mem_map_of_mem φ (Ideal.mem_sup_right
      (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun b hb => by simpa) m h3))
  · rw [← hℓ, ← hℓ]
    refine key _ _ le_sup_right ?_
    rw [map_mul, map_mul, hφ]
    refine Ideal.span_le.2 (Set.pair_subset ?_ ?_) h2
    · exact Ideal.mem_map_of_mem φ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ))
    · rw [← hφ, map_pow]
      exact Ideal.mem_map_of_mem φ (Ideal.mem_sup_right
        (Ideal.pow_le_pow_right (show k ≤ k + m + 1 by omega) (Ideal.pow_mem_pow (by simpa) _)))

variable [IsFiniteZpModule p Γ] [IsMulTorsionFree Γ]
  [IsNoetherianRing A] [IsLocalRing A] [PComplete p A] [IsDomain A] [IsAdicComplete (maximalIdeal A) A]
  [IsNoetherianRing B] [IsLocalRing B] [CharP B p] [IsDomain B] [IsAdicComplete (maximalIdeal B) B]
  [Algebra (Iwasawa A Γ) C] [IsAdicComplete (maximalIdeal (Iwasawa A Γ)) C]

theorem dvd_of_approx {r : A →+* B} (hr : Function.Surjective r) {u : A}
    (hu : RingHom.ker r = Ideal.span {u}) (hu0 : u ≠ 0) {π : G →ₜ* Γ} (hπ : Function.Surjective π)
    (hsep : ∀ c : C, (∀ ℓ : C →ₗ[Iwasawa A Γ] Iwasawa A Γ, ℓ c = 0) → c = 0)
    {n : Ideal (Iwasawa A Γ)} (hn : n ≠ ⊤) {θ : Iwasawa A G} (hθ : IsPrimitive θ) {Ξ : Iwasawa C G}
    (h : ∀ (y : Ideal (Iwasawa B Γ)) (x : Ideal (Iwasawa B G)), y.IsPrime → x.IsPrime → y.height ≤ 1 →
      x.height ≤ 1 → x ≤ y.comap (push B π) → ∃ D, mapCoeff G r D ∉ x ∧
        Approx n (y.comap (mapCoeff Γ r)) (algebraMap A _ u) (shear A π θ) (shear A π D) Ξ) :
    mapCoeff G (algebraMap _ C) (shear A π θ) ∣ Ξ := by
  have hru : r u = 0 := hu.ge (Ideal.mem_span_singleton_self u)
  have : IsAdicComplete ((maximalIdeal (Iwasawa A Γ)).map (algebraMap _ C)) C :=
    (IsAdicComplete.map_algebraMap_iff _ _).2 ‹_›
  refine (isPrimitive_shear π hθ).dvd_of_forall_mapAdd _ ((maximalIdeal (Iwasawa A Γ)).map (algebraMap _ C))
    (fun a ha => Ideal.le_radical (Ideal.mem_map_of_mem _ ha))
    (fun ℓ : C →ₗ[Iwasawa A Γ] Iwasawa A Γ => ℓ.toAddMonoidHom) (fun ℓ a b => by simp [← Algebra.smul_def])
    hsep fun ℓ => ?_
  obtain ⟨d, Φ, hΦ⟩ := exists_series A π
  obtain ⟨Z, hZ⟩ := Φ.surjective (mapAdd G ℓ.toAddMonoidHom Ξ)
  rw [← hZ, ← hΦ]
  refine map_dvd Φ (C_dvd_of_forall fun q z hq hz => ?_)
  obtain ⟨y, x, hy, hx, hy1, hx1, hqx, hxy⟩ := exists_points hr hu hu0 hπ hθ hz
  obtain ⟨D, hD, hA⟩ := h y x hy hx hy1 hx1 hxy
  obtain ⟨t, ht, hd⟩ := hA.dvd (p := p) hn (by simp [hru]) (by simp) ℓ
  obtain ⟨t, rfl⟩ := Φ.surjective t
  refine ⟨t * MvPowerSeries.C D, fun hm => ht ?_, (map_dvd_iff Φ).1 (by
    rwa [map_mul, map_mul, hΦ, hΦ, hZ, mul_assoc])⟩
  have h1 : t ∈ q.map MvPowerSeries.C := mem_map_C fun i => by
    have h2 : MvPowerSeries.map (Ideal.Quotient.mk q) (t * MvPowerSeries.C D) = 0 :=
      (Ideal.map_le_iff_le_comap (K := RingHom.ker _)).2
        (fun a ha => by simp [Ideal.Quotient.eq_zero_iff_mem.2 ha]) hm
    have h3 := congrArg (MvPowerSeries.coeff i) h2
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_mul_C, map_zero, Ideal.Quotient.eq_zero_iff_mem] at h3
    exact (hq.mem_or_mem h3).resolve_right fun h => hD (hqx h)
  refine (Ideal.map_le_iff_le_comap (K := ((y.comap (mapCoeff Γ r)).comap (aug _ G)).comap Φ)).2
    (fun a ha => ?_) h1
  simpa [hΦ, aug_shear, push_mapCoeff] using hxy (hqx ha)

end ArtinSoluble.R.Divides
