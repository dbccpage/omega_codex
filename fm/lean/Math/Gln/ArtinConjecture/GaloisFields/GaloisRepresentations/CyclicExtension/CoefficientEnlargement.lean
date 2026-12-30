import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CyclicExtension.TameInertia
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.r14_0

theorem natCast_mem_max (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsO p O] :
    (p : O) ∈ maximalIdeal O := by
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := O) (maximalIdeal ℤ_[p])
    (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
  have h : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  rw [← e, Ideal.mem_comap, map_natCast] at h
  rwa [← IsLocalRing.eq_maximalIdeal hQ]

theorem hatMap (hB : HatBasic) {S T : Type} [CommRing S] [CommRing T] [IsNoetherianRing S]
    [IsNoetherianRing T] (f : S →+* T) (𝔮 : Ideal S) [𝔮.IsPrime] (𝔭 : Ideal T) [𝔭.IsPrime]
    (h : 𝔭.comap f = 𝔮) : ∃ F, IsHatMap f 𝔮 𝔭 F := by
  subst h
  exact (hB T 𝔭).2.2.2.2.2 S f |>.exists

theorem exists_situation_enlarging_coefficients (hA : Alg) (hR : CompletedRepresentationExists) (hP : AxisBaseChange) {p : ℕ} [Fact p.Prime] (𝓦 : FamilySystem p)
    (hL : 𝓦.Laws) (i : 𝓦.I) (k₀ : 𝓦.Kf) (n : ℕ) (hn : 0 < n) (C : Cyc (𝓦.D i).F (p ^ n)) (z : Place p)
    (hsp : ∀ v ∈ pPlaces p, C.Split v) (hz : Spl (𝓦.D i) z) (hT : C.TotRam z)
    (hu : ∀ v ∉ z.prime (𝓦.D i).F, C.Unr v) :
    ∃ 𝔰 : CyclicExtensionSetting 𝓦, ∃ _ : 𝔰.i = i, 𝔰.n = n ∧ 𝔰.z = z ∧ (𝓦.cf k₀).O ≤ (𝓦.cf 𝔰.k).O ∧
      ∀ g : (𝓦.D i).F.toSubgroup, C.π g = 1 ↔ (g : 𝔾 p) ∈ (𝓦.D 𝔰.i').F := by
  obtain ⟨hS, hE, hB, hF, -, hFr, -⟩ := id hA
  obtain ⟨i', h, hc⟩ := hL.cyc i n C
  obtain ⟨τ, hτ, hπ⟩ := exists_tau hS hn C hz hT
  have hK : ∀ v, ¬ C.Unr v → v.Split (𝓦.D i).F.toSubgroup (𝓦.D i).K1.toSubgroup := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ : v ∈ z.prime (𝓦.D i).F := by_contra fun hn' => hv (hu v hn')
    rintro x ⟨hxD, hxF⟩
    have hx : g⁻¹ * x * g ∈ (𝓦.D i).K1 :=
      hz.2 ⟨Place.mem_D_smul.1 hxD, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hxF) hg⟩
    simpa [mul_assoc] using (𝓦.D i).conj_mem_K1 hg hx
  obtain ⟨k, hk, hmu, γ, hγ, het, hdesc⟩ := hL.f12 h n C hc hsp hK τ hπ k₀
  obtain ⟨a', hpull⟩ := hP hS p 𝓦 hL i' i h k (𝓦.D i) (𝓦.ax i k)
  set b := (𝓦.bc h k).b with hb
  have hP' : (𝓦.ax i k).P.comap b = a'.P := by
    ext t
    simp only [Ideal.mem_comap, AxOn.P, RingHom.mem_ker, AxOn.red, RingHom.comp_apply, hpull.1]
  have hγP : a'.P.comap γ.toRingHom = a'.P := by
    ext t
    rw [← hP']
    simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hb, hγ.inv]
  have : IsNoetherianRing (𝓦.Y i k).T := by
    have := (𝓦.Y i k).cover.2.2.2.1
    exact IsNoetherianRing.of_finite (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _
  have : IsNoetherianRing (𝓦.Y i' k).T := by
    have := (𝓦.Y i' k).cover.2.2.2.1
    exact IsNoetherianRing.of_finite (WeightAlgebra (𝓦.cf k) (𝓦.m i')) _
  obtain ⟨γh, hγh⟩ := hatMap hB γ.toRingHom a'.P a'.P hγP
  obtain ⟨σ', hσ'⟩ := hatMap hB (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i')) (𝓦.Y i' k).T)
    (und a'.P (𝓦.cf k).O (𝓦.m i')) a'.P rfl
  obtain ⟨bh, hbh⟩ := hatMap hB b a'.P (𝓦.ax i k).P hP'
  have hsP : (und (𝓦.ax i k).P (𝓦.cf k).O (𝓦.m i)).comap (𝓦.sm h k).toRingHom =
      und a'.P (𝓦.cf k).O (𝓦.m i') := by
    ext s
    rw [← hP']
    simp only [Ideal.mem_comap, hb, (𝓦.bc h k).hb]
    rfl
  obtain ⟨sh, hsh⟩ := hatMap hB (𝓦.sm h k).toRingHom _ _ hsP
  have hp : ((p : ℕ) : (𝓦.Y i k).T) ∈ (𝓦.ax i k).P := by
    simp only [AxOn.P, RingHom.mem_ker, map_natCast]
    rw [← map_natCast (MvPowerSeries.C (σ := Fin (𝓦.D i).d) (R := ResidueField (𝓦.cf k).O)),
      ← map_natCast (residue (𝓦.cf k).O), (residue_eq_zero_iff _).2 (natCast_mem_max p _), map_zero]
  obtain ⟨Φ⟩ := (hFr hE hB hF p (𝓦.cf k).O (𝓦.m i) (𝓦.Y i k).T (𝓦.ax i k).P (𝓦.Y i k).cover hp).2.1
  obtain ⟨r', hr'⟩ := hR hA p (𝓦.D i) (𝓦.D i') (𝓦.cf k) (𝓦.m i') (𝓦.Y i' k) (𝓦.ρ i' k) a'
    (hL.lev i' k) (hL.r01 i' k)
  refine ⟨{ i := i, i' := i', h := h, k := k, n := n, pos := hn, C := C, cuts := hc, splitAboveP := hsp, z := z
            spl := hz, tot := hT, unr := hu, τ := τ, tau := hτ, gen := hπ, mu := hmu, γ := γ, gam := hγ
            a' := a', pull := hpull
            et := fun Q _ h1 h2 => het Q h1 (hP' ▸ h2)
            desc := fun L _ _ σ y h1 h2 h3 h4 => hdesc L σ y h1 h2 h3 (hP' ▸ h4)
            γh := γh, hγ := hγh, σ' := σ', hσ' := hσ', sh := sh, hsh := hsh, bh := bh, hbh := hbh
            Φ := Φ, r' := r', hr' := hr' }, rfl, rfl, rfl, hk, fun g => (hc.2 g).symm⟩

end ArtinGaloisProofs.r14_0

theorem ArtinGalois.ReciprocityTheoremAssembly.r14_0_holds : ArtinGalois.ReciprocityTheoremAssembly.CyclicExtensionSettingExists := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.CyclicExtensionSettingExists
  intro hA hR hP _ p _ 𝓦 hL i k₀ n hn C z hsp hz hT hu
  exact ArtinGaloisProofs.r14_0.exists_situation_enlarging_coefficients hA hR hP 𝓦 hL i k₀ n hn C z hsp hz hT hu
