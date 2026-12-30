import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Torus
import Gln.ArtinConjecture.AllFields.GaloisPoints.DimensionByDerivations
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YSeeds
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

theorem isCompleteNoetherianLocal_iwasawa₃ (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] : IsCNL (Iwasawa ℤ_[p] G) :=
  have : IsCNL ℤ_[p] := {}
  {}

theorem resFin_iwasawa (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] : ResFin p (Iwasawa ℤ_[p] G) := by
  have hs : Function.Surjective (Iwasawa.aug ℤ_[p] G) := fun a => ⟨algebraMap ℤ_[p] _ a, by simp⟩
  let g := (residue ℤ_[p]).comp (Iwasawa.aug ℤ_[p] G).toRingHom
  have gs : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hs
  have e : RingHom.ker g = maximalIdeal (Iwasawa ℤ_[p] G) :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective g gs)
  have : Finite (ResidueField ℤ_[p]) := .of_equiv _ PadicInt.residueField.symm.toEquiv
  refine ⟨?_, fun u => (?_ : ¬ IsUnit (p : ℤ_[p])) (by simpa using u.map (Iwasawa.aug ℤ_[p] G))⟩
  · rw [ringJacobson_eq_maximalIdeal, ← e]
    exact Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective gs).symm.toEquiv
  · simp [PadicInt.isUnit_iff, (Fact.out : p.Prime).one_lt.ne']

theorem isSeedPt_torus (ok : Ok n b S) {z : Point (Y n b S)} (hz : z.IsSeed) :
    S.IsSeedPt (z.specialFibrePrime.comap (Y0.torus n b S)) ∧ S.ratios (z.specialFibrePrime.comap (Y0.torus n b S)) = z.characterRatioPrimes := by
  have loc := isLocPt_universalPoint n b S
  have lY : IsLocalHom (Ideal.Quotient.mk (I0 n b S)) := .of_surjective _ Ideal.Quotient.mk_surjective
  have loc0 := loc.map (Ideal.Quotient.mk (I0 n b S))
  have hU := BaseChange₃.hypU_of_full ok.full
  have has := (IsLocPt.toTorus_sum loc0 ok.deep (padicIntHom p (Y0 n b S)) (Y0.t_eq n b S) (Y0.chars n b S) fun i g => Y0.coe_chars n b S i g).1
  have h1 (i g) : (Y0.chars n b S i g : Y0 n b S) - 1 ∈ maximalIdeal (Y0 n b S) := by
    rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]; exact residue_chars loc0 i g
  obtain ⟨e, hiu⟩ := Fld.Lev.ratios_sum hU (padicIntHom p (Y0 n b S)) has h1 z.specialFibrePrime
  have e0 : RingHom.ker (Ideal.Quotient.lift _ z.f hz.le) = z.specialFibrePrime := Ideal.ker_quotient_lift _ hz.le
  have pr : z.specialFibrePrime.IsPrime := e0 ▸ RingHom.ker_isPrime _
  refine ⟨⟨Ideal.IsPrime.comap _, ?_, ?_⟩, e⟩
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) (iSup_le fun i => (hiu i).trans ?_)
    · rw [Ideal.mem_comap, map_natCast, Y0.p_eq]; exact zero_mem _
    · exact fun a ha => by rw [Ideal.mem_comap, show Y0.torus n b S a = 0 from ha]; exact zero_mem _
  · rw [show S.ratios (z.specialFibrePrime.comap (Y0.torus n b S)) = z.characterRatioPrimes from e]; exact hz.seed

theorem minimal_of_submersion (ok : Ok n b S) {z : Point (Y n b S)} (hz : z.IsSeed) (gen : z.ker = I0 n b S)
    (sub : let f := Ideal.Quotient.lift _ z.f hz.le
      ∀ d ∈ Der (f.comp (Y0.torus n b S)) (S.eis ℤ_[p] (n + 1) ⊔ S.linkIdeal (z.specialFibrePrime.comap (Y0.torus n b S)) : Ideal _),
        ∃ d' ∈ Der f ∅, d = d' ∘ Y0.torus n b S) :
    Minimal S.IsSeedPt (z.specialFibrePrime.comap (Y0.torus n b S)) := by
  obtain ⟨seed, -⟩ := isSeedPt_torus ok hz
  have := isCompleteNoetherianLocal_iwasawa₃ (p := p) (S.Tor (n + 1))
  have := resFin_iwasawa (p := p) (S.Tor (n + 1))
  let f0 := Ideal.Quotient.lift _ z.f hz.le
  let zz : Point (S.𝔸 ℤ_[p] (n + 1)) := ⟨f0.comp (Y0.torus n b S)⟩
  have e0 : RingHom.ker f0 = z.specialFibrePrime := Ideal.ker_quotient_lift _ hz.le
  have bot : z.specialFibrePrime = ⊥ := by rw [Point.specialFibrePrime, gen, Ideal.map_quotient_self]
  have ez : zz.ker = z.specialFibrePrime.comap (Y0.torus n b S) := (RingHom.comap_ker f0 _).symm.trans (by rw [e0])
  refine ⟨seed, fun 𝔱 t le => ?_⟩
  by_contra nle
  have : 𝔱.IsPrime := t.prime
  have hL := (seed.iff_of_le le).1 t
  have hpt : (p : S.𝔸 ℤ_[p] (n + 1)) ∈ 𝔱 := t.eis_le Fld.Lev.p_mem_eis
  have hpz : (p : S.𝔸 ℤ_[p] (n + 1)) ∈ zz.ker := ez ▸ le hpt
  let y := Point.ofPrime 𝔱
  have ey : y.ker = 𝔱 := Point.ker_ofPrime 𝔱
  have a1 : y.dim ≤ zz.tangentDim 𝔱 := ey ▸ Point.dim_le_tangentDim (y := y) (z := zz) (ey.symm ▸ hpt) (by rw [ey, ez]; exact le)
  have a2 : zz.tangentDim 𝔱 ≤ zz.tangentDim (S.eis ℤ_[p] (n + 1) ⊔ S.linkIdeal (z.specialFibrePrime.comap (Y0.torus n b S)) : Ideal _) :=
    Point.tangentDim_anti hpz hL
  have := finite_Der (z := zz) hpz (zz.ker : Set (S.𝔸 ℤ_[p] (n + 1)))
  have a3 : zz.tangentDim (S.eis ℤ_[p] (n + 1) ⊔ S.linkIdeal (z.specialFibrePrime.comap (Y0.torus n b S)) : Ideal _) ≤ zz.tangentDim zz.ker := by
    refine Submodule.finrank_mono fun d hd => ⟨hd.1, hd.2.1, fun a ha => ?_⟩
    obtain ⟨d', hd', rfl⟩ := sub d hd
    have : Y0.torus n b S a = 0 := by rw [ez, bot] at ha; exact Ideal.mem_bot.1 ha
    show d' (Y0.torus n b S a) = 0
    rw [this]
    simpa using hd'.1 0 0
  have a4 : zz.tangentDim zz.ker = zz.dim := Point.tangentDim_ker hpz
  have a5 : zz.dim < y.dim := Point.dim_lt (by rw [ey, ez]; exact lt_of_le_not_ge le nle)
  omega

end ArtinAllFieldsProofs.YSeeds
