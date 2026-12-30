import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.PlacesFromSequences
import Gln.ArtinConjecture.GaloisFields.Families.BasePointBaseChange.Main
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter Polynomial Pointwise NumberField
noncomputable section
namespace ArtinGaloisProofs.rk_out
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Lies Off PlaceLiesAbove LiesOverWithResidueDegree FamilyThroughAnchor F0 Coef)

theorem ovDeg_one {K K' : DworkFamily.St.Fld} [NumberField K] [NumberField K'] (h : K' = K) {P : Ideal DworkFamily.St.Zb} {w' : RamanujanSelberg.Pl K'}
    {w : RamanujanSelberg.Pl K} (hw' : Lies P w') (hw : Lies P w) : LiesOverWithResidueDegree w' w 1 := by
  subst h
  obtain rfl : w' = w := IsDedekindDomain.HeightOneSpectrum.ext (hw'.2.symm.trans hw.2)
  exact ⟨⟨P, hw.1, hw.2, hw.2⟩, by simp⟩

theorem off_tame {B : Base} (D : Datum B) (hS : D.S0p) {v : ℕ → QPlace} {w' : ℕ → RamanujanSelberg.Pl D.K}
    (hl : ∀ n, Lies (v n).ideal (w' n)) (ht : Tame (Place.ofSeq B.p v)) : Off D w' := by
  obtain ⟨⟨l, hc⟩, hp⟩ := ht
  have hl' : ∀ᶠ n in NatHyperfilter, (v n).char = l := by
    rw [Place.char_ofSeq] at hc
    exact Germ.coe_eq.1 hc
  have hlp : l ≠ B.p := fun h => hp (h ▸ hc)
  obtain ⟨n0, hn0⟩ := hl'.exists
  have hl0 : l ≠ 0 := hn0 ▸ (v n0).char_prime.ne_zero
  have hA : {s : RamanujanSelberg.Pl D.F | (l : 𝓞 D.F) ∈ s.asIdeal}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {(l : 𝓞 D.F)}) (by simp [hl0])).subset fun s hs =>
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hs)
  have hbad : {n : ℕ | ∃ i, (l : 𝓞 D.F) ∈ (D.q i n).asIdeal}.Finite := by
    refine ((hA.preimage D.hq.injOn).image Prod.snd).subset ?_
    rintro n ⟨i, hi⟩
    exact ⟨(i, n), hi, rfl⟩
  have hev : ∀ᶠ n : ℕ in NatHyperfilter, n ∉ {n : ℕ | ∃ i, (l : 𝓞 D.F) ∈ (D.q i n).asIdeal} :=
    Filter.hyperfilter_le_cofinite hbad.compl_mem_cofinite
  filter_upwards [hl', hev] with n hn hq hin
  obtain ⟨s, hs, hls⟩ := (ArtinGaloisProofs.CoordinateCoefficientChange.in_iff D (hl n) _).1 hin
  rcases hs with hs | hs
  · have := (ArtinGaloisProofs.CoordinateCoefficientChange.nat_mem hls B.p).1 ((hS s).1 hs)
    exact hlp (hn ▸ (QPlace.char_eq_of_mem B.fp.out this))
  · unfold Datum.AuxiliaryPlaceSet₂ at hs
    split_ifs at hs with h0
    · exact hs
    · obtain ⟨i, rfl⟩ := hs
      exact hq ⟨i, (ArtinGaloisProofs.CoordinateCoefficientChange.nat_mem hls l).2 (hn ▸ (v n).char_mem)⟩

theorem eq_of_pow {R : Type} [CommRing R] [IsDomain R] {N : ℕ} {P Q : R[X]} (h : ArtinGalois.Fam.PowRoots N 1 P Q) : Q = P := by
  obtain ⟨α, h1, h2⟩ := h (AlgebraicClosure (FractionRing R))
    ((algebraMap (FractionRing R) _).comp (algebraMap R (FractionRing R)))
  refine Polynomial.map_injective _ ?_ (h2.trans (by simpa using h1.symm))
  exact (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _)

theorem s0p {B : Base} {Δ : FamilySystemData B} {D : Datum B} {A : F0 D} (g : BelongsToGroundField Δ A) : D.S0p := g.1.2.2.2.2.2.1

variable [ArtinGalois.Fam.CanP]

theorem place {B : Base} {Δ : FamilySystemData B} {D : Datum B} {A : F0 D} {S : Setting B.p} (f : Fits Δ A S) (hS : D.S0p)
    {c : Coef B} {𝔊 : ArtinGalois.Fam.Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ} {k : PadicCoefficientRing₂ B.p} {m : ℕ}
    {e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c} {X : Fam S k m} (l : IsFam 𝓕 e X) (w : Place B.p) (ht : Tame w) :
    w ∉ S.pR ∪ X.lev := by
  obtain ⟨g, hg, v, w', rfl, hl, hiff⟩ := ArtinGaloisProofs.CoordinateCoefficientChange.core D S f.F f.K f.R w
  have ht' : Tame (Place.ofSeq B.p v) := by
    obtain ⟨⟨a, ha⟩, hp⟩ := ht
    exact ⟨⟨a, by simpa using ha⟩, by simpa using hp⟩
  obtain ⟨h1, h2⟩ := hiff.1 (off_tame D hS hl ht')
  rintro (h | h)
  · exact h1 h
  · exact h2 ((l.lev _).1 h)

theorem key (hin : FIn) (hext : K_ext) (hbc : FamilyBaseChangeExistsUnique) {B : Base} {Δ : FamilySystemData B} (hR : Recip Δ) (x : Pt Δ) (norms_le_uniformBound : Big Δ x.c)
    (hx : x.D.F = Δ.d9.F) (𝓦 : FamilySystem B.p) (r : IsPadicFamilySystem Δ x.D 𝓦) (hm : 𝓦.Match) : Fixed x := by
  obtain ⟨D, A, gr, c, 𝔊, φ, seed, 𝓕, a, S, fits, k, hk, m, bas, e, he, X, l⟩ := x
  dsimp only at norms_le_uniformBound hx r
  obtain ⟨k', rfl⟩ := r.exists_eq_of_big c norms_le_uniformBound
  obtain ⟨i, hi⟩ := r.all D.F (gr.1.1)
  obtain ⟨L⟩ := r.ov i
  have hK : (r.D i).K = D.K := by rw [(r.gr i).1.2.1, gr.1.2.1, hi]
  have hbcs : ArtinGalois.Fam.IsCuspidalBaseChange₃ φ (r.φ i) := ArtinGaloisProofs.FamilyBaseChangeExistence.pSeedBC_holds B Δ D (r.D i) A (r.A i) L (r.c k') φ (r.φ i) 𝔊 (r.𝔊 i k')
    𝓕 (r.𝓕 i k') hin gr (r.gr i) seed (r.seed i (r.c k') (r.big k'))
  obtain ⟨f, hf, -⟩ := hbc hin B Δ D (r.D i) A (r.A i) L (r.c k') φ (r.φ i) 𝔊 (r.𝔊 i k') 𝓕 (r.𝓕 i k') gr (r.gr i) seed
    (r.seed i (r.c k') (r.big k'))
  have hbij : Function.Bijective f := (hin.familyChangeOfDatum₂ B D (r.c k') 𝔊 φ 𝓕).1 (r.D i) L (r.𝔊 i k') (r.φ i) (r.𝓕 i k') f hi hK
    (ArtinGaloisProofs.FamilyBaseChangeExistence.containsBadPlacesAbove_of_above_p (s0p gr)) hbcs hf
  have hE : Ext S (𝓦.D i) := hext B Δ D (r.D i) A (r.A i) S (𝓦.D i) gr (r.gr i) hi.ge fits (r.fits i)
  have hSK : (𝓦.D i).K = S.K := SetLike.ext fun g => by rw [(r.fits i).K, fits.K, hK]
  have hSF : (𝓦.D i).F = S.F := SetLike.ext fun g => by rw [(r.fits i).F, fits.F, hi]
  have hK1 : (𝓦.D i).K1 = S.K1 := SetLike.ext fun g => by
    rw [(𝓦.D i).mem_K1, (𝓦.D i).mem_Kω, S.mem_K1, S.mem_Kω, hSK, hE.ω]
    constructor
    · rintro ⟨h, hr⟩
      exact ⟨h, (hE.rot g (hSF ▸ S.K_le_F h.1)).symm.trans hr⟩
    · rintro ⟨h, hr⟩
      exact ⟨h, (hE.rot g (hSF ▸ S.K_le_F h.1)).trans hr⟩
  let x' : Pt Δ := ⟨r.D i, r.A i, r.gr i, r.c k', r.𝔊 i k', r.φ i, r.seed i (r.c k') (r.big k'), r.𝓕 i k',
    r.a i k', 𝓦.D i, r.fits i, 𝓦.cf k', r.hk k', 𝓦.m i, r.bas i, r.e i k', r.he i k', 𝓦.Y i k', r.l₀ i k'⟩
  intro ρ hρ w hw g hg L' _ _ y hy
  dsimp only at *
  have hg' : (g : 𝔾 B.p) ∈ (𝓦.D i).K := hSK.symm ▸ g.2
  let g' : (𝓦.D i).GK := ⟨g, hg'⟩
  have hb := hR.bc ⟨D, A, gr, r.c k', 𝔊, φ, seed, 𝓕, a, S, fits, k, hk, m, bas, e, he, X, l⟩ x' f hE
    ⟨fun t ht => by
      obtain ⟨u, hu⟩ := ht
      obtain ⟨u', hu'⟩ := hbij.2 ↑u⁻¹
      exact IsUnit.of_mul_eq_one u' (hbij.1 (by rw [map_mul, map_one, hu', ← hu, Units.mul_inv]))⟩
    (fun w' w h' h ho => eq_of_pow (hf.1.2 w' w 1 h' h ho)) ρ (𝓦.ρ i k') hρ (r.rho i k') g' g rfl
  dsimp only [x'] at hb
  have hH : ((𝓦.Y i k').H w).map (f.comp (r.l₀ i k').eT.toRingHom) = (X.H w).map l.eT.toRingHom := by
    obtain ⟨g0, hg0, v, w', rfl, hl, -⟩ := ArtinGaloisProofs.CoordinateCoefficientChange.core D S fits.F fits.K fits.R w
    have ht : Tame (Place.ofSeq B.p v) := by
      obtain ⟨⟨b, hb⟩, hp⟩ := hw
      exact ⟨⟨b, by simpa using hb⟩, by simpa using hp⟩
    choose w'' hw'' using fun n => ArtinGaloisProofs.CoordinateCoefficientChange.exists_place_lies_qPlace (r.D i).K (v n)
    have o := off_tame D (s0p gr) hl ht
    have o' := off_tame (r.D i) (s0p (r.gr i)) hw'' ht
    rw [X.H_smul _ (place fits (s0p gr) l _ ht) g0 hg0,
      (𝓦.Y i k').H_smul _ (place (r.fits i) (s0p (r.gr i)) (r.l₀ i k') _ ht) g0 (hSK.symm ▸ hg0),
      ← Polynomial.map_map, (r.l₀ i k').H v w'' hw'' o', l.H v w' hl o]
    exact eq_of_pow (hf.1.2 w'' w' 1 o' o (Eventually.of_forall fun n => ovDeg_one hK (hw'' n) (hl n)))
  set ψ : (𝓦.Y i k').T →+* X.T := l.eT.symm.toRingHom.comp (f.comp (r.l₀ i k').eT.toRingHom) with hψ
  have tr : ∀ (P : (𝓦.Y i k').T[X]) (Q : X.T[X]),
      P.map (f.comp (r.l₀ i k').eT.toRingHom) = Q.map l.eT.toRingHom → P.map ψ = Q := by
    intro P Q h
    rw [hψ, ← Polynomial.map_map, h, Polynomial.map_map]
    simp
  have hinj : Function.Injective (y.comp ψ) :=
    hy.comp (l.eT.symm.injective.comp (hbij.1.comp (r.l₀ i k').eT.injective))
  have hgF : w.IsFrob (𝓦.D i).K (g : 𝔾 B.p) := by rw [hSK]; exact hg
  obtain ⟨α, β, h1, h2, h3⟩ := hm i k' w hw g' hgF L' (y.comp ψ) hinj
  refine ⟨α, β, ?_, ?_, ?_⟩
  · rw [← tr _ _ hH, Polynomial.map_map]; exact h1
  · rw [← tr _ _ hb, Polynomial.map_map]; exact h2
  · rw [hSK, hK1] at h3; exact h3

end ArtinGaloisProofs.rk_out

theorem ArtinGalois.ReciprocityTheoremAssembly.n_K_out_holds : ArtinGalois.ReciprocityTheoremAssembly.N_K_out := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.N_K_out
  intro _ hin _ hext hbc B Δ hR x norms_le_uniformBound hx 𝓦 hW hm
  exact ArtinGaloisProofs.rk_out.key hin hext hbc hR x norms_le_uniformBound hx 𝓦 hW hm
