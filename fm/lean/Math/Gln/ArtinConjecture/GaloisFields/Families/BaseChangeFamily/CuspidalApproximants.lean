import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor F0 Axis FiniteOrderDiamondBase Slice oW cstQ PadicComplexUltrapower)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CuspidalBaseChangeOpenLocus

theorem integersToConstants_injective {J : ArtinGalois.Fam.Base} (c : Coef J) : Function.Injective (oW c) := fun a b h => by
  have h' : cstQ J.p a.1 = cstQ J.p b.1 := congrArg Subtype.val h
  exact Subtype.ext ((cstQ J.p).injective h')

theorem ker_red {J : ArtinGalois.Fam.Base} (c : Coef J) :
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {(J.p : c.WW)})).comp (oW c)) = Ideal.span {(J.p : c.O)} := by
  obtain ⟨⟨hd, hdvr, -, -, -, -, hdW, hdvrW, -, hmap, -, -⟩, -⟩ := ArtinGalois.Fam.coefficientRingProperties_holds J c
  refine le_antisymm (fun x hx => ?_) ?_
  · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    obtain ⟨w, hw⟩ := hx
    rw [Ideal.mem_span_singleton]
    rcases ValuationRing.dvd_total (J.p : c.O) x with h | ⟨y, hy⟩
    · exact h
    · have p0 : (J.p : c.O) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : J.p.Prime).ne_zero
      have p1 : (J.p : c.WW) ≠ 0 := by
        rw [← map_natCast (oW c)]; exact (map_ne_zero_iff _ (integersToConstants_injective c)).2 p0
      have e : (J.p : c.WW) * (w * oW c y) = (J.p : c.WW) * 1 := by
        have := congrArg (oW c) hy
        rw [map_natCast, map_mul, hw] at this
        rw [mul_one, ← mul_assoc, ← this]
      have hu : IsUnit (oW c y) := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (mul_left_cancel₀ p1 e))
      have hy' : IsUnit y := by
        by_contra hn
        have hmem : oW c y ∈ IsLocalRing.maximalIdeal c.WW :=
          hmap ▸ Ideal.mem_map_of_mem (oW c) ((IsLocalRing.mem_maximalIdeal y).2 hn)
        exact (IsLocalRing.mem_maximalIdeal (oW c y)).1 hmem hu
      exact hy'.dvd_mul_right.1 (dvd_of_eq hy)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, map_natCast,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _

theorem mem_radical {J : ArtinGalois.Fam.Base} (c : Coef J) {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule J.p G]
    (x : ArtinSoluble.Iwasawa c.O G) (hx : Iwasawa.mapCoeff G (oW c) x ∈ (Ideal.span {(J.p : ArtinSoluble.Iwasawa c.WW G)}).radical) :
    x ∈ (Ideal.span {(J.p : ArtinSoluble.Iwasawa c.O G)}).radical := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 hk
  have hz : Iwasawa.mapCoeff G ((Ideal.Quotient.mk (Ideal.span {(J.p : c.WW)})).comp (oW c)) (x ^ k) = 0 := by
    have h0 : (J.p : c.WW ⧸ Ideal.span {(J.p : c.WW)}) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(J.p : c.WW)})), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    have h1 : (J.p : ArtinSoluble.Iwasawa (c.WW ⧸ Ideal.span {(J.p : c.WW)}) G) = 0 := by
      rw [← map_natCast (algebraMap (c.WW ⧸ Ideal.span {(J.p : c.WW)}) (ArtinSoluble.Iwasawa (c.WW ⧸ Ideal.span {(J.p : c.WW)}) G)),
        h0, map_zero]
    rw [← Iwasawa.mapCoeff_mapCoeff, map_pow, hw, map_mul, map_natCast, h1, zero_mul]
  have hm := RingHom.mem_ker.2 hz
  rwa [Iwasawa.ker_mapCoeff _ ((ker_red c).symm ▸ ⟨{(J.p : c.O)}, by simp⟩), ker_red, Ideal.map_span,
    Set.image_singleton, map_natCast] at hm

variable [ArtinGalois.Fam.CanP] {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {A : F0 D} {𝔊 : Loci D c}
  {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ0}

theorem toConstantCoefficients_not_mem (a : Axis A 𝓕) {t : 𝓕.TT} (ht : t ∉ a.PP) : 𝓕.toW t ∉ a.ExtendedHeckeIdeal := fun h => ht (by
  simp only [Axis.ExtendedHeckeIdeal, Ideal.mem_comap] at h
  simp only [Axis.PP, Ideal.mem_comap]
  rw [a.αWT] at h
  exact mem_radical c _ h)

end ArtinGaloisProofs.CuspidalBaseChangeOpenLocus

theorem ArtinGaloisProofs.CuspidalBaseChangeOpenLocus.open_of [ArtinGalois.Fam.CanP] (h103 : ArtinGalois.Fam.AxisOpenLocus) (hbc : ArtinGalois.ZV.CuspidalBaseChangeIsForm)
    (J : ArtinGalois.Fam.Base) (D : Datum J) (c : Coef J) (A : F0 D) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ)
    (𝓕 : FamilyThroughAnchor 𝔊 φ0) (a : Axis A 𝓕) (b : FiniteOrderDiamondBase D c) (Sl : Slice a b) (Bz : ArtinSoluble.Z.Base J.p) (hs : ArtinGalois.Fam.Seed A c φ0)
    (hc : DworkFamily.St.cyc J.p ≤ D.K) (hom : ∃ Ω, A.IsDisjointTotallyRealField Ω) (hN : D.N = J.p) (hfit : ArtinGalois.ZW.Fits Bz)
    (X : Family Bz (LimitField.ofField J.p D.K) Sl.Λ) (hX : ArtinGalois.ZW.IsBase Sl X) (R : ArtinGalois.ZW.Reached D A) :
    ∃ d ∈ nonZeroDivisors Sl.Λ, ∀ x ∈ X.pts, x d ≠ 0 → ∀ᶠ m in NatHyperfilter,
      ∃ π' : Form, π'.G = DworkFamily.St.Gal (R.F R.m m) ∧ π'.x = 0 ∧ π'.N = J.p ∧ (X.π x m).IsBC π' := by
  obtain ⟨Ω, hΩ⟩ := hom
  let _ : ∀ n, NumberField (R.F R.m n) := R.inst
  obtain ⟨h₁, h₂, -, hP, hb⟩ := h103 J D c A 𝔊 φ0 𝓕 a hs Ω hΩ R.m R.F R.e R.lim R.chain
  have hd : Sl.s (𝓕.toW h₂) ≠ 0 := fun e => ArtinGaloisProofs.CuspidalBaseChangeOpenLocus.toConstantCoefficients_not_mem a hP (by
    rw [← Sl.ov, Ideal.mem_comap, e]; exact zero_mem _)
  refine ⟨Sl.s (𝓕.toW h₂), mem_nonZeroDivisors_of_ne_zero hd, fun x hx hxd => ?_⟩
  obtain ⟨χ, y, Fs, hA, hE, hF⟩ := hX.forms x hx
  have hy : y h₂ ≠ 0 := fun e => hxd (by
    have := hE.1 h₂
    rw [RingHom.comp_apply, e, map_zero] at this
    exact this)
  filter_upwards [hF, hb χ y Fs hA (Or.inr hy), hbc J D c A 𝔊 φ0 𝓕 a b Sl Bz hs hc ⟨Ω, hΩ⟩ hN hfit χ y Fs hA R]
    with n hn ⟨φ', hφ⟩ hn'
  obtain ⟨π', hπ, hBC⟩ := hn' φ' hφ (X.π x n) hn
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hπ
  refine ⟨_, rfl, rfl, ?_, hBC⟩
  exact hN
