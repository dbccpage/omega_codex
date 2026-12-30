import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.MovingLemma

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem frobeniusCorrespondenceMap_eq_zero_on_p0 (hE2 : E2) (hE3 : E3) (hX1 : X1) (hIz : H.PointMapFibreStatement) (hX0 : X0) {l : ℕ} {κ F : Type} [Field κ] [Field F]
    [Algebra κ F] (hl : l.Prime) (hch : CharP κ l) (hacκ : IsAlgClosed κ) (hFb : PadicSections.V.IsAlgebraicOverFiniteField κ) (hF : IsFunField κ F)
    (a : κ) (f n N : ℕ) (c : Polynomial ℤ) (u0 w0 : Fin n → PtL a F) (s0 : ConstantPreservingAut₃ κ F) (Qs : HPlace κ F) (ha : IsLegendreParameter a)
    (hsκ : ∀ z : κ, s0.σ (algebraMap κ F z) = algebraMap κ F (z ^ l ^ (2 * f)))
    (hdat : ∀ i, IsNonconstantPoint a (u0 i) ∧ IsNonconstantPoint a (w0 i) ∧ vp a (w0 i) Qs = 0)
    (hZ : {W : HPlace κ F | FrobeniusCorrespondenceMap a N c s0 u0 w0 (df W Qs) = 0}.Infinite) :
    ∀ x ∈ P0 κ F, FrobeniusCorrespondenceMap a N c s0 u0 w0 x = 0 := by
  let K1 := AlgebraicClosure F
  letI : Algebra κ K1 := ((algebraMap F K1).comp (algebraMap κ F)).toAlgebra
  obtain ⟨L1, _, _, _, hXt1⟩ := hX0 l κ F K1 hl hch hacκ hFb inferInstance hF
  let ι : F →ₐ[κ] K1 := { (algebraMap F K1) with commutes' := fun c => rfl }
  have : Fact l.Prime := ⟨hl⟩
  have hchK1 : CharP K1 l := charP_of_injective_algebraMap (algebraMap κ K1).injective l
  have : ExpChar K1 l := ExpChar.prime hl
  let gh : K1 →+* K1 := iterateFrobenius K1 l (2 * f)
  have hgh : ∀ z, gh z = z ^ l ^ (2 * f) := fun z => iterateFrobenius_def _ _ _
  have hq : l ^ (2 * f) ≠ 0 := pow_ne_zero _ hl.ne_zero
  have hbij : Function.Bijective gh := ⟨gh.injective, fun y => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y (Nat.pos_of_ne_zero hq)
    exact ⟨x, by rw [hgh, hx]⟩⟩
  let g : K1 ≃+* K1 := RingEquiv.ofBijective gh hbij
  have hg : ∀ z, g z = z ^ l ^ (2 * f) := hgh
  obtain ⟨⟨φ1, -, hW1⟩, hQ2, hS3⟩ := hX1 l κ F K1 L1 hXt1
  obtain ⟨s1, hOn, hs1F⟩ := hS3 s0.σ g (fun c => ⟨c ^ l ^ (2 * f), hsκ c, by rw [hg, ← map_pow]⟩)
  have hsK1 : ∀ z : K1, s1.σ (algebraMap K1 L1 z) = algebraMap K1 L1 (z ^ l ^ (2 * f)) := fun z => by
    rw [hOn z, hg]
  obtain ⟨Qs1', hQs1', -⟩ := (hW1 Qs).1
  obtain ⟨Qι1, hQι1, -⟩ := hQ2 ι
  have h4 := frobeniusCorrespondenceMap_generic_vanishing hE2 hE3 hX1 hIz hXt1 a f n N c u0 w0 s1 s0 Qs Qs1' ι Qι1 ha hs1F hsK1 hsκ hdat hQs1' hQι1 hZ
  have hRV := correspondenceReduction_of_hypotheses hE2 hE3 hX1 hIz l κ F K1 L1 hXt1 a f n N c _ _ u0 w0 s1 s0 Qs Qs1' ι Qι1 ha hs1F hsK1 hsκ
    (fun i => ⟨isBaseChangePoint_im hXt1.2.2.2.2.2.2.2.2 (u0 i), isBaseChangePoint_im hXt1.2.2.2.2.2.2.2.2 (w0 i), hdat i⟩) hQs1' hQι1
  have hZD := existsRationalValuationOver κ F K1 hacκ inferInstance hF ι ∅ (by simp)
  have hev : ∀ᶠ W in Filter.cofinite, FrobeniusCorrespondenceMap a N c s0 u0 w0 (df W Qs) = 0 := by
    filter_upwards [hRV, hZD] with W h1 h2
    obtain ⟨V, hV, hVW, -⟩ := h2
    have := h1 V hV hVW 0 0 (by rw [QuotientAddGroup.mk_zero, h4]) (fun P => by simp)
    rw [QuotientAddGroup.mk_zero] at this
    exact this.symm
  obtain ⟨h, hh⟩ := exists_addHom_eq_frobeniusCorrespondenceMap a N c s0 u0 w0
  intro x hx
  rw [← hh]
  exact eq_zero_on_p0_of_cofinite_df hF h Qs (hev.mono fun W hW => by rw [hh]; exact hW) x hx

end PadicSections.G.LocalCurveModels
