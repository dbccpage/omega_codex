import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.OneDisc.Specialisations
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ThetaGerms.DeRhamFrames
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Power

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open Matrix Filter MumfordTateTateForms.LG Two.Dyadic ProP.Family ProP.Family.Varieties ProP.Index.Package OneDisc
open ProP.Count (tensorCoord)
open ProP.Count.Periods (tensor conj_of_intertwines trdeg_le isUnit_det_of_similitude)

theorem OneDisc.tensorCoord_eq {k : Type} [CommRing k] {g δ t : ℕ} (source target : Fin δ → Unit)
    {φ ψ : Fin t → Fin δ → Mx g ℤ} {c F : Mx g k} {f : Unit → Mx g k} (hc : IsUnit c.det)
    (h : ∀ b a, (ψ b a).map (Int.cast : ℤ → k) * c = c * (φ b a).map (Int.cast : ℤ → k))
    (hf : f () = F * c) :
    tensorCoord source target φ f = tensor fun b a => F * (ψ b a).map (Int.cast : ℤ → k) * F⁻¹ := by
  simp only [← conj_of_intertwines hc (h _ _).symm, ← hf]
  rfl

theorem oneDiscBound_of (ι : ℂ ≃+* ℂ_[2]) (bound : DyadicPeriodBound) (specialise : DyadicSpecialisations)
    (approximate : ProP.Bound.ExistsApproximation) (seed : LevelRing.Seed) (model : ModelExists ι)
    (dyadic : ModelsAreDyadic ι) (discs : SmallDiscsExist ι) (centres : CentresExist ι)
    (transports : TransportsInChart ι) (frames : FramesInChart) : OneDiscBound ι := by
  intro l g _ Ω hl hg hΩ reduction
  obtain ⟨K₀, n, Φ, Z, hS, overconvergent, ⟨z, origin⟩, w, hw, rfl, sheet, good⟩ :=
    model l g Ω hl hg hΩ reduction
  have hΦ := dyadic _ _ _ l Φ z overconvergent origin
  have h : MumfordTateTateForms.LG.Std (invertTwo Φ) K₀ l := ⟨hΦ.fam, le_rfl, hS.fin⟩
  specialize discs _ _ _ _ Z 0 l hS h.fam
  specialize centres _ _ _ _ Z 0 l hS h.fam
  obtain ⟨U, hU, D⟩ := exists_isGoodDisc h (discs w hw) sheet good
  obtain ⟨ε, pos, inChart⟩ :=
    transports _ _ _ l _ Z hg hS h.fam w hw _ (Disc.eventually_mem_nearby hU)
  refine ⟨ε, pos, fun X x T hT hX ⟨⟨⟩, moves⟩ => ?_⟩
  obtain ⟨v, hv, eX, toX⟩ := inChart _ (x ())
  obtain rfl : (fun _ => Z v) = X := funext fun _ => eX
  have mem := Disc.mem_of_mem_nearby toX.mem hv
  have over_iff {S} := isVarietyOver_fibre_iff (S := S) hS h.fam toX.mem
  have algebraic := Set.range_subset_iff.1 (over_iff.1 (hX ()))
  have finite (i) : IsAlgebraic ℚ_[2] (ι (Φ.y v i)) := isAlgebraic_apply ι.toRingHom hT (algebraic i)
  rw [over_iff, algebraicOver_empty, Set.range_subset_iff, not_forall] at moves
  obtain ⟨i, moves⟩ := moves
  obtain ⟨A, -⟩ := approximate 2 n (ι ∘ Φ.y v) i (D.good v mem).2.1 fun k =>
    moves (by simpa using k.algHom ι.symm.toRingHom.toRatAlgHom)
  obtain ⟨s₀, ⟨algebraic₀, -⟩, hs₀⟩ := ((centres w hw).and_eventually hU).exists
  obtain ⟨Ψ, G₀, filter, scale, hG₀, galois⟩ :=
    exists_specialisations specialise hS hΦ hl D hs₀ algebraic₀ toX.mem hv (discs v toX.mem) finite A
  rw [Set.iUnion_const]
  refine ⟨Ψ, G₀, hG₀, fun G le Y y F hF Θ => ?_⟩
  obtain ⟨u, hu, eY, toY⟩ := inChart _ (y ())
  obtain rfl : (fun _ => Z u) = Y := funext fun _ => eY
  obtain ⟨s, ⟨centre, γ, R, toCentre, lift⟩, hs⟩ := ((centres u toY.mem).and_eventually hu).exists
  obtain ⟨Γ, R', c⟩ := D.carries s hs v mem
  replace hu := Disc.mem_of_mem_nearby toY.mem hu
  obtain ⟨tate, deRham⟩ := toX.unique h
    (D.trans (Disc.mem_of_mem_nearby (Φ := invertTwo Φ) hw hU) hu mem toY (D.trans hu hs mem toCentre c))
  have frame := frames _ _ _ _ Z 0 l hS h.fam v toX.mem
  have rational := over_iff.2 subset_algebraicOver
  obtain ⟨C, hC⟩ := bound_lefschetz bound seed hS hΦ hg centre (D.good s hs) (D.sheet s hs)
    (D.near s hs v mem) c finite A (trdeg_le ι (T := T) (by simpa using algebraic))
    (isUnit_det_of_similitude (inv_ne_zero Complex.two_pi_I_ne_zero).isUnit (hF ()).legendre)
    ((hF ()).algebraic_change frame rational) (frame.algebraic_change (hF ()) rational) Θ
  refine ⟨C, fun δ t source target φ hφ => ?_⟩
  choose ψ hom onTate onDeRham using fun b a =>
    lift _ ((hom_iff_isHom hS h.fam toY.mem toY.mem).2 (hφ b a))
  obtain ⟨K, fin, hK⟩ := hC δ t ψ hom
  refine ⟨K, fin, fun ρ q orbit => ?_⟩
  rw [tensorCoord_eq (F := F () * R') source target toCentre.isUnit_det_deRham onDeRham (by
    simp only [deRham, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ toY.isUnit_det_deRham])]
  refine hK ρ q ?_
  rw [filter, scale] at orbit
  filter_upwards [orbit, galois] with j orbit galois
  refine orbit.mono ?_
  rintro _ ⟨σ, ⟨hσ, fixes⟩, rfl⟩
  obtain ⟨similitude, inGalois⟩ := galois σ (decompositionSet_anti le hσ)
  refine ⟨_, ⟨similitude, inGalois K fin fixes s hs Γ R' c⟩,
    congrArg q (tensorCoord_eq source target toCentre.isUnit_det_tate onTate ?_).symm⟩
  simp only [tate, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ toY.isUnit_det_tate]

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
