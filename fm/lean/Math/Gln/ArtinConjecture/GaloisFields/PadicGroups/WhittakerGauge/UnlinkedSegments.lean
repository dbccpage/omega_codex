import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.AnnihilatingPolynomial
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.ZelevinskyTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SegmentSubmodule
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.WhittakerGaugeRecursion
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer hiding IndS dualP
open WeilDeligneTheory hiding shift
open SymmetricPowerDeduction.Loc
open AutomorphicRepresentationsGL

theorem ex_iso {H V V' : Type} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {π : Representation ℂ H V} {π' : Representation ℂ H V'} (e : V ≃ₗ[ℂ] V') (he : ∀ g y, e (π g y) = π' g (e y))
    {U : Subgroup H} {t : H} {z : ℂ} (h : LocalHarmonicAnalysis.SquareIntegrableExponents.Ex π U t z) : LocalHarmonicAnalysis.SquareIntegrableExponents.Ex π' U t z := fun p hp => h p fun y => by
  have hcv : ∀ w : V', w ∈ SymplecticTransfer.LB.cv π' U → e.symm w ∈ SymplecticTransfer.LB.cv π U := fun w hw => by
    refine SymplecticTransfer.LB.coinvariantsKer_le₂ (π := π') (S := (SymplecticTransfer.LB.cv π U).comap e.symm.toLinearMap) (fun u hu ξ => ?_) hw
    show e.symm (π' u ξ - ξ) ∈ SymplecticTransfer.LB.cv π U
    have : e.symm (π' u ξ) = π u (e.symm ξ) := by
      apply e.injective; rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [map_sub, this]
    exact Submodule.subset_span ⟨u, hu, _, rfl⟩
  have k : e.symm (aeval (π' t) p (e y)) = aeval (π t) p y := by
    have := LocalHarmonicAnalysis.MirabolicRankinSelberg.map_aeval_of_intertwining e.symm.toLinearMap (a := π' t) (b := π t) (fun w => e.injective (by
      show e (e.symm _) = e (π t (e.symm w))
      rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply])) p (e y)
    simpa using this
  rw [← k]; exact hcv _ (hp _)

variable {x : Pt} {n : ℕ}

theorem seg_data (ρ : Rp (GLv (Fin n) x.v)) (ψ : AddChar x.K Circle) (hn : 0 < n) (g : ρ.Good)
    (G : GoodPsi x ψ) (w : Generic ρ ψ) :
    ∃ (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (Δ : Fin β.r → Sg x.v) (t : Fin β.r → ℝ),
      IsSegmentQuotientFamily β π Δ ∧ IsIsomorphicRep (parabolicProduct β π) ρ ∧ (∀ i, HasCentralExponent₄ (Δ i).σ (t i)) ∧ ∀ i, ∃ p ∈ rec' x _ ρ, p.2 = t i := by
  have W := LocalCoefficients.wlf
  have P := LocalCoefficients.ht LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have R := AutomorphicRepresentationsGL.Lc.isRec P x
  obtain ⟨β, π, Δ, s, u, e, he⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_holds x n ρ ψ hn g G w
  choose a t r using fun i => AutomorphicRepresentationsGL.Lt.sc_rec P (Δ i)
  have u := (AutomorphicRepresentationsGL.Lt.not_linked_iff_unlinked W P (a := fun i => ((a i, (Δ i).k), t i)) fun i => ⟨rfl, r i⟩).1 u
  have gi := fun i => AutomorphicRepresentationsGL.Lt.good_fin (s i).2.1
  have hr := R.lang n β π _ ρ (fun i => ⟨gi i, (AutomorphicRepresentationsGL.Red.rec_reidx P _ (gi i)).symm.trans (AutomorphicRepresentationsGL.Lt.seg_rec P (s i) (r i))⟩)
    (fun i j _ => u _ (AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩) _ (AutomorphicComparison.mem_sum_sing.2 ⟨j, rfl⟩)) g (AutomorphicComparison.quo_of _ e.toLinearMap e.surjective he)
  refine ⟨β, π, Δ, t, s, ⟨e, he⟩, fun i => AutomorphicRepresentationsGL.Lt.expo W P (Δ i).sc.2.1 (r i), fun i => ⟨((a i, (Δ i).k), t i), ?_, rfl⟩⟩
  rw [hr]; exact AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩


theorem norm_jacquet_exponent_le_rpow_half (ρ : Rp (GLv (Fin n) x.v)) (ψ : AddChar x.K Circle) (hn : 0 < n) (g : ρ.Good)
    (G : GoodPsi x ψ) (w : Generic ρ ψ) (hp : ∀ p ∈ rec' x _ ρ, -(1 / 2 : ℝ) ≤ p.2) {c : ℕ} (hc : c < n) {z : ℂ}
    (hz : LocalHarmonicAnalysis.WhittakerTypeLFactors.Xp ρ.π (om n c) z) : ‖z‖ ≤ qv x.v ^ ((c : ℝ) / 2) := by
  obtain ⟨β, π, Δ, t, s, ⟨e, he⟩, ex, ht⟩ := seg_data ρ ψ hn g G w
  have gi : ∀ i, (π i).Good := fun i => AutomorphicRepresentationsGL.Lt.good_fin (s i).2.1
  have d : LocalHarmonicAnalysis.LinkedSegments.Dat β π (List.ofFn fun i => LocalHarmonicAnalysis.LinkedSegments.cl (π i)) := ⟨gi, rfl⟩
  have h : ∀ a ∈ List.ofFn (fun i => LocalHarmonicAnalysis.LinkedSegments.cl (π i)), ∃ u, -(1 / 2 : ℝ) ≤ u ∧ LocalHarmonicAnalysis.ClassTwistDual.TM a u := fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨p, hp1, hp2⟩ := ht i
    exact ⟨t i, hp2 ▸ hp p hp1, _, _, LocalHarmonicAnalysis.LinkedSegments.class_reindex _ (gi i), LocalHarmonicAnalysis.Ja.segment_exponent_condition LocalHarmonicAnalysis.DescendingProductExponents.r1 G (s i) (ex i)⟩
  have H : LocalHarmonicAnalysis.WhittakerTypeLFactors.Xp (parabolicProduct β π).π (om n c) z := ex_iso e.symm (fun g y => e.injective (by
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply])) hz
  obtain ⟨y, hy, hn'⟩ := LocalHarmonicAnalysis.ClassTwistDual.bd d h (c := ⟨c, hc⟩) H
  rw [hn']
  apply Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ x.v).le
  have hc' : (c : ℝ) < n := by exact_mod_cast hc
  have : (0 : ℝ) ≤ (c : ℝ) * (n - c) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  simp only [Fin.val_mk] at hy ⊢
  nlinarith

end ArtinGaloisProofs.WhittakerGaugeRecursion
