import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.InducedBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.FiniteNorm
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem
open ArtinGaloisProofs.e_adj (qpos one_lt_residueCard₁₈ wt conv_iff norm_term summable_term)

section pair
variable {F : Type} [Field F] [NumberField F]

theorem term_swap (a b : Dat F) (x : ℝ) (p : RamanujanSelberg.Pl F × ℕ) : term b a x p = star (term a b x p) := by
  have hq := qpos p.1
  unfold term
  have e : ((p.2 + 1 : ℂ) * ((RamanujanSelberg.q p.1 : ℝ) : ℂ) ^ ((p.2 + 1 : ℂ) * (1 + (x : ℂ)))) =
      (((p.2 + 1 : ℝ) * RamanujanSelberg.q p.1 ^ ((p.2 + 1 : ℝ) * (1 + x)) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_cpow hq.le]; rfl
  rw [e, star_div₀, star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
  ring

theorem wt_sub_le (a b : Dat F) (x : ℝ) (p : RamanujanSelberg.Pl F × ℕ) : wt (a - b) x p ≤ 2 * wt a x p + 2 * wt b x p := by
  have hq := qpos p.1
  unfold wt
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Pi.sub_apply]
  have := norm_sub_le (a p.1 (p.2 + 1)) (b p.1 (p.2 + 1))
  nlinarith [norm_nonneg (a p.1 (p.2 + 1)), norm_nonneg (b p.1 (p.2 + 1)), norm_nonneg (a p.1 (p.2 + 1) - b p.1 (p.2 + 1)),
    sq_nonneg (‖a p.1 (p.2 + 1)‖ - ‖b p.1 (p.2 + 1)‖)]

theorem conv_sub {a b : Dat F} (ha : Conv a) (hb : Conv b) : Conv (a - b) := by
  rw [conv_iff] at ha hb ⊢
  intro x hx
  exact Summable.of_nonneg_of_le (fun p => ArtinGaloisProofs.e_adj.wt_nn _ _ _) (wt_sub_le a b x)
    (((ha x hx).mul_left 2).add ((hb x hx).mul_left 2))

theorem Z_sub_self {a b : Dat F} (ha : Conv a) (hb : Conv b) {x : ℝ} (hx : 0 < x) :
    Z (a - b) (a - b) x = Z a a x - Z a b x - star (Z a b x) + Z b b x := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have s1 := summable_term ha ha hx'
  have s2 := summable_term ha hb hx'
  have s3 := summable_term hb ha hx'
  have s4 := summable_term hb hb hx'
  have hst : star (Z a b x) = Z b a x := by
    unfold Z
    rw [tsum_star]
    exact tsum_congr fun p => (term_swap a b x p).symm
  rw [hst]
  unfold Z
  rw [← s1.tsum_sub s2, ← (s1.sub s2).tsum_sub s3, ← ((s1.sub s2).sub s3).tsum_add s4]
  refine tsum_congr fun p => ?_
  simp only [term, Pi.sub_apply, star_sub]
  ring

theorem pair_sub_self {a b : Dat F} {c1 c2 c3 : ℂ} (h1 : Pair a a c1) (h2 : Pair a b c2) (h3 : Pair b b c3) :
    Pair (a - b) (a - b) (c1 - c2 - star c2 + c3) := by
  refine ⟨conv_sub h1.1 h2.2.1, conv_sub h1.1 h2.2.1, ?_⟩
  have hst : Tendsto (fun x : ℝ => star (Z a b x / (Real.log (1 / x) : ℂ))) (𝓝[>] 0) (𝓝 (star c2)) :=
    (continuous_star.tendsto _).comp h2.2.2
  have ht := ((h1.2.2.sub h2.2.2).sub hst).add h3.2.2
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Z_sub_self h1.1 h2.2.1 hx]
  simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
  ring

end pair

theorem form_fin0 (hip : IsSemidefiniteInnerProduct) (horth : Orth) {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F)
    (hf : ArtinGalois.Aut.Sph f.φ) : HasFiniteNorm (cuspFormDatum f) ∧ ip (cuspFormDatum f) (cuspFormDatum f) = 1 := by
  have h := (horth F f f hf hf).2
  have hn : Near f f := Eventually.of_forall fun v m _ => rfl
  rw [if_pos hn] at h
  exact ⟨((hip F F).2.1 _ _ _ h).2 rfl, ((hip F F).2.1 _ _ _ h).1⟩

theorem scalar_products_twisted_induction (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hBa : Base) {F K : Type} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] (hpp : ArtinGalois.InducedDatumApproximation.PP F K) (B η : RamanujanSelberg.Form K) (hB : ArtinGalois.Aut.Sph B.φ)
    (hη : ArtinGalois.InducedDatumApproximation.FinChar η) (hηb : ∀ v m, ‖cuspFormDatum η v m‖ ≤ 1) :
    ∃ (π : RamanujanSelberg.Form F) (n N : ℤ), ArtinGalois.Aut.Sph π.φ ∧ 1 ≤ n ∧ ip (ind F (cuspFormDatum η * cuspFormDatum B)) (cuspFormDatum π) = n ∧
      ip (ind F (cuspFormDatum η * cuspFormDatum B)) (ind F (cuspFormDatum η * cuspFormDatum B)) = N ∧
      (N = 1 → n = 1 → EqAtAlmostAllPlaces (ind F (cuspFormDatum η * cuspFormDatum B)) (cuspFormDatum π)) := by
  have hip := hBa.ip
  obtain ⟨g, hg, -, hgae⟩ := (hBa.tw K).1 B η hB hη.2.1 hη.1
  obtain ⟨hInts, hInducedEqOfPairZero, hExistsPositivePairConstituent⟩ := hpp g hg
  obtain ⟨π, n, hπ, hn1, hpair⟩ := hExistsPositivePairConstituent
  obtain ⟨N, hN⟩ := hInts.1
  obtain ⟨ϑ1, hϑ1, hb1⟩ := hM.lrs K B hB
  obtain ⟨ϑ2, hϑ2, hb2⟩ := hM.lrs K g hg
  obtain ⟨ϑ3, hϑ3, hb3⟩ := hM.lrs F π hπ
  set ϑ := min (min ϑ1 ϑ2) ϑ3
  have hϑ : 0 < ϑ := lt_min (lt_min hϑ1 hϑ2) hϑ3
  set a := ind F (cuspFormDatum η * cuspFormDatum B)
  set a' := ind F (cuspFormDatum g)
  have hBa1 : Bd ϑ a := bd_ind (bd_mul_le (bd_mono hb1 ((min_le_left _ _).trans (min_le_left _ _))) hηb)
  have hBa2 : Bd ϑ a' := bd_ind (bd_mono hb2 ((min_le_left _ _).trans (min_le_right _ _)))
  have hBπ : Bd ϑ (cuspFormDatum π) := bd_mono hb3 (min_le_right _ _)
  have hae : EqAtAlmostAllPlaces a' a := ae_ind (by rw [mul_comm (cuspFormDatum η)]; exact hgae)
  have hfa' : HasFiniteNorm a' := ((hip F F).2.1 _ _ _ hN).2 rfl
  have hfπ := form_fin0 hip hM.orth π hπ
  have hipn : ip a' (cuspFormDatum π) = n := ((hip F F).2.1 _ _ _ hpair).1
  have hipN : ip a' a' = N := ((hip F F).2.1 _ _ _ hN).1
  obtain ⟨hfa, e1⟩ := ip_eq_of_ae_eq_left hip hϑ hBa2 hBa1 hBπ hae hfa' hfπ.1
  obtain ⟨-, e2⟩ := ip_eq_of_ae_eq_left hip hϑ hBa2 hBa1 hBa1 hae hfa' hfa
  obtain ⟨-, e3⟩ := ip_eq_of_ae_eq_left hip hϑ hBa2 hBa1 hBa2 hae hfa' hfa'
  refine ⟨π, n, N, hπ, hn1, by rw [e1, hipn], ?_, ?_⟩
  · rw [e2, herm hip hfa hfa', e3, hipN]; simp
  · intro hN1 hn1'
    let S : RamanujanSelberg.RealIsobaricSum F := ⟨1, fun _ => π, fun _ => 0⟩
    have hS : IsSum S := ⟨fun _ => rfl, fun _ => hπ⟩
    have hdS : isobaricSumDatum S = cuspFormDatum π := by funext v m; simp [isobaricSumDatum, S]
    have hππ := (hM.orth F π π hπ hπ).2
    have hnπ : Near π π := Eventually.of_forall fun v m _ => rfl
    rw [if_pos hnπ] at hππ
    have hp0 := pair_sub_self hN hpair hππ
    rw [hN1, hn1'] at hp0
    have : ((1 : ℤ) : ℂ) - ((1 : ℤ) : ℂ) - star ((1 : ℤ) : ℂ) + 1 = 0 := by simp
    rw [this, ← hdS] at hp0
    have := hInducedEqOfPairZero S hS hp0
    rw [hdS] at this
    exact ae_trans' (ae_symm' hae) this

end ArtinGaloisProofs.e_s3
