import Gln.ArtinConjecture.GaloisFields.LFunctions.PairingSeries.AnalyticDifference
set_option autoImplicit false
open NumberField Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.brT
open ArtinGalois.Pair

variable {F : Type} [Field F] [NumberField F]

theorem cont_mul {ϑ : ℝ} (hϑ : 0 < ϑ) {a a' b b' : Dat F} (ha : Bd ϑ a) (ha' : Bd ϑ a') (hb : Bd ϑ b)
    (hb' : Bd ϑ b') (hc : Conv a) (hc' : Conv a') (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces a' b') (G : ℂ → ℂ)
    (hG : Cont a a' G) : Cont b b' ((fun z => Complex.exp (D a a' b b' z)) * G) := by
  have hD := D_analytic hϑ ha ha' hb hb' h h'
  have ho : IsOpen {z : ℂ | -ϑ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨⟨U, hU, hsub, hm⟩, hG⟩ := hG
  refine ⟨⟨U ∩ {z : ℂ | -ϑ < z.re}, hU.inter ho, fun z hz => ⟨hsub hz, ?_⟩, ?_⟩, fun z hz => ?_⟩
  · have : 0 ≤ z.re := hz
    show -ϑ < z.re
    linarith
  · exact fun z hz => ((hD z hz.2).cexp).meromorphicAt.mul (hm z hz.1)
  · show Complex.exp (D a a' b b' z) * G z = Complex.exp (Z b b' z)
    rw [hG z hz, Z_eq hϑ ha ha' hb hb' hc hc' h h' z hz, Complex.exp_add]
    ring

theorem order_eq {ϑ : ℝ} (hϑ : 0 < ϑ) {a a' b b' : Dat F} (ha : Bd ϑ a) (ha' : Bd ϑ a') (hb : Bd ϑ b)
    (hb' : Bd ϑ b') (hc : Conv a) (hc' : Conv a') (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces a' b') (G G' : ℂ → ℂ)
    (hG : Cont a a' G) (hG' : Cont b b' G') (t : ℝ) :
    meromorphicOrderAt G (t * I) = meromorphicOrderAt G' (t * I) := by
  have hD := D_analytic hϑ ha ha' hb hb' h h'
  obtain ⟨⟨U, hU, hsub, hm⟩, hG⟩ := hG
  obtain ⟨⟨U', hU', hsub', hm'⟩, hG'⟩ := hG'
  have h0 : (0 : ℝ) ≤ ((t : ℂ) * I).re := by simp
  have m1 : MeromorphicAt G (t * I) := hm _ (hsub h0)
  have m2 : MeromorphicAt G' (t * I) := hm' _ (hsub' h0)
  have an : AnalyticAt ℂ (fun z => Complex.exp (D a a' b b' z)) (t * I) :=
    (hD _ (show -ϑ < ((t : ℂ) * I).re by simp; linarith)).cexp
  have e1 := meromorphicOrderAt_mul_of_ne_zero (f := G) an (Complex.exp_ne_zero _)
  have tend : Tendsto (fun ε : ℝ => (t : ℂ) * I + ε) (𝓝[>] 0) (𝓝[≠] ((t : ℂ) * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have := (show Continuous fun ε : ℝ => (t : ℂ) * I + ε from
        continuous_const.add Complex.continuous_ofReal).tendsto (0 : ℝ)
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (show (0 : ℝ) < ε from hε).ne'
      simpa using this
  have ev2 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (((fun z => Complex.exp (D a a' b b' z)) * G) - G') ((t : ℂ) * I + (ε : ℂ)) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hre : 0 < ((t : ℂ) * I + ε).re := by simpa using hε
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [hG _ hre, hG' _ hre, Z_eq hϑ ha ha' hb hb' hc hc' h h' _ hre, Complex.exp_add]
    ring
  have mh : MeromorphicAt (((fun z => Complex.exp (D a a' b b' z)) * G) - G') (t * I) :=
    (an.meromorphicAt.mul m1).sub m2
  have ev := mh.frequently_zero_iff_eventuallyEq_zero.1 (tend.frequently ev2.frequently)
  have ev' : ((fun z => Complex.exp (D a a' b b' z)) * G) =ᶠ[𝓝[≠] ((t : ℂ) * I)] G' := by
    filter_upwards [ev] with z hz
    exact sub_eq_zero.1 hz
  rw [← e1, meromorphicOrderAt_congr ev']

end ArtinGaloisProofs.brT
