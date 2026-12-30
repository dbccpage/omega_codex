import Gln.GaussianModel.FiniteCovers.Diffusion.Marginals.Limit

namespace FiniteCoverTheory.Diffusion
open GaussianFoundations MeasureTheory Set

variable {L : Lin} [World L] {S : Set Site} {M' M U' U Y : L.Sub Unit}

structure Marginals (S : Set Site) (M' M U' U Y : L.Sub Unit) (V : ℝ → L.Sub Unit) : Prop where
  anti : Antitone V
  on (u) : On Sᶜ (V u)
  ge (u) : U' ≤ V u
  le (u) : V u ≤ U
  rk_eq : ∫ u in Ioo 0 (rk M - rk M'), (rk (V u) - rk U') = rk Y - rk (M' ⊓ U ⊔ M ⊓ U')
  le_of {N X : L.Sub Unit} {u : ℝ} : On S N → On Sᶜ X → M' ≤ N → U' ≤ X → Y ≤ N ⊔ X → rk (N ⊓ M) - rk M' < u → V u ≤ X
  bdl : ∀ᵐ u ∂volume.restrict (Ioo 0 (rk M - rk M')), Bdl (V u)
  integrable : IntegrableOn (fun u => ht (V u)) (Ioo 0 (rk M - rk M'))
  deg_le (b : ℝ) : ht (M' ⊓ U ⊔ M ⊓ U') - ht Y + b * (rk Y - rk (M' ⊓ U ⊔ M ⊓ U')) ≤
    (∫ u in Ioo 0 (rk M - rk M'), (ht U' - ht (V u))) + (rk U - rk U') * h0 M' M b

namespace Marginal
variable {N X X' : L.Sub Unit}

theorem sup_inf (n : On S N) (x : On Sᶜ X) (y : On Sᶜ X') : N ⊔ X ⊓ X' = (N ⊔ X) ⊓ (N ⊔ X') := by
  simpa [sup_comm N] using inf_sup_pow (On.indep_compl n x).symm (On.indep_compl n y).symm

theorem rk_sub_le (o : On S M') (n : On S N) (x : On Sᶜ X) (y : On Sᶜ X') (k : M' ≤ N) (l : X' ≤ X) (h : Y ⊓ (M' ⊔ X) ≤ N ⊔ X') :
    rk (Y ⊓ (M' ⊔ X)) - rk (Y ⊓ (M' ⊔ X')) ≤ (rk N - rk M') * (rk X - rk X') := by
  have h₁ := excess_mono₃ (le_inf h inf_le_right) (le_refl (M' ⊔ X'))
  have h₂ := rk_sup_add_inf (N ⊔ X') (M' ⊔ X)
  rw [excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ (by order), show Y ⊓ (M' ⊔ X) ⊓ (M' ⊔ X') = Y ⊓ (M' ⊔ X') by order] at h₁
  rw [show N ⊔ X' ⊔ (M' ⊔ X) = N ⊔ X by order] at h₂
  linarith [(On.indep_compl n x).rk_sup, (On.indep_compl n y).rk_sup, (On.indep_compl o x).rk_sup, (On.indep_compl o y).rk_sup]

theorem weight (m : M' ≤ M) (u : IsSubbundlePair U' U) (oM' : On S M') (oM : On S M) (oU' : On Sᶜ U') (oU : On Sᶜ U) (le : Y ≤ M) :
    Weight Sᶜ U' U (rk M - rk M') fun X => rk (Y ⊓ (M' ⊔ X)) where
  subq := u
  bot := ⟨oU', le_rfl, u.3⟩
  top := ⟨oU, u.3, le_rfl⟩
  nonneg := sub_nonneg.2 (rk_mono m)
  cont := by fun_prop
  mono _ _ l := rk_mono (by gcongr)
  super {X X'} x y := by
    rw [← rk_sup_add_inf, sup_inf oM' x.on y.on, ← inf_inf_distrib_left]
    exact add_le_add (rk_mono (by order)) le_rfl
  lip y x l := rk_sub_le oM' oM x.on y.on m l (by order)

theorem bound (m : IsSubbundlePair M' M) (oM' : On S M') (oM : On S M) (y : Bdl Y) (le : Y ≤ M) (b : ℝ) :
    Bound Sᶜ U' U (rk M - rk M') (fun X => rk (Y ⊓ (M' ⊔ X))) fun X => b * rk (Y ⊓ (M' ⊔ X)) - ht (Y ⊓ (M' ⊔ X)) - rk X * h0 M' M b := by
  intro X' X ⟨x', _, _⟩ ⟨x, _, _⟩ q a
  have p : Adds X' X M' M (M' ⊔ X' ⊓ M) (M' ⊔ X ⊓ M) := by simpa using adds_layer q m (Indep.symm (by indep))
  have e X : (M' ⊔ X ⊓ M) ⊓ Y = Y ⊓ (M' ⊔ X) := by rw [← sup_inf_assoc_of_le _ m.3]; order
  have s := p.isSubbundlePair_tensor.inf (.refl y)
  have := (le_h0 s s.2 s.3 le_rfl (b - a)).trans ((h0_inf_le p.isSubbundlePair_tensor y _).trans (p.h0_le_add a _))
  simp only [e, add_sub_cancel] at this ⊢
  linarith

end Marginal

open Marginal in
theorem exists_marginals (m : IsSubbundlePair M' M) (u : IsSubbundlePair U' U) (oM' : On S M') (oM : On S M) (oU' : On Sᶜ U') (oU : On Sᶜ U) (y : Bdl Y)
    (ge : M' ⊓ U ⊔ M ⊓ U' ≤ Y) (le : Y ≤ M ⊓ U) : ∃ V, Marginals S M' M U' U Y V := by
  obtain ⟨lM, lU⟩ := le_inf_iff.1 le
  have w := weight m.3 u oM' oM oU' oU lM
  have top : Y ⊓ (M' ⊔ U) = Y := by order
  have bot : Y ⊓ (M' ⊔ U') = M' ⊓ U ⊔ M ⊓ U' := by
    have := sup_inf_assoc_of_le U' m.3
    have := sup_inf_assoc_of_le M' (inf_le_of_left_le u.3 : U' ⊓ M ≤ U)
    order
  have H b := w.integral_ht (bound m oM' oM y lM b)
  refine ⟨w.marginal, w.anti, fun t => (w.mem t).on, fun t => (w.mem t).ge, fun t => (w.mem t).le, by rw [w.integral_rk, top, bot],
    fun {N X t} n x lN lX h lt => ?_, (H 0).1, (H 0).2.1, fun b => ?_⟩
  · have v := w.mem t
    have o := (On Sᶜ).inf v.on x
    have h₁ := w.max t ⟨o, le_inf v.ge lX, inf_le_of_left_le v.le⟩
    generalize w.marginal t = V at *
    have h₂ := rk_sub_le (Y := Y) oM' ((On S).inf n oM) v.on o (le_inf lN m.3) inf_le_left (by
      rw [sup_comm (N ⊓ M), sup_inf o (by rwa [compl_compl]) (by rwa [compl_compl]), sup_comm _ N, sup_inf n v.on x]; order)
    exact inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (le_of_mul_le_mul_left (by linarith) (sub_pos.2 lt)))
  · have := (H b).2.2
    rw [top, bot] at this
    rw [integral_sub (integrable_const _) (H b).2.1, setIntegral_const, Real.volume_real_Ioo_of_le w.nonneg, smul_eq_mul]
    linarith

end FiniteCoverTheory.Diffusion
