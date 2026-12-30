import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.WeylTranslate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerSupport
variable {x : LF}

def GmF {n : ℕ} (t : x.K) (ρ : Fin (n - 1) → x.K) : Matrix (Fin n) (Fin n) x.K := of fun a b =>
  if a.val + 1 < n then (if b.val = a.val + 1 then 1 else 0) else t * rh ρ b

theorem continuous_shiftMatrix_inv_param (n : ℕ) : Continuous fun p : x.K × (Fin (n - 1) → x.K) => GmF p.1 p.2 := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [GmF, of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · refine continuous_fst.mul ?_
    unfold rh
    split_ifs
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_snd

theorem shiftMatrix_eq_inv_param {n : ℕ} (θ : x.K) (ρ : Fin (n - 1) → x.K) : GmE θ ρ = GmF θ⁻¹ ρ := rfl

theorem small_near {X : Type} [TopologicalSpace X] (m : ℕ) {z₀ : X} {n : ℕ}
    (H : X → Matrix (Fin n) (Fin n) x.K) (hH : ContinuousAt H z₀) (h1 : H z₀ = 1) :
    ∀ᶠ z in 𝓝 z₀, InPrincipalCongruenceSubgroup m (H z) := by
  let φ : X → (Fin n → Fin n → x.K) := fun c a b => (H c - 1) a b
  have hφ : ContinuousAt φ z₀ := hH.sub (continuousAt_const (y := (1 : Matrix (Fin n) (Fin n) x.K)))
  have h0 : φ z₀ = 0 := by funext a b; simp [φ, h1]
  have := hφ.norm.eventually (eventually_lt_nhds (show ‖φ z₀‖ < (x.q : ℝ) ^ (-(m : ℤ)) by
    rw [h0, norm_zero]; exact ArtinGaloisProofs.z6int2.eps_pos x m))
  filter_upwards [this] with c hc a b
  exact ((norm_le_pi_norm (φ c a) b).trans (norm_le_pi_norm (φ c) a)).trans hc.le

theorem eventually_eq_eval_shiftMatrix {n m : ℕ} (hn : 2 ≤ n) (W : x.G n → ℂ) (hinv : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g)
    {θ₀ : x.K} (hθ₀ : θ₀ ≠ 0) (ρ₀ : Fin (n - 1) → x.K) :
    ∀ᶠ z in 𝓝 (θ₀, ρ₀), ev W (CompanionTorusMatrix z.1 z.2) = ev W (CompanionTorusMatrix θ₀ ρ₀) := by
  let H : x.K × (Fin (n - 1) → x.K) → Matrix (Fin n) (Fin n) x.K := fun z => ShiftMatrixInverse θ₀ ρ₀ * GmE z.1 z.2
  have hH : ContinuousAt H (θ₀, ρ₀) := by
    have h1 : Continuous fun p : x.K × (Fin (n - 1) → x.K) => ShiftMatrixInverse θ₀ ρ₀ * GmF p.1 p.2 :=
      continuous_const.matrix_mul (continuous_shiftMatrix_inv_param n)
    have h2 : ContinuousAt (fun z : x.K × (Fin (n - 1) → x.K) => (z.1⁻¹, z.2)) (θ₀, ρ₀) :=
      (continuous_fst.continuousAt.inv₀ hθ₀).prodMk continuous_snd.continuousAt
    have e : H = (fun p : x.K × (Fin (n - 1) → x.K) => ShiftMatrixInverse θ₀ ρ₀ * GmF p.1 p.2) ∘
        (fun z : x.K × (Fin (n - 1) → x.K) => (z.1⁻¹, z.2)) := by
      funext z; simp only [H, Function.comp_apply, shiftMatrix_eq_inv_param]
    rw [e]
    exact ContinuousAt.comp (f := fun z : x.K × (Fin (n - 1) → x.K) => (z.1⁻¹, z.2)) h1.continuousAt h2
  have E := small_near m H hH (_root_.mul_eq_one_comm.1 (shiftMatrix_mul_shiftMatrixInverse hn θ₀ hθ₀ ρ₀))
  have hU : ∀ᶠ z : x.K × (Fin (n - 1) → x.K) in 𝓝 (θ₀, ρ₀), z.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually_ne hθ₀
  filter_upwards [E, hU] with z hz hz0
  rw [ev_Gm hn hz0, ev_Gm hn hθ₀]
  have e : supportParameterElement hn hz0 z.2 = supportParameterElement hn hθ₀ ρ₀ * ((supportParameterElement hn hθ₀ ρ₀)⁻¹ * supportParameterElement hn hz0 z.2) := by group
  rw [e, hinv]
  rw [Units.val_mul, val_inv_gG_eq_GiE, val_gG_eq_GmE]; exact hz

theorem ev_Gm_zero {n : ℕ} (hn : 2 ≤ n) (W : x.G n → ℂ) (ρ : Fin (n - 1) → x.K) : ev W (CompanionTorusMatrix 0 ρ) = 0 := by
  have hd : (CompanionTorusMatrix (0 : x.K) ρ).det = 0 := by
    rw [Gm_eq hn]
    refine Matrix.det_eq_zero_of_row_eq_zero (⟨n - 1, by omega⟩ : Fin n) fun b => ?_
    simp [GmE, show ¬ (n - 1 + 1 < n) by omega]
  unfold ev; rw [dif_neg (not_not.2 hd)]

theorem ev_meas {n m : ℕ} (hn : 2 ≤ n) (W : x.G n → ℂ) (hinv : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) :
    Measurable fun z : x.K × (Fin (n - 1) → x.K) => ev W (CompanionTorusMatrix z.1 z.2) := by
  intro S _
  set f := fun z : x.K × (Fin (n - 1) → x.K) => ev W (CompanionTorusMatrix z.1 z.2)
  have hsplit : f ⁻¹' S = ({z | z.1 ≠ 0} ∩ f ⁻¹' S) ∪ ({z | z.1 = 0} ∩ f ⁻¹' S) := by
    ext z; by_cases h : z.1 = 0 <;> simp [h]
  rw [hsplit]
  refine MeasurableSet.union (IsOpen.measurableSet ?_) ?_
  · rw [isOpen_iff_mem_nhds]
    rintro ⟨θ₀, ρ₀⟩ ⟨h0, hS⟩
    have h0' : θ₀ ≠ 0 := h0
    filter_upwards [eventually_eq_eval_shiftMatrix hn W hinv h0' ρ₀, continuous_fst.continuousAt.eventually_ne h0'] with z hz hz0
    exact ⟨hz0, by simp only [Set.mem_preimage, f] at hS ⊢; rw [hz]; exact hS⟩
  · by_cases h0 : (0 : ℂ) ∈ S
    · have : ({z : x.K × (Fin (n - 1) → x.K) | z.1 = 0} ∩ f ⁻¹' S) = {z | z.1 = 0} := by
        ext z; constructor
        · exact fun h => h.1
        · intro h; refine ⟨h, ?_⟩
          simp only [Set.mem_preimage, f]; rw [show z.1 = 0 from h, ev_Gm_zero hn]; exact h0
      rw [this]; exact (isClosed_eq continuous_fst continuous_const).measurableSet
    · have : ({z : x.K × (Fin (n - 1) → x.K) | z.1 = 0} ∩ f ⁻¹' S) = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_and, f]
        intro h; rw [h, ev_Gm_zero hn]; exact h0
      rw [this]; exact MeasurableSet.empty

theorem ev_cont {n m : ℕ} (hn : 2 ≤ n) (W : x.G n → ℂ) (hinv : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g)
    {θ : x.K} (hθ : θ ≠ 0) : Continuous fun ρ : Fin (n - 1) → x.K => ev W (CompanionTorusMatrix θ ρ) := by
  refine continuous_iff_continuousAt.2 fun ρ₀ => ?_
  have h := (Continuous.prodMk_right θ).continuousAt.tendsto.eventually (eventually_eq_eval_shiftMatrix hn W hinv hθ ρ₀)
  exact continuousAt_const.congr (h.mono fun ρ hρ => hρ.symm)

end ArtinGaloisProofs.WhittakerSupport
