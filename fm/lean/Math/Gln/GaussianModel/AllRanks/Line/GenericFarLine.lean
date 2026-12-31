import Gln.GaussianModel.AllRanks.Line.AdelicCoordinates
import Gln.GaussianModel.AllRanks.Line.FarLine
import Gln.GaussianModel.AllRanks.Line.CountCriterion
import Gln.GaussianModel.AllRanks.ShtukaField.Defs

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] {j : SitedFieldEmbedding (Const L) Ω} {T : FarModel Ω n}

def _root_.Maass.Divisor.divisorProfile (E : Divisor (FarGroup n) (Fin n → 𝔸)) : ContinuousProfile n := ⟨⟨E, by fun_prop⟩, E.hasCompactSupport_points⟩

def Far.ContinuousProfile.div (ψ : ContinuousProfile n) : Divisor (FarGroup n) (Fin n → 𝔸) :=
  .ofContinuous _ (fun u => max (ψ u) 0) (by simp) (by fun_prop) (ψ.hasCompactSupport.comp_left (g := (max · 0)) (by simp))

@[simp] theorem _root_.Maass.Divisor.divisorProfile_apply (E : Divisor (FarGroup n) (Fin n → 𝔸)) (u) : E.divisorProfile u = E u := rfl
@[simp] theorem Far.ContinuousProfile.div_apply (ψ : ContinuousProfile n) (u) : ψ.div u = max (ψ u) 0 := rfl
@[simp] theorem _root_.Maass.Divisor.divisor_profile_div (E : Divisor (FarGroup n) (Fin n → 𝔸)) : E.divisorProfile.div = E := by ext; simp

variable {I B : Type} {𝒰 : Ultrafilter I} [AddCommGroup B] [Module ℚ B] (x : I → FarPoint n) (b : I → B →ₗ[ℚ] Qbar)

variable (n B) in
def noOffset : (Fin n → 𝔸) →[FarGroup n] (Fin n → 𝔸) × Offsets B := ⟨(·, 0), fun _ _ => rfl⟩

section
omit [NeZero n] [Module ℚ B]

theorem noOffset_injective : Function.Injective (noOffset n B) := fun _ _ e => congrArg Prod.fst e

theorem exists_offsets (E : Divisor (FarGroup n) ((Fin n → 𝔸) × Offsets B)) : ∃ (K : Set (Fin n → 𝔸)) (s : Finset B), IsCompact K ∧
    ∀ u β, E (u, toOffsets β) ≠ 0 → u ∈ K ∧ β ∈ s := by
  obtain ⟨K, s, c, f, h⟩ := E.eventually_zero
  refine ⟨_, (f.image (toOffsets.symm ·.2)).toFinset, (c.image shift.symm.continuous).add (f.image Prod.fst).isCompact, fun u β z => ?_⟩
  obtain ⟨g, a, y, m, e⟩ := h z
  exact ⟨⟨_, ⟨g, a, rfl⟩, _, ⟨y, m, rfl⟩, congrArg Prod.fst e⟩, (Set.Finite.mem_toFinset _).2 ⟨y, m, congrArg Prod.snd e⟩⟩

end

variable (τ) in
@[simps] def FarSites.offsets (r : Tendsto (fun i => (x i).g) 𝒰 (recedingFilter n))
    (d : ∀ K, IsCompact K → ∀ β, ∀ᶠ i in 𝒰, ∀ t, address (x i).g t ∈ K → (x i).site t + b i β = 0 → t = 0 ∧ β = 0) :
    FarSites 𝒰 (fun _ => Adm (τ := τ)) (FarGroup n) ((Fin n → 𝔸) × Offsets B) ((Fin n → ℚ) × B) where
  addr i := (address (x i).g).prodMap (toOffsets.toAddMonoidHom.toRatLinearMap)
  site i := (Fintype.linearCombination ℚ (x i).α).coprod (b i)
  density i := Far.density (x i).g
  density_pos _ := Far.density_pos _
  finite i E := let ⟨_, s, c, h⟩ := exists_offsets E; ((finite_address (x i).g c).prod s.finite_toSet).subset fun t => h (address (x i).g t.1) t.2
  tendsto_mass E := by
    obtain ⟨K, s, c, h⟩ := exists_offsets E
    have f := Translates.smul_injective (G := FarGroup n) (A := (Fin n → 𝔸) × Offsets B)
    let ψ (β : B) := (Line.part f E (0, toOffsets β)).about (0 : Fin n → 𝔸)
    have e (β u) : ψ β u = E (u, toOffsets β) := by simp [ψ]
    convert tendsto_finsetSum s fun β _ => (tendsto_finsum (ψ β).divisorProfile).comp r using 2 with i
    · have F := finite_address (x i).g c
      rw [finsum_eq_sum_of_support_subset (s := F.toFinset ×ˢ s) _ fun t z => by simpa using h _ t.2 z, Finset.sum_product_right, Finset.sum_div]
      refine Finset.sum_congr rfl fun β _ => congrArg (· / _) ?_
      simp only [Divisor.divisorProfile_apply, e]
      exact (finsum_eq_sum_of_support_subset _ fun t z => by simpa using (h _ _ z).1).symm
    · conv_lhs => rw [← Line.sum_parts f (E := E) (s := s.map (toOffsets.toEquiv.toEmbedding.trans (.sectR 0 _))) (by simp +contextual [Set.Pairwise])
        fun y p => ⟨_, Finset.mem_map_of_mem _ (h y.1 y.2 p.ne').2, shift y.1, Prod.ext (add_zero y.1) rfl⟩]
      simp [← mass_shift, -about_shift, ψ]
  powers := by simp
  distinct E := let ⟨K, s, c, h⟩ := exists_offsets E
    (s.eventually_all.2 fun β _ => d K c β).mono fun _ d t p z => ⟨fun e => z (Prod.ext_iff.2 (d t.2 (h _ _ p.ne').2 t.1 (h _ _ p.ne').1
      (by simpa [FarPoint.site, Fintype.linearCombination_apply, Rat.smul_def] using e))), by simp⟩

theorem FarSites.model_noOffset (r d i) {Q : Width τ} (𝒜 : RankTwoForms.Planes.Acts Q Adm L) (w) (ψ : ContinuousProfile n) (v) (p : 0 < w) :
    (offsets τ x b (𝒰 := 𝒰) r d).model i 𝒜 w (ψ.div.push _ noOffset_injective) v = (x i).frame 𝒜 w (ψ, v) := by
  have q := mul_pos p (Far.density_pos (x i).g)
  have e (t) : ψ.div.push _ noOffset_injective ((offsets τ x b (𝒰 := 𝒰) r d).addr i (t, 0)) = max (ψ (address (x i).g t)) 0 := Divisor.push_apply (noOffset n B) ..
  rw [model, 𝒜.model_support (S' := (Far.vectors (x i).g ψ).map (.sectL _ 0)) fun t z => ?_, 𝒜.model_finsetMap, FarPoint.frame]
  · refine (𝒜.model_congr (fun t _ => ?_) fun t _ => ?_).trans 𝒜.model_max
    · simp [FarPoint.site, Fintype.linearCombination_apply, Rat.smul_def]
    · rw [Function.Embedding.sectL_apply, e, offsets_density, ← max_div_div_right q.le, zero_div]
  obtain ⟨t, β⟩ := t
  replace z := (div_pos_iff_of_pos_right q).1 z
  obtain ⟨_, h⟩ := Divisor.mem_range_of_push _ _ z.ne'
  obtain rfl : 0 = β := congrArg Prod.snd h
  exact iff_of_true ((mem_vectors _).2 z) (Finset.mem_map_of_mem _ (Far.mem_vectors.2 fun h => by rw [e, h] at z; simp at z))

namespace IsGeneric
variable [Complete Ω] [IsRich Ω] [IsRich L] (h : IsGeneric W j T) (w : Pos)

include h in
theorem exists_line : ∃ (C : Maass.Curve Ω (FarGroup n) (Fin n → 𝔸)) (U : Pos → Frame Ω (FarGroup n) (Fin n → 𝔸)), C.IsLine ∧ C.IsFull ∧ ∀ w, U w ∈ C.frames ∧
    (U w).width = w ∧ (U w).unit = w.1⁻¹ ∧ ∀ ψ v, T w (ψ, v) = (U w).K ψ.div ⊓ C.KernelAtInfinity (U w) (w - v) := by
  obtain ⟨x⟩ : Nonempty (GenericPoint W n) := inferInstance
  let S := FarSites.offsets τ x.pt (fun _ => (0 : Unit →ₗ[ℚ] Qbar)) ((tendsto_lattice W).comp x.tendsto) fun K c _ =>
    (x.tendsto.eventually (eventually_injOn W (c.insert 0))).mono fun i h t m e => ⟨h (.inr m) (by simp) (by simpa [FarPoint.site] using e), rfl⟩
  have z (i) := Far.density_pos (x.pt i).g
  let F (w : Pos) (i) := ((levels W).frame (w * Far.density (x.pt i).g)).ordinary
  have s (w : Pos) (i) := (levels W).scale_width (mul_pos w.2 (z i))
  let C : Maass.Curve x.field (FarGroup n) (Fin n → 𝔸) := (S.line (fun _ => W.ordinary) z).restrict _ noOffset_injective
  let U (w : Pos) : Frame x.field (FarGroup n) (Fin n → 𝔸) := (S.frame (F w) w.2).restrict _ noOffset_injective
  have key (w : Pos) (ψ : ContinuousProfile n) (v : ℝ) : x.model w (ψ, v) = (U w).K ψ.div ⊓ C.KernelAtInfinity (U w) (w - v) := by
    rw [Curve.kernelAtInfty_restrict _ _ (S.frame_mem (F w) w.2 z (s w)), Frame.restrict_K, S.K_inf_kernelAtInfty_eq_ulim (F w) w.2 z (s w), sub_sub_cancel]
    exact congrArg (ulim x.𝒰) (funext fun i => (FarSites.model_noOffset x.pt _ _ _ i (F w i).toActs w ψ v w.2).symm)
  obtain ⟨C', U', l, f, h⟩ := (x.isGeneric.sameCounts h).exists_line (C := C) (o := 0) (T := U) (fun u => ⟨shift u, by simp⟩)
    (fun w => ⟨_, S.frame_mem (F w) w.2 z (s w), rfl⟩) (fun w p => ⟨⟨w, p⟩, rfl⟩) fun w => Set.Subset.antisymm
      (Set.range_subset_iff.2 fun l => ⟨(l.1.div, w - l.2), (key w l.1 l.2).symm⟩) (Set.range_subset_iff.2 fun a => ⟨(a.1.divisorProfile, w - a.2), by rw [key, Divisor.divisor_profile_div, sub_sub_cancel]⟩)
  exact ⟨C', U', l, f, fun w => ⟨(h w).1, (h w).2.1, (h w).2.2.1, fun ψ v => (h w).2.2.2 _ _ _ (key w ψ v)⟩⟩

def line : Maass.Curve Ω (FarGroup n) (Fin n → 𝔸) := h.exists_line.choose

def frame : Frame Ω (FarGroup n) (Fin n → 𝔸) := h.exists_line.choose_spec.choose w

instance : h.line.IsLine := h.exists_line.choose_spec.choose_spec.1
theorem isFull_line : h.line.IsFull := h.exists_line.choose_spec.choose_spec.2.1
theorem frame_mem : h.frame w ∈ h.line.frames := (h.exists_line.choose_spec.choose_spec.2.2 w).1
@[simp] theorem frame_width : (h.frame w).width = w := (h.exists_line.choose_spec.choose_spec.2.2 w).2.1
@[simp] theorem frame_unit : (h.frame w).unit = w.1⁻¹ := (h.exists_line.choose_spec.choose_spec.2.2 w).2.2.1
theorem model_eq (ψ v) : T w (ψ, v) = (h.frame w).K ψ.div ⊓ h.line.KernelAtInfinity (h.frame w) (w - v) := (h.exists_line.choose_spec.choose_spec.2.2 w).2.2.2 ψ v

theorem frame_K (E) : (h.frame w).K E = T w (E.divisorProfile, w) := by
  rw [h.model_eq, Curve.kernelAtInfty_of_nonpos (h.frame_mem w) (by simp), Divisor.divisor_profile_div, inf_of_le_left (Frame.K_le ..)]

end IsGeneric

theorem FarSites.exists_ext [Countable I] [IsRich L] (r d) {j : SitedFieldEmbedding (Const L) (FieldUltrapower 𝒰 L)} (h : IsGeneric W j fun w l => ulim 𝒰 fun i => (x i).model W w l) :
    ∃ e : h.line.Ext ((offsets τ x b (𝒰 := 𝒰) r d).line (fun _ => W.ordinary) fun i => Far.density_pos (x i).g), e.emb = .id _ ∧ (∀ u, e.pt u = (u, 0)) ∧
      ∀ w, (e.frame (h.frame w)).K = ((offsets τ x b r d).frame (fun i => ((levels W).frame (w * Far.density (x i).g)).ordinary) w.2).K := by
  have m (w : Pos) := (offsets τ x b r d).frame_mem (fun i => ((levels W).frame (w * Far.density (x i).g)).ordinary) w.2 (fun i => Far.density_pos (x i).g)
    fun i => (levels W).scale_width (mul_pos w.2 (Far.density_pos _))
  have K (w : Pos) (E : Divisor (FarGroup n) (Fin n → 𝔸)) : ((offsets τ x b r d).frame (fun i => ((levels W).frame (w * Far.density (x i).g)).ordinary) w.2).K
      (E.push _ noOffset_injective) = (h.frame w).K E := by
    rw [h.frame_K, frame_K]
    exact congrArg (ulim 𝒰) (funext fun i => by rw [FarPoint.model, ← model_noOffset x b r d i _ w E.divisorProfile w w.2, E.divisor_profile_div]; rfl)
  obtain ⟨e, a, c⟩ := Curve.exists_ext_of_wide (C := h.line) _ noOffset_injective (isFull _ _ _) fun v =>
    have p := lt_max_of_lt_right (b := v) one_pos; ⟨_, h.frame_mem ⟨_, p⟩, by simp, _, m ⟨_, p⟩, by simp, K ⟨_, p⟩⟩
  exact ⟨e, a, fun u => by rw [c]; rfl, fun w => Line.ext_frame_K e (h.frame_mem w) (m w) 0 fun ψ => by rw [a, c, ← K, Divisor.push_about]; rfl⟩

end Grand
