import Gln.GaussianModel.AllRanks.Line.AdelicCoordinates
import Gln.GaussianModel.AllRanks.Line.RankTransfer
import Gln.GaussianModel.AllRanks.Line.PolynomialLine
import Gln.GaussianModel.AllRanks.Line.FreeOrbitDivisors

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Line Filter Topology Matrix

variable {n : ℕ} [NeZero n] {k : Lin} [Tensor k] {I : Type} {𝒰 : Ultrafilter I} {ξ : I → Fin n → 𝔸}

def Divisor.divisorAtFrequency (E : Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋)) (ξ : Fin n → 𝔸) : Divisor (FarGroup n) (Fin n → 𝔸) :=
  .ofContinuous _ (fun u => E (u, phase (ξ ⬝ᵥ u))) (by simp) (by fun_prop) <|
    .of_support_subset_isCompact (E.hasCompactSupport_points.image continuous_fst) fun _ h => ⟨_, subset_tsupport E h, rfl⟩

@[simp] theorem Divisor.divisorAtFrequency_apply (E : Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋)) (ξ u) : E.divisorAtFrequency ξ u = E (u, phase (ξ ⬝ᵥ u)) := rfl

variable (t : Tendsto ξ 𝒰 (cocompact _))

include t in
theorem Divisor.tendsto_divisorAtFrequency (E : Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋)) : Tendsto (fun i => (E.divisorAtFrequency (ξ i)).mass) 𝒰 (𝓝 E.mass) := by
  simp only [mass_shift]; exact (tendsto_integral_phase E.continuous_points E.hasCompactSupport_points).comp t

@[simps] def Frame.twisted (T : Frame k (FarGroup n) (Fin n → 𝔸)) : Frame (FieldUltrapower 𝒰 k) (TwistGroup n) ((Fin n → 𝔸) × 𝕋) :=
  haveI _ (E : I → _) : HasLim fun i => T.K (E i) := .of_on T.countable fun _ => T.on_K _
  ⟨fun E => ulim 𝒰 fun i => T.K (E.divisorAtFrequency (ξ i)), T.width, T.unit, T.sites, T.unit_pos, T.countable, fun _ => on_ultralimit (.of_forall fun _ => T.on_K _),
    fun E => rk_ultralimit_eq (by simpa only [T.rk_K] using (((E.tendsto_divisorAtFrequency t).const_sub _).max tendsto_const_nhds).const_mul _),
    fun E E' => by rw [← ultralimit_inf]; simp only [← T.K_sup]; rfl⟩

namespace Twisting
variable {ψ : Profile (TwistGroup n)}

def profile (ψ : Profile (TwistGroup n)) (ξ : Fin n → 𝔸) : Profile (FarGroup n) := part Translates.smul_injective ((ψ.about 0).divisorAtFrequency ξ) 0

@[simp] theorem profile_apply (ξ u) : profile ψ ξ (shift u) = ψ (shift (u, phase (ξ ⬝ᵥ u))) := by simp [profile]

include t in
theorem tendsto_mass (ψ : Profile (TwistGroup n)) : Tendsto (fun i => (profile ψ (ξ i)).mass) 𝒰 (𝓝 ψ.mass) :=
  (ψ.mass_about (0 : (Fin n → 𝔸) × 𝕋) ▸ (ψ.about 0).tendsto_divisorAtFrequency t).congr fun i => by
    rw [← (profile ψ _).mass_about (0 : Fin n → 𝔸)]; congr 1; ext; simp

include t in
theorem exists_factors (φ : Profile (TwistGroup n)) : ∃ c : I → ℝ, (∀ᶠ i in 𝒰, (c i • profile φ (ξ i)).mass = φ.mass) ∧
    ∀ ψ ≤ φ, Tendsto (fun i => (c i • profile ψ (ξ i)).mass) 𝒰 (𝓝 ψ.mass) := by
  obtain rfl | z := eq_or_ne φ 0
  · exact ⟨0, by simp⟩
  have p := Divisor.mass_pos.2 z
  exact ⟨fun i => φ.mass / (profile φ (ξ i)).mass, ((tendsto_mass t φ).eventually_const_lt p).mono fun i q => by simp [(div_pos p q).le, q.ne'],
    fun ψ _ => by simpa [p.ne'] using (((tendsto_const_nhds (x := φ.mass)).div (tendsto_mass t φ) p.ne').max (tendsto_const_nhds (x := 0))).mul (tendsto_mass t ψ)⟩

variable [Complete k] [IsRich k] {C : Curve k (FarGroup n) (Fin n → 𝔸)} [C.IsAdditive]

variable (C ξ) in
structure Limit (T : I → Frame k (FarGroup n) (Fin n → 𝔸)) (U : Frame (FieldUltrapower 𝒰 k) (TwistGroup n) ((Fin n → 𝔸) × 𝕋)) : Prop where
  mem (i) : T i ∈ C.frames
  width : Tendsto (fun i => (T i).width) 𝒰 (𝓝 U.width)
  unit (i) : (T i).unit = U.unit
  sites (i) : (T i).sites = U.sites
  K (E) : U.K E = ulim 𝒰 fun i => (T i).K (E.divisorAtFrequency (ξ i))

namespace Limit
variable {T T' : I → Frame k (FarGroup n) (Fin n → 𝔸)} {U U' : Frame (FieldUltrapower 𝒰 k) (TwistGroup n) ((Fin n → 𝔸) × 𝕋)} (h : Limit ξ C T U) (h' : Limit ξ C T' U')
  (d : Disjoint U.sites U'.sites)
include h

theorem hasLim (E : I → _) : HasLim fun i => (T i).K (E i) := .of_on U.countable fun i => h.sites i ▸ (T i).on_K _

include h' in
theorem hasLim_D (ψ : I → _) : HasLim fun i => (T i).D (T' i) (ψ i) := .of_on (U.countable.union U'.countable) fun i => h.sites i ▸ h'.sites i ▸ Frame.on_D ..

include t

theorem sub (E) : Limit ξ C (fun i => (T i).sub (E.divisorAtFrequency (ξ i))) (U.sub E) :=
  ⟨fun i => C.sub_mem (h.mem i) _, h.width.sub (E.tendsto_divisorAtFrequency t), h.unit, h.sites, fun _ => h.K _⟩

include h' d

theorem D_eq (ψ : Profile (TwistGroup n)) {c : I → ℝ} (m : Tendsto (fun i => (c i • profile ψ (ξ i)).mass) 𝒰 (𝓝 ψ.mass)) :
    U.D U' ψ = ulim 𝒰 (fun i => (T i).D (T' i) (c i • profile ψ (ξ i))) ∧ rk (U.D U' ψ) = U.unit * U'.unit * (max (U.width - ψ.mass) 0 * max (U'.width - ψ.mass) 0) := by
  have := h.hasLim; have := h'.hasLim; have := h.hasLim_D h'
  have r {φ : I → Profile _} (m : Tendsto (fun i => (φ i).mass) 𝒰 (𝓝 ψ.mass)) :
      rk (ulim 𝒰 fun i => (T i).D (T' i) (φ i)) = U.unit * U'.unit * (max (U.width - ψ.mass) 0 * max (U'.width - ψ.mass) 0) :=
    rk_ultralimit_eq <| ((((h.width.sub m).max tendsto_const_nhds).mul ((h'.width.sub m).max tendsto_const_nhds)).const_mul _).congr fun i => by
      rw [Curve.IsAdditive.rk_D (h.mem i) (h'.mem i) (by rwa [h.sites, h'.sites]), h.unit, h'.unit]
  have e := r (tendsto_mass t ψ)
  rw [← eq_D (ψ := ψ) d (by rw [h.K, h'.K, ← ultralimit_inf]; exact ultralimit_mono₄ (.of_forall fun _ => Frame.D_le ..)) (fun A B b => ?_) e.ge]
  · refine ⟨?_, e⟩
    obtain l | l := 𝒰.em fun i => c i ≤ 1
    · exact eq_of_le_of_rk_le (ultralimit_mono₄ (l.mono fun i l => Frame.D_anti _ _ (Divisor.le_def.2 fun g => mul_le_of_le_one_left (Divisor.nonneg ..) (by simpa)))) (by rw [e, r m])
    · exact (eq_of_le_of_rk_le (ultralimit_mono₄ (l.mono fun i l => Frame.D_anti _ _ (Divisor.le_def.2 fun g =>
        le_mul_of_one_le_left (Divisor.nonneg ..) (le_max_of_le_left (not_le.1 l).le)))) (by rw [e, r m])).symm
  rw [h.K, h'.K, ← ultralimit_sup]
  exact ultralimit_mono₄ <| .of_forall fun i => (Frame.D_le_box _ _ fun _ _ p q => by simpa using b _ _ p q).trans (sup_le_sup inf_le_left inf_le_right)

theorem meet : Meet U U' := by
  have e (ψ) := h.D_eq t h' d ψ (c := fun _ => 1) (by simpa using tendsto_mass t ψ)
  refine ⟨d, fun ψ => (e ψ).2.ge, fun {α A E} m a b => ?_⟩
  have := h.hasLim; have := h'.hasLim; have := h.hasLim_D h'
  rw [(e α).1, Frame.box, h.K, h.K, h'.K, h'.K, ← ultralimit_inf, ← ultralimit_inf, ← ultralimit_sup]
  refine le_of_tendsto_of_tendsto (tendsto_exc_ultralimit 𝒰 _ _) (((tendsto_mass t α).mul ((h.width.add h'.width).sub (A.tendsto_divisorAtFrequency t))).const_mul _) ?_
  filter_upwards [(tendsto_mass t α).eventually_lt h.width a, (A.tendsto_divisorAtFrequency t).eventually_lt h'.width b] with i a b
  rw [← h.unit i, ← h'.unit i, show (1 : ℝ) • profile α (ξ i) = profile α (ξ i) by ext; simp]
  refine (Curve.meet (h.mem i) (h'.mem i) (by rwa [h.sites, h'.sites])).exc_le (shift.surjective.forall.2 fun u x => ?_) a b
  simpa using m (shift (u, phase (ξ i ⬝ᵥ u))) (x, phase (ξ i ⬝ᵥ x))

end Limit
end Twisting

namespace Curve
variable [Complete k] [IsRich k] (C : Curve k (FarGroup n) (Fin n → 𝔸)) [C.IsLine] {T : Frame k (FarGroup n) (Fin n → 𝔸)}

theorem exists_twisted : ∃ C' : Curve (FieldUltrapower 𝒰 k) (TwistGroup n) ((Fin n → 𝔸) × 𝕋), C'.IsLine ∧ C'.IsFull ∧
    ∀ T ∈ C.frames, T.twisted t ∈ C'.frames ∧ ∀ e, C'.KernelAtInfinity (T.twisted t) e = udiag 𝒰 k (C.KernelAtInfinity T e) := by
  let flag {T} (m : T ∈ C.full.frames) : Flagged (FieldUltrapower 𝒰 k) _ _ := ⟨T.twisted t, fun e => udiag 𝒰 k (C.full.KernelAtInfinity T e), fun _ _ l => (udiag 𝒰 k).mono (kernelAtInfty_antitone m l),
    fun e => (udiag 𝒰 k).mono (kernelAtInfty_le m e), fun e => (udiag 𝒰 k).on (on_kernelAtInfty m e), fun p => by simp [rk_kernelAtInfty m p]⟩
  have lim {T} (m : T ∈ C.full.frames) : Twisting.Limit ξ C.full (fun _ => T) (flag m).toFrame := ⟨fun _ => m, tendsto_const_nhds, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨C', _, f, h⟩ := exists_additive {U | ∃ T m, @flag T m = U} (Translates.comm ((Fin n → 𝔸) × 𝕋)) (by
    rintro _ ⟨T, m, rfl⟩ g
    have := (lim m).hasLim
    exact ⟨_, C.full.move_mem m g, Flagged.ext (funext fun _ => ultralimit_perm _ g) rfl rfl rfl (funext fun e => by simp [flag, kernelAtInfty_move m])⟩)
    (fun w p => let ⟨T, m, e⟩ := C.full.lineFamily.widths p; ⟨_, ⟨_, m.1, rfl⟩, e⟩) <| by
    rintro _ ⟨T, m, rfl⟩ _ ⟨T', m', rfl⟩ d
    have := (lim m).hasLim_D (lim m')
    have e {c} (ψ) := (lim m).D_eq (c := c) t (lim m') d ψ
    refine ⟨fun E E' => ((lim m).sub t E).meet t ((lim m').sub t E') d, ⟨fun ψ => ((lim m).meet t (lim m') d).rk_D ψ, fun {ψ a b} p q l => ?_⟩, fun ψ φ l => ?_⟩
    · obtain ⟨c, s, h⟩ := Twisting.exists_factors t ψ
      rw [(e ψ (h ψ le_rfl)).1]
      exact (ultralimit_mono₄ (s.mono fun i s => C.full.isInfinity.box m m' d p q (l.trans s.ge))).trans (ultralimit_sup ..).le
    obtain ⟨c, s, h⟩ := Twisting.exists_factors t (ψ ⊔ φ)
    rw [(e _ (h _ inf_le_sup)).1, (e ψ (h ψ le_sup_left)).1, (e φ (h φ le_sup_right)).1, ← ultralimit_sup]
    refine (ultralimit_inf ..).ge.trans (ultralimit_mono₄ (s.mono fun i s => le_trans (le_of_eq ?_) (C.full.isInfinity.bezout m m' d (le_trans (le_of_eq ?_) (s.trans_le l)))))
    · congr 2; ext g; obtain ⟨u, rfl⟩ := shift.surjective g; simp [mul_min_of_nonneg]
    · congr 1; ext g; obtain ⟨u, rfl⟩ := shift.surjective g; simp [mul_max_of_nonneg]
  refine ⟨C', .of_wide 0 fun a z e _ pow w => ?_, f, fun T m => by simpa only [← kernelAtInfty_full m] using h _ ⟨T, ⟨T, m, .refl T⟩, rfl⟩⟩
  obtain ⟨T, m, l⟩ := C.unbounded w
  obtain ⟨e', p, pow'⟩ := Divisible.out (G := FarGroup n) z
  obtain ⟨U, u, w, K⟩ := IsLine.dilate p pow' 0 T m
  have a (ψ : Profile (TwistGroup n)) (ξ) : (ψ.about 0).divisorAtFrequency ξ = (Twisting.profile ψ ξ).about 0 := by ext; simp
  refine ⟨_, (h _ ⟨T, ⟨T, m, .refl T⟩, rfl⟩).1, l, U.twisted t, ⟨_, (h _ ⟨U, u, rfl⟩).1, .refl _⟩, w, fun ψ => congrArg (ulim 𝒰) (funext fun i => ?_)⟩
  rw [a, a, K]; congr 2; ext g
  obtain ⟨g, rfl⟩ := e'.surjective g; obtain ⟨x, rfl⟩ := shift.surjective g
  rw [Divisor.image_apply, e'.symm_apply_apply, pow', shift_zpow, Twisting.profile_apply, Twisting.profile_apply, Divisor.image_apply]
  exact congrArg ψ (e.eq_symm_apply.2 (by rw [pow, shift_zpow, dotProduct_smul, map_zsmul phase]; rfl))

def twisted : Curve (FieldUltrapower 𝒰 k) (TwistGroup n) ((Fin n → 𝔸) × 𝕋) := (exists_twisted t C).choose

instance : (C.twisted t).IsLine := (exists_twisted t C).choose_spec.1
theorem isFull_twisted : (C.twisted t).IsFull := (exists_twisted t C).choose_spec.2.1

variable {C} (m : T ∈ C.frames)
include m

theorem twisted_mem : T.twisted t ∈ (C.twisted t).frames := ((exists_twisted t C).choose_spec.2.2 T m).1
theorem kernelAtInfty_twisted (e) : (C.twisted t).KernelAtInfinity (T.twisted t) e = udiag 𝒰 k (C.KernelAtInfinity T e) := ((exists_twisted t C).choose_spec.2.2 T m).2 e

end Curve
end Maass
