import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SequencesToScales
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.WeakLimitNorm

noncomputable section

namespace FormsAsCovers.Summit.Far.Short

open Filter Topology Fibres Summit.Boundary Layers Transport
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B u : P → ℝ} {F : Layers.Family X} {t : F.Tests} {D : F.I → Set (P → ℝ)} {a : ℝ}

theorem deep_multiple {k : ℕ} (k0 : 0 < k) (small : F.Small (insert u <| D ·)) (a0 : 0 ≤ a) (h : F.Deep t (insert ((k : ℝ)⁻¹ • u) <| D ·) a) :
    F.Deep t (insert u <| D ·) (2 * price d ^ 3 * a) :=
  have := price_one_le_frameConstant d
  Layers.Family.bind h h (2 * price d ^ 3) (168200 * k * price d ^ 5) 2 (by positivity) (by positivity) two_pos fun i _ _ b θ w η η0 p _ Y E f => by
    obtain ⟨u0, g, rfl, dom⟩ := small i u (.inl rfl)
    have := slight_pos d
    have step (j : ℕ) : (((j + 1 : ℕ) / k : ℝ) • g - (j / k : ℝ) • g).1 = (k : ℝ)⁻¹ • g.1 := by push_cast; module
    refine (bounded_chain (S := fun j => (j / k : ℝ) • g) (k := k) (a := a + η) (F.ample i) (F.big i) (fun z m => small i z (.inr m)) (by simp)
      (fun j => step j ▸ smul_nonneg (by positivity) u0) (fun m n x y => ?_) w.mono (by positivity) (fun j _ => by rwa [step]) (by simpa [k0.ne'] using f)).trans ?_
    · have le : (n / k - m / k : ℝ) ∈ Set.Icc 0 1 := ⟨sub_nonneg.2 (by gcongr), (sub_le_self _ (by positivity)).trans (div_le_one_of_le₀ (Nat.cast_le.2 y) k.cast_nonneg)⟩
      exact ((dom.smul le.1).congr (smul_smul ..) (sub_smul ..)).of_le (F.ample i).nef (mul_le_of_le_one_left this.le le.2)
    dsimp only; grw [← ((w.mul two_pos le_rfl).mul two_pos le_rfl).gauges_nonneg]; linarith

theorem eventually_share {ω x η} (small : F.Small (insert u <| D ·)) (a0 : 0 ≤ a) (h : F.Deep t (insert u <| D ·) a) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (x0 : 0 ≤ x) (pos : 0 < η) :
    ∀ᶠ i in F.l, ∀ ⦃Y : X.Over⦄ ⦃σ⦄ ⦃E I : Y.Cx (F.H i)⦄ ⦃m⦄ ⦃g : Deg (F.H i)⦄, g.1 = u → Rounds (F.h i) 2 (price d) σ → IsFine (D i) (F.h i) E → HasModulus (F.h i) ω m E →
      IsShare σ E I (F.h i) (price d) x (Y.all.rich _) → Frame.KilledByEquation g I → |value (t i) I| ≤ price d * (a + η) * size (F.h i) I + η * m := by
  have := price_one_le_frameConstant d
  obtain ⟨ε, ε0, tiny, less, half⟩ := ((eventually_mul_le (4 * price d * x) pos).and ((eventually_le_nhds pos).and (eventually_le_nhds one_half_pos))).exists_gt
  obtain ⟨ι, _, b, θ, w, sum, bound⟩ := h (tendsto_stretch (Summit.Hecke.tendsto_modulus lim) 1 two_pos) ε ε0
  replace w : Weighs b θ (1 / 2) := ⟨w.1, w.2, fun j => (w.3 j).trans half⟩
  filter_upwards [bound] with i bound
  rintro Y σ E I m g rfl r fine mod share dies
  have m0 := (size_nonneg ..).trans mod.size; have := size_nonneg (F.h i) I
  have le : gauges (F.h i) b (2 * θ ·) E ≤ ε * m := by
    grw [← sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have := w.1 j; have := w.2 j
    grw [Transport.gauge, mod.thin _ ⟨by positivity, by linarith only [w.3 j]⟩, mod.size]; exact le_of_eq (by ring)
  grw [share_le (F.ample i) r (small i) fine share x0 dies w (by positivity) bound, le]
  exact add_le_add (by gcongr) (by linarith only [mul_le_mul_of_nonneg_right tiny m0])

theorem deep_of_parts (theta : X.HasTheta B) (B0 : 0 ≤ B) (cB : IsConvex B) (du : u ∈ (convex P).Div) (u0 : 0 ≤ u) {L : ℕ → List (P → ℝ)}
    (cover : ∀ n : ℕ, Covers X B u (1 / (n + 1)) (L n)) : ∀ᶠ H in polars P, ∀ ⦃S : Scale X⦄, S.H = H → S.l.IsCountablyGenerated → B ∈ S.base → letI F := S.fits.family
      ∀ ⦃t D a c⦄, F.Small (insert u <| (D : S.I → _) ·) → 0 ≤ a → 0 ≤ c → (∀ᶠ i in S.l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx S.H⦄, IsThick E → |value ((t : F.Tests) i) E| ≤ c * size (F.h i) E) →
        (∀ n, ∀ v ∈ L n, ∀ᶠ y : ℝ in 𝓝[>] 0, F.Small (insert (y • v) <| D ·) ∧ F.Deep t (insert (y • v) <| D ·) a) → F.Deep t (insert u <| D ·) (580 * price d ^ 8 * a) := by
  have one := price_one_le_frameConstant d
  filter_upwards [eventually_le_thin one theta B0 cB (Submodule.smul_mem _ ((4 : ℕ) : ℝ)⁻¹ du) (smul_nonneg (by positivity) u0)
    fun n => (cover n).mono (smul_le_of_le_one_left u0 (by norm_num)) le_rfl, polars_mem du, polars_mem (Tests.Space.mem_div (Y := convex P) cB)]
  rintro _ main mu mB S rfl _ base t D a c small a0 c0 norm each
  refine Layers.Family.mono (deep_multiple (F := S.fits.family) (a := 290 * price d ^ 5 * a) four_pos small (by positivity) ?_) (le_of_eq (by ring))
  refine deep_of_weight (l := S.l) (.of_forall (S.fits.family.ample · |>.nef)) (by positivity) fun ω lim ε ε0 => ?_
  obtain ⟨⟨κ, κ0, ample⟩, x, x0, -, dom⟩ := And.intro S.ample (S.sub base)
  obtain ⟨r, r0, r₁, r₂⟩ := ((eventually_le_nhds κ0).and (eventually_mul_le x one_pos)).exists_gt
  obtain ⟨n, main⟩ := (@main S.large ⟨B, mB⟩ (((4 : ℕ) : ℝ)⁻¹ • ⟨u, mu⟩) rfl rfl r r0 ω lim c _ (half_pos ε0)).exists
  obtain ⟨y, each, y0⟩ := (((L n).finite_toSet.eventually_all.2 (each n)).and eventually_mem_nhdsWithin).exists
  obtain ⟨η, η0, main⟩ := main y y0
  obtain ⟨θ, θ0, θ₁, θ₂⟩ := ((eventually_le_nhds η0).and (eventually_mul_le (290 * price d ^ 5) (half_pos ε0))).exists_gt
  have cost : 0 ≤ lastPiecesConstCost (price d) := by unfold lastPiecesConstCost; positivity
  filter_upwards [norm, S.lim.eventually (tendsto_nat_floor_atTop.eventually main),
    (L n).finite_toSet.eventually_all.2 fun v m => eventually_share (each v m).1 a0 (each v m).2 lim cost θ0] with i norm main parts Y E m m0 fine mod
  obtain ⟨σ, frame⟩ := (frames d).2 S.large (S.fits.family.ample i) Y
  have above : Summit.Hecke.Above ⟨B, mB⟩ r ⌊S.N i⌋₊ (S.fits.family.h i) :=
    ⟨(((IsConvex.add ample (IsConvex.const_mul S.H.2 (sub_nonneg.2 r₁))).add (IsConvex.const_mul dom (c := r * ⌊S.N i⌋₊) (by positivity))).add
      (IsConvex.const_mul S.B.2 (c := S.N i - x * r * ⌊S.N i⌋₊) (by grw [r₂, one_mul, Nat.floor_le (S.pos i).le, sub_self]))).congr fun q => by
        change _ = S.U.1 q + S.N i * S.B.1 q - r * (S.H.1 q + ⌊S.N i⌋₊ • B q); simp; ring⟩
  obtain ⟨-, g, e, slim⟩ := small i u (.inl rfl)
  obtain rfl : g = ⟨u, mu⟩ := Subtype.ext e
  replace slim := (slim.smul (x := ((4 : ℕ) : ℝ)⁻¹) (by positivity)).congr (smul_smul ..) rfl
  have tiny := Layers.small_insert (D := D i) (Z := ((4 : ℕ) : ℝ)⁻¹ • ⟨u, mu⟩) (fun z m => small i z (.inr m)) (smul_nonneg (α := ℝ) (by positivity) u0)
    (slim.of_le (S.fits.family.ample i).nef (mul_le_of_le_one_left (slight_pos d).le (by norm_num)))
  refine (main (τ := value (t i)) above (slim.of_le (S.fits.family.ample i).nef (le_of_eq (by rw [Layers.slight]; push_cast; ring))) frame.toIsFrame fine.regular mod
    (annihilates_of_fine_sheaf fine S.large (S.fits.family.ample i) tiny (.inl rfl)) ⟨c0, fun _ _ _ e _ _ => Scales.test_ext (t i) e, fun _ s => norm (share_thick (S.fits.family.ample i) s cost fine.thick)⟩
    (price d * (a + θ)) (by positivity) fun v mem G I e share _ dies => (parts v mem (congrArg (y • ·) e) frame (fine.fewer (Set.subset_insert ..)) mod share dies).trans (by gcongr)).trans ?_
  grw [mod.size]; linarith only [mul_le_mul_of_nonneg_right θ₂ m0.le]

end FormsAsCovers.Summit.Far.Short
