import Gln.GaussianModel.AllRanks.CountingFunctions.Hull

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {𝒰 : Ultrafilter I} {X Y K : I → Sys Ω} {κ : I → ℝ} {Λ Λ' t c σ : ℝ} {α : Type*}

theorem tendsto_limUnder_of_mem {J : Type*} {𝒱 : Ultrafilter J} {f : J → ℝ} {a b : ℝ} (h : ∀ᶠ n in 𝒱, f n ∈ Set.Icc a b) :
    Tendsto f 𝒱 (𝓝 (limUnder (𝒱 : Filter J) f)) :=
  have ⟨x, _, t⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒱.map f) (le_principal_iff.2 h)
  tendsto_nhds_limUnder ⟨x, t⟩

namespace Systems

theorem const {X : Sys Ω} (x : X.Over k ⊤) : Systems k 𝒰 fun _ => X := .of_forall fun _ => x

protected theorem one : Systems k 𝒰 (1 : I → Sys Ω) := const .one

protected theorem mul (x : Systems k 𝒰 X) (y : Systems k 𝒰 Y) : Systems k 𝒰 (X * Y) := (x.and y).mono fun _ h => h.1.mul h.2

protected theorem pow (x : Systems k 𝒰 X) (m : ℕ) : Systems k 𝒰 (X ^ m) := x.mono fun _ h => h.pow m

protected theorem prod {s : Finset α} {X : α → I → Sys Ω} (h : ∀ a ∈ s, Systems k 𝒰 (X a)) : Systems k 𝒰 (∏ a ∈ s, X a) :=
  Finset.prod_induction _ _ (fun _ _ => .mul) .one h

protected theorem flow (x : Systems k 𝒰 X) (φ : Scaling k) (t : ℝ) : Systems k 𝒰 fun n => φ.flow t (X n) := x.mono fun _ => φ.over_flow t

protected theorem box (x : Systems k 𝒰 X) (φ : Scaling k) (a b : I → ℤ) : Systems k 𝒰 fun n => φ.box (X n) (a n) (b n) :=
  x.mono fun _ h => φ.over_box h _ _

end Systems

namespace IsPart

theorem systems (h : IsPart k 𝒰 K X) (x : Systems k 𝒰 X) : Systems k 𝒰 K :=
  have ⟨_, p, h⟩ := h
  (h.and x).mono fun _ ⟨h, x⟩ => h.1.over x ((mul_pos p x.pos).trans_le h.2)

theorem refl (x : Systems k 𝒰 X) : IsPart k 𝒰 X X := ⟨1, one_pos, x.mono fun _ x => ⟨.refl x.source, by simp⟩⟩

theorem trans (h : IsPart k 𝒰 K Y) (h' : IsPart k 𝒰 Y X) : IsPart k 𝒰 K X := by
  obtain ⟨σ, p, h⟩ := h
  obtain ⟨τ, q, h'⟩ := h'
  exact ⟨σ * τ, by positivity, (h.and h').mono fun n ⟨h, h'⟩ => ⟨h.1.trans h'.1, by linear_combination h.2 + σ * h'.2⟩⟩

theorem mul_right (h : IsPart k 𝒰 K X) (y : Systems k 𝒰 Y) : IsPart k 𝒰 (K * Y) (X * Y) :=
  h.imp fun σ ⟨p, h⟩ => ⟨p, (h.and y).mono fun n ⟨h, y⟩ => ⟨h.1.mul_right y.source, by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right h.2 y.pos.le⟩⟩

end IsPart

section
variable (x : Systems k 𝒰 X) (p : ∀ n, 0 < κ n)
include x p

theorem Systems.hull_mem (l : 0 ≤ Λ) : ∀ᶠ n in 𝒰, (X n).hull k (Λ * κ n) / κ n ∈ Set.Icc 0 Λ := x.mono fun n x => by
  have := p n
  exact ⟨div_nonneg (Sys.hull_nonneg (by positivity)) this.le, (div_le_iff₀ this).2 (x.hull_le (by positivity))⟩

theorem tendsto_hullIn (l : 0 ≤ Λ) : Tendsto (fun n => (X n).hull k (Λ * κ n) / κ n) 𝒰 (𝓝 (hullIn k 𝒰 X κ Λ)) :=
  tendsto_limUnder_of_mem (x.hull_mem p l)

theorem hullIn_le_of_eventually (l : 0 ≤ Λ) (h : ∀ᶠ n in 𝒰, (X n).hull k (Λ * κ n) ≤ c * κ n) : hullIn k 𝒰 X κ Λ ≤ c :=
  le_of_tendsto (tendsto_hullIn x p l) (h.mono fun n => (div_le_iff₀ (p n)).2)

theorem le_hullIn_of_eventually (l : 0 ≤ Λ) (h : ∀ᶠ n in 𝒰, c * κ n ≤ (X n).hull k (Λ * κ n)) : c ≤ hullIn k 𝒰 X κ Λ :=
  ge_of_tendsto (tendsto_hullIn x p l) (h.mono fun n => (le_div_iff₀ (p n)).2)

theorem eventually_hull_le (l : 0 ≤ Λ) (h : hullIn k 𝒰 X κ Λ < c) : ∀ᶠ n in 𝒰, (X n).hull k (Λ * κ n) ≤ c * κ n :=
  ((tendsto_hullIn x p l).eventually_le_const h).mono fun n => (div_le_iff₀ (p n)).1

theorem eventually_le_hull (l : 0 ≤ Λ) (h : c < hullIn k 𝒰 X κ Λ) : ∀ᶠ n in 𝒰, c * κ n ≤ (X n).hull k (Λ * κ n) :=
  ((tendsto_hullIn x p l).eventually_const_le h).mono fun n => (le_div_iff₀ (p n)).1

theorem hullIn_nonneg (l : 0 ≤ Λ) : 0 ≤ hullIn k 𝒰 X κ Λ := ge_of_tendsto (tendsto_hullIn x p l) ((x.hull_mem p l).mono fun _ h => h.1)

theorem hullIn_le (l : 0 ≤ Λ) : hullIn k 𝒰 X κ Λ ≤ Λ := le_of_tendsto (tendsto_hullIn x p l) ((x.hull_mem p l).mono fun _ h => h.2)

theorem hullIn_mono (l : 0 ≤ Λ) (h : Λ ≤ Λ') : hullIn k 𝒰 X κ Λ ≤ hullIn k 𝒰 X κ Λ' :=
  le_of_tendsto_of_tendsto' (tendsto_hullIn x p l) (tendsto_hullIn x p (l.trans h)) fun n => by have := p n; gcongr

theorem hullIn_le_add (l : 0 ≤ Λ) (h : Λ ≤ Λ') : hullIn k 𝒰 X κ Λ' ≤ hullIn k 𝒰 X κ Λ + (Λ' - Λ) :=
  le_of_tendsto_of_tendsto (tendsto_hullIn x p (l.trans h)) ((tendsto_hullIn x p l).add_const _) <| x.mono fun n x => by
    have := p n
    have := x.hull_le_add (Λ := Λ * κ n) (Λ' := Λ' * κ n) (by positivity) (by gcongr)
    simp only; rw [div_add' _ _ _ (p n).ne']; gcongr ?_ / _; linarith

theorem concaveOn_hullIn : ConcaveOn ℝ (Set.Ici 0) (hullIn k 𝒰 X κ) := by
  refine ⟨convex_Ici 0, fun u (hu : 0 ≤ u) v (hv : 0 ≤ v) a b ha hb e => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto' (((tendsto_hullIn x p hu).const_mul a).add ((tendsto_hullIn x p hv).const_mul b))
    (tendsto_hullIn x p (by positivity)) fun n => ?_
  have := p n
  have h := ((X n).concaveOn_hull k).2 (show 0 ≤ u * κ n by positivity) (show 0 ≤ v * κ n by positivity) ha hb e
  simp only [smul_eq_mul] at h
  rw [add_mul, mul_assoc, mul_assoc]; linear_combination h / κ n

theorem hullIn_mul_le (l : 0 ≤ Λ) (t1 : 1 ≤ t) : hullIn k 𝒰 X κ (t * Λ) ≤ t * hullIn k 𝒰 X κ Λ :=
  le_of_tendsto_of_tendsto' (tendsto_hullIn x p (by positivity)) ((tendsto_hullIn x p l).const_mul t) fun n => by
    have := p n
    rw [mul_assoc, ← mul_div_assoc]; gcongr ?_ / _; exact Sys.hull_mul_le (by positivity) t1

theorem hullIn_unit (c0 : 0 < c) (l : 0 ≤ Λ) : hullIn k 𝒰 X (fun n => c * κ n) Λ = hullIn k 𝒰 X κ (c * Λ) / c :=
  Tendsto.limUnder_eq <| ((tendsto_hullIn x p (by positivity)).div_const c).congr fun n => by rw [div_div]; ring_nf

variable [Complete Ω]

theorem hullIn_le_mul (r : k.Rich) (y : Systems k 𝒰 Y) (l : 0 ≤ Λ) : hullIn k 𝒰 X κ Λ ≤ hullIn k 𝒰 (X * Y) κ Λ :=
  le_of_tendsto_of_tendsto (tendsto_hullIn x p l) (tendsto_hullIn (x.mul y) p l) <| (x.and y).mono fun n h =>
    div_le_div_of_nonneg_right (Sys.hull_le_mul r h.1.source h.2 (mul_nonneg l (p n).le)) (p n).le

theorem hullIn_mul_le_of_size (r : k.Rich) (y : Systems k 𝒰 Y) (c0 : 0 ≤ c) (h : ∀ᶠ n in 𝒰, (Y n).size ≤ c * (Y n).rank) (l : 0 ≤ Λ) :
    hullIn k 𝒰 (X * Y) κ (c * Λ) ≤ c * hullIn k 𝒰 X κ Λ :=
  le_of_tendsto_of_tendsto (tendsto_hullIn (x.mul y) p (by positivity)) ((tendsto_hullIn x p l).const_mul c) <| by
    filter_upwards [x, y, h] with n x y h
    have := p n
    rw [mul_assoc, ← mul_div_assoc]; gcongr ?_ / _; exact hull_mul_le_of_size r x y h (by positivity)

theorem hullIn_sub_le (s : 0 < σ) (h : ∀ᶠ n in 𝒰, (K n).IsSub k (X n) ∧ σ * (X n).rank ≤ (K n).rank) (l : 0 ≤ Λ) (le : Λ ≤ Λ') :
    σ * (hullIn k 𝒰 K κ Λ' - hullIn k 𝒰 K κ Λ) ≤ hullIn k 𝒰 X κ Λ' - hullIn k 𝒰 X κ Λ := by
  have y := IsPart.systems ⟨σ, s, h⟩ x
  refine le_of_tendsto_of_tendsto (((tendsto_hullIn y p (l.trans le)).sub (tendsto_hullIn y p l)).const_mul σ)
    ((tendsto_hullIn x p (l.trans le)).sub (tendsto_hullIn x p l)) ?_
  filter_upwards [x, y, h] with n x y h
  have := p n
  have l' : 0 ≤ Λ * κ n := by positivity
  have le' : Λ * κ n ≤ Λ' * κ n := by gcongr
  have a := h.1.unnormalisedHull_sub_le x.source l' le'
  have b := mul_le_mul_of_nonneg_right h.2 (sub_nonneg.2 ((K n).hull_mono (k := k) l' le'))
  simp only [x.raw_eq_rank_mul_hull, y.raw_eq_rank_mul_hull] at a
  rw [← sub_div, ← sub_div, ← mul_div_assoc]; gcongr ?_ / _
  exact le_of_mul_le_mul_left (by linarith) x.pos

end

@[simp] theorem hullIn_zero : hullIn k 𝒰 X κ 0 = 0 := Tendsto.limUnder_eq (by simp)

theorem hullIn_congr (h : ∀ᶠ n in 𝒰, X n = Y n) : hullIn k 𝒰 X κ Λ = hullIn k 𝒰 Y κ Λ := by
  unfold hullIn limUnder; rw [Filter.map_congr (h.mono fun n e => by rw [e])]

end Grand.Count
