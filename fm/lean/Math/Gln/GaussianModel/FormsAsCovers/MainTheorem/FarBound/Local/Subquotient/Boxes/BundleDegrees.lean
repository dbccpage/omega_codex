import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.CornerLattices

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃.Stage
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Diagonal Boxes
open Filter (atTop eventually_ge_atTop)

variable {P P₀ I J α σ K Ψ : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {H b E : P → ℝ} {l : Filter I} {A : I → Native X} {L : ∀ i, (A i).Limit}
  {W : Bool → ∀ i, (P → ℝ) → (L i).host.Sub} {F : I → P → ℝ} (s : Stage J B H l L W F)

variable (b) in
structure IsLower (a : P → ℝ) : Prop where
  first : IsConvex b ∧ IsLarge b
  rest : IsConvex (a - b) ∧ IsLarge (a - b)

abbrev lower (b) (h : IsLower b s.b) : Stage J B H l L W F := { s with
  b, u := s.u + (s.b - b), first := h.first
  slow := ⟨isConvex_add₂ s.slow.1 h.rest.1, add_nonneg s.slow.2 h.rest.2.nonneg⟩
  above i := ⟨isConvex_congr (isConvex_add₂ (s.above i).1 h.rest.1), (s.above i).2⟩
  degree i := (s.degree i).trans (by module)
  size x p := (s.size x p).imp fun _ k => k.mono fun _ => le_of_eq_of_le (by congr 2; module) }

variable [∀ i, Faithful (L i)] [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Fintype α] [DecidableEq α] {V : Boxes.Surface K Ψ P₀} {f : P₀ → ℝ} (π : Boxes.Link V X) (Y : σ → Boxes.Cross V f)

set_option maxHeartbeats 1000000 in
theorem exists_designs {G t a} (x0 : 0 ≤ a / t) (slow : IsConvex H ∧ 0 ≤ H) (large : IsLarge s.u) (ends : IsConvex E ∧ 0 ≤ E) (flat : G ∈ V.cone ∧ -G ∈ V.cone) (big : ∃ D ∈ V.cone, 0 < V.dot D D)
    (fits : ∀ x : Block α → ℝ, (∀ k, 0 < x k) → ∃ D₀ : V.Offset, ∀ (n : ℕ) k, ∃ u, D₀.Fits (fun D => X.vol (x k • s.b + n • E + π.pull D)) u)
    (order : s.κ ∈ Set.Icc 0 s.β) (cofinal : ∀ D ∈ V.cone, ∃ k : ℕ, E + π.pull D ≤ k • (s.β - s.κ)) (poles : ∀ j, ∃ k : ℕ, s.β ≤ E + π.pull G + k • π.pull (Y j).A)
    (inside : ∃ c : ℝ, ∀ j, s.κ ≤ c • π.pull ((Y j).U ⊓ (Y j).z)) (room : ∀ j, Room s.β s.κ (π.pull (Y j).A) ∧ ∀ i, Room (F i + s.O i) (s.N i • s.κ) (π.pull (Y j).A)) :
    ∃ (D₀ : _) (c area : ℝ) (D : ∀ j, Design (Block α) D₀ π (Y j)), ∀ j, s.Suits t a c area (D j) := by
  have pos {D} (p : 0 ≤ D) : 0 ≤ π.pull D := (map_zero π.pull).ge.trans (π.mono p)
  have b0 := s.first.2.nonneg; have β0 := sub_nonneg.2 order.2
  have level (k : Block α) : 0 ≤ k.level * a / t := mul_div_assoc (k.level : ℝ) a t ▸ mul_nonneg k.level.cast_nonneg x0
  have row (k : Block α) := isConvex_add₂ s.slow.1 (isConvex_smul slow.1 _ (level k))
  obtain ⟨M, M0, gap, rows⟩ := ((eventually_ge_atTop 0).and ((IsLarge.eventually_le s.first.2 (isConvex_smul slow.1 _ x0)).and
    (Filter.eventually_all.2 fun k => IsLarge.eventually_le s.first.2 (row k)))).exists
  let x (k : Block α) := if k = .top then M + M else M
  have mem k : x k ∈ Set.Icc M (M + M) := by unfold x; split <;> simpa
  have x0 k := M0.trans (mem k).1
  obtain ⟨D₀, fits⟩ := fits (1 + x ·) fun k => by linarith [x0 k]
  choose u fits using fits
  obtain ⟨⟨c₁, first⟩, ⟨c₂, second⟩, D, cone, square⟩ := And.intro (cofinal G flat.1) (And.intro inside big)
  obtain ⟨k, third⟩ := cofinal D cone
  obtain ⟨c, ⟨⟨l₁, l₂⟩, l₃⟩, top⟩ := ((((eventually_ge_atTop (c₁ : ℝ)).and (eventually_ge_atTop c₂)).and (eventually_ge_atTop (k : ℝ))).and
    (IsLarge.eventually_le large (isConvex_smul s.first.1 (1 + (M + M))))).exists
  obtain ⟨area, size⟩ := s.size 0 le_rfl
  have c0 := c₁.cast_nonneg.trans l₁
  have below {y} (l : y ≤ 1 + (M + M)) : y • s.b ≤ c • s.u := (smul_le_smul_of_nonneg_right l b0).trans top
  have fast {k : ℕ} (l : k ≤ c) : k • (s.β - s.κ) ≤ c • (s.β - s.κ) := (Nat.cast_smul_eq_nsmul ℝ ..).ge.trans (smul_le_smul_of_nonneg_right l β0)
  refine ⟨D₀, c, Fintype.card (Block α) * (c ^ d * area / (V.dot D D / 2)), fun j => ⟨fun k => s.u + (k.level * a / t) • H, (x · • s.b), s.b, s.β, E, s.κ, G, u, c, ⟨s.first.1, b0⟩,
    fun k => ⟨row k, isConvex_smul s.first.1 _ (x0 k), add_nonneg s.slow.2 (smul_nonneg (level k) slow.2), (rows k).trans (smul_le_smul_of_nonneg_right (mem k).1 b0)⟩, ends.1,
    fun {n} _ k => by simpa only [add_smul, one_smul, add_assoc] using fits n k, ⟨0, by simpa using flat.1, by simpa using flat.2⟩, (room j).1, ⟨order.2, ?_⟩,
    fun k p _ => ⟨((below (by linarith [(mem k).2])).trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (smul_nonneg (level k) slow.2)) c0)) p,
      le_add_of_nonneg_of_le (order.1.trans order.2 p) (first.trans (fast l₁) p), (second j).trans (smul_le_smul_of_nonneg_right l₂ (pos (le_inf (Y j).U_nonneg (Y j).z_nonneg))) p⟩⟩,
    fun j => ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun k ne => by simpa [x, ne, add_smul] using gap, (room j).2, size.mono fun i size => ?_⟩⟩
  · obtain ⟨⟨a, x⟩, b, y⟩ := And.intro (poles j) (cofinal _ (Y j).mem)
    exact ⟨a + b, x.trans (add_le_add le_rfl (nsmul_le_nsmul_left (pos (Y j).nonneg) (a.le_add_right b))),
      (le_of_add_le_of_nonneg_right y ends.2).trans (nsmul_le_nsmul_left β0 (b.le_add_left a))⟩
  simp only [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => (le_div_iff₀ (half_pos square)).2 ?_).trans_eq (nsmul_eq_mul ..)
  have ρ0 := (s.free i).pos; have whole := isConvex_add₂ s.first.1 (isConvex_add₂ (isConvex_add₂ s.slow.1 (isConvex_smul slow.1 0 le_rfl)) (isConvex_nsmul (room j).1.1.1 (s.N i)))
  have key := ((fits (s.N i) k).2 _ (nsmul_mem cone (s.N i))).1.trans (Free.vol_mono X (isConvex_add₂ (isConvex_add₂ (isConvex_smul s.first.1 _ (by linarith [x0 k])) (isConvex_nsmul ends.1 _))
    (π.convex (nsmul_mem cone _))) (isConvex_smul whole c c0) (le_of_eq_of_le (by rw [map_nsmul]; module) ((add_le_add (smul_nonneg c0 b0) (add_le_add (below (y := 1 + x k) (by linarith [(mem k).2]))
      (nsmul_le_nsmul_right ((third.trans (fast l₃)).trans (smul_le_smul_of_nonneg_left (sub_le_self _ order.1) c0)) (s.N i)))).trans_eq (by module))))
  grw [← size, mul_left_comm (c ^ d), ← X.vol_smul whole c0, ← key]
  exact le_of_eq (by simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul _ (_ : ℝ)]; ring)

theorem room_of {Z F κ A : P → ℝ} {m ν : ℝ} (cv : IsConvex Z ∧ IsConvex F ∧ IsConvex A) (less : IsConvex (Z - κ)) (ν0 : 0 < ν) (ample : IsConvex (Z - ν • A)) (apart : A ⊓ κ = 0)
    (two : 2 ≤ m) : Room (m • Z + F) κ A := by
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt one_pos (m + ν⁻¹)
  have rest := isConvex_add₂ (isConvex_add₂ (isConvex_smul cv.2.1 (1 - θ) (by linarith [mul_le_mul_of_nonneg_right two θ0.le, mul_pos (inv_pos.2 ν0) θ0])) (isConvex_smul ample (ν⁻¹ * θ)))
    (isConvex_smul cv.1 (m - 1 - (m + ν⁻¹) * θ) (by linarith))
  exact ⟨⟨isConvex_add₂ (isConvex_smul cv.1 m) cv.2.1, cv.2.2⟩, apart, θ, θ0, isConvex_congr (isConvex_add₂ rest cv.1) (by match_scalars <;> field_simp <;> ring),
    isConvex_congr (isConvex_add₂ rest less) (by match_scalars <;> field_simp <;> ring)⟩

end FormsAsCovers.Summit.Far.Subquotient₃.Stage
