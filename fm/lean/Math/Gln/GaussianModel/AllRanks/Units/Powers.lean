import Gln.GaussianModel.AllRanks.Units.SmoothCells

noncomputable section

namespace Grand.Lens
open GaussianFoundations GaussianFoundations.Galois Filter Topology Maass Jets

variable {n : ℕ} [NeZero n] {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Curve Ω (FarGroup n) P}
  {v : C.Var} {φ : Base.Flow v} (h : Lens φ) {σ τ : Test (Fin n) ℝ} {β β' : Profile (FarGroup n)} {ε : ℝ}

theorem exists_pow {Ω : Lin} [Tensor Ω] (x y : Auto Ω) (l : ℕ) : ∃ X Y, matrixClass X = matrixClass x ^ l ∧ matrixClass Y = matrixClass y ^ l ∧ matrixClass (X * Y) = matrixClass (x * y) ^ l := by
  induction l with
  | zero => exact ⟨1, 1, by simp⟩
  | succ l h =>
    obtain ⟨X, Y, a, b, c⟩ := h
    obtain ⟨S, cS, oX, oY⟩ := Site.exists_large ((eventually_on X.1.graph).and (eventually_on Y.1.graph))
    obtain ⟨R, cR, ox, oy⟩ := Site.exists_large ((eventually_on x.1.graph).and (eventually_on y.1.graph))
    obtain ⟨g, d⟩ := Site.exists_disjoint cR cS
    have i {A B : Auto Ω} (a : On S A.1.graph) (b : On R B.1.graph) : Indep A.1.graph (Auto.copy g B).1.graph := Auto.graph_copy g B ▸ On.indep a (On.image b g) d
    refine ⟨X * Auto.copy g x, Y * Auto.copy g y, by rw [matrixClass_mul_of_indep (i oX ox), matrixClass_copy, a, pow_succ], by rw [matrixClass_mul_of_indep (i oY oy), matrixClass_copy, b, pow_succ], ?_⟩
    rw [(Auto.commute (i oY ox)).symm.mul_mul_mul_comm, ← map_mul, matrixClass_mul_of_indep (i (Auto.mul_mem oX oY) (Auto.mul_mem ox oy)), matrixClass_copy, c, pow_succ]

variable (v σ β β') in
structure Acts (T : Frame Ω (FarGroup n) P) (δ : ℝ) (F m m' : Auto Ω) : Prop where
  width : T.width = 1
  top : T.K 0 = ⊤
  dom : v.dom T F.1.graph
  div : HasDiv v v.base (fun g => σ (shift.symm g)) F.1.graph δ δ
  const : v.const m.1.graph
  const' : v.const m'.1.graph
  near : dist m.1.graph (v.reduce T (β.about v.base) F.1.graph) ≤ δ
  near' : dist m'.1.graph (v.reduce T (β'.about v.base) F.1.graph) ≤ δ

theorem powers (f : φ.Pointed) (compact : HasCompactSupport σ) (zero : ∫ x, σ x = 0) (b : Jets.Apart β σ) (b' : Jets.Apart β' σ)
    (e : ∀ x, τ x = (∫ u, σ (u + x) * β (shift u)) - ∫ u, σ (u + x) * β' (shift u)) (c : ℝ) (p : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ a : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ T in h.bases c, ∀ F m m', Acts v σ β β' T δ F m m' →
      disc ((matrixClass (m ^ a * (m' ^ a)⁻¹) ^ l).map (h.flowed (a * l : ℝ)⁻¹)) (h.ρ τ) ≤ ε := by
  choose conv val _ using fun β : Profile (FarGroup n) =>
    Test.exists_convolve σ (β.continuous.comp shift.continuous) (β.hasCompactSupport.comp_homeomorph shift) fun _ => β.nonneg _
  obtain rfl : τ = conv β - conv β' := Test.ext fun x => by rw [e, Test.sub_apply, val, val]; rfl
  have q : 0 < ε / 4 := by positivity
  obtain ⟨s, Θ⟩ := h.thetas.theta compact zero
  filter_upwards [h.ρ.disc_pow_le b.mass (val β) q, h.ρ.disc_pow_le b'.mass (val β') q, eventually_gt_atTop 0] with l law law' pos
  have t := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < (l : ℝ) by positivity))
  filter_upwards [t.eventually (h.cross f h.takes (h.thetas.isCell b _) (h.thetas.isCell b' _) (h.thetas.plenty h.free) (Θ (l : ℝ)⁻¹ (by positivity)).choose_spec c one_pos
    (show 0 < ε / 4 / l by positivity)), eventually_gt_atTop 0] with a main pa
  obtain ⟨θ, main, z⟩ := (main.and eventually_mem_nhdsWithin).exists
  filter_upwards [small (a * ·) 0 (ε := θ) z] with δ le
  rw [zero_add] at le
  filter_upwards [main, (eventually_sSup.2 fun _ h => h.1 : ∀ᶠ T in h.bases c, T ∈ v.frames)] with T main mem F m m' k
  have near {β : Profile (FarGroup n)} {m : Auto Ω} (b : Jets.Apart β σ) (d : dist m.1.graph (v.reduce T (β.about v.base) F.1.graph) ≤ δ) :
      dist (m ^ a).1.graph (v.reduce T (β.about v.base) (F ^ a).1.graph) ≤ θ :=
    (Jets.dist_pow (Fills.spec ⟨mem, by simp [b.mass, k.width], k.top⟩) k.dom m a).trans ((mul_le_mul_of_nonneg_left d a.cast_nonneg).trans le)
  obtain ⟨x, y, e, mix, mix'⟩ := main _ _ _ (Auto.pow_mem k.dom a) (by convert (k.div.pow a).mono le le using 1; ext; simp [mul_assoc, pos.ne'])
    (Auto.pow_mem k.const a) (Auto.pow_mem k.const' a) (near b k.near) (near b' k.near')
  rw [InvertibleMatrixClass.map_pow _ (InvertibleMatrixClass.over_matrixClass_iff.2 (Auto.mul_mem (Auto.pow_mem k.const a) (Auto.inv_mem (Auto.pow_mem k.const' a)))), show InvertibleMatrixClass.map (h.flowed (a * l : ℝ)⁻¹) _ = _ from e]
  obtain ⟨X, Y, eX, eY, e⟩ := exists_pow x y⁻¹ l
  rw [← e, h.ρ.sub, div_eq_mul_inv]
  grw [disc_comp, eX, eY, matrixClass_inv, inv_pow, disc_inv, law _ _ mix, law' _ _ mix', mul_div_cancel₀ _ (by positivity)]; linarith

end Grand.Lens
