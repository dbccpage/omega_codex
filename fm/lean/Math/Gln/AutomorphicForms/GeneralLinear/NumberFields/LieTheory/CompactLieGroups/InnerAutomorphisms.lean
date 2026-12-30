import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Function Module Real
open GaussianFoundations.Lie (IsLie Exp Ad diff dmap)

noncomputable section
namespace GeneralLinearForms.Unique
namespace InnerP
variable {G : Cpt} [IsLie G] {r : ℕ}

theorem Ad_back {Z X Y : CompactLieAlgebra G} {θ : ℝ} (a : ⁅Z, X⁆ = θ • Y) (b : ⁅Z, Y⁆ = -θ • X) : Ad (Exp Z) (cos θ • X - sin θ • Y) = X := by
  let D : CompactLieAlgebra G →L[ℝ] CompactLieAlgebra G := diff Ad Z
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • D) (cos (t * θ) • X - sin (t * θ) • Y)) 0 t := by
    have m : HasDerivAt (fun t : ℝ => t * θ) θ t := by simpa using (hasDerivAt_id t).mul_const θ
    convert (hasDerivAt_exp_smul_const D t).clm_apply ((m.cos.smul_const X).fun_sub (m.sin.smul_const Y)) using 1
    rw [mul_apply_eq_comp, ← map_add]
    simp only [D, GaussianFoundations.Lie.diff_Ad_apply, lie_sub, lie_smul, a, b]
    rw [← map_zero (NormedSpace.exp (t • D))]; congr 1; module
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
  rw [GaussianFoundations.Lie.map_Exp GaussianFoundations.Lie.continuous_Ad]
  simpa using this
theorem Ad_rot {Z X Y : CompactLieAlgebra G} {θ : ℝ} (a : ⁅Z, X⁆ = θ • Y) (b : ⁅Z, Y⁆ = -θ • X) : Ad (Exp Z) X = cos θ • X + sin θ • Y := by
  have := congrArg (Ad (Exp Z)) (Ad_back (Z := -Z) (θ := -θ) (X := X) (Y := Y) (by rw [neg_lie, a, neg_smul]) (by rw [neg_lie, b, ← neg_smul]))
  rw [GaussianFoundations.Lie.Exp_neg, GaussianFoundations.Lie.Ad_Ad_inv] at this
  simpa using this.symm
variable {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G} {H : RealCoordinateSpace₂ r}
theorem Ad_root {c X Y} (h : Root j c X Y) (Z) : Ad (Exp (j Z)) X = cos (c Z) • X + sin (c Z) • Y ∧ Ad (Exp (j Z)) Y = cos (c Z) • Y - sin (c Z) • X :=
  ⟨Ad_rot (h Z).1 (h Z).2, by
    rw [Ad_rot (Y := -X) (θ := c Z) (by rw [(h Z).2, smul_neg, neg_smul]) (by rw [lie_neg, (h Z).1, neg_smul]), smul_neg, sub_eq_add_neg]⟩
theorem Ad_torus (t : Torus j) (Z Z') : Ad (Exp (j Z)) (j Z') = j Z' := by simpa using GaussianFoundations.Lie.lie_eq_zero_iff.1 (t.lie Z Z') 1

theorem ext (P : Pin j H) (b : CompactLieAlgebra G →ₗ⁅ℝ⁆ CompactLieAlgebra G) (g : G) (t : ∀ Z, b (j Z) = Ad g (j Z)) (x : ∀ i, b (P.X i) = Ad g (P.X i) ∧ b (P.Y i) = Ad g (P.Y i)) (W) :
    b W = Ad g W := by
  let S : LieSubalgebra ℝ (CompactLieAlgebra G) := ⟨LinearMap.eqLocus b.toLinearMap (Ad g).toLinearMap, fun {u v} (p : b u = Ad g u) (q : b v = Ad g v) =>
    show b _ = Ad g _ by rw [b.map_lie, GaussianFoundations.Lie.Ad_lie, p, q]⟩
  have : ⊤ ≤ S := by
    rw [← P.span, LieSubalgebra.lieSpan_le]
    rintro _ ((⟨Z, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [t Z, (x i).1, (x i).2]
  exact this (LieSubalgebra.mem_top W)

theorem exists_values {l : ℕ} {a : Fin l → RealWeightSpace r} (i : LinearIndependent ℝ a) (θ : Fin l → ℝ) : ∃ Z, ∀ k, a k Z = θ k := by
  obtain ⟨g, e⟩ := (Finsupp.linearCombination ℝ a).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  obtain ⟨Z, z⟩ := (evalEquiv ℝ (RealCoordinateSpace₂ r)).surjective (Finsupp.linearCombination ℝ θ ∘ₗ g)
  refine ⟨Z, fun k => ?_⟩
  have p := LinearMap.congr_fun e (Finsupp.single k 1)
  have q := LinearMap.congr_fun z (a k)
  simp at p q
  rw [q, p]; simp

theorem h_ne (P : Pin j H) (i) : j (P.h i) ≠ 0 := fun e => (P.pos i).2.ne' (by rw [P.reg.1.1 (e.trans j.map_zero.symm), map_zero])

theorem alg (P : Pin j H) (b : CompactLieAlgebra G →ₗ⁅ℝ⁆ CompactLieAlgebra G) (t : ∀ Z, b (j Z) = j Z) : ∃ Z, ∀ W, b W = Ad (Exp (j Z)) W := by
  have this (i) : ∃ θ : ℝ, b (P.X i) = cos θ • P.X i + sin θ • P.Y i ∧ b (P.Y i) = cos θ • P.Y i - sin θ • P.X i := by
    obtain ⟨p, q, x, y⟩ := P.line i (b (P.X i)) (b (P.Y i)) fun Z => by
      rw [← t, ← b.map_lie, ← b.map_lie, (P.root i Z).1, (P.root i Z).2, map_smul, map_smul]; exact ⟨rfl, rfl⟩
    have c := (P.cross i i).2
    rw [ite_eq_left rfl] at c
    have e : (p ^ 2 + q ^ 2) • j (P.h i) = (1 : ℝ) • j (P.h i) := by
      conv_rhs => rw [← t, ← c, map_sub, b.map_lie, b.map_lie, x, y]
      rw [← c]
      simp only [add_lie, lie_add, sub_lie, lie_sub, lie_smul, smul_lie, lie_self]
      module
    have e := smul_left_injective ℝ (h_ne P i) e
    obtain ⟨θ, k⟩ := (Complex.norm_eq_one_iff ⟨p, q⟩).1 (by rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [e, sqrt_one])
    have k1 : cos θ = p := by simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re k
    have k2 : sin θ = q := by simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im k
    exact ⟨θ, by rw [k1, k2]; exact ⟨x, y⟩⟩
  choose θ h using this
  obtain ⟨Z, z⟩ := exists_values P.indep θ
  exact ⟨Z, ext P b _ (fun Z' => by rw [t, Ad_torus P.reg.1]) fun i => by
    rw [(Ad_root (P.root i) Z).1, (Ad_root (P.root i) Z).2, z]; exact h i⟩

theorem exists_gen (h18 : St_mono) (a : ∀ Z Z', ⁅j Z, j Z'⁆ = 0) : ∃ Z₀, ∀ Z, Exp (j Z) ∈ closure (Set.range fun n : ℕ => Exp (j Z₀) ^ n) := by
  obtain ⟨_, ⟨Z₀, rfl⟩, h⟩ := h18 G j.range 1 (by rintro _ ⟨Z, rfl⟩; exact ⟨by simp, by rintro _ ⟨Z', rfl⟩; exact a Z Z'⟩)
  exact ⟨Z₀, fun Z => by simpa using h 1 one_pos _ ⟨Z, rfl⟩⟩
end InnerP

open InnerP in
theorem s_inner (h18 : St_mono) (h19 : St_roots) (h20 : St_pin) : St_inner := by
  refine ⟨fun G _ r j H P => ⟨fun Z h => ContinuousLinearMap.ext fun W => (ext P LieHom.id _ (fun Z' => (Ad_torus P.reg.1 Z Z').symm) (fun i => ?_) W).symm, alg P⟩,
    fun G _ _ b h => ?_⟩
  · have k1 : cos (P.a i Z) = 1 := by simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re (h i)
    have k2 : sin (P.a i Z) = 0 := by simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im (h i)
    rw [(Ad_root (P.root i) Z).1, (Ad_root (P.root i) Z).2, k1, k2]; simp
  obtain ⟨r, j, H, g⟩ := (h19 G).1
  obtain ⟨d, ρ, i⟩ := exists_faithful G
  obtain ⟨P, -⟩ := h20 G r d j H ρ i g
  obtain ⟨Z₀, z⟩ := exists_gen h18 g.1.lie
  obtain ⟨y, e⟩ := isConj_iff.1 (h (Exp (j Z₀)))
  let f : G →* G := (MulAut.conj y⁻¹).toMonoidHom.comp b.toMonoidHom
  have v (u) : f u = y⁻¹ * b u * y := by simp [f]
  have c : Continuous f := by rw [funext v]; fun_prop
  have x : f (Exp (j Z₀)) = Exp (j Z₀) := by rw [v, ← e]; group
  obtain ⟨Z, w⟩ := alg P (dmap f c) fun Z => (GaussianFoundations.Lie.differential_eq_iff f c).2 fun t => by
    rw [← map_smul]
    exact closure_minimal (t := {u | f u = u}) (by rintro _ ⟨n, rfl⟩; exact (map_pow f _ n).trans (by rw [x])) (isClosed_eq c continuous_id) (z _)
  have t : f.eqLocus (MulAut.conj (Exp (j Z))).toMonoidHom = ⊤ := GaussianFoundations.Lie.eq_top_of_Exp_mem fun W =>
    show f _ = _ * _ * _ by rw [← GaussianFoundations.Lie.Exp_differential f c, w, GaussianFoundations.Lie.Exp_Ad]
  refine ⟨y * Exp (j Z), fun u => ?_⟩
  have : f u = Exp (j Z) * u * (Exp (j Z))⁻¹ := t.ge (Subgroup.mem_top u)
  rw [v] at this
  calc b u = y * (y⁻¹ * b u * y) * y⁻¹ := by group
    _ = _ := by rw [this]; group

end GeneralLinearForms.Unique
