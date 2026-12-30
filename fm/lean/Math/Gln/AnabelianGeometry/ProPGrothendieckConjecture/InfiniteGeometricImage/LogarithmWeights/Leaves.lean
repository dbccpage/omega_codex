import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements

noncomputable section
namespace ProPGrothendieck.SO.P
open ProPGrothendieck.VirtuallySolubleAction
theorem exists_inverse_mem_Ch {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {t : V →* ℂ_[p]} (h : t ∈ FiniteOrderCharacters₂ p V) : ∃ s ∈ FiniteOrderCharacters₂ p V, t * s = 1 ∧ ∀ y, t y = 1 → s y = 1 :=
  ⟨⟨⟨fun y => (t y)⁻¹, by simp⟩, fun a b => by simp [mul_comm]⟩, IsLocallyConstant.comp h (·⁻¹), MonoidHom.ext fun y => mul_inv_cancel₀ ((Group.isUnit y).map t).ne_zero, fun y e => by simp [e]⟩
theorem jumpAlongLeaf_of_twoLeafPointsFirstGood (fc : TwoLeafPointsFirstGood) (ba : GradedBasesMoments) (kw : FlagInBasis) (l2 : L2) : JumpAlongLeaf := by
  intro p _ Q _ _ _ _ _ _ g a b G p2 pp sf i1 i2 E _ _ _ _ κ c sm θ d U su op α β x A a0 pn K k1 k2 k3 m z sg nw lw t ht s hs xs t1 go
  have ts : t * s ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.mul ht hs
  obtain ⟨r, B⟩ := ba p Q g a b G p2 pp sf i1 i2 E κ c sm θ d U su op α β x A a0 pn
  obtain ⟨N, W⟩ := kw p Q g a b G p2 pp sf i1 i2 E κ c sm θ d U su op α β x A a0 pn K k1 k2 k3
  obtain ⟨e, μ, M, w, n, b1, b2, b3, b4⟩ := B t ht
  obtain ⟨e', μ', M', w', n', c1, c2, c3, c4⟩ := B _ ts
  obtain ⟨Ω, _, _, j, j', u, j0, j1, iw, f⟩ := l2 p Q g a b G p2 pp sf i1 i2 E κ c sm θ d U su op α β x A a0 pn K k1 k2 k3 t ht s hs xs r e e' μ μ' M M' b1 c1
  obtain ⟨v, v1, v2⟩ := fc _ α β r a0 Ω j j' μ μ' M M' u m N _ _ _ sg j0 j1 ((W t ht m).2 r e μ M z b1 (lw t ht) nw) ((W _ ts m).2 r e' μ' M' z c1 (lw _ ts) nw) iw f fun n => by
    obtain ⟨S, s1, s2⟩ := go n
    have R := (Fintype.range_linearCombination _ e).trans (b1.2.1.trans s2.symm)
    refine ⟨S.comap (Fintype.linearCombination _ e), disjoint_iff.2 (by rw [← Submodule.comap_inf, s1]; exact LinearMap.ker_eq_bot.2 b1.1.fintypeLinearCombination_injective), codisjoint_iff.2 (top_unique fun x _ => ?_)⟩
    obtain ⟨y, y1, z, z1, y2⟩ := Submodule.mem_sup.1 (R.le ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := R.ge (Submodule.mem_sup_left y1)
    exact Submodule.mem_sup.2 ⟨y, y1, x - y, by rwa [Submodule.mem_comap, map_sub, ← y2, add_sub_cancel_left], add_sub_cancel ..⟩
  obtain rfl := b2.2 t1
  have q (i) : tj θ w' i t = tj θ w i t := by simp only [tj, if_neg t1]
  refine ⟨w', v + n', fun o z => c2.1 (by omega) o, by rw [q, c3, b3, v1], ?_⟩
  rw [q]; push_cast at b4 ⊢
  linear_combination c4 + v2 - b4
theorem false_of_moments_eq {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {θ : MulAut Q →₀ ℂ_[p]} {α β e e' : ℂ_[p]} {U : Subgroup Q} {t : U →* ℂ_[p]} {c : ℕ} (g : HasWeightSigns α β) (t1 : t ≠ 1) (c0 : c ≠ 0)
    (h : ∀ j ≤ 2, tj θ e j t = tj θ e j (1 : U →* _)) (h1 : tj θ e' 1 (1 : U →* _) = tj θ e' 1 t) (h2 : tj θ e' 2 (1 : U →* _) + 2 * α * β * c = tj θ e' 2 t) : False := by
  obtain ⟨φ, a, b⟩ := g
  have k1 := h 1 one_le_two
  have k2 := h 2 le_rfl
  obtain rfl : e = e' := by simp only [tj, if_neg t1, if_true, pow_one] at k1 h1; linear_combination k1 + h1
  have : 2 * α * β * c = 0 := by linear_combination h2 + k2
  simp only [mul_eq_zero, Nat.cast_eq_zero, c0, or_false, OfNat.ofNat_ne_zero, false_or] at this
  rcases this with rfl | rfl
  · exact a.ne φ.map_zero
  · exact b.elim (·.ne' φ.map_zero) (·.1.ne φ.map_zero)
theorem noPlaneConstantMoments_of_jumpAlongLeaf (lj : JumpAlongLeaf) (kw : FlagInBasis) (gp : ExistsComplementedPoint) : NoPlaneConstantMoments := by
  intro p _ Q _ _ _ _ _ _ g a b G p2 pp sf i1 i2 E _ _ _ _ κ c sm θ d U su op α β x A a0 pn K k1 k2 k3 m e wk nw h sg
  obtain ⟨N, W⟩ := kw p Q g a b G p2 pp sf i1 i2 E κ c sm θ d U su op α β x A a0 pn K k1 k2 k3
  obtain ⟨t, ht, t1, xt, go⟩ := gp p Q g a b G p2 pp sf i1 i2 E κ c sm θ d U su op α β x A a0 pn K k1 k2 k3
  obtain ⟨s, hs, o, st⟩ := exists_inverse_mem_Ch ht
  obtain ⟨w, n, n0, h1, h2⟩ := lj p Q g a b G p2 pp sf i1 i2 E κ c sm θ d U su op α β x A a0 pn K k1 k2 k3 m 0 sg (fun q => .inr (nw q)) (fun t ht => (W t ht _).1 wk) t ht s hs (fun y q => st y (xt y q)) t1 go
  rw [o] at h1 h2
  exact false_of_moments_eq sg t1 (n0 o) (fun j l => h j l t ht) h1 h2
end ProPGrothendieck.SO.P
