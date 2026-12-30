import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.PlaneShiftStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.OperatorMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Leaves

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P
open ProPGrothendieck.HyperbolicCurves (lg lw)
theorem Uc_mul₂ {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {x : Q → ℂ_[p]} {t s : U →* ℂ_[p]} {u : MulAut Q} (hs : s ∈ FiniteOrderCharacters₂ p U) (xs : ∀ y : U, x y = 0 → s y = 1) (h : IsUnipotentOnCoset x t u) : IsUnipotentOnCoset x (t * s) u := by
  obtain ⟨u', N, h1, h2⟩ := h
  exact ⟨u', N, h1, fun s' hs' xs' c hc => h2 (s * s') (IsLocallyConstant.mul hs hs') (fun y q => by rw [MonoidHom.mul_apply, xs y q, xs' y q, one_mul]) c (by rwa [← mul_assoc])⟩
theorem noOneRootShiftedPlane_of_innerErrorsAffine (fp : RationalLineTwoLeafPoints) (ia : InnerErrorsAffine) (ra : BoundedCoefficientsPlaneShift) (l2 : P.L2) : NoOneRootShiftedPlane := by
  classical
  have ba : P.GradedBasesMoments := ba_holds₂
  have kw : P.FlagInBasis := kw_holds₂
  have ot : P.MomentDifferencesInfiniteSupport := auxiliary_reduction_of nodalCurveReduction_holds₇
  have i : P.InnerMapsOnPlane := in_of nodalCurveReduction_holds₇ (ev_of nodalCurveReduction_holds₇)
  intro p _ Q _ _ _ _ _ _ g a b G p2 pp sf i1 i2 E _ _ _ _ κ c sm θ d U su op α β x A a0 ps le xz H
  have su' (v : MulAut Q) (hv : v ∈ κ.range) (γ : ℂ_[p]) : ∀ k ∈ θ.support ∪ (Finsupp.single v γ).support, k ∈ κ.range := fun k h =>
    (Finset.mem_union.1 h).elim (fun h => su k (Finset.mem_union_left _ h)) fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ hv
  have L : ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → s y = 1) → t ≠ 1 → ∃ (e : ℂ_[p]) (c : ℕ), (t * s = 1 → c ≠ 0) ∧ tj θ e 1 (t * s) = tj θ e 1 t ∧ tj θ e 2 (t * s) + 2 * α * β * c = tj θ e 2 t := by
    intro t ht s hs xs t1
    obtain ⟨v, hv, γ, pn, wk, uc, sh⟩ := H t ht
    have ts : t * s ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.mul ht hs
    obtain ⟨k1, k2, k3, -, go, -⟩ := i p Q g a b G p2 pp sf i1 i2 E κ c sm θ _ U (su' v hv γ) op α β x A a0 pn le _ rfl
    obtain ⟨z, az, lw⟩ := ia p Q g a b G p2 pp sf i1 i2 E κ c sm θ _ U (su' v hv γ) op α β x A a0 pn le 1 wk
    obtain ⟨r, B⟩ := ba p Q g a b G p2 pp sf i1 i2 E κ c sm θ _ U (su' v hv γ) op α β x A a0 pn
    obtain ⟨N, W⟩ := kw p Q g a b G p2 pp sf i1 i2 E κ c sm θ _ U (su' v hv γ) op α β x A a0 pn _ k1 k2 k3
    have R := ra p Q g a b G p2 pp sf i1 i2 E κ c sm θ _ U (su' v hv γ) op α β x A a0 pn _ k1 k2 k3 xz
    obtain ⟨e, μ, M, w, n, b1, b2, b3, b4⟩ := B t ht
    obtain ⟨e', μ', M', w', n', c1, c2, c3, c4⟩ := B _ ts
    obtain ⟨Ω, _, _, j, j', u, j0, j1, iw, f⟩ := l2 p Q g a b G p2 pp sf i1 i2 E κ c sm θ _ U (su' v hv γ) op α β x A a0 pn _ k1 k2 k3 t ht s hs xs r e e' μ μ' M M' b1 c1
    obtain ⟨r1, r2⟩ := R t ht v γ rfl uc sh r e μ M b1
    obtain ⟨-, r3⟩ := R _ ts v γ rfl (Uc_mul₂ hs xs uc) sh r e' μ' M' c1
    have F1 := (W t ht 0).2 r e μ M z b1 (lw t ht) fun _ => .inl rfl
    have F2 := (W _ ts 0).2 r e' μ' M' z c1 (lw _ ts) fun _ => .inl rfl
    rw [pow_zero, one_smul] at F1 F2
    obtain ⟨q, v1, v2⟩ := fp _ α β r a0 Ω j j' μ μ' M M' u N z _ _ ps j0 j1 F1 F2 az r1 (fun n => ⟨r2 n, r3 n⟩) iw f fun n => by
      obtain ⟨S, s1, s2⟩ := go t ht t1 n
      have R := (Fintype.range_linearCombination _ e).trans (b1.2.1.trans s2.symm)
      refine ⟨S.comap (Fintype.linearCombination _ e), disjoint_iff.2 (by rw [← Submodule.comap_inf, s1]; exact LinearMap.ker_eq_bot.2 b1.1.fintypeLinearCombination_injective), codisjoint_iff.2 (top_unique fun x _ => ?_)⟩
      obtain ⟨y, y1, z, z1, y2⟩ := Submodule.mem_sup.1 (R.le ⟨x, rfl⟩)
      obtain ⟨y, rfl⟩ := R.ge (Submodule.mem_sup_left y1)
      exact Submodule.mem_sup.2 ⟨y, y1, x - y, by rwa [Submodule.mem_comap, map_sub, ← y2, add_sub_cancel_left], add_sub_cancel ..⟩
    obtain rfl := b2.2 t1
    have q' (i) : tj θ w' i t = tj θ w i t := by simp only [tj, if_neg t1]
    refine ⟨w', q + n', fun o z => c2.1 (by omega) o, by rw [q', c3, b3, v1], ?_⟩
    rw [q']; push_cast at b4 ⊢
    linear_combination c4 + v2 - b4
  obtain ⟨v, hv, γ, pn, -, -, -⟩ := H 1 (IsLocallyConstant.const (1 : ℂ_[p]))
  obtain ⟨-, -, -, ⟨s, hs, s1, xs⟩, -, -⟩ := i p Q g a b G p2 pp sf i1 i2 E κ c sm θ _ U (su' v hv γ) op α β x A a0 pn le _ rfl
  obtain ⟨e, ot⟩ := ot p Q g a b G p2 pp sf i1 i2 E κ c sm θ d U su op
  obtain ⟨r, hr, o, st⟩ := exists_inverse_mem_Ch hs
  obtain ⟨w, n, n0, h1, h2⟩ := L s hs r hr (fun y q => st y (xs y q)) s1
  rw [o] at h1 h2
  have F : ∀ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 → t ≠ r → tj θ e 1 (t * s) = tj θ e 1 t ∧ tj θ e 2 (t * s) = tj θ e 2 t := fun t ht t1 tr => by
    have u : t * s * r = t := by rw [mul_assoc, o, mul_one]
    have v : t * s ≠ 1 := fun q => tr (by rw [← u, q, one_mul])
    have ts : t * s ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.mul ht hs
    obtain ⟨_, k, -, a1, a2⟩ := L t ht s hs xs t1
    obtain ⟨_, l, -, -, b2⟩ := L _ ts r hr (fun y q => st y (xs y q)) v
    rw [u] at b2
    simp only [tj, if_neg t1, if_neg v] at a1 a2 b2 ⊢
    refine ⟨a1, ?_⟩
    have : 2 * α * β * ((k + l : ℕ) : ℂ_[p]) = 0 := by push_cast; linear_combination a2 + b2
    rcases mul_eq_zero.1 this with q | q
    · simpa [q] using a2
    · simpa [show k = 0 by have := Nat.cast_eq_zero.1 q; omega] using a2
  have f (j) (h : ∀ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 → t ≠ r → tj θ e j (t * s) = tj θ e j t) : {t | t ∈ FiniteOrderCharacters₂ p U ∧ tj θ e j (t * s) ≠ tj θ e j t}.Finite :=
    (Set.toFinite {1, r}).subset fun t m => by_contra fun q => m.2 (h t m.1 (not_or.1 q).1 (not_or.1 q).2)
  have k1 := ot 1 one_le_two s hs (f 1 fun t a b c => (F t a b c).1)
  have k2 := ot 2 le_rfl s hs (f 2 fun t a b c => (F t a b c).2)
  obtain rfl : e = w := by simp only [tj, if_neg s1, if_true, pow_one] at k1 h1; linear_combination k1 + h1
  have : 2 * α * β * n = 0 := by linear_combination h2 + k2
  simp only [mul_eq_zero, Nat.cast_eq_zero, n0 o, or_false, OfNat.ofNat_ne_zero, false_or] at this
  obtain ⟨a', b', η, ha, hab, e1, e2⟩ := ps
  rcases this with q | q
  · exact a0 q
  · rw [e2, mul_eq_zero, Nat.cast_eq_zero] at q
    rcases q with q | q
    · omega
    · exact a0 (by rw [e1, q, mul_zero])
end ProPGrothendieck.SO.A
