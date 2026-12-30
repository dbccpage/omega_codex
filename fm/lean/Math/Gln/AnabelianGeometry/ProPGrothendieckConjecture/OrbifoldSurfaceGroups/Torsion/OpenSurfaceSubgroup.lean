import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Torsion.OpenSubgroupShape
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.UnitriangularMatrices

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {P D : Type} [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D]
  {S : CuspidalExtension.ProPSurfaceGroup p g n P} {φ : P →ₜ* D} {a : Fin n → ℤ_[p]}

omit [Pf D] in
theorem exists_not_commute_openSubgroup (hv : NotVirtuallyCommutative D) (U : OpenSubgroup D) : ∃ x y : U.toSubgroup, ¬ Commute x y := by
  obtain ⟨x, hx, y, hy, h⟩ := hv U
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, fun k => h (k.map U.toSubgroup.subtype)⟩

theorem marks_malnormal₂ (hS : ProPSurfaceSubgroupLemma) (h : IsCuspPowerQuotient S φ a) (hv : NotVirtuallyCommutative D) (hy : 2 < 2 * g + n) (hn : 0 < n) (i i' : Fin n) (y : D) (t t' : ℤ_[p])
    (e : y * φ (S.c i (ofAdd t)) * y⁻¹ = φ (S.c i' (ofAdd t'))) (h1 : φ (S.c i' (ofAdd t')) ≠ 1) : i = i' ∧ ∃ r, y = φ (S.c i r) := by
  have h2 : φ (S.c i (ofAdd t)) ≠ 1 := fun k => h1 (by rw [← e, k]; simp)
  have ht : t ≠ 0 := by rintro rfl; exact h2 (by simp)
  have cm : ∀ c r s, φ (S.c c r) * φ (S.c c s) = φ (S.c c s) * φ (S.c c r) := fun c r s => by simp only [← map_mul, mul_comm]
  obtain ⟨V₁, k1, k2⟩ := to_sep ((MulAut.conj y).toMonoidHom.comp (φ.comp ((S.c i).comp (padicScalingHom t))).toMonoidHom).range
    ((fun s => y * φ (S.c i (ofAdd s)) * y⁻¹) '' {s | ¬ t ∣ s})
    (isCompact_range (show Continuous fun s => y * φ (S.c i (padicScalingHom t s)) * y⁻¹ by fun_prop)) ((to_op ht).image (by fun_prop)) (by
      rintro _ ⟨r, rfl⟩ ⟨s, hs, k⟩
      have k : φ (S.c i (ofAdd s)) = φ (S.c i (ofAdd (t * toAdd r))) := mul_left_cancel (mul_right_cancel k)
      refine h2 (to_one (s := s - t * toAdd r) _ _ (by rw [ofAdd_sub, map_div, map_div, k, div_self']) ?_)
      obtain ⟨w, e | e⟩ := ValuationRing.cond t (s - t * toAdd r)
      · exact (hs ⟨w + toAdd r, by linear_combination -e⟩).elim
      · exact ⟨w, e.symm⟩)
  obtain ⟨V₂, k3, k4⟩ := to_sep (φ.comp (S.c i')).toMonoidHom.range {x | x = y ∧ y ∉ (φ.comp (S.c i')).toMonoidHom.range}
    (isCompact_range (φ.comp (S.c i')).continuous) ((Set.finite_singleton y).subset fun _ k => k.1).isCompact (by rintro _ k ⟨rfl, k'⟩; exact k' k)
  let U := V₁ ⊓ V₂
  have := profinite_of_isOpen_subgroup_torsion U.toSubgroup U.isOpen
  have hz : φ (S.c i' (ofAdd t')) ∈ U.toSubgroup := ⟨k1 _ ⟨ofAdd 1, e ▸ show y * φ (S.c i (ofAdd (t * 1))) * y⁻¹ = _ by rw [mul_one]⟩, k3 _ ⟨_, rfl⟩⟩
  obtain ⟨V, _, γ, k, T, ψ, a', j, q, ε, hT, -, -, f1, f2, f3⟩ := openSubgroup_same_shape hS h hy hn U.toSubgroup U.isOpen
  obtain ⟨b, rfl, v, hv1, r, hr⟩ := f3 i y
  obtain ⟨b', rfl, v', hv2, r', hr'⟩ := f3 i' 1
  have cj : ∀ c x w r s, x = w * q c * φ (S.c (j c) r) → q c * φ (S.c (j c) s) * (q c)⁻¹ = w⁻¹ * (x * φ (S.c (j c) s) * x⁻¹) * w := by
    rintro c _ w r s rfl
    rw [mul_assoc _ _ (φ (S.c (j c) s)), cm]; group
  obtain ⟨s, hs⟩ := f2 b t (by rw [cj _ _ _ _ _ hr, e]; exact mul_mem (mul_mem (inv_mem hv1) hz) hv1)
  obtain ⟨s', hs'⟩ := f2 b' t' (by rw [cj _ _ _ _ _ hr', one_mul, inv_one, mul_one]; exact mul_mem (mul_mem (inv_mem hv2) hz) hv2)
  have hu : IsUnit s := by
    have : t ∣ ε b * 1 := by
      by_contra k
      refine k2 _ ?_ ⟨_, k, rfl⟩
      have := mul_mem (mul_mem hv1 (ψ (T.c b (ofAdd 1))).2) (inv_mem hv1)
      rw [f1, cj _ _ _ _ _ hr] at this
      simpa [mul_assoc] using this.1
    rw [hs] at this ht
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left (left_ne_zero_of_mul ht)).1 this)
  obtain rfl : b = b' := to_two hT (exists_not_commute_openSubgroup hv U) (s' := s') hu (fun k => h2 (by
      have := congrArg Subtype.val (to_one _ _ k (one_dvd s))
      rw [f1, ← hs] at this
      simpa using this)) (isConj_iff.2 ⟨⟨v'⁻¹ * v, mul_mem (inv_mem hv2) hv1⟩, Subtype.ext (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, f1, ← hs, ← hs', cj _ _ _ _ _ hr, cj _ _ _ _ _ hr', e]; group)⟩)
  refine ⟨rfl, ?_⟩
  by_contra k
  refine k4 y ?_ ⟨rfl, fun ⟨r, e⟩ => k ⟨r, e.symm⟩⟩
  have : y = v * v'⁻¹ * (φ (S.c (j b) r'))⁻¹ * φ (S.c (j b) r) := by
    rw [hr, ← eq_inv_of_mul_eq_one_left hr'.symm]
    group
  rw [this]
  exact mul_mem (mul_mem (mul_mem hv1.2 (inv_mem hv2.2)) (inv_mem (k3 _ ⟨_, rfl⟩))) (k3 _ ⟨_, rfl⟩)

omit [Pf P] in
theorem exists_openSubgroup_avoiding_finite_marks (h : IsCuspPowerQuotient S φ a) (H : Subgroup D) (hH : IsCompact (H : Set D)) (k : ∀ i x t, a i ≠ 0 → x * φ (S.c i t) * x⁻¹ ∈ H → φ (S.c i t) = 1) :
    ∃ V : OpenSubgroup D, (∀ x ∈ H, x ∈ V) ∧ ∀ i x t, a i ≠ 0 → x * φ (S.c i t) * x⁻¹ ∈ V → φ (S.c i t) = 1 := by
  obtain ⟨V, k1, k2⟩ := to_sep H (⋃ i : {i // a i ≠ 0}, (fun z : D × Multiplicative ℤ_[p] => z.1 * φ (S.c i z.2) * z.1⁻¹) ''
      Set.univ ×ˢ ((φ.comp (S.c i)).toMonoidHom.ker : Set _)ᶜ) hH
    (isCompact_iUnion fun i => (isCompact_univ.prod (IsOpen.isClosed_compl (Subgroup.isOpen_of_mem_nhds (φ.comp (S.c i)).toMonoidHom.ker (g := ofAdd 0) (Filter.mem_of_superset
      ((to_op i.2).isClosed.isOpen_compl.mem_nhds fun k => k (dvd_zero _)) fun s hs => to_one (t := s) _ _ (to_kill h i) (not_not.1 hs)))).isCompact).image (by fun_prop))
    (fun x hx hk => by
      obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.1 hk
      exact hz.2 (k _ _ _ i.2 hx))
  exact ⟨V, k1, fun i x t hi hx => by_contra fun e => k2 _ hx (Set.mem_iUnion.2 ⟨⟨i, hi⟩, (x, t), ⟨trivial, e⟩, rfl⟩)⟩

theorem openSubgroup_surfaceGroup_of_avoids_finite_marks (hF : OrbifoldQuotientLemma1) (hS : ProPSurfaceSubgroupLemma) (h : IsCuspPowerQuotient S φ a) (hv : NotVirtuallyCommutative D) (hy : 2 < 2 * g + n) (hn : 0 < n) (U : OpenSubgroup D)
    (hU : ∀ i x t, a i ≠ 0 → x * φ (S.c i t) * x⁻¹ ∈ U → φ (S.c i t) = 1) :
    IsTorsionFreeSubgroup U.toSubgroup ∧ Subgroup.center U.toSubgroup = ⊥ ∧ ∀ i t, a i = 0 → φ (S.c i t) = 1 → t = 1 := by
  classical
  have := profinite_of_isOpen_subgroup_torsion U.toSubgroup U.isOpen
  obtain ⟨V, _, γ, k, T, ψ, a', j, q, ε, hT, f0, f4, f1, -, f3⟩ := openSubgroup_same_shape hS h hy hn U.toSubgroup U.isOpen
  let s := ((Finset.univ.filter fun b => a' b = 0).orderEmbOfFin rfl).toEmbedding
  have hs : ∀ b, b ∈ Set.range s ↔ a' b = 0 := fun b => by
    change b ∈ Set.range ((Finset.univ.filter fun b => a' b = 0).orderEmbOfFin rfl) ↔ _
    rw [Finset.range_orderEmbOfFin]; simp
  obtain ⟨T', -, -, hc⟩ := hF p γ k V U.toSubgroup T ψ a' _ s hT (fun b => (hs _).1 ⟨b, rfl⟩) fun b hb => Subtype.ext (by
    rw [f1, hU (j b) (q b) _ (f0 b ▸ mul_ne_zero (f4 b) fun e => hb ((hs b).2 e)) (f1 b 1 ▸ (ψ _).2)]; simp)
  have hh := to_hyp T' (.id _) Function.surjective_id (exists_not_commute_openSubgroup hv U)
  obtain ⟨c1, -, c2⟩ := unitriangular_CU_of_CZ finiteOrderExponent_CZ_holds p _ _ _ T' hh
  refine ⟨fun x hx o => by_contra fun e => ?_, c1, fun i t hi e => ?_⟩
  · obtain ⟨w, w1, w2, -⟩ := finiteOrderExponent_CZ_holds p _ _ _ T' ⟨x, hx⟩ hh fun k => e (congrArg Subtype.val k)
    obtain ⟨t, ht⟩ := (w2 _).1 (Commute.refl _)
    have o' : IsOfFinOrder (w.toMonoidHom t) := by
      change IsOfFinOrder (w t)
      rw [← ht]; exact Submonoid.isOfFinOrder_coe.1 o
    rw [(w1.isOfFinOrder_iff.1 o').eq_one', map_one] at ht
    exact e (congrArg Subtype.val ht)
  · obtain ⟨b, rfl, -⟩ := f3 i 1
    obtain ⟨b, rfl⟩ := (hs b).2 ((mul_eq_zero.1 ((f0 b).trans hi)).resolve_left (f4 b))
    obtain ⟨w, hw⟩ := isConj_iff.1 (hc b)
    have k := map_apply_ofAdd_eq_conj_of_one (T.c (s b)) (T'.c b) ψ.toMonoidHom ψ.continuous 1 w hw.symm (toAdd t)
    have k' : ψ.toMonoidHom (T.c (s b) (ofAdd (toAdd t))) = 1 := Subtype.ext ((f1 _ _).trans (by
      rw [to_one (s := toAdd t) _ _ e (dvd_mul_left _ _)]; simp))
    rw [k', eq_comm, conj_eq_one_iff, one_mul] at k
    exact (c2 b).1 (k.trans (map_one _).symm)
end

theorem orbifoldQuotientLemma2_of_orbifoldQuotientLemma1 : OrbifoldQuotientLemma1 → ProPSurfaceSubgroupLemma → OrbifoldQuotientLemma2 := by
  intro hF hS p hp g n P D _ _ _ _ _ _ S φ a h hv hn
  have hy := to_hyp S φ h.1 (by obtain ⟨x, -, y, -, k⟩ := hv ⊤; exact ⟨x, y, k⟩)
  have ml := marks_malnormal₂ hS h hv hy hn
  have ce : ∀ i y t x, φ (S.c i t) ≠ 1 → Commute x (y * φ (S.c i t) * y⁻¹) → ∃ r, x = y * φ (S.c i r) * y⁻¹ := fun i y t x k c => by
    obtain ⟨-, r, e⟩ := ml i i (y⁻¹ * x * y) (toAdd t) (toAdd t) (by
      have : y⁻¹ * x * y * φ (S.c i t) * (y⁻¹ * x * y)⁻¹ = y⁻¹ * (x * (y * φ (S.c i t) * y⁻¹)) * x⁻¹ * y := by group
      rw [ofAdd_toAdd, this, c.eq]; group) k
    exact ⟨r, by rw [← e]; group⟩
  obtain ⟨U, -, hU⟩ := exists_openSubgroup_avoiding_finite_marks h ⊥ (by simp) fun i x t _ k => conj_eq_one_iff.1 k
  obtain ⟨u1, -, u3⟩ := openSubgroup_surfaceGroup_of_avoids_finite_marks hF hS h hv hy hn U hU
  have fo : ∀ x : D, IsOfFinOrder x → ∃ i y t, x = y * φ (S.c i t) * y⁻¹ := fun x o => by
    by_cases k : ∀ i y t, a i ≠ 0 → y * φ (S.c i t) * y⁻¹ ∈ Subgroup.zpowers x → φ (S.c i t) = 1
    · obtain ⟨V, k1, k2⟩ := exists_openSubgroup_avoiding_finite_marks h _ (show (Subgroup.zpowers x : Set D).Finite from finite_zpowers.2 o).isCompact k
      exact ⟨⟨0, hn⟩, 1, 1, by simpa using (openSubgroup_surfaceGroup_of_avoids_finite_marks hF hS h hv hy hn V k2).1 x (k1 _ (Subgroup.mem_zpowers x)) o⟩
    · push Not at k
      obtain ⟨i, y, t, -, ⟨m, hm⟩, k⟩ := k
      exact ⟨i, y, ce i y t x k (hm ▸ Commute.self_zpow x m)⟩
  refine ⟨hy, fun x o => ?_, u3, fun i i' q t t' e k => ml i i' (φ q) (toAdd t) (toAdd t') (by simpa using e) k, fun W x hx => ?_, U, u1⟩
  · obtain ⟨i, y, t, e⟩ := fo x o
    obtain ⟨y, rfl⟩ := h.1 y
    exact ⟨i, y, t, by simpa using e⟩
  · obtain ⟨-, c, -⟩ := openSubgroup_surfaceGroup_of_avoids_finite_marks hF hS h hv hy hn (W ⊓ U) fun i x t k k' => hU i x t k k'.2
    have := Subgroup.finiteIndex_of_finite_quotient (H := (W ⊓ U).toSubgroup)
    obtain ⟨m, m1, -, m2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero this.index_ne_zero x
    have : (⟨_, m2⟩ : (W ⊓ U).toSubgroup) ∈ Subgroup.center _ := Subgroup.mem_center_iff.2 fun y => Subtype.ext ((hx y y.2.1).pow_left m).symm
    rw [c] at this
    obtain ⟨i, y, t, rfl⟩ := fo x (isOfFinOrder_iff_pow_eq_one.2 ⟨m, m1, congrArg Subtype.val this⟩)
    by_contra k
    have k : φ (S.c i t) ≠ 1 := fun e => k (by rw [e]; simp)
    obtain ⟨v, hv, w, hw, c⟩ := hv W
    obtain ⟨r, rfl⟩ := ce i y t v k (hx v hv).symm
    obtain ⟨r', rfl⟩ := ce i y t w k (hx w hw).symm
    exact c ((((Commute.all r r').map (S.c i)).map φ).map (MulAut.conj y))
end ProPGrothendieck.OrbifoldSurfaceGroup
