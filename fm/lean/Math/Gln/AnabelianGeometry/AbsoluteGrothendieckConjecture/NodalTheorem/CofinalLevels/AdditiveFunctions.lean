import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.CofinalLevels.Transfer

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.CofinalLevels
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem norm_prime_padicComplex_lt_one₂ : ‖(p : ℂ_[p])‖ < 1 := by
  have h := PadicComplex.norm_extends' p (p : ℚ_[p])
  rw [map_natCast, PadicComplex.coe_natCast] at h
  rw [h]
  exact Padic.norm_p_lt_one

theorem additive_eq_zero_of_mem_pPower_index (φ : G → ℂ_[p]) (hc : Continuous φ) (ha : ∀ u v : G, φ (u * v) = φ u + φ v) (u : G)
    (hu : ∀ V : Subgroup G, V.Normal → IsOpen (V : Set G) → (∃ a : ℕ, V.index = p ^ a) → u ∈ V) : φ u = 0 := by
  by_contra h0
  have hε : 0 < ‖φ u‖ := norm_pos_iff.2 h0
  have h1 : φ 1 = 0 := by
    have := ha 1 1
    rw [mul_one] at this
    exact left_eq_add.1 this
  have hw : ∀ (g : G) (m : ℕ), φ (g ^ m) = m * φ g := by
    intro g m
    induction m with
    | zero => simp [h1]
    | succ m ih => rw [pow_succ, ha, ih]; push_cast; ring
  let V : Subgroup G :=
    { carrier := {g | ‖φ g‖ < ‖φ u‖}
      one_mem' := by simpa [h1] using h0
      mul_mem' := fun {a b} h h' => by
        show ‖φ (a * b)‖ < ‖φ u‖
        rw [ha]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')
      inv_mem' := fun {a} h => by
        show ‖φ a⁻¹‖ < ‖φ u‖
        rw [additive_apply_inv₂ φ ha, norm_neg]
        exact h }
  have hn : V.Normal := ⟨fun a h g => by
    show ‖φ (g * a * g⁻¹)‖ < ‖φ u‖
    rw [ha, ha, additive_apply_inv₂ φ ha, show φ g + φ a + -φ g = φ a by ring]
    exact h⟩
  have ho : IsOpen (V : Set G) := isOpen_lt hc.norm continuous_const
  have : Finite (G ⧸ V) := Subgroup.quotient_finite_of_isOpen V ho
  have hP : IsPGroup p (G ⧸ V) := by
    intro c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_prime_padicComplex_lt_one₂ p)).mul_const ‖φ g‖
    rw [zero_mul] at ht
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    show ‖φ (g ^ p ^ k)‖ < ‖φ u‖
    rw [hw, norm_mul, Nat.cast_pow, norm_pow]
    exact hk
  exact lt_irrefl _ (show ‖φ u‖ < ‖φ u‖ from hu V hn ho (IsPGroup.iff_card.1 hP))

omit hp [IsTopologicalGroup G] in
theorem exists_continuous_additive_factor {H : Type} [Group H] [TopologicalSpace H] [T2Space H] {A : Type} [AddCommGroup A]
    [TopologicalSpace A] (q : G →* H) (hq : Continuous q) (hs : Function.Surjective q) (φ : G → A)
    (hc : Continuous φ) (ha : ∀ u v : G, φ (u * v) = φ u + φ v) (hk : ∀ u : G, q u = 1 → φ u = 0) :
    ∃ φ1 : H → A, Continuous φ1 ∧ (∀ u v : H, φ1 (u * v) = φ1 u + φ1 v) ∧ ∀ u : G, φ1 (q u) = φ u := by
  have h1 : ∀ u : G, φ (Function.surjInv hs (q u)) = φ u := by
    intro u
    have := hk (u⁻¹ * Function.surjInv hs (q u)) (by rw [map_mul, map_inv, Function.surjInv_eq hs, inv_mul_cancel])
    rw [ha, additive_apply_inv₂ φ ha] at this
    exact (neg_add_eq_zero.1 this).symm
  refine ⟨fun h => φ (Function.surjInv hs h), ?_, fun u v => ?_, h1⟩
  · rw [(hq.isClosedMap.isQuotientMap hq hs).continuous_iff]
    exact hc.congr fun u => (h1 u).symm
  · obtain ⟨a, rfl⟩ := hs u
    obtain ⟨b, rfl⟩ := hs v
    simp only [← map_mul, h1, ha]

omit hp in
theorem exists_open_subgroup_acting_trivially_mod {E : Type} [Group E] [TopologicalSpace E] (ρ : E →* MulAut G)
    (hρ : ∀ f : G, Continuous fun e : E => ρ e f) (U : Subgroup G) (hU : IsOpen (U : Set G))
    (hn : ∀ e : E, ∀ u ∈ U, ρ e u ∈ U) :
    ∃ K : Subgroup E, IsOpen (K : Set E) ∧ ∀ e ∈ K, ∀ f : G, f⁻¹ * ρ e f ∈ U := by
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  let K : Subgroup E :=
    { carrier := {e | ∀ f : G, f⁻¹ * ρ e f ∈ U}
      one_mem' := fun f => by simp
      mul_mem' := fun {a b} h h' f => by
        have := U.mul_mem (h f) (hn a _ (h' f))
        simpa [mul_assoc] using this
      inv_mem' := fun {a} h f => by
        have := U.inv_mem (h (ρ a⁻¹ f))
        simpa using this }
  refine ⟨K, ?_, fun e he => he⟩
  have hK : (K : Set E) = ⋂ c : G ⧸ U, (fun e : E => c.out⁻¹ * ρ e c.out) ⁻¹' (U : Set G) := by
    ext e
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    refine ⟨fun h c => h _, fun h f => ?_⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U f
    have := U.mul_mem (U.mul_mem u.2 (h (f : G ⧸ U))) (U.inv_mem (hn e _ u.2))
    rw [hu] at this
    simpa [mul_assoc] using this
  rw [hK]
  exact isOpen_iInter_of_finite fun c => hU.preimage (continuous_const.mul (hρ _))

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.CofinalLevels
