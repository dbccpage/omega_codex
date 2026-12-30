import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A hiding TangentKernelIsTranslation
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {g k : ℕ} {n : Type} [Fintype n] [DecidableEq n] {𝔖 : ℕ → Set (Fin (k + 1) → HandleIndex g → HandleFreeAlgebra p g)} {Y : HandleIndex g → Matrix n n ℂ_[p]}
theorem cot_hom (t : ℂ_[p]) {m : ℕ} {x : HandleFreeAlgebra p g} (hx : x ∈ GeneratorSpanPower m) : FreeAlgebra.lift ℚ_[p] (t • Y) x = t ^ m • FreeAlgebra.lift ℚ_[p] Y x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i _ _ a b => simp [a, b]
  | mem_mul y hy i x _ a =>
    have : FreeAlgebra.lift ℚ_[p] (t • Y) y = t • FreeAlgebra.lift ℚ_[p] Y y := by
      induction hy using Submodule.span_induction with
      | mem _ h => obtain ⟨j, rfl⟩ := h; simp
      | zero => simp
      | add _ _ _ _ a b => simp [a, b]
      | smul r _ _ a => simp only [map_smul, a, smul_comm r t]
    rw [map_mul, map_mul, this, a, smul_mul_smul_comm, pow_succ']
theorem cot_tr {m : ℕ} {x : HandleFreeAlgebra p g} (hx : x ∈ GeneratorSpanPower (m + 2)) (hl : x ∈ LieSubalgebra.lieSpan ℚ_[p] _ (Set.range ia)) : (FreeAlgebra.lift ℚ_[p] Y x).trace = 0 := by
  have e : (FreeAlgebra.lift ℚ_[p] ((2 : ℂ_[p]) • Y) x).trace = 2 * (FreeAlgebra.lift ℚ_[p] Y x).trace := by
    clear hx
    induction hl using LieSubalgebra.lieSpan_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; simp
    | zero => simp
    | add _ _ _ _ a b => simp [a, b, mul_add]
    | smul r _ _ a => simp only [map_smul, trace_smul, a, mul_smul_comm]
    | lie a b => simp [Ring.lie_def, trace_mul_comm (FreeAlgebra.lift ℚ_[p] _ a)]
  rw [cot_hom 2 hx, trace_smul, smul_eq_mul] at e
  refine (mul_eq_mul_right_iff.1 e).resolve_left fun h => ?_
  have : (2 : ℕ) ^ (m + 2) = 2 ^ 1 := by exact_mod_cast h
  have := Nat.pow_right_injective le_rfl this
  omega
theorem exists_degree_mem_of_mem_bracketsOfDegreeGe (sa : IsGradedDerivationTupleAlgebra 𝔖) {i : ℕ} {ζ : _} (h : ζ ∈ Br 𝔖 i) : ∃ m, i ≤ m ∧ ζ ∈ 𝔖 m := by
  obtain ⟨m, m', l, σ, a, σ', b, rfl⟩ := h
  exact ⟨_, l, ((sa.2 m).2 σ a).2.1 m' σ' b⟩
theorem cot_mono {i j : ℕ} (l : i ≤ j) : Br 𝔖 j ⊆ Br 𝔖 i := fun _ ⟨m, m', h, r⟩ => ⟨m, m', l.trans h, r⟩
theorem cot_scale (sa : IsGradedDerivationTupleAlgebra 𝔖) {i : ℕ} (h : IsGoodConePoint Y (Br 𝔖 i) True) {t : ℂ_[p]} (t0 : t ≠ 0) : IsGoodConePoint (t • Y) (Br 𝔖 i) True := by
  obtain ⟨⟨a, j, b⟩, c⟩ := h
  refine ⟨⟨fun Z z => a Z fun j => smul_right_injective _ t0 (by simpa using z j), j, by simp [t0, b]⟩, fun ξ U e u => ?_⟩
  have := c ξ (t • U) (smul_right_injective _ t0 (by simpa [mu, Finset.smul_sum, smul_sub] using e)) (by simp [u])
  simp only [Pi.smul_apply, smul_lie, lie_smul] at this ⊢
  refine Submodule.span_le.2 ?_ this
  rintro _ (h | ⟨σ, s, rfl⟩)
  · exact Submodule.subset_span (.inl h)
  obtain ⟨m, -, q⟩ := exists_degree_mem_of_mem_bracketsOfDegreeGe sa s
  have : (fun c j => FreeAlgebra.lift ℚ_[p] Y (σ c j)) = (t ^ (m + 1))⁻¹ • fun c j => FreeAlgebra.lift ℚ_[p] (t • Y) (σ c j) := by
    funext c j
    simp only [Pi.smul_apply]
    rw [cot_hom t ((((sa.2 m).2 σ q).2.2.2 c).2 j).1, inv_smul_smul₀ (pow_ne_zero _ t0)]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨σ, s, rfl⟩))
theorem cot_move (N : Submodule ℂ_[p] (HandleIndex g → ℂ_[p])) (v : HandleIndex g → ℂ_[p]) (j : HandleIndex g) (hj : v j ≠ 0)
    (h : ∀ A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p], (fun i => ∑ l, A i l • v l) ∈ N) (s : HandleIndex g → ℂ_[p]) : s ∈ N := by
  have k1 : ∀ a : HandleIndex g → ℚ_[p], ∑ l, (J (Fin g) ℚ_[p] *ᵥ a) l • v l ≠ 0 → (fun i => a i • (1 : ℂ_[p])) ∈ N := fun a ha => by
    refine (N.smul_mem_iff ha).1 ?_
    convert h _ (((sp_holds₃ ℚ_[p] g fun _ => True).1 a).1 fun _ _ => trivial).1 using 2 with i
    simp only [Pi.smul_apply, tv, vecMulVec_apply, smul_eq_mul, mul_smul_comm, mul_one, mul_smul, Finset.smul_sum]
  obtain ⟨e, he⟩ : ∃ e, J (Fin g) ℚ_[p] *ᵥ e = Pi.single j 1 :=
    ⟨-(J (Fin g) ℚ_[p] *ᵥ Pi.single j 1), by rw [mulVec_neg, mulVec_mulVec, J_squared, neg_mulVec, neg_neg, one_mulVec]⟩
  have k2 : ∀ a : HandleIndex g → ℚ_[p], (fun i => a i • (1 : ℂ_[p])) ∈ N := fun a => by
    by_cases ha : ∑ l, (J (Fin g) ℚ_[p] *ᵥ a) l • v l = 0
    · convert N.sub_mem (k1 (a + e) (by
        simp only [mulVec_add, he, Pi.add_apply, add_smul, Finset.sum_add_distrib, ha]; simpa [Pi.single_apply] using hj)) (k1 e (by simpa [he, Pi.single_apply] using hj)) using 2
      simp [add_smul]
    · exact k1 a ha
  rw [pi_eq_sum_univ s]
  refine N.sum_mem fun i _ => N.smul_mem _ ?_
  convert k2 (Pi.single i 1) using 2
  simp [Pi.single_apply, eq_comm]
theorem symplectic_action_mem_submodule (sa : IsGradedDerivationTupleAlgebra 𝔖) (W : Submodule ℂ_[p] (Fin (k + 1) → HandleIndex g → Matrix n n ℂ_[p])) (hW : ∀ σ ∈ Br 𝔖 0, (fun c j => FreeAlgebra.lift ℚ_[p] Y (σ c j)) ∈ W)
    {A : Matrix (HandleIndex g) (HandleIndex g) ℚ_[p]} (a : A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p]) : (fun _ i => ∑ l, A i l • Y l) ∈ W := by
  have := ((sp_holds₃ ℚ_[p] g fun _ => True).2.1 A ⟨a, fun _ _ _ => ⟨trivial, trivial⟩⟩).2
  clear a
  induction this using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨B, B', b, b', rfl⟩ := h
    convert hW _ ⟨0, 0, le_rfl, _, sa.1 B' b'.1, _, sa.1 B b.1, rfl⟩ using 3 with c i
    simp only [br, map_sub, map_sum, map_smul, dw_generator, FreeAlgebra.lift_ι_apply, Ring.lie_def, Matrix.sub_apply, mul_apply, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
    refine congrArg₂ (· - ·) ?_ ?_ <;> exact Finset.sum_comm
  | zero => convert W.zero_mem; simp
  | add _ _ _ _ a b => convert W.add_mem a b using 3; simp [add_smul, Finset.sum_add_distrib]
  | smul r _ _ a => convert W.smul_of_tower_mem r a using 3; simp [mul_smul, Finset.smul_sum]
theorem cot_zero (sa : IsGradedDerivationTupleAlgebra 𝔖) (n0 : Fintype.card n ≠ 0) (h : IsGoodConePoint Y (Br 𝔖 1) True) : IsGoodConePoint Y (Br 𝔖 0) False := by
  refine ⟨h.1, ?_⟩
  set W := Submodule.span ℂ_[p] {ζ : Fin (k + 1) → HandleIndex g → Matrix n n ℂ_[p] | (False ∧ ∀ j, ∃ s, ∀ c, ζ c j = scalar n s) ∨ ∃ σ ∈ Br 𝔖 0, ζ = fun c j => FreeAlgebra.lift ℚ_[p] Y (σ c j)}
  let sc : (HandleIndex g → ℂ_[p]) →ₗ[ℂ_[p]] Fin (k + 1) → HandleIndex g → Matrix n n ℂ_[p] := ⟨⟨fun s _ j => s j • 1, fun _ _ => by ext; simp [add_mul]⟩, fun _ _ => by ext; simp [mul_assoc]⟩
  let tr : (Fin (k + 1) → HandleIndex g → Matrix n n ℂ_[p]) →ₗ[ℂ_[p]] HandleIndex g → ℂ_[p] := ⟨⟨fun ζ j => (ζ 0 j).trace / Fintype.card n, fun _ _ => by ext; simp [add_div]⟩, fun _ _ => by ext; simp [mul_div_assoc]⟩
  have k1 : ∀ ξ (U : Fin (k + 1) → Matrix n n ℂ_[p]) ζ, mu Y ξ + mu ξ Y = 0 → U 0 = 0 → (ζ = fun c j => ξ j + ⁅U c, Y j⁆) → ζ - sc (tr ζ) ∈ W := fun ξ U ζ e u z => by
    refine (Submodule.span_le (p := W.comap (LinearMap.id - sc ∘ₗ tr))).2 ?_ (z ▸ h.2 ξ U e u)
    rintro ζ (⟨-, h⟩ | ⟨σ, s, rfl⟩)
    · choose s hs using h
      change ζ - sc (tr ζ) ∈ W
      convert W.zero_mem
      funext c j
      simp [sc, tr, hs, n0, smul_eq_diagonal_mul]
    · obtain ⟨_ | m, l, q⟩ := exists_degree_mem_of_mem_bracketsOfDegreeGe sa s
      · omega
      change _ - sc (tr _) ∈ W
      have : tr (fun c j => FreeAlgebra.lift ℚ_[p] Y (σ c j)) = 0 := funext fun j => by
        have := (((sa.2 _).2 σ q).2.2.2 0).2 j
        simp [tr, cot_tr this.1 this.2]
      rw [this, map_zero, sub_zero]
      exact Submodule.subset_span (.inr ⟨σ, cot_mono zero_le_one s, rfl⟩)
  obtain ⟨j, hj⟩ := h.1.2
  have k2 := cot_move (W.comap sc) (tr fun _ => Y) j (by simp [tr, hj, n0]) fun A a => by
    have b := symplectic_action_mem_submodule sa W (fun σ s => Submodule.subset_span (.inr ⟨σ, s, rfl⟩)) a
    have e := congrArg (FreeAlgebra.lift ℚ_[p] Y) (((sa.2 0).2 _ (sa.1 A a)).2.2.1)
    have := W.sub_mem b (k1 (fun i => ∑ l, A i l • Y l) 0 (fun _ i => ∑ l, A i l • Y l) (by
      rw [add_comm]; simpa only [mu, map_add, map_sum, map_sub, map_mul, map_smul, map_zero, FreeAlgebra.lift_ι_apply] using e) rfl (by simp))
    rw [sub_sub_cancel] at this
    change sc _ ∈ W
    convert this using 3
    simp [tr, add_div, Finset.sum_div, smul_div_assoc]
  intro ξ U e u
  exact (W.sub_mem_iff_left (k2 _)).1 (k1 ξ U _ e u rfl)
theorem co_of (la : LA) (u2 : U2) (hz : HorizontalPart) (v2 : V2) (v1 : V1) : SmallGoodPointsExist := by
  intro p _ g k 𝔖 sa s1 nn n _ _ i n3
  have la := la p g k 𝔖 sa s1
  obtain ⟨Y, hY⟩ : ∃ Y : _ → Matrix n n ℂ_[p], IsGoodConePoint Y (Br 𝔖 (i + 1)) True := by
    obtain ⟨g2, h⟩ | ⟨g1, h⟩ := nn
    · obtain ⟨Y, a, b, c⟩ := hz p g _ n n3 (.inl ⟨g2, (u2 p g k 𝔖 sa).1 h⟩) fun m δ d => ((sa.2 m).2 _ d.1).2.2.1
      exact ⟨Y, v2 p g k 𝔖 sa la n Y _ a (b g2) (c _)⟩
    · obtain ⟨Y, a, -, c⟩ := hz p g _ n n3 (.inr ⟨g1, (u2 p g k 𝔖 sa).2 h⟩) fun m δ ⟨σ, d, e⟩ => e ▸ ((sa.2 m).2 _ d.1).2.2.1
      exact v1 p g k 𝔖 sa g1 la n Y _ n3 a (c _)
  have mo : ∀ {Y : _ → Matrix n n ℂ_[p]} {j}, j ≤ i + 1 → IsGoodConePoint Y (Br 𝔖 (i + 1)) True → IsGoodConePoint Y (Br 𝔖 j) True := fun l h =>
    ⟨h.1, fun ξ U e u => Submodule.span_mono (fun _ z => z.imp_right fun ⟨σ, s, r⟩ => ⟨σ, cot_mono l s, r⟩) (h.2 ξ U e u)⟩
  let f : HandleIndex g × n × n → ℂ_[p] := fun x => Y x.1 x.2.1 x.2.2
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℂ_[p] ‖f‖
  have t0 : 0 < ‖t‖ := (norm_nonneg _).trans_lt ht
  have h := cot_scale sa hY (inv_ne_zero (norm_pos_iff.1 t0))
  refine ⟨_, mo (by omega) h, cot_zero sa (by omega) (mo (by omega) h), fun j a b => ?_⟩
  simp only [Pi.smul_apply, Matrix.smul_apply, norm_smul, norm_inv]
  exact inv_mul_le_one_of_le₀ ((norm_le_pi_norm f (j, a, b)).trans ht.le) t0.le
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
