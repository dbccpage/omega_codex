import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.EulerCharacteristicTateDuality
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineLifts
open Matrix Module Blk Blk.BlockBundleRank Blk.BlockBundleRank.EulerCharacteristicDuality
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C ι ι' : Type} [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra (PadicAlgCl p) C] [CompleteSpace C] [Fintype ι] [Fintype ι']

theorem exists_points [DecidableEq ι] {G : Type} {v : ι → G → C} (h : LinearIndependent C v) : ∃ g : ι → G, (of fun l i => v i (g l)).det ≠ 0 := by
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' C (flip v)
  have e := (Pi.basisFun C ι).indexEquiv (.mk li (s.trans (span_flip_eq_top_iff_linearIndependent.2 h)).ge)
  exact ⟨a ∘ e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (li.comp e e.injective))).ne_zero⟩

theorem card_le (θ : K.fixingSubgroup →ₜ* C) {k : ι → K.fixingSubgroup → C} {y : ι' → K.fixingSubgroup → C} (ck : ∀ i, Continuous (k i))
    (hk : ∀ i g h, k i (g * h) = EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C g * k i h + k i g * θ h) (lk : LinearIndependent C fun i => Option.elim i (fun g => θ g - EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C g) k)
    (cy : ∀ j, Continuous (y j)) (hy : ∀ j g h, y j (g * h) = y j g + θ g * y j h) (ly : LinearIndependent C y)
    (H : ∀ j i, ∃ e : K.fixingSubgroup → C, Continuous e ∧ ∀ g h, e (g * h) = e g + (k i g * y j h + EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C g * e h)) :
    Fintype.card ι + Fintype.card ι' ≤ finrank ℚ_[p] K + 1 := by
  classical
  have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact
  obtain ⟨t, t0, ht⟩ : ∃ t ≠ (0 : C), ∀ i g, ‖t * k i g‖ < 1 := by
    obtain ⟨M, M0, hM⟩ := (isCompact_iUnion fun i => isCompact_range (ck i)).isBounded.exists_pos_norm_le
    obtain ⟨t, t0, ht⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (one_div_pos.2 M0)
    exact ⟨algebraMap _ C t, by simpa using t0, fun i g =>
      (norm_mul_le_of_le (norm_algebraMap' C t).le (hM _ (Set.mem_iUnion.2 ⟨i, g, rfl⟩))).trans_lt ((lt_div_iff₀ M0).1 ht)⟩
  have k1 (i) : k i 1 = 0 := by simpa using hk i 1 1
  obtain ⟨r, hr⟩ : ∃ r : K.fixingSubgroup →ₜ* Matrix (Option ι) (Option ι) C, ⇑r = fun g =>
      of fun i j => Option.elim j (Option.elim i (θ g) (t * k · g)) fun j => if i = some j then EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C g else 0 := by
    refine ⟨⟨⟨⟨_, ?_⟩, fun a b => ?_⟩, continuous_matrix ?_⟩, rfl⟩
    · ext (_ | i) (_ | j) <;> simp [k1, one_apply]
    · ext (_ | i) (_ | j) <;> simp [mul_apply, hk]; ring
    · rintro i (_ | j)
      · cases i; exacts [θ.continuous, continuous_const.mul (ck _)]
      · exact (EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C).continuous.if_const _ continuous_const
  obtain ⟨g, hg⟩ := exists_points (v := fun i g => r g i none - if i = none then EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C g else 0) <| by
    convert lk.units_smul fun i => i.elim 1 fun _ => .mk0 t t0 using 1
    ext (_ | i) g <;> simp [hr, Units.smul_def]
  have dim := (finrank_cocycles r (by
    rw [hr]; rintro g i (_ | j)
    · cases i; exacts [ok_character_of_finite_quotient θ g, ok_of_norm_lt_one (ht _ g)]
    · dsimp; split_ifs; exacts [ok_character_of_finite_quotient (EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C) g, ok_of_norm_lt_one (by simp)]) fun l => (g l, none)).2 (by convert hg)
  rw [Nat.card_eq_fintype_card, Fintype.card_option] at dim
  have : FiniteDimensional C (cocycles r) := .of_finrank_pos (by rw [dim]; positivity)
  let f : cocycles r →ₗ[C] K.fixingSubgroup → C := ⟨⟨fun z g => z.1 g none, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let i : (ι → cocycles (mat (EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C))) →ₗ[C] LinearMap.ker f := ⟨⟨fun z => ⟨⟨fun g i => i.elim 0 fun i => (z i).1 g (),
    continuous_pi (Option.rec continuous_const fun i => (mem_mat.1 (z i).2).1), fun a b => by ext (_ | i) <;> simp [hr, mulVec, dotProduct, (mem_mat.1 (z _).2).2]⟩, rfl⟩,
    fun _ _ => by ext g (_ | i) <;> simp⟩, fun _ _ => by ext g (_ | i) <;> simp⟩
  have := finite_cocycles (EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C)
  have h1 := i.finrank_le_finrank_of_injective fun _ _ h => funext fun l => Subtype.ext (funext₂ fun g _ => congrArg (fun z : LinearMap.ker f => z.1.1 g (some l)) h)
  have h2 := f.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype, Finset.sum_const, finrank_char, if_pos rfl, Finset.card_univ, smul_eq_mul] at h1
  suffices Submodule.span C (.range y) ≤ LinearMap.range f by linarith [Submodule.finrank_mono this, finrank_span_eq_card ly]
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)
  choose e ce he using H j
  exact ⟨⟨fun g i => i.elim (y j g) (t * e · g), continuous_pi (Option.rec (cy j) fun i => continuous_const.mul (ce i)),
    fun a b => by ext (_ | i) <;> simp [hr, mulVec, dotProduct, hy, he]; ring⟩, rfl⟩

variable (α β : K.fixingSubgroup →ₜ* (PadicAlgCl p)ˣ) (χ : K.fixingSubgroup → C) (k : ι → K.fixingSubgroup → C)
local notation "↟" => algebraMap (PadicAlgCl p) C

def ann : Submodule (PadicAlgCl p) (K.fixingSubgroup → PadicAlgCl p) where
  carrier := {x | Continuous x ∧ (∀ g h, x (g * h) = α g * x h + x g * β h) ∧
    ∀ i, ∃ e : K.fixingSubgroup → C, Continuous e ∧ ∀ g h, e (g * h) = e g + χ g * (↟ (α g) * e h + ↟ (x g) * k i h)}
  zero_mem' := ⟨continuous_const, by simp, fun _ => ⟨0, continuous_const, by simp⟩⟩
  add_mem' a b := ⟨a.1.add b.1, fun _ _ => by simp only [Pi.add_apply, a.2.1, b.2.1]; ring, fun i =>
    let ⟨e, c, h⟩ := a.2.2 i; let ⟨e', c', h'⟩ := b.2.2 i; ⟨e + e', c.add c', fun _ _ => by simp only [Pi.add_apply, h, h', map_add]; ring⟩⟩
  smul_mem' t _ a := ⟨a.1.const_smul t, fun _ _ => by simp only [Pi.smul_apply, a.2.1, smul_eq_mul]; ring, fun i =>
    let ⟨e, c, h⟩ := a.2.2 i; ⟨↟ t • e, c.const_smul _, fun _ _ => by simp only [Pi.smul_apply, h, smul_eq_mul, map_mul]; ring⟩⟩

variable {α β χ k}

theorem ann_le (eps : ∀ g, EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C g = χ g * ↟ (α g)) {b} (hb : χ b * ↟ (β b) ≠ 1)
    (hk : ∀ i, Continuous (k i) ∧ k i b = 0 ∧ ∀ g h, k i (g * h) = k i g + χ g * ↟ (β g) * k i h) (lk : LinearIndependent C k)
    {y : ι' → _} (my : ∀ j, y j ∈ ann α β χ k) (ly : LinearIndependent (PadicAlgCl p) y) (card : finrank ℚ_[p] K < Fintype.card ι + Fintype.card ι') :
    ann α β χ k ≤ .span _ (.range y) := fun x mx => not_not.1 fun n => by
  obtain ⟨z, lz, mz⟩ : ∃ z : Option ι' → _, LinearIndependent (PadicAlgCl p) z ∧ ∀ j, z j ∈ ann α β χ k := ⟨_, ly.option n, Option.rec mx my⟩
  have ne (a : (PadicAlgCl p)ˣ) : ↟ a ≠ 0 := by simp
  have ca := continuous_algebraMap (PadicAlgCl p) C
  have cd {f : K.fixingSubgroup → _} (h : Continuous f) : Continuous fun g => ↟ (f g) / ↟ (β g) :=
    (ca.comp h).div (ca.comp (Units.continuous_val.comp β.continuous)) fun _ => ne _
  obtain ⟨θ, hθ⟩ : ∃ θ : K.fixingSubgroup →ₜ* C, ∀ g, θ g = ↟ (α g) / ↟ (β g) :=
    ⟨⟨⟨⟨fun g => ↟ (α g) / ↟ (β g), by simp⟩, by simp [div_mul_div_comm]⟩, cd (Units.continuous_val.comp α.continuous)⟩, fun _ => rfl⟩
  have θ0 (g) : θ g ≠ 0 := by simp [hθ]
  refine absurd (card_le θ (k := fun i g => k i g * θ g) (y := fun j g => ↟ (z j g) / ↟ (β g)) (fun i => (hk i).1.mul θ.continuous) (fun i g h => ?_) ?_
    (fun j => cd (mz j).1) (fun j g h => ?_) ?_ fun j i => ?_) (by rw [Fintype.card_option]; omega)
  · rw [(hk i).2.2, map_mul, eps, hθ g]; field_simp [ne]; ring
  · refine Fintype.linearIndependent_iff.2 fun c h => ?_
    have c0 : c none = 0 := Or.resolve_right (b := θ b = EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C b) (by simpa [(hk _).2.1, sub_eq_zero] using congrFun h b) fun e => hb <| by
      rw [hθ, eps, div_eq_iff (ne _)] at e; exact mul_left_cancel₀ (ne (α b)) (by linear_combination -e)
    exact Option.rec c0 (Fintype.linearIndependent_iff.1 lk (c <| some ·) (funext fun g => by simpa [c0, ← mul_assoc, ← Finset.sum_mul, θ0] using congrFun h g))
  · simp only [(mz j).2.1, hθ, map_mul, map_add, Units.val_mul]; field_simp [ne]; ring
  · refine Fintype.linearIndependent_iff.2 fun c h j => (forall_dual_apply_eq_zero_iff (PadicAlgCl p) _).1 fun φ =>
      Fintype.linearIndependent_iff.1 lz (φ <| c ·) (funext fun g => ?_) j
    have h := congrFun h g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_div_assoc', ← Finset.sum_div, div_eq_zero_iff, ne, or_false] at h ⊢
    simpa only [map_sum, mul_comm (c _), ← Algebra.smul_def, map_smul, map_zero, smul_eq_mul, mul_comm (z _ g)] using congrArg φ h
  · obtain ⟨e, ce, he⟩ := (mz j).2.2 i
    refine ⟨fun g => k i g * (↟ (z j g) / ↟ (β g)) - e g, ((hk i).1.mul (cd (mz j).1)).sub ce, fun g h => ?_⟩
    simp only [(mz j).2.1, (hk i).2.2, he, eps, hθ, map_mul, map_add, Units.val_mul]; field_simp [ne]; ring

open Classical in
theorem exists_cocycles (κ : K.fixingSubgroup →ₜ* C) (b) : ∃ (n : ℕ) (k : Fin n → K.fixingSubgroup → C), (finrank ℚ_[p] K + if κ = EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C then 1 else 0) ≤ n ∧
    LinearIndependent C k ∧ ∀ i, Continuous (k i) ∧ k i b = 0 ∧ ∀ g h, k i (g * h) = k i g + κ g * k i h := by
  let f : cocycles (mat κ) →ₗ[C] C := ⟨⟨fun z => z.1 b (), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let j : LinearMap.ker f →ₗ[C] K.fixingSubgroup → C := ⟨⟨fun z g => z.1.1 g (), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have := finite_cocycles κ
  have e := finBasis C (LinearMap.ker f)
  refine ⟨_, j ∘ e, ?_, e.linearIndependent.map_injOn j fun _ _ _ _ h => Subtype.ext (Subtype.ext (funext₂ fun g _ => congrFun h g)),
    fun i => ⟨(mem_mat.1 (e i).1.2).1, (e i).2, (mem_mat.1 (e i).1.2).2⟩⟩
  linarith [f.finrank_range_add_finrank_ker, finrank_char κ, (LinearMap.range f).finrank_le, finrank_self C]

end ArtinSoluble.L.Crys.CrystallineLifts
