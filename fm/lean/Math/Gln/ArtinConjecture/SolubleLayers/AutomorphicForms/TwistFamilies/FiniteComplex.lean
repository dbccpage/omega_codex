import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.DemushkinPresentation
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Padic
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies.FiniteComplex
open Function Filter Topology Matrix IsLocalRing ArtinSoluble.L.Blk.BlockBundleRank.EulerCharacteristicDuality
variable {A F G m n J : Type} [CommRing A] [Field F] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {r N : ℕ}

lemma exists_rows (P : Matrix m n F) (h : r ≤ P.rank) : ∃ f : Fin r → m, LinearIndependent F (P.submatrix f id).row := by
  obtain ⟨κ, f, inj, sp, li⟩ := exists_linearIndependent' F P.row
  have := Fintype.ofInjective f inj
  rw [rank_eq_finrank_span_row, ← sp, finrank_span_eq_card li, ← Fintype.card_fin r] at h
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le h
  exact ⟨f ∘ e, li.comp e e.2⟩

lemma map_scalar (x : A →+* F) (a : A) : (a • 1 : Matrix n n A).map x = x a • 1 := by ext; simp [one_apply, apply_ite x]

lemma split (red : A →+* F) (hm : Fintype.card m = r + (Fintype.card n + Fintype.card n)) {B U : Matrix n m A} {W D : Matrix m n A} {a : A} (a0 : red a ≠ 0)
    (bw : B * W = a • 1) (ud : U * D = a • 1) (bd : B * D = 0) (uw : U * W = 0) :
    ∃ (s : A) (c : Matrix m (Fin r) A) (l : Matrix (Fin r) m A), red s ≠ 0 ∧ B * c = 0 ∧ l * c = s • 1 ∧
      ∀ {K : Type} [Field K] (x : A →+* K), x s ≠ 0 → ∀ v, B.map x *ᵥ v = 0 → (l.map x *ᵥ v = 0 ↔ ∃ u, v = D.map x *ᵥ u) := by
  obtain ⟨P, hP⟩ : ∃ P, P = a • 1 - W * B - D * U := ⟨_, rfl⟩
  obtain ⟨bp, up⟩ : B * P = 0 ∧ U * P = 0 := by simp [hP, Matrix.mul_sub, ← Matrix.mul_assoc, bw, ud, bd, uw]
  obtain ⟨pw, pd⟩ : P * W = 0 ∧ P * D = 0 := by simp [hP, Matrix.sub_mul, Matrix.mul_assoc, bw, ud, bd, uw]
  have pp : P * P = a • P := by nth_rw 1 [hP]; simp [Matrix.sub_mul, Matrix.mul_assoc, bp, up]
  obtain ⟨f, hf⟩ := exists_rows (r := r) (P.map red) <| by
    let T := (B.map red).mulVecLin.prod (U.map red).mulVecLin
    have le : T.ker ≤ (P.map red).mulVecLin.range := fun v h => ⟨(red a)⁻¹ • v, by
      have h : B.map red *ᵥ v = 0 ∧ U.map red *ᵥ v = 0 := Prod.ext_iff.1 h
      rw [_root_.map_smul, mulVecLin_apply, hP]
      simp only [Matrix.map_sub _ (map_sub red), Matrix.map_mul, map_scalar, sub_mulVec, ← mulVec_mulVec, h]; simp [smul_mulVec, a0]⟩
    have h1 := Submodule.finrank_mono le; have h2 := T.finrank_range_add_finrank_ker; have h3 := T.range.finrank_le
    simp only [Module.finrank_prod, Module.finrank_pi] at h2 h3; rw [rank]; omega
  obtain ⟨g, hg⟩ := exists_rows (r := r) ((P.map red).submatrix f id)ᵀ (by rw [rank_transpose, hf.rank_matrix, Fintype.card_fin])
  obtain ⟨s, c, l, s0, lc, bc, uc, lw, ld⟩ : ∃ (s : A) (c : Matrix m (Fin r) A) (l : Matrix (Fin r) m A),
      red s ≠ 0 ∧ l * c = s • 1 ∧ B * c = 0 ∧ U * c = 0 ∧ l * W = 0 ∧ l * D = 0 := by
    have z {X : Matrix m n A} (h : P * X = 0) : P.submatrix f id * X = 0 := congrArg (submatrix · f id) h
    refine ⟨a * (P.submatrix f g).det, P.submatrix id g, (P.submatrix f g).adjugate * P.submatrix f id, ?_, ?_, congrArg (submatrix · id g) bp,
      congrArg (submatrix · id g) up, by simp [Matrix.mul_assoc, z pw, z pd]⟩
    · rw [_root_.map_mul, red.map_det]
      exact mul_ne_zero a0 ((isUnit_iff_isUnit_det _).1 ((linearIndependent_cols_iff_isUnit (A := red.mapMatrix (P.submatrix f g))).1 hg)).ne_zero
    rw [Matrix.mul_assoc, show P.submatrix f id * P.submatrix id g = a • P.submatrix f g from congrArg (submatrix · f g) pp, Matrix.mul_smul, adjugate_mul, smul_smul]
  refine ⟨a * s, a • c, l, by simp [a0, s0], by simp [bc], by simp [lc, smul_smul], fun x x0 v z => ⟨fun e => ?_, ?_⟩⟩; swap
  · rintro ⟨u, rfl⟩; rw [mulVec_mulVec, ← Matrix.map_mul, ld]; simp
  rw [_root_.map_mul, mul_ne_zero_iff] at x0
  refine ⟨(x a)⁻¹ • U.map x *ᵥ v, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa)
    (f := (l.map x).mulVecLin.prod ((B.map x).mulVecLin.prod (U.map x).mulVecLin))).2
    (fun y => ⟨(x s)⁻¹ • c.map x *ᵥ y.1 + (x a)⁻¹ • (W.map x *ᵥ y.2.1 + D.map x *ᵥ y.2.2), ?_⟩) ?_⟩ <;>
  simp [mulVec_add, mulVec_smul, smul_mulVec, ← Matrix.map_mul, ← Matrix.mul_assoc, lc, bc, uc, lw, ld, bw, ud, bd, uw, Matrix.map_smulₛₗ x x _ (_root_.map_mul x _), x0, e, z]

variable [IsLocalRing A] [IsNoetherianRing A] [Finite (ResidueField A)]

lemma euler {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] A] (mem : (p : A) ∈ maximalIdeal A) {H : Subgroup (PadicHodge.Γ p)} (hH : IsOpen (H : Set (PadicHodge.Γ p))) {ρ : H → n → n → A}
    (one : ∀ i j, ρ 1 i j = if i = j then 1 else 0) (mul : ∀ a b i j, ρ (a * b) i j = ∑ l, ρ a i l * ρ b l j)
    (cts : ∀ (k : ℕ) i j, ∀ᶠ g in 𝓝 1, ρ g i j - ρ 1 i j ∈ maximalIdeal A ^ k) {τ : H × n → n → A}
    (hτ : ∀ a i, τ a i = ρ a.1 i a.2 - if i = a.2 then algebraMap ℤ_[p] A (cyclotomicCharacter (PadicAlgCl p) p a.1.1.toRingEquiv) else 0)
    (M : Type) [AddCommGroup M] [Module A M] [Finite M] : Euler M ρ τ (Nat.card n * (H.index + 1)) := by
  let _ := Module.compHom M (algebraMap ℤ_[p] A)
  obtain ⟨m, le⟩ := Demushkin.exists_pow_le A M
  have k (a) (h) := Module.mem_annihilator.1 (@le a h)
  let α : LocEuler.Act H (n → M) := ⟨fun g => .mk' (fun v i => ∑ j, ρ g i j • v j) fun _ _ => by ext; simp [Finset.sum_add_distrib],
    by simp [one], fun a b v => by ext; simp only [AddMonoidHom.mk'_apply, mul, Finset.sum_smul, Finset.smul_sum, smul_smul]; exact Finset.sum_comm⟩
  have t : IsTorsionKilledByPow p (n → M) := ⟨m, fun v => by rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow]; exact funext fun i => k _ (Ideal.pow_mem_pow mem m) _⟩
  have := LocEuler.card_Z_padic hH (τ := α) ⟨inferInstance, t, (eventually_all.2 fun i : n × n => cts m i.1 i.2).mono fun g h v =>
    Eq.trans (funext fun i => Finset.sum_congr rfl fun j _ => by rw [← sub_eq_zero, ← sub_smul]; exact k _ (h (i, j)) _) (α.one v)⟩
  have e (g) (v : n → M) : α g v - pmul (cyclotomicCharacter (PadicAlgCl p) p g.1.toRingEquiv).1 v = fun i => ∑ l, τ (g, l) i • v l := by
    rw [pmul_eq_smul t]; ext i; simp only [hτ, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Fintype.sum_ite_eq]; rfl
  rw [Nat.card_fun, ← pow_mul] at this
  refine Eq.trans (Nat.card_congr ((Equiv.curry _ _ _).subtypeEquiv fun h => ?_)) (this.trans (congrArg (_ * AddSubgroup.index ·) ?_))
  · refine ⟨fun c => ⟨fun a b => funext (c.1 a b), (eventually_all.2 fun i => (c.2 i).eventually_eq 1).mono fun g e =>
      funext fun i => (e i).trans (by simpa [one] using c.1 1 1 i)⟩, fun c => ⟨fun a b => congrFun (c.1 a b), fun i => (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_⟩⟩
    rw [← map_mul_left_nhds_one, eventually_map]
    exact c.2.mono fun a e => by have := c.1 g a; rw [e, map_zero, add_zero] at this; exact congrFun this i
  apply le_antisymm <;> refine (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun a => ?_)
  · exact (congrArg (· ∈ rel M τ) (e a.1 a.2)).mpr (sum_mem_rel _ _)
  · exact AddSubgroup.subset_closure ⟨(a.1.1, Pi.single a.1.2 a.2), (e _ _).trans (by simp [Pi.single_apply])⟩

variable [IsAdicComplete (maximalIdeal A) A] [Group G] [TopologicalSpace G] [CompactSpace G] {ρ : G → n → n → A}
local notation "𝔮" k:max => Ideal.Quotient.mk (maximalIdeal A ^ k)

lemma eq_of {a b : A} (h : ∀ k : ℕ, (𝔮 k) a = (𝔮 k) b) : a = b := (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)).2 fun k => by
  rw [smul_eq_mul, Ideal.mul_top]; exact h k

variable (ρ) in
def Pres (x : m → G × n) (B : Matrix n m A) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module A M] (k : ℕ), maximalIdeal A ^ k ≤ Module.annihilator A M → Gens M ρ x ∧ Rels M ρ x B

lemma exists_pres [Nonempty n] {τ : J → n → A} (E : ∀ (M : Type) [AddCommGroup M] [Module A M] [Finite M], Euler M ρ τ N) (j : n → J) :
    ∃ (x : Fin (N + Nat.card n) → G × n) (B : _) (W : Matrix (Fin (N + Nat.card n)) n A), Pres ρ x B ∧ B * W = (of (τ ∘ j)).det • (1 : Matrix n n A) := by
  have : Finite (A ⧸ maximalIdeal A) := ‹Finite (ResidueField A)›
  have (k : ℕ) : Finite (A ⧸ maximalIdeal A ^ k) := finite_quotient_iff.2 ⟨k, le_rfl⟩
  obtain ⟨x, gens⟩ := exists_gens (maximalIdeal A) (E _)
  choose B P _ W hW using fun k : ℕ => exists_finite (ρ := fun g i j => (𝔮 k) (ρ g i j)) (τ := fun a i => (𝔮 k) (τ a i)) (x := x) (fun M _ _ _ => by
    let _ := Module.compHom M (𝔮 k)
    exact ⟨E M, gens M fun a m => (Demushkin.exists_pow_le A M).imp fun k le => le (Ideal.pow_mem_pow m k)⟩) j
  obtain ⟨B, rfl⟩ : ∃ b : ℕ → n → _ → A, B = fun k i l => (𝔮 k) (b k i l) := ⟨fun k i l => (B k i l).out, by simp⟩
  choose V hV using fun k i l => Ideal.Quotient.mk_surjective (W k (Pi.single i 1) l)
  have lim (B : ℕ → n → Fin (N + Nat.card n) → A) :
      ∃ b : Matrix n _ A, ∀ k : ℕ, ∀ᶠ t in Ultrafilter.of (atTop : Filter ℕ), k ≤ t ∧ ∀ i l, B t i l - b i l ∈ maximalIdeal A ^ k := by
    choose b h using fun i l => Demushkin.exists_ultrafilter_adic_limit₂ (.of atTop) (B · i l)
    exact ⟨b, fun k => .and (Ultrafilter.of_le _ (eventually_ge_atTop k)) (eventually_all.2 fun i => eventually_all.2 fun l => h i l k)⟩
  obtain ⟨b, hb⟩ := lim B; obtain ⟨w, hw⟩ := lim V
  refine ⟨x, b, wᵀ, fun M _ _ k le => ?_, Matrix.ext fun i a => eq_of fun k => ?_⟩
  · obtain ⟨t, l, h⟩ := (hb k).exists
    have e (i l) (y : M) : b i l • y = B t i l • y := (sub_eq_zero.1 ((sub_smul ..).symm.trans (Module.mem_annihilator.1 (le (h i l)) y))).symm
    simp only [Rels, e]
    let _ := Module.IsTorsionBySet.module (I := maximalIdeal A ^ t) (M := M) fun m a => Module.mem_annihilator.1 (le (Ideal.pow_le_pow_right l a.2)) m
    exact P t M
  obtain ⟨t, ⟨l, h⟩, -, h'⟩ := ((hb k).and (hw k)).exists
  have e := congrArg (Ideal.Quotient.factor (Ideal.pow_le_pow_right l)) ((hW t (Pi.single a 1) i).trans (congrArg (· * _) ((𝔮 t).map_det (of (τ ∘ j))).symm))
  simp only [← Ideal.Quotient.eq] at h h'
  by_cases c : i = a <;> simpa [← hV, h, h', mul_apply, c] using e

variable (ρ) in
def Z : Submodule A (G × n → A) := ⨅ k : ℕ, (matrixCocycles _ ρ A).comap ((maximalIdeal A ^ k).mkQ.compLeft _)
lemma mem_Z {h} : h ∈ Z ρ ↔ ∀ k : ℕ, Coc ρ fun g => (𝔮 k) (h g) := Submodule.mem_iInf _
lemma mem_Z' {h} : h ∈ Z ρ ↔ (∀ a b i, h (a * b, i) = h (a, i) + ∑ j, ρ a i j * h (b, j)) ∧ ∀ (k : ℕ) i a, ∀ᶠ b in 𝓝 a, h (b, i) - h (a, i) ∈ maximalIdeal A ^ k := by
  refine mem_Z.trans (forall_and.trans (and_congr ⟨fun c a b i => eq_of fun k => ?_, fun c k a b i => ?_⟩ ?_))
  · simpa [Algebra.smul_def] using c k a b i
  · simp [c, Algebra.smul_def]
  simp only [IsLocallyConstant.iff_eventually_eq, Ideal.Quotient.eq]

variable {x : m → G × n} {B : Matrix n m A} (P : Pres ρ x B)
include P
lemma Pres.quot (k : ℕ) : Gens (A ⧸ maximalIdeal A ^ k) ρ x ∧ Rels (A ⧸ maximalIdeal A ^ k) ρ x B := P _ k Ideal.annihilator_quotient.ge
lemma Pres.ext {k : ℕ} {a b : G × n → A ⧸ maximalIdeal A ^ k} (c : Coc ρ a) (d : Coc ρ b) (e : ∀ l, a (x l) = b (x l)) : a = b :=
  sub_eq_zero.1 ((P.quot k).1 _ ((matrixCocycles (A ⧸ maximalIdeal A ^ k) ρ A).sub_mem (x := a) (y := b) c d) fun l => sub_eq_zero.2 (e l))
lemma Pres.inj {a b} (c : a ∈ Z ρ) (d : b ∈ Z ρ) (e : ∀ l, a (x l) = b (x l)) (g) : a g = b g :=
  eq_of fun k => congrFun (P.ext (mem_Z.1 c k) (mem_Z.1 d k) fun l => congrArg _ (e l)) g
lemma Pres.rel {a} (c : a ∈ Z ρ) (i) : ∑ l, B i l * a (x l) = 0 := eq_of fun k => by
  simpa [Algebra.smul_def] using ((P.quot k).2 _).2 ⟨_, mem_Z.1 c k, fun _ => rfl⟩ i

lemma Pres.lift {C : Matrix m J A} (z : B * C = 0) (j) : ∃ a ∈ Z ρ, ∀ l, a (x l) = C l j := by
  choose a c e using fun k : ℕ => Ideal.Quotient.mk_surjective.comp_left.exists.1 (((P.quot k).2 fun l => (𝔮 k) (C l j)).1 fun i => by
    simpa [mul_apply, Algebra.smul_def] using congrArg (𝔮 k) (Matrix.ext_iff.2 z i j))
  choose b h using fun g => IsPrecomplete.prec' (I := maximalIdeal A) (a · g) fun {k t} l => by
    have le := Ideal.pow_le_pow_right (I := maximalIdeal A) l
    rw [smul_eq_mul, Ideal.mul_top]
    exact congrFun (P.ext (c k) ((c t).map (Submodule.factor le)) fun l => (e k l).trans (congrArg (Submodule.factor le) (e t l)).symm) g
  simp only [smul_eq_mul, Ideal.mul_top] at h
  exact ⟨b, mem_Z.2 fun k => (congrArg (Coc ρ) (funext (h · k))).mp (c k), fun l => eq_of fun k => (Eq.symm (h _ k)).trans (e k l)⟩

lemma Pres.point {K : Type} [NormedField K] [IsUltrametricDist K] (f : A →+* K) (le : ∀ a, ‖f a‖ ≤ 1) (lt : ∀ a ∈ maximalIdeal A, ‖f a‖ < 1) {y : G → n → K}
    (c : Continuous y) (mul : ∀ a b i, y (a * b) i = y a i + ∑ j, f (ρ a i j) * y b j) :
    (∀ i, ∑ l, f (B i l) * y (x l).1 (x l).2 = 0) ∧ ((∀ l, y (x l).1 (x l).2 = 0) → ∀ g i, y g i = 0) := by
  suffices h : ∀ δ > 0, (∀ i, ‖∑ l, f (B i l) * y (x l).1 (x l).2‖ ≤ δ) ∧ ((∀ l, y (x l).1 (x l).2 = 0) → ∀ g i, ‖y g i‖ ≤ δ) from
    ⟨fun i => norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun δ d => (h δ d).1 i),
      fun z g i => norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun δ d => (h δ d).2 z g i)⟩
  intro δ d
  obtain ⟨_, hf⟩ : ∃ _ : Module A K, ∀ (a : A) (v : K), a • v = f a * v := ⟨.compHom K f, fun _ _ => rfl⟩
  have ball {r : ℝ} (h : 0 < r) : ∃ N : Submodule A K, ∀ v, v ∈ N ↔ ‖v‖ ≤ r :=
    ⟨⟨⟨⟨{v | ‖v‖ ≤ r}, fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)⟩, by simp [h.le]⟩,
      fun a v m => by simpa [hf] using norm_mul_le_of_le (le a) m⟩, fun _ => .rfl⟩
  obtain ⟨R, R0, bd⟩ := (isCompact_range c).isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := ball R0
  obtain ⟨T, hT⟩ : ∃ T : Submodule A N, ∀ v, T.mkQ v = 0 ↔ ‖v.1‖ ≤ δ := (ball d).elim fun T h => ⟨T.comap N.subtype, fun v => by simp [h]⟩
  obtain ⟨k, kill⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal A) (J := Module.annihilator A (N ⧸ T)) (fun a m =>
    (exists_pow_lt_of_lt_one (div_pos d R0) (lt a m)).imp fun k l => Module.mem_annihilator.2 (T.mkQ_surjective.forall.2 fun v => (hT (a ^ k • v)).2 (by
      simpa [hf, R0.ne'] using norm_mul_le_of_le ((norm_pow _ k).trans_le l.le) ((hN _).1 v.2)))) (IsNoetherian.noetherian _)
  obtain ⟨z, hz⟩ : ∃ z : G × n → N, ∀ g, z g = y g.1 g.2 := ⟨fun g => ⟨_, (hN _).2 ((norm_le_pi_norm _ g.2).trans (bd _ ⟨g.1, rfl⟩))⟩, fun _ => rfl⟩
  have co : Coc ρ fun g => T.mkQ (z g) := ⟨fun a b i => by
    simp only [← _root_.map_smul, ← map_sum, ← _root_.map_add]; exact congrArg _ (Subtype.ext (by simp [hz, hf, mul])),
    fun i => (IsLocallyConstant.iff_eventually_eq _).2 fun g => (Metric.continuous_iff'.1 (continuous_pi_iff.1 c i) g δ d).mono fun a l => by
      rw [← sub_eq_zero, ← _root_.map_sub, hT]; simpa [hz, dist_eq_norm] using l.le⟩
  obtain ⟨gens, rels⟩ := P _ k kill
  exact ⟨fun i => by simpa [hf, hz] using (hT (∑ l, B i l • z (x l))).1 ((map_sum ..).trans ((rels _).2 ⟨_, co, fun _ => rfl⟩ i)),
    fun o g i => by simpa [hz] using (hT _).1 (congrFun (gens _ co fun l => (hT _).2 (by simp [hz, o, d.le])) (g, i))⟩
end ArtinSoluble.X.CohomologyInFamilies.FiniteComplex
