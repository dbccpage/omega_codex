import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.BranchTransfer
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.ValuesOnModules

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Tf
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open UltrafilterModuleSystem
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ : ExponentialSizeIndexSets b}
abbrev cI (b : Base) (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] : ExponentialSizeIndexSets b := { ι := fun _ => T, small := ⟨Real.log (card T), .of_forall fun j =>
  le_mul_of_one_le_right (Real.log_natCast_nonneg _) (b.ge j)⟩ }
theorem most_all {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {p : (ℕ → T) → Prop} (h : ∀ᶠ q in most (cI b T), p q) (q) : p q := by
  have : 𝓟 {q} ≤ most (cI b T) := le_countableGenerate_iff_of_countableInterFilter.2 (by
    rintro _ ⟨f, a, e, rfl⟩ _ rfl
    exact ⟨card T, e.mono fun j e => (Finset.single_le_sum (fun x _ => a j x) (Finset.mem_univ _)).trans e⟩)
  exact this h rfl
theorem le_anti {x y : S.X ι} (h : S.MatrixCarriesInto (fun _ => 1) x y) (h' : S.MatrixCarriesInto (fun _ => 1) y x) : x = y := by
  rcases le_total y.mean x.mean with a | a
  · exact (op_one' x).symm.trans (h.eq q1 a)
  · exact (h'.eq q1 a).symm.trans (op_one' y)
theorem ex_blk {α β : Type} [Fintype α] [Fintype β] (e : β ↪ α) {n : ℕ} (h : card α = (n + 1) * card β) :
    ∃ g : (β × Fin (n - 1 + 1)) × Option (Fin n) → α × Fin (n - 1 + 1), g.Bijective ∧ (∀ p, g (p, none) = (e p.1, p.2)) ∧
      ∀ p i, (g (p, some i)).1 ∉ Set.range e ∧ ((g (p, some i)).2 : ℕ) = i := by
  have c : Fin n → (β × Fin (n - 1 + 1) ≃ ↥(Set.range e)ᶜ) := fun i => equivOfCardEq (by
    have := i.pos
    rw [card_compl_set, card_range, card_prod, card_fin, h, Nat.sub_add_cancel this, add_mul, one_mul, Nat.add_sub_cancel, mul_comm])
  refine ⟨fun x => x.2.elim (e x.1.1, x.1.2) fun i => (c i x.1, i.castLE (by omega)), (bijective_iff_injective_and_card _).2 ⟨?_, by simp [h]; ring⟩,
    fun _ => rfl, fun p i => ⟨(c i p).2, rfl⟩⟩
  rintro ⟨p, _ | i⟩ ⟨p', _ | i'⟩ a <;> obtain ⟨a, a'⟩ := Prod.ext_iff.1 a
  · exact congrArg (·, none) (Prod.ext (e.injective a) a')
  · exact ((c i' p').2 ⟨_, a⟩).elim
  · exact ((c i p).2 ⟨_, a.symm⟩).elim
  · obtain rfl : i = i' := Fin.ext (congrArg Fin.val a' :)
    exact congrArg (·, some i) ((c i).injective (Subtype.ext a))
section
variable {R α β : Type} [CommRing R] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : β ↪ α) {t : Matrix α α R}
theorem sub_r (h : ∀ x ∉ Set.range e, ∀ y, t x (e y) = 0) : mx R e * t.submatrix e e = t * mx R e := by
  ext x y
  rw [Vl.mul_functionMatrix]
  by_cases m : x ∈ Set.range e
  · obtain ⟨x, rfl⟩ := m; simp [mx, mul_apply]
  · rw [h x m]; exact Finset.sum_eq_zero fun z _ => mul_eq_zero_of_left (if_neg fun w => m ⟨_, w.symm⟩) _
theorem sub_l (h : ∀ x ∉ Set.range e, ∀ y, t (e y) x = 0) : (mx R e)ᵀ * t = t.submatrix e e * (mx R e)ᵀ := by
  simpa using congrArg transpose (sub_r e (t := tᵀ) h).symm
theorem sub_mul (u : Matrix α α R) (h : ∀ x ∉ Set.range e, ∀ y, t x (e y) = 0) : (u * t).submatrix e e = u.submatrix e e * t.submatrix e e := by
  ext x y
  rw [submatrix_apply, ← Vl.mul_functionMatrix (u * t) e, Matrix.mul_assoc, ← sub_r e h, ← Matrix.mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => congrArg (· * _) (Vl.mul_functionMatrix _ _ _ _)
theorem sub_unit (u : IsUnit t) (h : ∀ x ∉ Set.range e, ∀ y, t x (e y) = 0) : IsUnit (t.submatrix e e) := let ⟨w, a⟩ := u.exists_left_inv
  .of_mul_eq_one_right (w.submatrix e e) (by rw [← sub_mul e w h, a, submatrix_one_embedding])
variable {e} {n : ℕ} {g : (β × Fin (n - 1 + 1)) × Option (Fin n) → α × Fin (n - 1 + 1)}
  (a : g.Bijective ∧ (∀ p, g (p, none) = (e p.1, p.2)) ∧ ∀ p i, (g (p, some i)).1 ∉ Set.range e ∧ ((g (p, some i)).2 : ℕ) = i)
include a
theorem blk_fac {d : α → ℕ} (h : ∀ x ∉ Set.range e, ∀ y, d (e y) ≠ d x) {x x'} (w : (g x).2 + (n - 1 + 1) * d (g x).1 = (g x').2 + (n - 1 + 1) * d (g x').1) : x.2 = x'.2 := by
  have w1 : d (g x).1 = d (g x').1 := by simpa [Nat.add_mul_div_left, Nat.div_eq_of_lt (Fin.is_lt _)] using congrArg (· / (n - 1 + 1)) w
  have w2 : ((g x).2 : ℕ) = (g x').2 := by rw [w1] at w; omega
  obtain ⟨x, _ | u⟩ := x <;> obtain ⟨x', _ | u'⟩ := x'
  · rfl
  · rw [a.2.1] at w1; exact (h _ (a.2.2 _ _).1 _ w1).elim
  · rw [a.2.1] at w1; exact (h _ (a.2.2 _ _).1 _ w1.symm).elim
  · rw [(a.2.2 _ _).2, (a.2.2 _ _).2] at w2; exact congrArg some (Fin.ext w2)
theorem blk_in : mx R g * mx R (·, none) = mx R e ⊗ₖ (1 : Matrix _ _ R) ∧ (mx R (·, none))ᵀ = (mx R e)ᵀ ⊗ₖ (1 : Matrix (Fin (n - 1 + 1)) _ R) * mx R g := by
  constructor
  · ext ⟨x, i⟩ ⟨x', i'⟩; by_cases u : x = e x' <;> simp [mx, mul_apply, a.2.1, one_apply, u]
  · ext ⟨x, i⟩ ⟨⟨x', i'⟩, _ | u⟩ <;> rw [Vl.mul_functionMatrix]
    · by_cases u : x' = x <;> simp [mx, a.2.1, one_apply, u, eq_comm (a := i)]
    · have := (a.2.2 (x', i') u).1
      exact (if_neg (by simp)).trans (mul_eq_zero_of_left (if_neg fun w => this ⟨_, Eq.symm w⟩) _).symm
theorem blk_eq (h : ∀ x ∉ Set.range e, ∀ y, t x y = (if x = y then 1 else 0) ∧ t y x = if y = x then 1 else 0) :
    t ⊗ₖ (1 : Matrix (Fin (n - 1 + 1)) _ R) * mx R g = mx R g * blockDiagonal fun q => q.elim (t.submatrix e e ⊗ₖ 1) fun _ => 1 := by
  ext x ⟨x', u⟩
  obtain ⟨⟨x, v⟩, rfl⟩ := a.1.2 x
  have : ∀ s : Matrix _ _ R, (mx R g * s) (g (x, v)) (x', u) = s (x, v) (x', u) := fun s => by simp [mx, mul_apply, a.1.1.eq_iff]
  rw [this, Vl.mul_functionMatrix, kronecker_apply, blockDiagonal_apply]
  have o : ∀ s s' : α × Fin (n - 1 + 1), (if s.1 = s'.1 then (1 : R) else 0) * (1 : Matrix _ _ R) s.2 s'.2 = if s = s' then 1 else 0 := fun s s' => by
    by_cases s.1 = s'.1 <;> simp [*, one_apply, Prod.ext_iff]
  cases v
  · cases u
    · rw [a.2.1, a.2.1, if_pos rfl]; rfl
    · rw [(h _ (a.2.2 _ _).1 _).2, o]; simp [a.1.1.eq_iff]
  · rw [(h _ (a.2.2 _ _).1 _).1, o]; simp [a.1.1.eq_iff, one_apply, ite_and]; split_ifs <;> rfl
end
theorem block_piece_eq {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {x : S.X (ι.mul (cI b T))} {y w} (p : S.IsDirectSumOfPieces x y) (q : T)
    (h : S.MatrixCarriesInto (κ := ι.mul (cI b T)) (fun _ => mx _ (·, q)) w x) (h' : S.MatrixCarriesInto (ι := ι.mul (cI b T)) (fun _ => (mx _ (·, q))ᵀ) x w) : y (fun _ => q) = w := by
  have P := piecesStatement_holds _ _ _ S
  have o : blockDiagonalFamily (R := R) (ι := ι) (κ := ι) (ν := cI b T) (fun _ _ => 1) = fun _ => 1 := funext fun _ => blockDiagonal_one
  have a := le_bd (S := S) (θ := fun _ _ => 1) (o ▸ q1) (fun _ => q) q1 w
  rw [o, op_one', op_one'] at a
  have m : SmallnessTransfers₂ ι (ι.mul (cI b T)) := .of 1 one_pos (.of_forall fun j => by
    rw [one_mul, Nat.cast_le]; exact card_le_of_injective (·, q) (Prod.mk_left_injective q))
  have k : ∀ {x x' : S.X (ι.mul (cI b T))} {y y'}, S.IsDirectSumOfPieces x y → S.IsDirectSumOfPieces x' y' → S.MatrixCarriesInto (fun j => mx _ (·, q) * (mx (R j) fun a : ι.ι j => (a, q))ᵀ) x x' →
      S.MatrixCarriesInto (fun _ => 1) (y fun _ => q) (y' fun _ => q) := fun p p' l =>
    il.mono _ _ _ _ (most_all ((P.into (fun _ t => {s | t = q ∧ s = (1, 1)}) _ _ _ _ p p').1 (il.mono _ _ _ _ l (.of_forall fun j => ?_))) fun _ => q)
      (.of_forall fun j s a => Submodule.subset_span ⟨rfl, Prod.ext a.1 a.2⟩)
  · have c := P.cp (ν := cI b T) 1 w
    have r := lw.rename_one₂ (S := S) (ι := ι) (fun j => (1 : Rg G (cI b T)) j q) (.of_forall fun _ => rfl) w
    exact le_anti (r ▸ k p c (a.1.mul h' m)) (r ▸ k c p (h.mul a.2 m))
  · rintro s ⟨t, θ, ⟨rfl, e⟩, e'⟩
    refine Submodule.subset_span ⟨congrArg Prod.fst e, e'.trans ?_⟩
    obtain rfl : θ = 1 := congrArg Prod.snd e
    ext ⟨a, u⟩ ⟨a', u'⟩
    by_cases f : u = t <;> by_cases f' : u' = t <;> simp [mx, mul_apply, one_apply, single_apply, f, f', eq_comm (a := t), eq_comm (a := a)]

variable {μ ν : ExponentialSizeIndexSets b} {g : ∀ j, κ.ι j → ι.ι j} {d : ∀ j, ι.ι j → ℕ} {ρ : Rg G ι}
theorem auxiliary_matrix_lemma (q : S.AsymptoticMatrixCondition (ι := κ) (κ := ι) fun j => mx _ (g j)) (f : IsConstantOnFibres d ρ) (X) :
    S.gr d ρ (S.op (fun j => mx _ (g j)) X) = S.op (fun j => mx _ (g j)) (S.gr (fun j x => d j (g j x)) (fun j x => ρ j (g j x)) X) :=
  lw.gr_op _ _ _ _ _ _ (fun j _ _ => f j _ _) f q (.of_forall fun j => ⟨fun a x => by
    by_cases u : a = g j x <;> simp [mx, u], fun a x u => by by_contra v; exact u (if_neg fun w => v (congrArg _ w))⟩) X
theorem gr_c (f : IsConstantOnFibres d ρ) (Z) : S.gr (ι := ι.mul μ) (fun j a => d j a.1) (fun j a => ρ j a.1) (S.cp 1 Z) = S.cp 1 (S.gr d ρ Z) :=
  lw.grading_copies_compat _ _ _ _ _ _ f (fun j _ _ => f j _ _) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => by simp) Z
theorem op_c {t : Mat R κ ι} (q : S.AsymptoticMatrixCondition t) (Z) : S.op (Lf.k1 t μ) (S.cp 1 Z) = S.cp 1 (S.op t Z) := lw.copies_operator_compat 1 1 _ _ q q1 (.of_forall fun _ _ _ _ => rfl) Z
theorem le_c {s : Mat R κ ι} {x x'} (a : S.MatrixCarriesInto s x x') : S.MatrixCarriesInto (Lf.k1 s μ) (S.cp 1 x) (S.cp 1 x') := MatrixCarriesInto.tn a (.of_forall fun j q' q =>
  Submodule.mem_span_singleton.2 ⟨(1 : Matrix _ _ (R j)) q' q, by ext; simp [mul_comm]⟩)
theorem exists_pieces_of_graded_fixed {X : S.X (ι.mul ν)} {D} (s : S.gr D 1 X = X) (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ x x', D j x = D j x' → x.2 = x'.2) : ∃ y, S.IsDirectSumOfPieces X y :=
  ((piecesStatement_holds _ _ _ S).ex X (fun _ q => equivFin _ q) fun _ _ _ a => (equivFin _).injective (Fin.ext a)).2 ((il.split _ _).2 (Into.span ((il.split _ _).1 s) (h.mono fun j a => by
    rintro _ ⟨c, rfl⟩
    exact Submodule.subset_span ⟨Function.extend (D j) (fun x => c (equivFin _ x.2)) 0, congrArg diagonal (funext fun x => Function.FactorsThrough.extend_apply
      (fun x x' w => congrArg (fun u => c (equivFin _ u)) (a x x' w)) _ x)⟩)))
theorem sqrt_mul_dist_eq_dist_of_pieces {n : ℕ} {X X' : S.X (ι.mul (cI b (Option (Fin n))))} {y y'} (p : S.IsDirectSumOfPieces X y) (p' : S.IsDirectSumOfPieces X' y') (h : ∀ i, y (fun _ => some i) = y' fun _ => some i) :
    √(n + 1 : ℕ) * dist X X' = dist (y fun _ => none) (y' fun _ => none) := by
  obtain ⟨f, F, -, F'⟩ := (piecesStatement_holds _ _ _ S).dist _ _ _ _ p p'
  have := tendsto_nhds_unique F ((tendsto_finset_sum Finset.univ fun i _ => (most_all F' fun _ => i).pow 2).div_const (card (Option (Fin n)) : ℝ))
  refine (pow_left_inj₀ (by positivity) dist_nonneg two_ne_zero).1 ?_
  rw [mul_pow, this, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp [sum_option, h]; field_simp

section
variable {n : ℕ} {e : ∀ j, κ.ι j ↪ ι.ι j} {g : ∀ j, ((κ.mul (cI b (Fin (n - 1 + 1)))).mul (cI b (Option (Fin n)))).ι j → (ι.mul (cI b (Fin (n - 1 + 1)))).ι j} {θ : Mat R ι ι} {Z : S.X ι} {z : S.X κ} {X : S.X ((κ.mul (cI b (Fin (n - 1 + 1)))).mul (cI b (Option (Fin n))))}
  (h : ∀ᶠ j in (b.U : Filter ℕ), card (ι.ι j) = (n + 1) * card (κ.ι j) ∧ IsUnit (θ j) ∧ ∀ x ∉ Set.range (e j), ρ j x = 1 ∧ (∀ y, d j (e j y) ≠ d j x) ∧
    ∀ y, θ j x y = (if x = y then 1 else 0) ∧ θ j y x = if y = x then 1 else 0)
  (hg : ∀ᶠ j in (b.U : Filter ℕ), (g j).Bijective ∧ (∀ p, g j (p, none) = (e j p.1, p.2)) ∧ ∀ p i, (g j (p, some i)).1 ∉ Set.range (e j) ∧ ((g j (p, some i)).2 : ℕ) = i)
  (qt : S.AsymptoticMatrixCondition (ι := (κ.mul (cI b (Fin (n - 1 + 1)))).mul (cI b (Option (Fin n)))) (κ := ι.mul (cI b (Fin (n - 1 + 1)))) fun j => mx _ (g j)) (hX : S.op (κ := ι.mul (cI b (Fin (n - 1 + 1)))) (fun j => mx _ (g j)) X = S.cp 1 Z)
include qt hX
theorem two_s (sp : S.gr d 1 Z = Z) (D : ∀ j, (ι.mul (cI b (Fin (n - 1 + 1)))).ι j → ℕ) (a : ∀ j q a a', D j (a, q) ≤ D j (a', q) ↔ d j a ≤ d j a') : S.gr (fun j x => D j (g j x)) 1 X = X :=
  inj qt ((auxiliary_matrix_lemma (ρ := 1) qt (fun _ _ _ _ => rfl) X).symm.trans (by rw [hX, lw.grading_copies_compat d _ 1 1 1 1 (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) a (fun _ _ _ => rfl), sp]))
include h hg
theorem two_p (sp : S.gr d 1 Z = Z) : ∃ y, S.IsDirectSumOfPieces X y := by
  have := two_s qt hX sp (fun j a => a.2.1 + (n - 1 + 1) * d j a.1) fun _ _ _ _ => Nat.add_le_add_iff_left.trans (Nat.mul_le_mul_left_iff (n - 1).succ_pos)
  refine exists_pieces_of_graded_fixed this ?_
  filter_upwards [h, hg] with j a a' x x' w using blk_fac (d := d j) (x := x) (x' := x') a' (fun x m => (a.2.2 x m).2.1) w
theorem two_y {y} (p : S.IsDirectSumOfPieces X y) (l : S.MatrixCarriesInto (fun j => mx _ (e j)) z Z) (l' : S.MatrixCarriesInto (fun j => (mx _ (e j))ᵀ) Z z) : y (fun _ => none) = S.cp 1 z := by
  have cm : SmallnessTransfers₂ (κ.mul (cI b (Fin (n - 1 + 1)))) (ι.mul (cI b (Fin (n - 1 + 1)))) := .of 1 one_pos (.of_forall fun j => by
    rw [one_mul, Nat.cast_le]; exact card_le_of_injective (Prod.map (e j) id) ((e j).injective.prodMap Function.injective_id))
  have cm' : SmallnessTransfers₂ (ι.mul (cI b (Fin (n - 1 + 1)))) (κ.mul (cI b (Fin (n - 1 + 1)))) := .of (n + 1 : ℕ) (by positivity) (h.mono fun j a => by
    rw [← Nat.cast_mul, Nat.cast_le]; exact le_of_eq (by simp only [card_prod, a.1, mul_assoc]))
  have l1 := le_c (μ := (cI b (Fin (n - 1 + 1)))) l
  have l2 := MatrixCarriesInto.op qt X
  rw [← hX] at l1
  rw [hX] at l2
  exact block_piece_eq p none (Lf.canL qt cm (l1.congr (hg.mono fun j a => (blk_in a).1))) (((le_c l').mul l2 cm').congr (hg.mono fun j a => (blk_in a).2))
theorem two_d {y} (p : S.IsDirectSumOfPieces X y) (fb : IsConstantOnFibres d ρ) (sp : S.gr d 1 Z = Z) (y0 : y (fun _ => none) = S.cp 1 z) : √(n + 1 : ℕ) * dist (S.op θ (S.gr d ρ Z)) Z =
    dist (S.op (ι := κ) (κ := κ) (fun j => (θ j).submatrix (e j) (e j)) (S.gr (fun j => d j ∘ e j) (fun j => ρ j ∘ e j) z)) z := by
  have P := piecesStatement_holds _ _ _ S
  have qθ : S.AsymptoticMatrixCondition θ := qU (h.mono fun _ a => a.2.1)
  have qk : S.AsymptoticMatrixCondition (Lf.k1 θ (cI b (Fin (n - 1 + 1)))) := lw.quasiIso_kronecker _ _ qθ q1
  obtain ⟨τ, τ0, τ1, eq⟩ : ∃ τ : ∀ j, (cI b (Option (Fin n))).ι j → Matrix ((κ.mul (cI b (Fin (n - 1 + 1)))).ι j) ((κ.mul (cI b (Fin (n - 1 + 1)))).ι j) (R j), (τ · none) = Lf.k1 (ι := κ) (κ := κ) (fun j => (θ j).submatrix (e j) (e j)) (cI b (Fin (n - 1 + 1))) ∧
      (∀ i, (τ · (some i)) = fun _ => 1) ∧ ∀ᶠ j in (b.U : Filter ℕ), Lf.k1 θ (cI b (Fin (n - 1 + 1))) j * mx (R j) (g j) = mx (R j) (g j) * blockDiagonalFamily τ j :=
    ⟨fun j q => q.elim ((θ j).submatrix (e j) (e j) ⊗ₖ 1) fun _ => 1, rfl, fun _ => rfl, (h.and hg).mono fun j a => blk_eq (t := θ j) a.2 fun x m => (a.1.2.2 x m).2.2⟩
  obtain ⟨q2, e2⟩ := qC (lw.qi_mul _ _ qk qt) eq
  have qb : S.AsymptoticMatrixCondition (blockDiagonalFamily τ) := (lw.quasiIso_of_mul _ _ sim0 q2).2
  have qs : S.AsymptoticMatrixCondition (ι := κ) (κ := κ) fun j => (θ j).submatrix (e j) (e j) := qU (h.mono fun j a => sub_unit _ a.2.1 fun x m y =>
    ((a.2.2 _ m).2.2 _).1.trans (if_neg fun w => m ⟨_, w.symm⟩))
  have f0 : IsConstantOnFibres (ι := ι.mul (cI b (Fin (n - 1 + 1)))) (fun j a => d j a.1) fun j a => ρ j a.1 := fun j _ _ => fb j _ _
  have p' := P.op τ _ _ (P.gr (fun j x => d j (g j x).1) (fun j x => ρ j (g j x).1) _ _ (fun j _ _ => fb j _ _) p) qb
  have p1 := P.gr (fun j x => d j (g j x).1) 1 _ _ (fun _ _ _ _ => rfl) p
  rw [two_s qt hX sp (fun j a => d j a.1) fun _ _ _ _ => Iff.rfl] at p1
  have F := sqrt_mul_dist_eq_dist_of_pieces p' p fun i => by
    have := most_all ((P.congr _ _ _ p1).1 p) fun _ => some i
    beta_reduce at this ⊢
    rw [τ1, lw.op_one, lw.gr_congr (ι := κ.mul (cI b (Fin (n - 1 + 1)))) _ (fun j a => d j (g j (a, some i)).1) _ 1 ((h.and hg).mono fun j a =>
      ⟨fun _ _ => Iff.rfl, funext fun x => (a.1.2.2 _ (a.2.2.2 x i).1).1⟩) (fun j _ _ => fb j _ _) fun _ _ _ _ => rfl]
    exact this
  beta_reduce at F
  rw [← (lw.op_iso _ qt).1.dist_eq, ← lw.op_mul _ _ qt qb, e2, lw.op_mul _ _ qk qt, ← auxiliary_matrix_lemma qt f0, hX, gr_c fb, op_c qθ, (lw.cp_iso _).dist_eq, y0, τ0,
    lw.gr_congr (ι := κ.mul (cI b (Fin (n - 1 + 1)))) _ (fun j a => (d j ∘ e j) a.1) _ (fun j a => (ρ j ∘ e j) a.1) (hg.mono fun j a => by simp [a.2.1]) (fun j _ _ => fb j _ _) (fun j _ _ => fb j _ _),
    gr_c (d := fun j => d j ∘ e j) (ρ := fun j => ρ j ∘ e j) fun j _ _ => fb j _ _, op_c qs, (lw.cp_iso _).dist_eq] at F
  exact F
end
theorem _root_.TranscendenceDegreeOne.E.move_trivial_off_small_part : MoveTrivialOffSmallPart := fun b R G _ _ S ι κ e d₀ θ d ρ Z z fb h sp l l' => by
  obtain ⟨n, rfl⟩ : ∃ n, d₀ = n + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl; obtain ⟨j, a⟩ := h.exists; exact card_ne_zero (a.1.trans (zero_mul _)))
  obtain ⟨g, hg⟩ := Lf.exists_fun_eventually_of_eventually_exists (h.mono fun j a => ex_blk (e j) a.1)
  have qt : S.AsymptoticMatrixCondition (ι := (κ.mul (cI b (Fin (n - 1 + 1)))).mul (cI b (Option (Fin n)))) (κ := ι.mul (cI b (Fin (n - 1 + 1)))) fun j => mx _ (g j) :=
    UltrafilterModuleSystem.AsymptoticMatrixCondition.mx (hg.mono fun _ a => a.1.1) (.of_eq (hg.mono fun _ a => card_of_bijective a.1))
  obtain ⟨X, hX⟩ := (lw.op_iso _ qt).2 (S.cp 1 Z)
  obtain ⟨y, p⟩ := two_p h hg qt hX sp
  exact two_d h hg qt hX p fb sp (two_y h hg qt hX p l l')

end TranscendenceDegreeOne.E.Tf
