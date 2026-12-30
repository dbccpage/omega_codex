import Gln.GaussianModel.ArthurParameters.Trace.Limit.Family
import Gln.GaussianModel.ArthurParameters.Chow.TorusLimit

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open Module Function IsLocalRing RamanujanBound Variety
variable {k K L S : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] [CommRing S] [Algebra k S] {B : Variety k} [B.Projective]
  [IsDomain B.A] {τ : K}

theorem eq_zero_of_sum {E : IntermediateField k K} (t : Transcendental E τ) {c : ℤ → K} (m : ∀ n, c n ∈ E) {s : Finset ℤ}
    (z : ∑ n ∈ s, τ ^ (-n) * c n = 0) : ∀ n ∈ s, c n = 0 := fun n h => by
  have ne : τ ≠ 0 := fun e => t (e ▸ isAlgebraic_zero)
  obtain ⟨N, le⟩ := s.exists_le
  have := transcendental_iff.1 t (∑ n ∈ s, .monomial (N - n).toNat ⟨c n, m n⟩) <| by
    rw [map_sum, ← mul_zero (τ ^ N), ← z, Finset.mul_sum]; congr! 1 with n h
    rw [Polynomial.aeval_monomial, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (le n h)), sub_eq_add_neg, zpow_add₀ ne]; exact mul_rotate' ..
  have := congr((($this).coeff (N - n).toNat).1)
  rwa [Polynomial.finsetSum_coeff, s.sum_eq_single_of_mem n h fun j l ne => Polynomial.coeff_monomial_of_ne _ (by have := le n h; have := le j l; omega),
    Polynomial.coeff_monomial_same] at this

variable (S B) in
structure Leading where
  ι : Type
  [monoid : AddCommMonoid ι]
  M : ι × ℤ → Submodule k (S × B.A)
  [graded : SetLike.GradedMonoid M]
  deg : ι → B.G
  mem {i a} : a ∈ M i → a.2 ∈ B.deg (deg i.1)
  one : (1, 0) ∈ M (0, -1)
  indep (i n) : ∃ π : B.A →ₗ[k] B.A, ∀ m, ∀ a ∈ M (i, m), π a.2 = if m = n then a.2 else 0
  U : Set B.Point
  lower : IsLowerSet U
  div {y i n f} : y ∈ U → (f, 0) ∈ M (i, n) → ∃ j, ∃ u ∈ M j, u.2 ∉ y.ideal ∧ ∃ b, (u.1 * f, b) ∈ M (j + (i, n + 1))
  ample {y z} (i) : y ∈ U → z ∈ U → ∃ j, ∀ x ∈ ({y, z} : Set _), ∀ l ∈ ({j, j + i} : Set _), ∃ n, ∃ u ∈ M (l, n), u.2 ∉ x.ideal
  enough {y} (g) : y ∈ U → ∃ i, ∃ c ∉ y.ideal, ∀ s ∈ B.deg g, c * s ∈ ⨆ n, (M (i, n)).map (.snd k S B.A)

attribute [instance] Leading.monoid Leading.graded

namespace Leading
variable (F : Leading S B) (v : S →ₐ[k] K) {i : F.ι} {n : ℤ} {a : S × B.A}

variable (τ) in
def shift (n : ℤ) : S × B.A →ₗ[k] K × B.A := (τ ^ (-n) • v.toLinearMap).prodMap .id

variable (τ) in
def pairs (i : F.ι) : Submodule k (K × B.A) := ⨆ n, (F.M (i, n)).map (shift τ v n)

theorem mem_pairs (m : a ∈ F.M (i, n)) : (τ ^ (-n) * v a.1, a.2) ∈ F.pairs τ v i := Submodule.mem_iSup_of_mem n ⟨a, m, rfl⟩

@[elab_as_elim] theorem induction {P : K × B.A → Prop} {a} (m : a ∈ F.pairs τ v i) (mem : ∀ n, ∀ a ∈ F.M (i, n), P (τ ^ (-n) * v a.1, a.2))
    (add : ∀ a b, P a → P b → P (a + b)) : P a :=
  Submodule.iSup_induction _ (motive := P) m (fun n _ ⟨a, m, e⟩ => e ▸ mem n a m) (by simpa [Prod.mk_zero_zero] using mem 0 0 (zero_mem _)) add

theorem exists_sum {a} (m : a ∈ F.pairs τ v i) : ∃ (s : Finset ℤ) (f : ℤ → S × B.A), (∀ n, f n ∈ F.M (i, n)) ∧
    ∑ n ∈ s, τ ^ (-n) * v (f n).1 = a.1 ∧ ∑ n ∈ s, (f n).2 = a.2 := by
  obtain ⟨c, h, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 m
  choose f m e using fun n => Submodule.mem_map.1 (h n)
  exact ⟨c.support, f, m, by simp only [Finsupp.sum, ← e, Prod.fst_sum, Prod.snd_sum]; exact ⟨rfl, rfl⟩⟩

variable (ne : τ ≠ 0)

include ne in
theorem mul_pairs {j a b} (p : a ∈ F.pairs τ v i) (q : b ∈ F.pairs τ v j) : a * b ∈ F.pairs τ v (i + j) := by
  refine F.induction v p (fun m a p => F.induction v q (fun n b q => ?_) (by simp +contextual only [mul_add, add_mem, implies_true]))
    (by simp +contextual only [add_mul, add_mem, implies_true])
  convert F.mem_pairs (τ := τ) (i := i + j) (n := m + n) v (SetLike.mul_mem_graded p q) using 1
  simp [zpow_add₀ ne]; ring

def family : Family B τ where
  ι := F.ι
  M := F.pairs τ v
  graded := { one_mem := by simpa [Prod.mk_one_one] using F.mem_pairs (τ := τ) v (i := 0) (n := 0) (SetLike.one_mem_graded _), mul_mem := fun _ _ _ _ => F.mul_pairs v ne }
  deg := F.deg
  mem m := F.induction v m (fun _ _ => F.mem) fun _ _ => Submodule.add_mem _
  ne := ne
  τ_mem := by simpa using F.mem_pairs (τ := τ) v F.one
  U := F.U
  lower := F.lower
  div {y i r} u m := by
    obtain ⟨s, f, mem, rfl, z⟩ := F.exists_sum v m
    let P (r : K) := ∃ j, ∃ u ∈ F.pairs τ v j, u.2 ∉ y.ideal ∧ ∃ b, (u.1 * r / τ, b) ∈ F.pairs τ v (j + i)
    have key {n f} (m : (f, 0) ∈ F.M (i, n)) : P (τ ^ (-n) * v f) := by
      obtain ⟨⟨j, l⟩, a, p, no, b, q⟩ := F.div u m
      refine ⟨j, _, F.mem_pairs v p, no, b, Set.mem_of_eq_of_mem ?_ (F.mem_pairs v q)⟩
      simp [zpow_add₀ ne]; ring
    refine s.sum_induction _ P ?_ (by simpa using @key 0 0 (zero_mem _)) fun n h => key ?_
    · rintro r r' ⟨j, a, p, n, b, q⟩ ⟨j', a', p', n', b', q'⟩
      refine ⟨_, _, F.mul_pairs v ne p p', y.isPrime.mul_notMem n n', a'.2 * b + a.2 * b', ?_⟩
      convert add_mem (add_left_comm j' j i ▸ F.mul_pairs v ne p' q) (F.mul_pairs v ne p q') using 1
      exacts [by rw [add_assoc], Prod.ext (by simp; ring) rfl]
    obtain ⟨π, e⟩ := F.indep i n
    convert mem n; simpa [e _ _ (mem _), h] using congr(π $z).symm
  ample i y z := (F.ample i y z).imp fun _ h x p l q => have ⟨_, _, m, n⟩ := h x p l q; ⟨_, F.mem_pairs v m, n⟩
  enough {y g s t} u p q no := by
    obtain ⟨i, c, n, h⟩ := F.enough g u
    have le : ⨆ n, (F.M (i, n)).map (.snd k S B.A) ≤ (F.pairs τ v i).map (.snd k K B.A) := iSup_le fun _ _ ⟨_, m, e⟩ => ⟨_, F.mem_pairs v m, e⟩
    obtain ⟨⟨a, p, e : a.2 = _⟩, b, q, f : b.2 = _⟩ := And.intro (le (h s p)) (le (h t q))
    exact ⟨i, a, p, b, q, f ▸ y.isPrime.mul_notMem n no, by rw [e, f, mul_right_comm]⟩

theorem ideal_family {E : IntermediateField k K} (t : Transcendental E τ) (m : ∀ f, v f ∈ E) :
    (F.family v ne).ideal = .span {b | ∃ i f, (f, b) ∈ F.M i ∧ v f = 0} := by
  refine le_antisymm (Ideal.span_le.2 fun b ⟨i, h⟩ => ?_) (Ideal.span_mono fun b ⟨⟨i, n⟩, f, h, z⟩ => ⟨i, by simpa [z, family] using F.mem_pairs (τ := τ) v h⟩)
  obtain ⟨s, f, mem, z, rfl⟩ := F.exists_sum v h
  exact sum_mem fun n h => Ideal.subset_span ⟨_, _, mem n, eq_zero_of_sum t (fun _ => m _) z n h⟩

theorem ratios_family {E : IntermediateField k K} (le : ∀ i m n, ∀ a ∈ F.M (i, m), ∀ b ∈ F.M (i, n), v a.1 / v b.1 ∈ E)
    (ge : ∀ r ∈ E, ∃ i m n, ∃ a ∈ F.M (i, m), ∃ b ∈ F.M (i, n), v a.1 / v b.1 = r) : (F.family v ne).ratios = E ⊔ .adjoin k {τ} := by
  have t : τ ∈ (F.family v ne).ratios := IntermediateField.subset_adjoin _ _ ⟨0, _, (F.family v ne).τ_mem, 1, SetLike.one_mem_graded _, div_one τ⟩
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (sup_le (fun r h => ?_) (by simpa))
  · rintro _ ⟨i, a, p, b, q, rfl⟩
    obtain ⟨s, f, mem, e, -⟩ := F.exists_sum v q
    by_cases! z : ∀ n, v (f n).1 = 0
    · simp [← e, z]
    obtain ⟨n, z⟩ := z
    have {a} (p : a ∈ F.pairs τ v i) : a.1 / v (f n).1 ∈ E ⊔ .adjoin k {τ} := by
      refine F.induction v p (fun m a p => ?_) fun a b p q => add_div a.1 b.1 _ ▸ add_mem p q
      rw [mul_div_assoc]; exact mul_mem (zpow_mem (le_sup_right (a := E) (IntermediateField.mem_adjoin_simple_self k τ)) _) (le_sup_left (a := E) (le i m n a p _ (mem n)))
    exact div_div_div_cancel_right₀ z a.1 b.1 ▸ div_mem (this p) (this q)
  obtain ⟨i, m, n, a, p, b, q, rfl⟩ := ge r h
  convert mul_mem (div_mem (zpow_mem t m) (zpow_mem t n)) (IntermediateField.subset_adjoin _ _ ⟨i, _, F.mem_pairs v p, _, F.mem_pairs v q, rfl⟩) using 1
  rw [← mul_div_mul_comm]; simp [zpow_ne_zero _ ne]

theorem tends_of_pairs {V : ValuationSubring K} {φ : ResidueField V →+* L} {w : B.Coords L} (h : ∀ i m n, ∀ a ∈ F.M (i, m), ∀ b ∈ F.M (i, n), ∃ c ≠ 0, ∃ d,
    (∃ r : V, v a.1 = τ ^ m * (c * r) ∧ w.eval a.2 = d * φ (residue V r)) ∧ ∃ r : V, v b.1 = τ ^ n * (c * r) ∧ w.eval b.2 = d * φ (residue V r)) :
    (F.family v ne).Tends V φ w := by
  intro i a p b q no
  obtain ⟨n, f, m, hd⟩ : ∃ n, ∃ f ∈ F.M (i, n), w.eval f.2 ≠ 0 := by contrapose! no; exact F.induction v q no (by simp +contextual)
  have key (j a) (p : a ∈ F.M (i, j)) : v f.1 ≠ 0 ∧ ∃ r : V, τ ^ (-j) * v a.1 = τ ^ (-n) * v f.1 * r ∧ w.eval a.2 = w.eval f.2 * φ (residue V r) := by
    obtain ⟨c, hc, d, ⟨r, e⟩, s, g⟩ := h i j n a p f m
    have u := (residue_ne_zero_iff_isUnit s).1 fun z => hd (by simp [g, z])
    obtain ⟨r, rfl⟩ := u.dvd (a := r)
    exact ⟨by simp [g, hc, u.ne_zero, zpow_ne_zero _ ne], r, by simp [e, g, zpow_ne_zero _ ne, mul_assoc]⟩
  have {a} (p : a ∈ F.pairs τ v i) : ∃ r : V, a.1 = τ ^ (-n) * v f.1 * r ∧ w.eval a.2 = w.eval f.2 * φ (residue V r) :=
    F.induction v p (fun j a p => (key j a p).2) fun a b ⟨r, e⟩ ⟨s, f⟩ => ⟨r + s, by simp [e, f, mul_add]⟩
  have hc := mul_ne_zero (zpow_ne_zero (-n) ne) (key n f m).1
  obtain ⟨⟨r, e, e'⟩, s, g, g'⟩ := And.intro (this p) (this q)
  have u := (residue_ne_zero_iff_isUnit s).1 fun z => no (by simp [g', z])
  obtain ⟨r, rfl⟩ := u.dvd (a := r)
  have nz : b.1 ≠ 0 := g ▸ mul_ne_zero hc (by simpa using u.ne_zero)
  exact ⟨nz, r, eq_div_of_mul_eq nz (by simp [e, g]; ring), eq_div_of_mul_eq no (by simp [e', g']; ring)⟩

theorem tends {V : ValuationSubring K} {φ : ResidueField V →+* L} {w : B.Coords L}
    (h : ∀ i, ∃ c ≠ 0, ∃ d ≠ 0, ∀ n, ∀ a ∈ F.M (i, n), ∃ r : V, v a.1 = τ ^ n * (c * r) ∧ w.eval a.2 = d * φ (residue V r)) : (F.family v ne).Tends V φ w :=
  F.tends_of_pairs v ne fun i m n a p b q => have ⟨c, ne, d, _, h⟩ := h i; ⟨c, ne, d, h m a p, h n b q⟩

end Leading

open Chow
variable (T : Word.Action ℤ B) {g : B.G} {n : ℤ} {f : B.A}

def heavy (g : B.G) (n : ℤ) : Submodule k B.A := ⨆ m ≥ n, T.part (g, m)

variable {T}

theorem mem_formsOfWeightGe {m} (h : f ∈ T.part (g, m)) (l : n ≤ m := by omega) : f ∈ heavy T g n := Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem l h)

theorem mem_of_mem_weightFiltration (S : Submodule k B.A) (h : f ∈ heavy T g n) (p : ∀ m, n ≤ m → ∀ f ∈ T.part (g, m), f ∈ S) : f ∈ S := (iSup₂_le p : heavy T g n ≤ S) h

theorem mul_mem_formsOfWeightGe {g' n' m f'} (p : f ∈ heavy T g n) (q : f' ∈ heavy T g' n') (l : m ≤ n + n' := by omega) : f * f' ∈ heavy T (g + g') m := by
  suffices heavy T g n * heavy T g' n' ≤ heavy T (g + g') m from this (Submodule.mul_mem_mul p q)
  rw [heavy, heavy]; simp only [Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff, Submodule.mul_le]
  exact fun j _ i _ _ p _ q => mem_formsOfWeightGe (m := i + j) (T.stack.mul_mem p q rfl)

theorem term_part {m} (h : f ∈ T.part (g, m)) : term T g n f = if m = n then f else 0 := by
  split_ifs with e
  exacts [e ▸ T.stack.O.proj_of_mem h, T.stack.O.proj_of_ne h (mt (congrArg Prod.snd) e)]

theorem mem_weightFiltration_iff : f ∈ heavy T g n ↔ f ∈ B.deg g ∧ ∀ m < n, term T g m f = 0 := by
  refine ⟨fun h => ⟨mem_of_mem_weightFiltration _ h fun m _ => T.part_le (g, m), fun m l => mem_of_mem_weightFiltration (term T g m).ker h
    fun j _ _ p => (term_part p).trans (ite_eq_right_iff.2 (by omega))⟩, fun ⟨d, z⟩ => ?_⟩
  have (g' : B.G) (m : ℤ) : term T g' m f ∈ heavy T g n := by
    obtain rfl | ne := eq_or_ne g g'
    · obtain l | l := lt_or_ge m n
      exacts [by simp [z m l], mem_formsOfWeightGe (term_mem T g m f)]
    · simp [term_of_ne m d ne]
  exact Set.mem_of_eq_of_mem (T.stack.O.sum_proj f).symm ((heavy T g n).sum_mem fun (d : B.G × ℤ) _ => this d.1 d.2)

theorem exists_weight_bound₂ (h : f ∈ B.deg g) : ∃ n, f ∈ heavy T g n := ((T.stack.O.degrees f).image (α := B.G × ℤ) Prod.snd).bddBelow.imp fun _ b =>
  mem_weightFiltration_iff.2 ⟨h, fun m l => by_contra fun ne => l.not_ge (b (Finset.mem_image_of_mem Prod.snd (a := (g, m)) (T.stack.O.mem_degrees.2 ne)))⟩

theorem sub_term (h : f ∈ heavy T g n) : f - term T g n f ∈ heavy T g (n + 1) := by
  rw [mem_weightFiltration_iff] at h ⊢
  refine ⟨sub_mem h.1 (T.part_le _ (term_mem ..)), fun m l => ?_⟩
  rw [map_sub, term_part (term_mem ..)]; split_ifs with e
  exacts [by simp [e], by simp [h.2 m (by omega)]]

variable (T) in
def leads (d : B.G × ℤ) : Submodule k (B.A × B.A) := (T.part d).comap (.snd k B.A B.A) ⊓ (heavy T d.1 (d.2 + 1)).comap (LinearMap.fst k B.A B.A - .snd k B.A B.A)

theorem mem_leads {d a} : a ∈ leads T d ↔ a.2 ∈ T.part d ∧ a.1 - a.2 ∈ heavy T d.1 (d.2 + 1) := .rfl

theorem self_leads {d} (m : f ∈ T.part d) : (f, f) ∈ leads T d := by simpa [mem_leads]

instance : SetLike.GradedMonoid (leads T) where
  one_mem := self_leads T.stack.one_mem
  mul_mem := fun ⟨g, m⟩ ⟨h, n⟩ a b p q => by
    simp only [mem_leads, Prod.mk_add_mk, Prod.fst_mul, Prod.snd_mul] at p q ⊢
    rw [show a.1 * b.1 - a.2 * b.2 = (a.1 - a.2) * (b.1 - b.2) + (a.1 - a.2) * b.2 + a.2 * (b.1 - b.2) by ring]
    exact ⟨T.graded.mul_mem p.1 q.1, add_mem (add_mem (mul_mem_formsOfWeightGe p.2 q.2) (mul_mem_formsOfWeightGe p.2 (mem_formsOfWeightGe q.1 le_rfl))) (mul_mem_formsOfWeightGe (mem_formsOfWeightGe p.1 le_rfl) q.2)⟩

variable (T) in
def leading : Leading B.A B where
  ι := B.G
  M := leads T
  deg := id
  mem m := T.part_le _ m.1
  one := mem_leads.2 ⟨(T.part _).zero_mem, by simpa using mem_formsOfWeightGe (T := T) (g := 0) (m := 0) T.stack.one_mem le_rfl⟩
  indep g n := ⟨term T g n, fun _ _ m => term_part m.1⟩
  U := .univ
  lower := isLowerSet_univ
  div {y g n f} _ m := ⟨0, 1, SetLike.one_mem_graded _, y.ideal.one_notMem, term T g (n + 1) f,
    by simpa [mem_leads] using ⟨term_mem .., sub_term (by simpa [mem_leads] using m)⟩⟩
  ample g _ _ := by
    obtain ⟨a, b, -, p, -, q, rfl⟩ := B.exists_ample.choose_spec.exists_sub g
    refine ⟨b, fun x _ l e => ?_⟩
    obtain ⟨f, m, no⟩ : l ∈ x.cone := by obtain rfl | rfl := e; exacts [q x, by simpa using p x]
    contrapose! no
    exact mem_of_mem_weightFiltration (x.ideal.restrictScalars k) (exists_weight_bound₂ (T := T) m).choose_spec fun n _ f m => no n _ (self_leads m)
  enough {y} g _ := ⟨g, 1, y.ideal.one_notMem, fun s m => (one_mul s).symm ▸ mem_of_mem_weightFiltration _ (exists_weight_bound₂ (T := T) m).choose_spec
    fun n _ _ m => Submodule.mem_iSup_of_mem n ⟨_, self_leads m, rfl⟩⟩

theorem mem_leading {a} : a ∈ (leading T).M (g, n) ↔ a.1 ∈ heavy T g n ∧ term T g n a.1 = a.2 := by
  refine ⟨fun ⟨(p : a.2 ∈ T.part _), (q : a.1 - a.2 ∈ heavy T g (n + 1))⟩ => ⟨?_, ?_⟩,
    fun ⟨h, e⟩ => show a.2 ∈ T.part _ ∧ a.1 - a.2 ∈ heavy T g (n + 1) from e ▸ ⟨term_mem .., sub_term h⟩⟩
  · exact (Submodule.sub_mem_iff_left _ (mem_formsOfWeightGe p)).1 (mem_of_mem_weightFiltration _ q fun _ _ _ m => mem_formsOfWeightGe m)
  · simpa [term_part p, sub_eq_zero] using (mem_weightFiltration_iff.1 q).2 n (by omega)

variable (v : B.Coords K) (ne : τ ≠ 0)

theorem ideal_leading {E : IntermediateField k K} (t : Transcendental E τ) (m : ∀ f, v.eval f ∈ E) : ((leading T).family v.eval ne).ideal = initial T v.pt.ideal := by
  rw [Leading.ideal_family _ _ ne t m, initial]; congr! 3 with b
  refine Prod.exists.trans (exists₃_congr fun g n f => ?_)
  rw [mem_leading, mem_weightFiltration_iff, mem_without]
  by_cases h : f ∈ B.deg g
  exacts [by simp [v.mem_pt h]; tauto, by simp [h]]

theorem ratios_leading : ((leading T).family v.eval ne).ratios = field v ⊔ .adjoin k {τ} :=
  Leading.ratios_family _ _ ne (fun _ _ _ _ p _ q => div_mem_field v (mem_weightFiltration_iff.1 (mem_leading.1 p).1).1 (mem_weightFiltration_iff.1 (mem_leading.1 q).1).1)
    fun _ ⟨g, a, p, b, q, _, e⟩ => ⟨g, _, _, (a, term T g _ a), mem_leading.2 ⟨(exists_weight_bound₂ p).choose_spec, rfl⟩,
      (b, term T g _ b), mem_leading.2 ⟨(exists_weight_bound₂ q).choose_spec, rfl⟩, e⟩

theorem tends_leading {V : ValuationSubring K} {φ : ResidueField V →+* L} {w : B.Coords L} (l : B.A →+* V) (res : ∀ f, w.eval f = φ (residue V (l f)))
    (lt : V.valuation τ < 1) (h : ∀ g, ∃ c ≠ 0, ∀ n, ∀ f ∈ T.part (g, n), v.eval f = τ ^ n * (c * l f)) : ((leading T).family v.eval ne).Tends V φ w := by
  lift τ to V using (V.valuation_le_one_iff _).1 lt.le
  have z := (residue_eq_zero_iff τ).2 ((V.valuation_lt_one_iff τ).2 lt)
  refine Leading.tends _ _ _ fun g => (h g).imp fun c ⟨nz, h⟩ => ⟨nz, 1, one_ne_zero, fun n a m => ?_⟩
  obtain ⟨m, e⟩ := mem_leading.1 m
  rw [heavy, iSup_subtype'] at m; rw [← e]
  refine Submodule.iSup_induction _ (motive := fun f => ∃ r : V, v.eval f = τ.1 ^ n * (c * r) ∧ w.eval (term T g n f) = 1 * φ (residue V r)) m ?_ ⟨0, by simp⟩ ?_
  · rintro ⟨j, le⟩ f m
    obtain ⟨j, rfl⟩ := Int.le.dest le
    exact ⟨τ ^ j * l f, by simp [h _ _ m, zpow_add₀ ne]; ring, by by_cases e : j = 0 <;> simp [term_part m, z, e, res]⟩
  · rintro a b ⟨r, e⟩ ⟨s, f⟩; exact ⟨r + s, by simp [e, f, mul_add]⟩

end ArthurParameters.Limit
