import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.PrimitiveCombinations

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open scoped IntermediateField

theorem exists_choice_of_eventually_exists {U : Filter ℕ} {α : ℕ → Type} [∀ l, Nonempty (α l)] {p : ∀ l, α l → Prop} (h : ∀ᶠ l in U, ∃ a, p l a) :
    ∃ a : ∀ l, α l, ∀ᶠ l in U, p l (a l) := ⟨fun l => Classical.epsilon (p l), h.mono fun _ => Classical.epsilon_spec⟩

section
variable {k K : Type} [Field k] [Field K] {U : Ultrafilter ℕ} {μ : (ℕ → k) →+* K} (hμ : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0)
include hμ
theorem ultralimit_eq_iff_eventually_eq₂ (f g : ℕ → k) : μ f = μ g ↔ ∀ᶠ l in U, f l = g l := by
  rw [← sub_eq_zero, ← map_sub, hμ]
  simp [sub_eq_zero]

theorem eval_ultralimit_of_isHomogeneous {m : Type} [Fintype m] {R : ℕ} {F : ℕ → MvPolynomial m k} {F' : MvPolynomial m K} (h : ∀ d, F'.coeff d = μ fun l => (F l).coeff d)
    (hF : ∀ᶠ l in U, (F l).IsHomogeneous R) (x : m → ℕ → k) : eval (fun i => μ (x i)) F' = μ fun l => eval (x · l) (F l) := by
  classical
  let S := (Finsupp.finite_of_degree_le (σ := m) R).toFinset
  have key : ∀ {A : Type} [CommRing A] (G : MvPolynomial m A) (y : m → A), (∀ d ∉ S, G.coeff d = 0) → eval y G = ∑ d ∈ S, G.coeff d * ∏ i, y i ^ d i :=
    fun G y hG => by
      rw [eval_eq']
      exact Finset.sum_subset (fun d hd => by_contra fun e => mem_support_iff.1 hd (hG d e)) fun d _ hd => by rw [notMem_support_iff.1 hd, zero_mul]
  have h1 : ∀ᶠ l in U, ∀ d ∉ S, (F l).coeff d = 0 := hF.mono fun l hl d hd => hl.coeff_eq_zero fun e => hd (by simp [S, e])
  rw [key F' _ fun d hd => (h d).trans ((hμ _).2 (h1.mono fun l hl => hl d hd)),
    (ultralimit_eq_iff_eventually_eq₂ hμ _ (∑ d ∈ S, (fun l => (F l).coeff d) * ∏ i, x i ^ d i)).2 (h1.mono fun l hl => by rw [key _ _ hl]; simp)]
  simp [h]
end

variable {k K Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K] [Group Q] [TopologicalSpace Q]
  {U : Ultrafilter ℕ} {μ : (ℕ → k) →+* K} {T : ℕ → BranchedGaloisCover k Q} {T' : BranchedGaloisCover K Q} {B : Subring (∀ l, (T l).KK)} {ν : B →+* T'.KK}
  {f g : ∀ l, (T l).KK} {z w : T'.KK}
variable (ν) in
def IsClassOfSeq (f : ∀ l, (T l).KK) (z : T'.KK) : Prop := ∃ h : f ∈ B, ν ⟨f, h⟩ = z

theorem isClassOfSeq_add (hf : IsClassOfSeq ν f z) (hg : IsClassOfSeq ν g w) : IsClassOfSeq ν (fun l => f l + g l) (z + w) :=
  ⟨B.add_mem hf.1 hg.1, hf.2 ▸ hg.2 ▸ map_add ν ⟨f, hf.1⟩ ⟨g, hg.1⟩⟩
theorem isClassOfSeq_sub (hf : IsClassOfSeq ν f z) (hg : IsClassOfSeq ν g w) : IsClassOfSeq ν (fun l => f l - g l) (z - w) :=
  ⟨B.sub_mem hf.1 hg.1, hf.2 ▸ hg.2 ▸ map_sub ν ⟨f, hf.1⟩ ⟨g, hg.1⟩⟩
theorem isClassOfSeq_mul (hf : IsClassOfSeq ν f z) (hg : IsClassOfSeq ν g w) : IsClassOfSeq ν (fun l => f l * g l) (z * w) :=
  ⟨B.mul_mem hf.1 hg.1, hf.2 ▸ hg.2 ▸ map_mul ν ⟨f, hf.1⟩ ⟨g, hg.1⟩⟩
theorem isClassOfSeq_pow (hf : IsClassOfSeq ν f z) (n : ℕ) : IsClassOfSeq ν (fun l => f l ^ n) (z ^ n) :=
  ⟨B.pow_mem hf.1 n, hf.2 ▸ map_pow ν ⟨f, hf.1⟩ n⟩
theorem isClassOfSeq_zero : IsClassOfSeq ν (fun _ => 0) 0 := ⟨B.zero_mem, map_zero ν⟩
theorem isClassOfSeq_one : IsClassOfSeq ν (fun _ => 1) 1 := ⟨B.one_mem, map_one ν⟩
theorem isClassOfSeq_sum {ι : Type} (s : Finset ι) {f : ι → ∀ l, (T l).KK} {z : ι → T'.KK} (h : ∀ i, IsClassOfSeq ν (f i) (z i)) :
    IsClassOfSeq ν (fun l => ∑ i ∈ s, f i l) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isClassOfSeq_zero
  | insert i s hi ih => simpa [Finset.sum_insert hi] using isClassOfSeq_add (h i) ih

variable (H : IsUltraproductTower U μ T T' B ν)
include H
theorem isClassOfSeq_eq_iff_eventually_eq (hf : IsClassOfSeq ν f z) (hg : IsClassOfSeq ν g w) : z = w ↔ ∀ᶠ l in U, f l = g l := by
  obtain ⟨h, e⟩ := isClassOfSeq_sub hf hg
  rw [← sub_eq_zero, ← e, H.ker]
  simp [sub_eq_zero]
theorem isClassOfSeq_congr (hf : IsClassOfSeq ν f z) (e : ∀ᶠ l in U, f l = g l) : IsClassOfSeq ν g z := by
  obtain ⟨N, D, h⟩ := (H.mem f).1 hf.1
  have hg : g ∈ B := (H.mem g).2 ⟨N, D, (h.and e).mono fun l hl => hl.2 ▸ hl.1⟩
  exact ⟨hg, ((isClassOfSeq_eq_iff_eventually_eq H hf ⟨hg, rfl⟩).2 e).symm⟩
theorem isClassOfSeq_inv (hf : IsClassOfSeq ν f z) : IsClassOfSeq ν (fun l => (f l)⁻¹) z⁻¹ := by
  obtain ⟨N, D, h⟩ := (H.mem f).1 hf.1
  have hg : (fun l => (f l)⁻¹) ∈ B := (H.mem _).2 ⟨N, D, h.mono fun l hl => ⟨inv_mem hl.1, by
    have : k⟮(f l)⁻¹⟯ = k⟮f l⟯ := le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self _ _)))
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self _ _)))
    exact this ▸ hl.2⟩⟩
  refine ⟨hg, ?_⟩
  rcases U.em fun l => f l = 0 with e | e
  · rw [(isClassOfSeq_eq_iff_eventually_eq H hf isClassOfSeq_zero).2 e, inv_zero]
    exact (isClassOfSeq_eq_iff_eventually_eq H ⟨hg, rfl⟩ isClassOfSeq_zero).2 (e.mono fun l hl => by simp [hl])
  · exact eq_inv_of_mul_eq_one_left ((isClassOfSeq_eq_iff_eventually_eq H (isClassOfSeq_mul ⟨hg, rfl⟩ hf) isClassOfSeq_one).2 (e.mono fun l hl => inv_mul_cancel₀ hl))
theorem af_eq_of_isClassOfSeq (hf : IsClassOfSeq ν f z) (hg : IsClassOfSeq ν g w) (q : Q) (e : ∀ᶠ l in U, g l = (T l).af q (f l)) : T'.af q z = w := by
  obtain ⟨h, rfl⟩ := isClassOfSeq_congr H hg e
  exact hf.2 ▸ (H.eqv ⟨f, hf.1⟩ ⟨_, h⟩ q fun _ => rfl).symm
theorem exists_isClassOfSeq (z : T'.KK) : ∃ f, IsClassOfSeq ν f z := let ⟨f, e⟩ := H.sur z; ⟨f.1, f.2, e⟩

theorem isClassOfSeq_valuation_lt_one_iff {P : Place K T'.KK} {O : ∀ l, Place k (T l).KK} (h : ∀ f, ν f ∈ P.1 ↔ ∀ᶠ l in U, f.1 l ∈ (O l).1) (hf : IsClassOfSeq ν f z) :
    P.1.valuation z < 1 ↔ ∀ᶠ l in U, (O l).1.valuation (f l) < 1 := by
  obtain ⟨h1, e⟩ := isClassOfSeq_inv H hf
  simp only [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₁]
  rw [Ultrafilter.eventually_or, Ultrafilter.eventually_not, ← e, h, isClassOfSeq_eq_iff_eventually_eq H hf isClassOfSeq_zero]

variable (hc : ∀ c : ℕ → k, IsClassOfSeq ν (fun l => algebraMap k _ (c l)) (algebraMap K _ (μ c)))
include hc

omit H in
theorem isClassOfSeq_sum_smul {ι : Type} [Fintype ι] (c : ι → ℕ → k) {f : ι → ∀ l, (T l).KK} {z : ι → T'.KK} (h : ∀ i, IsClassOfSeq ν (f i) (z i)) :
    IsClassOfSeq ν (fun l => ∑ i, c i l • f i l) (∑ i, μ (c i) • z i) := by
  simp only [Algebra.smul_def]
  exact isClassOfSeq_sum _ fun i => isClassOfSeq_mul (hc _) (h i)

theorem isClassOfSeq_linearSystem_image_iff (hμ : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) {P : Place K T'.KK} {O : ∀ l, Place k (T l).KK} (h : ∀ f, ν f ∈ P.1 ↔ ∀ᶠ l in U, f.1 l ∈ (O l).1)
    {n : ℕ} {ω : ∀ l, Fin n → (T l).KK} {ω' : Fin n → T'.KK} (hω : ∀ i, IsClassOfSeq ν (ω · i) (ω' i)) (y : Fin n → ℕ → k) :
    Im T' ω' P (fun i => μ (y i)) ↔ ∀ᶠ l in U, Im (T l) (ω l) (O l) (y · l) := by
  simp only [linearSystem_image_iff_valuation_lt_one]
  rw [Ultrafilter.eventually_exists_iff]
  refine exists_congr fun j => ?_
  rw [eventually_and, eventually_all]
  refine and_congr ((hμ _).not.trans Ultrafilter.eventually_not.symm) (forall_congr' fun i => ?_)
  exact isClassOfSeq_valuation_lt_one_iff H h (isClassOfSeq_sub (isClassOfSeq_mul (isClassOfSeq_mul (hc _) (isClassOfSeq_inv H (hω j))) (hω i)) (hc _))

variable (hs : Function.Surjective μ)
include hs

theorem exists_place_of_place_seq (O : ∀ l, Place k (T l).KK) (hf : IsClassOfSeq ν f z) (h : ∀ᶠ l in U, f l ∉ (O l).1) :
    ∃ P : Place K T'.KK, ∀ f, ν f ∈ P.1 ↔ ∀ᶠ l in U, f.1 l ∈ (O l).1 := by
  let P : ValuationSubring T'.KK :=
    { carrier := {z | ∃ f, IsClassOfSeq ν f z ∧ ∀ᶠ l in U, f l ∈ (O l).1}
      mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, isClassOfSeq_mul a c, (b.and d).mono fun l e => mul_mem e.1 e.2⟩
      add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, isClassOfSeq_add a c, (b.and d).mono fun l e => add_mem e.1 e.2⟩
      one_mem' := ⟨_, isClassOfSeq_one, .of_forall fun l => one_mem _⟩
      zero_mem' := ⟨_, isClassOfSeq_zero, .of_forall fun l => zero_mem _⟩
      neg_mem' := fun {x} ⟨_, a, b⟩ => ⟨_, zero_sub x ▸ isClassOfSeq_sub isClassOfSeq_zero a, b.mono fun l e => sub_mem (zero_mem _) e⟩
      mem_or_inv_mem' := fun z => by
        obtain ⟨f, hf⟩ := exists_isClassOfSeq H z
        exact (Ultrafilter.eventually_or.1 (.of_forall fun l => (O l).1.mem_or_inv_mem (f l))).imp (fun e => ⟨_, hf, e⟩) fun e => ⟨_, isClassOfSeq_inv H hf, e⟩ }
  have hP : ∀ f : B, ν f ∈ P ↔ ∀ᶠ l in U, f.1 l ∈ (O l).1 := fun f =>
    ⟨fun ⟨g, a, b⟩ => (b.and ((isClassOfSeq_eq_iff_eventually_eq H a ⟨f.2, rfl⟩).1 rfl)).mono fun l e => e.2 ▸ e.1, fun e => ⟨_, ⟨f.2, rfl⟩, e⟩⟩
  refine ⟨⟨P, fun c => ?_, fun e => ?_⟩, hP⟩
  · obtain ⟨c, rfl⟩ := hs c
    exact ⟨_, hc c, .of_forall fun l => (O l).2.1 _⟩
  · exact Ultrafilter.eventually_not.1 h ((hP ⟨f, hf.1⟩).1 (e ▸ trivial))

theorem exists_isClassOfSeq_mem_adjoin (hf : IsClassOfSeq ν f z) (hw : w ∈ K⟮z⟯) : ∃ g, IsClassOfSeq ν g w ∧ ∀ l, g l ∈ k⟮f l⟯ := by
  induction hw using adjoin_induction with
  | mem x hx => exact ⟨f, hx ▸ hf, fun l => mem_adjoin_simple_self _ _⟩
  | algebraMap c =>
    obtain ⟨c, rfl⟩ := hs c
    exact ⟨_, hc c, fun l => IntermediateField.algebraMap_mem _ _⟩
  | add x y _ _ a b => exact let ⟨_, a, a'⟩ := a; let ⟨_, b, b'⟩ := b; ⟨_, isClassOfSeq_add a b, fun l => add_mem (a' l) (b' l)⟩
  | mul x y _ _ a b => exact let ⟨_, a, a'⟩ := a; let ⟨_, b, b'⟩ := b; ⟨_, isClassOfSeq_mul a b, fun l => mul_mem (a' l) (b' l)⟩
  | inv x _ a => exact let ⟨_, a, a'⟩ := a; ⟨_, isClassOfSeq_inv H a, fun l => inv_mem (a' l)⟩

theorem powersIndependentOver_of_isClassOfSeq (hf : IsClassOfSeq ν f z) (hg : IsClassOfSeq ν g w) {d : ℕ} (h : ∀ᶠ l in U, PowersIndependentOver k⟮f l⟯ (g l) d) : PowersIndependentOver K⟮z⟯ w d := fun a ha e b => by
  choose s h1 h2 using fun b => exists_isClassOfSeq_mem_adjoin H hc hs hf (ha b)
  have := (isClassOfSeq_eq_iff_eventually_eq H (isClassOfSeq_sum Finset.univ fun b : Fin d => isClassOfSeq_mul (h1 b) (isClassOfSeq_pow hg b)) isClassOfSeq_zero).1 e
  exact (isClassOfSeq_eq_iff_eventually_eq H (h1 b) isClassOfSeq_zero).2 ((h.and this).mono fun l hl => hl.1 (s · l) (h2 · l) hl.2 b)
end ProPGrothendieck.SurfaceActionLimitTower.C
