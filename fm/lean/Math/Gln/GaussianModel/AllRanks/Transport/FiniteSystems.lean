import Gln.GaussianModel.AllRanks.Variety.AmbientSpace

noncomputable section
namespace Grand.Transport
open GaussianFoundations.Laurent QuaternionForms Filter Variety
open GaussianFoundations (Site)
open scoped Pointwise

section
variable {α : Type} [MulAction 𝔖 α] {N N' M M' : Set α} {A : Set Site}

def away (N : Set α) : Filter 𝔖 where
  sets := {s | ∃ A : Set Site, A.Countable ∧ ∀ g : 𝔖, (∀ a ∈ N, Lies Aᶜ (g • a)) → g ∈ s}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset := fun ⟨A, c, h⟩ l => ⟨A, c, fun g k => l (h g k)⟩
  inter_sets := fun ⟨_, c, h⟩ ⟨_, d, k⟩ => ⟨_, c.union d, fun g o => ⟨h g fun a m => (o a m).mono (by simp), k g fun a m => (o a m).mono (by simp)⟩⟩

theorem eventually_lies (c : A.Countable) : ∀ᶠ g in away N, ∀ a ∈ N, Lies Aᶜ (g • a) := ⟨A, c, fun _ => id⟩

def Sep (N M : Set α) : Prop := ∀ a ∈ N, ∀ b ∈ M, a ⫫ b

theorem Sep.symm (h : Sep N M) : Sep M N := fun a m b n => (h b n a m).symm

variable [Nominal α]

theorem exists_sites (f : N.Finite) : ∃ A : Set Site, A.Countable ∧ ∀ a ∈ N, Lies A a :=
  have := f.to_subtype
  (exists_lies (Subtype.val : N → α)).imp fun _ h => ⟨h.1, fun a m => h.2.apply ⟨a, m⟩⟩

theorem exists_off (f : N.Finite) (f' : M.Finite) (c : A.Countable) (o : ∀ a ∈ M, Lies Aᶜ a) :
    ∃ g : 𝔖, (∀ a ∈ M, g • a = a) ∧ ∀ a ∈ N, Lies Aᶜ (g • a) :=
  have := f.to_subtype; have := f'.to_subtype
  ((lies_pi.2 fun a : M => o a a.2).exists_copy c (Nominal.lies (Subtype.val : N → α))).imp fun _ h =>
    ⟨fun a m => congrFun h.1 ⟨a, m⟩, fun a m => h.2.apply ⟨a, m⟩⟩

theorem away_neBot (f : N.Finite) : (away N).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, c, h⟩ =>
  (exists_off f Set.finite_empty c (by simp)).imp fun g k => h g k.2

theorem eventually_sep (f : M.Finite) : ∀ᶠ g in away N, Sep (g • N) M :=
  let ⟨_, c, o⟩ := exists_sites f
  (eventually_lies c).mono fun _ h => Set.forall_mem_image.2 fun a m b n => (h a m).apart (o b n) disjoint_compl_left

theorem apart_tuples {ι κ : Type} [Finite ι] [Finite κ] {x : ι → α} {y : κ → α} (h : ∀ i j, x i ⫫ y j) : x ⫫ y :=
  pi_apart.2 fun i => (pi_apart.2 fun j => (h i j).symm).symm

theorem Sep.exists_sites (h : Sep N M) (f : N.Finite) (f' : M.Finite) : ∃ T : Set Site, T.Countable ∧ (∀ a ∈ N, Lies T a) ∧ ∀ a ∈ M, Lies Tᶜ a :=
  have := f.to_subtype; have := f'.to_subtype
  (apart_tuples fun (a : N) (b : M) => h a a.2 b b.2).symm.exists_countable.imp fun _ h =>
    ⟨h.1, fun a m => h.2.2.apply ⟨a, m⟩, fun a m => h.2.1.apply ⟨a, m⟩⟩

theorem exists_move_on (e : Site ↪ Site) (f : N.Finite) : ∃ g : 𝔖, ∀ a ∈ N, move e a = g • a :=
  let ⟨_, c, o⟩ := exists_sites f
  (GaussianFoundations.Site.exists_extend c e.injective.injOn).imp fun _ h a m => move_eq e (o a m) h
end

@[ext] structure Term (F Γ : Type) where
  f : F
  l : Γ

variable {F Γ : Type} [OpField F] [AddCommMonoid Γ]

namespace Term
instance instDecidableEq : DecidableEq (Term F Γ) := Classical.decEq _
@[simps] instance instMul : Mul (Term F Γ) := ⟨fun a b => ⟨a.f * b.f, a.l + b.l⟩⟩
@[simps] instance instOne : One (Term F Γ) := ⟨⟨1, 0⟩⟩
@[simps] instance : SMul 𝔖 (Term F Γ) := ⟨fun g a => ⟨g • a.f, a.l⟩⟩

instance instMonoid : Monoid (Term F Γ) where
  mul_assoc _ _ _ := Term.ext (mul_assoc ..) (add_assoc ..)
  one_mul _ := Term.ext (one_mul _) (zero_add _)
  mul_one _ := Term.ext (mul_one _) (add_zero _)

instance : MulDistribMulAction 𝔖 (Term F Γ) where
  one_smul _ := Term.ext (one_smul ..) rfl
  mul_smul _ _ _ := Term.ext (mul_smul ..) rfl
  smul_mul _ _ _ := Term.ext (smul_mul' ..) rfl
  smul_one g := Term.ext (smul_one g) rfl

@[simp] theorem lies_iff {A} {a : Term F Γ} : Lies A a ↔ Lies A a.f := by simp [Lies, Term.ext_iff]

instance : Nominal (Term F Γ) := ⟨fun _ => lies_iff.2 (Nominal.lies _)⟩

theorem apart_iff {a b : Term F Γ} : a ⫫ b ↔ a.f ⫫ b.f := by simp [Apart]

def copy (e : Site ↪ Site) (U : Finset (Term F Γ)) : Finset (Term F Γ) := U.image fun t => ⟨move e t.f, t.l⟩

def tens (U V : Finset (Term F Γ)) := copy GaussianFoundations.TestsBoundedBy.even U * copy GaussianFoundations.TestsBoundedBy.odd V

variable {U U' V V' : Finset (Term F Γ)}

def Fits (U V : Finset (Term F Γ)) : Prop := ∃ g : 𝔖, ∀ a ∈ U, g • a ∈ V

theorem Fits.of_subset (h : U ⊆ V) : Fits U V := ⟨1, fun _ m => by simpa using h m⟩
theorem Fits.trans : Fits U V → Fits V V' → Fits U V' := fun ⟨g, h⟩ ⟨g', k⟩ => ⟨g' * g, fun a m => mul_smul g' g a ▸ k _ (h a m)⟩

theorem fits_smul (g : 𝔖) (U : Finset (Term F Γ)) : Fits (g • U) U ∧ Fits U (g • U) :=
  ⟨⟨g⁻¹, fun _ => Finset.inv_smul_mem_iff.2⟩, g, fun _ => Finset.smul_mem_smul_finset⟩

theorem fits_copy (e) (U : Finset (Term F Γ)) : Fits (copy e U) U ∧ Fits U (copy e U) := by
  obtain ⟨g, h⟩ := exists_move_on e (U.finite_toSet.image Term.f)
  rw [show copy e U = g • U from Finset.image_congr fun t m => Term.ext (h _ ⟨t, m, rfl⟩) rfl]; exact fits_smul g U

theorem Fits.mul (h : Fits U U') (k : Fits V V') (a : Sep (U : Set (Term F Γ)) V) (b : Sep (U' : Set (Term F Γ)) V') : Fits (U * V) (U' * V') := by
  obtain ⟨⟨g, h⟩, g', k⟩ := And.intro h k
  obtain ⟨q, x, y⟩ := (apart_tuples fun (u : U) (v : V) => a u u.2 v v.2).exists_glue (g := g) (h := g')
    (apart_tuples fun u v => b _ (h _ u.2) _ (k _ v.2))
  refine ⟨q, Finset.forall_mem_image₂.2 fun u m v n => ?_⟩
  rw [smul_mul', show q • u = g • u from congrFun x ⟨u, m⟩, show q • v = g' • v from congrFun y ⟨v, n⟩]
  exact Finset.mul_mem_mul (h u m) (k v n)

theorem sep_copy (U V : Finset (Term F Γ)) : Sep (copy GaussianFoundations.TestsBoundedBy.even U : Set (Term F Γ)) (copy GaussianFoundations.TestsBoundedBy.odd V) :=
  Finset.forall_mem_image.2 fun u _ => Finset.forall_mem_image.2 fun v _ => apart_iff.2 (evenEmbedding_apart_oddEmbedding u.f v.f)

theorem Fits.tens (h : Fits U U') (k : Fits V V') : Fits (tens U V) (tens U' V') :=
  ((fits_copy ..).1.trans (h.trans (fits_copy ..).2)).mul ((fits_copy ..).1.trans (k.trans (fits_copy ..).2)) (sep_copy _ _) (sep_copy _ _)
end Term
open Term

variable (F Γ) in
def Shape : Type := Quotient (α := Finset (Term F Γ)) ⟨fun U V => Fits U V ∧ Fits V U,
  fun _ => ⟨.of_subset le_rfl, .of_subset le_rfl⟩, And.symm, fun a b => ⟨a.1.trans b.1, b.2.trans a.2⟩⟩

def shape (U : Finset (Term F Γ)) : Shape F Γ := Quotient.mk _ U

theorem shape_surjective : Function.Surjective (shape (F := F) (Γ := Γ)) := Quotient.mk_surjective

instance : PartialOrder (Shape F Γ) where
  le := Quotient.lift₂ Fits fun _ _ _ _ a b => propext ⟨fun h => a.2.trans (h.trans b.1), fun h => a.1.trans (h.trans b.2)⟩
  le_refl := shape_surjective.forall.2 fun _ => Fits.of_subset le_rfl
  le_trans := shape_surjective.forall₃.2 fun _ _ _ => Fits.trans
  le_antisymm := shape_surjective.forall₂.2 fun _ _ a b => Quotient.sound ⟨a, b⟩

instance : Mul (Shape F Γ) := ⟨Quotient.map₂ Term.tens fun _ _ a _ _ b => ⟨a.1.tens b.1, a.2.tens b.2⟩⟩

variable {U V : Finset (Term F Γ)}

theorem shape_le : shape U ≤ shape V ↔ Fits U V := .rfl
theorem shape_tens : shape (Term.tens U V) = shape U * shape V := rfl
@[simp] theorem shape_smul (g : 𝔖) : shape (g • U) = shape U := Quotient.sound (fits_smul g U)

theorem Sep.shape_mul (h : Sep (U : Set (Term F Γ)) V) : shape (U * V) = shape U * shape V :=
  Quotient.sound ⟨(fits_copy ..).2.mul (fits_copy ..).2 h (sep_copy _ _), (fits_copy ..).1.mul (fits_copy ..).1 (sep_copy _ _) h⟩

theorem Shape.exists_sep (n : Shape F Γ) (V : Finset (Term F Γ)) : ∃ U, shape U = n ∧ Sep (U : Set (Term F Γ)) V := by
  obtain ⟨U, rfl⟩ := shape_surjective n
  have := away_neBot U.finite_toSet
  obtain ⟨g, h⟩ := (eventually_sep (N := (U : Set (Term F Γ))) V.finite_toSet).exists
  exact ⟨g • U, by simp, by simpa⟩

theorem Shape.comm (m n : Shape F Γ) : m * n = n * m := by
  obtain ⟨V, rfl⟩ := shape_surjective n
  obtain ⟨U, rfl, h⟩ := m.exists_sep V
  rw [← h.shape_mul, ← h.symm.shape_mul]
  exact congrArg shape ((Finset.image₂_congr (f' := fun a b => b * a) fun a m b n =>
    Term.ext (apart_iff.1 (h a m b n)).commute.eq (add_comm ..)).trans (Finset.image₂_swap ..).symm)

theorem Shape.one_mul (n : Shape F Γ) : shape 1 * n = n := by
  obtain ⟨V, rfl⟩ := shape_surjective n
  rw [← Sep.shape_mul (by simp [Sep, apart_iff]), _root_.one_mul]

instance : CommMonoid (Shape F Γ) where
  one := shape 1
  one_mul := Shape.one_mul
  mul_one n := (n.comm _).trans n.one_mul
  mul_comm := Shape.comm
  mul_assoc l m n := by
    obtain ⟨W, rfl⟩ := shape_surjective n
    obtain ⟨V, rfl, h⟩ := m.exists_sep W
    obtain ⟨U, rfl, k⟩ := l.exists_sep (V ∪ W)
    have a : Sep (U : Set (Term F Γ)) V := fun a m b n => k a m b (Finset.mem_union_left _ n)
    have b : Sep (U : Set (Term F Γ)) W := fun a m b n => k a m b (Finset.mem_union_right _ n)
    have mul {U V W : Finset (Term F Γ)} (a : Sep (U : Set (Term F Γ)) W) (b : Sep (V : Set (Term F Γ)) W) : Sep ↑(U * V) (W : Set (Term F Γ)) :=
      Finset.forall_mem_image₂.2 fun u m v n w o => apart_iff.2 ((apart_iff.1 (a u m w o)).mul (apart_iff.1 (b v n w o)))
    rw [← a.shape_mul, ← h.shape_mul, ← (mul b h).shape_mul, ← (mul a.symm b.symm).symm.shape_mul, mul_assoc]

instance : IsOrderedMonoid (Shape F Γ) where
  mul_le_mul_left := shape_surjective.forall₂.2 fun _ _ h => shape_surjective.forall.2 fun _ => Fits.tens h (.of_subset le_rfl)

theorem one_le_shape (h : 1 ∈ U) : 1 ≤ shape U := Fits.of_subset (Finset.one_subset.2 h)

def cost (𝒟 : Finset (Finset (Term F Γ) × ℕ)) : Shape F Γ := ∏ x ∈ 𝒟, shape x.1 ^ (x.2 + 1)

theorem exists_smooth (𝒟 : Finset (Finset (Term F Γ) × ℕ)) (one : ∀ x ∈ 𝒟, 1 ∈ x.1) (val : Finset (Term F Γ) → ℝ) (bdd : ∀ U, val U ∈ Set.Icc 0 1)
    {A : Set Site} (c : A.Countable) : ∃ U, 1 ∈ U ∧ (∀ t ∈ U, Lies Aᶜ t.f) ∧ shape U ≤ cost 𝒟 ∧
      ∀ x ∈ 𝒟, ∀ᶠ g in away (x.1 : Set (Term F Γ)), val (g • x.1 * U) ≤ val U + (x.2 + 1 : ℝ)⁻¹ := by
  by_contra no
  have le {n : _ → ℕ} {U} (h : ∑ x ∈ 𝒟, n x * (x.2 + 1 : ℝ)⁻¹ ≤ val U) (x) (m : x ∈ 𝒟) : n x ≤ x.2 + 1 := by
    have := ((Finset.single_le_sum (fun _ _ => by positivity) m).trans h).trans (bdd U).2
    rw [mul_inv_le_iff₀ (by positivity), one_mul] at this; exact_mod_cast this
  have (r : ℕ) : ∃ (n : _ → ℕ) (U : _), ∑ x ∈ 𝒟, n x = r ∧ 1 ∈ U ∧ (∀ t ∈ U, Lies Aᶜ t.f) ∧ shape U ≤ ∏ x ∈ 𝒟, shape x.1 ^ n x ∧
      ∑ x ∈ 𝒟, n x * (x.2 + 1 : ℝ)⁻¹ ≤ val U := by
    induction r with
    | zero => exact ⟨0, 1, by simp, by simp, by simpa using (lying F Aᶜ).one_mem, by simp; rfl, by simpa using (bdd 1).1⟩
    | succ r ih =>
      obtain ⟨n, U, rfl, o, l, s, v⟩ := ih
      obtain ⟨x, m, h⟩ := not_forall₂.1 fun h =>
        no ⟨U, o, l, s.trans (Finset.prod_le_prod fun x m => pow_le_pow_right' (one_le_shape (one x m)) (le v x m)), h⟩
      obtain ⟨g, h, off, sep⟩ := ((not_eventually.1 h).and_eventually ((eventually_lies c).and (eventually_sep U.finite_toSet))).exists
      refine ⟨fun y => (if y = x then 1 else 0) + n y, g • x.1 * U, by simp [Finset.sum_add_distrib, m, add_comm],
        by simpa using Finset.mul_mem_mul (Finset.smul_mem_smul_finset (a := g) (one x m)) o,
        Finset.forall_mem_image₂.2 (Finset.forall_mem_image.2 fun a m b n => (lying F _).mul_mem (Term.lies_iff.1 (off a m)) (l b n)), ?_, ?_⟩
      · rw [Sep.shape_mul (by simpa), shape_smul]; simpa [pow_add, Finset.prod_mul_distrib, m, -ite_mul] using mul_le_mul' le_rfl s
      · simp [add_mul, Finset.sum_add_distrib, m]; linarith
  obtain ⟨n, U, e, -, -, -, v⟩ := this (∑ x ∈ 𝒟, (x.2 + 1) + 1)
  linarith [Finset.sum_le_sum (le v)]

end Grand.Transport
