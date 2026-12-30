import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.Order
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GenericTwist.PolynomialWitnesses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LinesDefs
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Purity₂.PurityLeadingForms
open PreBlocks
variable {k Γ Y W : Type} [Field k] [Group Γ] [MulAction Γ Y] {B : Blocks k Γ} {K L : Subgroup Γ} {χ : Γ → kˣ} {N M : Subgroup K} {η θ : K → kˣ}

theorem exists_eig_all (c : IsChar L χ) (h : ∀ z : Y, SameAt L z χ 1) : ∃ u : Y → k, (∀ z, u z ≠ 0) ∧ Eig L χ u := by
  have (A : Set Y) : ∃ u : Y → kˣ, ∀ z, orb L z = A → ∀ l ∈ L, u (l • z) = χ l * u z := by
    by_cases e : ∃ z, orb L z = A
    · obtain ⟨z, rfl⟩ := e
      exact (exists_eig c z (h z)).imp fun u h t e l m => h.2 l m t (e ▸ mem_orb_self)
    · exact ⟨1, fun z h => (e ⟨z, h⟩).elim⟩
  choose u e using this
  exact ⟨fun z => u (orb L z) z, by simp, fun l m z => by simp [orb_eq (L := L) (s := z) ⟨l, m, rfl⟩, e _ z rfl l m]⟩

theorem pull {Γ' : Type} [Group Γ'] {A : PreBlocks k Γ} {A' : PreBlocks k Γ'} {L' χ' T T' f f' x x' G} (h : A'.Lifts L' χ' T' f' x' G)
    (σ : A.S → A'.S) (R : (A.X → k) →ₗ[k] A'.X → k) (C P : A.Pt →ₗ[k] A'.Pt) (mul : ∀ φ e, P (φ • e) = R φ • C e)
    (ok : ∀ s ∈ T, ∀ φ e, A.IsRow L χ s φ → A.IsCol L χ s e → σ s ∈ T' ∧ A'.IsRow L' χ' (σ s) (R φ) ∧ A'.IsCol L' χ' (σ s) (C e))
    (eq : ∀ d ∈ A.dirs L χ T, f (x + d) = f' (x' + P d)) : ∃ G, A.Lifts L χ T f x G := by
  refine ⟨fun s => (G (σ s)).compl₁₂ C R, fun n s φ e a => ?_⟩
  rw [eq _ (sum_mem fun i _ => (a i).2.1.smul_mem_directions_of_mem (a i).2.2 (a i).1), show f x = f' x' by simpa using eq 0 (zero_mem _), map_sum]
  simp only [mul]
  exact h n _ _ _ fun i => ok _ (a i).1 _ _ (a i).2.1 (a i).2.2

def up (M : Subgroup K) : Subgroup Γ := M.map K.subtype

open Classical in
def ex (η : K → kˣ) (g : Γ) : kˣ := if h : g ∈ K then η ⟨g, h⟩ else 1

@[simp] theorem ex_apply (g : K) : ex η g = η g := dif_pos g.2
@[simp] theorem ex_one : ex (1 : K → kˣ) = 1 := by ext; simp [ex]
theorem ex_mul : ex (η * θ) = ex η * ex θ := by ext g; by_cases h : g ∈ K <;> simp [ex, h]
theorem all_up {P : Γ → Prop} : (∀ l ∈ up M, P l) ↔ ∀ m ∈ M, P m := Set.forall_mem_image
@[simp] theorem mem_up {g : K} : g.1 ∈ up M ↔ g ∈ M := Subgroup.mem_map_iff_mem K.subtype_injective
theorem up_le : up M ≤ K := Subgroup.map_subtype_le _
@[simp] theorem up_mono : up N ≤ up M ↔ N ≤ M := Subgroup.map_subtype_le_map_subtype
@[simp] theorem up_top : up (⊤ : Subgroup K) = K := up_le.antisymm fun g m => ⟨⟨g, m⟩, trivial, rfl⟩
theorem exists_up (le : L ≤ K) : ∃ M : Subgroup K, up M = L := ⟨_, Subgroup.map_subgroupOf_eq_of_le le⟩
theorem orb_up (z : Y) : orb (up M) z = orb M z := Set.ext fun t => Set.exists_mem_image (p := fun g : Γ => g • z = t)
theorem index_up : (up N).relIndex (up M) = N.relIndex M := Subgroup.relIndex_map_map_of_injective _ _ K.subtype_injective
theorem char_up (h : IsChar M η) : IsChar (up M) (ex η) := all_up.2 fun a i => all_up.2 fun b j => by rw [← K.coe_mul, ex_apply, h a i b j]; simp
theorem charOf_up (h : CharOf N M η) : CharOf (up N) (up M) (ex η) := ⟨char_up h.1, all_up.2 fun a i => by simp [h.2 a i]⟩

theorem lists_up {ι : Type} [Fintype ι] {θ : ι → K → kˣ} (h : Lists N M θ) : Lists (up N) (up M) fun i => ex (θ i) :=
  ⟨up_mono.2 h.le, fun i => charOf_up (h.char i), fun i j e => h.inj i j fun g m => by simpa using e g (mem_up.2 m), h.card.trans index_up.symm⟩

theorem reach_up : Reach K (up M) ↔ Reach ⊤ M := by
  have c (A : Subgroup K) : ⁅up A, up A⁆ = up ⁅A, A⁆ := (Subgroup.map_commutator ..).symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · generalize e : up M = L at h
    induction h generalizing M with
    | refl => rw [top_unique (up_mono.1 (up_le.trans e.ge))]; exact .refl
    | tail r s ih =>
      obtain ⟨A, rfl⟩ := exists_up (Reach.le r)
      exact (ih rfl).tail (by simpa [← e, c] using s)
  induction h with
  | refl => rw [up_top]; exact .refl
  | tail _ s ih => exact ih.tail (by simpa [c] using s)

theorem normal_up (h : Galois (up M) K) : M.Normal := ⟨fun _ m g => mem_up.1 (h.2 g g.2 _ (mem_up.2 m))⟩

def fst : (B.X ⊕ W → B.V × k) →ₗ[k] B.Pt := ⟨⟨fun x r => (x (.inl r)).1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def snd : (B.X ⊕ W → B.V × k) →ₗ[k] W → k := ⟨⟨fun x r => (x (.inr r)).2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (W) in
def blk : B.Pt →ₗ[k] B.X ⊕ W → B.V × k := .pi (Sum.elim (fun r => .inl k _ _ ∘ₗ .proj r) 0)

variable (B) in
def lin (t : W → k) : B.X ⊕ W → B.V × k := Sum.elim 0 fun z => (0, t z)

@[simp] theorem fst_apply (x : B.X ⊕ W → B.V × k) (r) : fst x r = (x (.inl r)).1 := rfl
@[simp] theorem snd_apply (x : B.X ⊕ W → B.V × k) (r) : snd x r = (x (.inr r)).2 := rfl
@[simp] theorem blk_inl (x : B.Pt) (r) : blk W x (.inl r) = (x r, 0) := rfl
@[simp] theorem blk_inr (x : B.Pt) (r) : blk W x (.inr r) = 0 := rfl
@[simp] theorem fst_blk (x : B.Pt) : fst (blk W x) = x := rfl
@[simp] theorem snd_blk (x : B.Pt) : snd (blk W x) = 0 := rfl
@[simp] theorem fst_lin (t : W → k) : fst (lin B t) = 0 := rfl

variable (B K χ) in
structure NonvanishingEigenfunction where
  u : B.X → k
  ne : ∀ r, u r ≠ 0
  eig : ∀ (g : K) r, u (g • r) = χ g * u r
  char : IsChar K χ

variable [K.FiniteIndex] [MulAction K W] [Finite (MulAction.orbitRel.Quotient K W)]

theorem fin_up : (up M).FiniteIndex ↔ M.FiniteIndex := by
  simp [Subgroup.finiteIndex_iff, up, Subgroup.index_map_subtype, ‹K.FiniteIndex›.1]

@[simp] theorem coe_smul (g : K) (z : Y) : g.1 • z = g • z := rfl
@[simp] theorem inl_mem_orbit_inl_iff {a b : Y} : (.inl a : Y ⊕ W) ∈ orb M (.inl b) ↔ a ∈ orb (up M) b := by rw [orb_up]; simp [orb]
@[simp] theorem inr_mem_orbit_inr_iff {a b : W} : (.inr a : Y ⊕ W) ∈ orb M (.inr b) ↔ a ∈ orb M b := by simp [orb]
@[simp] theorem orb_lr {a b} : (.inl a : Y ⊕ W) ∉ orb M (.inr b) := by simp [orb]
@[simp] theorem inr_notMem_orbit_inl {a b} : (.inr a : Y ⊕ W) ∉ orb M (.inl b) := by simp [orb]

theorem inv_fst {x : B.X ⊕ W → B.V × k} (h : Inv M x) : Inv (up M) (fst x) := all_up.2 fun g m r => congrArg Prod.fst (h g m (.inl r))
theorem inv_snd {x : B.X ⊕ W → B.V × k} (h : Inv M x) : Inv M (snd x) := fun g m r => congrArg Prod.snd (h g m (.inr r))
theorem inv_blk {x : B.Pt} (h : Inv (up M) x) : Inv M (blk W x) := fun g m => Sum.forall.2 ⟨fun r => Prod.ext (h g (mem_up.2 m) r) rfl, fun _ => rfl⟩

namespace NonvanishingEigenfunction
variable (U : NonvanishingEigenfunction B K χ)

variable (W) in
def cols : Submodule k (B.X ⊕ W → B.V × k) where
  carrier := {e | U.u • fst e ∈ B.cols ∧ (∀ r, (e (.inl r)).2 = 0) ∧ ∀ z, (e (.inr z)).1 = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨by simpa using add_mem a.1 b.1, by simp [a.2, b.2]⟩
  smul_mem' c _ a := ⟨by rw [map_smul, smul_comm]; exact B.cols.smul_mem c a.1, by simp [a.2]⟩

variable (W) in
abbrev pre : PreBlocks k K where
  X := B.X ⊕ W
  S := B.S ⊕ W
  V := B.V × k
  slot := Sum.map B.slot id
  slot_smul g := Sum.forall.2 ⟨fun r => congrArg Sum.inl (B.slot_smul g r), fun _ => rfl⟩
  slot_surj := B.slot_surj.sumMap Function.surjective_id
  finite := by
    obtain ⟨n, v, -, -, h⟩ := B.exists_row_reps K .univ
    refine .of_surjective (fun a : Fin n ⊕ MulAction.orbitRel.Quotient K W => ⟦a.map v Quotient.out⟧) (Quotient.ind ?_)
    rintro (r | z)
    · obtain ⟨a, g, m, e⟩ := h r trivial
      exact ⟨.inl a, .symm (Quotient.sound ⟨⟨g, m⟩, congrArg Sum.inl e⟩)⟩
    · obtain ⟨g, e⟩ := Quotient.mk_out (s := MulAction.orbitRel K W) z
      exact ⟨.inr ⟦z⟧, Quotient.sound ⟨g, congrArg Sum.inr e⟩⟩
  cols := U.cols W
  cols_tr g e h := by
    refine ⟨?_, fun _ => h.2.1 _, fun _ => h.2.2 _⟩
    convert B.cols.smul_mem (χ g : k) (B.cols_tr g _ h.1) using 1
    ext r
    change U.u r • fst e (g⁻¹ • r) = (χ g : k) • U.u (g⁻¹ • r) • fst e (g⁻¹ • r)
    rw [smul_smul, ← U.eig, smul_inv_smul]
  cols_mul c e h := ⟨by have := B.cols_mul (c ∘ .inl) _ h.1; rwa [smul_comm] at this, by simp [h.2]⟩
  junk := Sum.elim (fun r => (B.junk r).comap (.fst k _ _)) fun _ => (LinearMap.snd k _ _).ker
  commonKernel_smul g := Sum.forall.2 ⟨fun r => congrArg (Submodule.comap _) (B.commonKernel_smul g r), fun _ => rfl⟩

theorem blk_mem {e} (h : e ∈ B.cols) : blk W (U.u⁻¹ • e) ∈ U.cols W :=
  ⟨by convert h using 1; ext; simp [U.ne], fun _ => rfl, fun _ => rfl⟩

theorem lin_mem (t) : lin B t ∈ U.cols W := ⟨by simp, fun _ => rfl, fun _ => rfl⟩

variable {U} {s : B.S} {z : W}

theorem col_fst {e} (h : (U.pre W).IsCol M η (.inl s) e) : B.IsCol (up M) (χ * ex η) s (U.u • fst e) :=
  ⟨h.mem.1, all_up.2 fun g m r => by simp [U.eig, show e (.inl (g • r)) = _ from h.eig g m (.inl r), smul_smul, mul_right_comm],
    fun r n => by simp [h.on (.inl r) (mt inl_mem_orbit_inl_iff.1 n)]⟩

theorem row_fst {φ} (h : (U.pre W).IsRow M η (.inl s) φ) : B.IsRow (up M) (χ * ex η) s (φ ∘ .inl * U.u⁻¹) :=
  ⟨all_up.2 fun g m r => by simp [U.eig, show φ (.inl (g • r)) = _ from h.eig g m (.inl r)]; ring,
    fun r n => by simp [h.on (.inl r) (mt inl_mem_orbit_inl_iff.1 n)]⟩

variable (U)

theorem fst_smul (φ : B.X ⊕ W → k) (e : B.X ⊕ W → B.V × k) : fst (φ • e) = (φ ∘ .inl * U.u⁻¹) • U.u • fst e := by
  ext; simp [smul_smul, U.ne]

theorem col_blk {e} (h : B.IsCol (up M) (χ * ex η) s e) : (U.pre W).IsCol M η (.inl s) (blk W (U.u⁻¹ • e)) := by
  refine ⟨U.blk_mem h.mem, fun g m => Sum.forall.2 ⟨fun r => ?_, by simp⟩, Sum.forall.2 ⟨fun r n => by simp [h.on r (mt inl_mem_orbit_inl_iff.2 n)], by simp⟩⟩
  simp [U.eig, show e (g • r) = _ from h.eig g (mem_up.2 m) r, smul_smul]
  congr 1; field_simp

theorem row_blk {φ} (h : B.IsRow (up M) χ s φ) : (U.pre W).IsRow M 1 (.inl s) (Sum.elim (φ * U.u) 0) := by
  refine ⟨fun g m => Sum.forall.2 ⟨fun r => ?_, by simp⟩, Sum.forall.2 ⟨fun r n => by simp [h.on r (mt inl_mem_orbit_inl_iff.2 n)], by simp⟩⟩
  simp [U.eig, show φ (g • r) = _ from h.eig g (mem_up.2 m) r]
  field_simp

theorem null_inl {r v} : v ∈ (U.pre W).null M η (.inl r) ↔ v.1 ∈ B.null (up M) (χ * ex η) r := by
  have := U.ne r
  refine ⟨fun h => (sup_le (Submodule.comap_mono le_sup_left) (Submodule.span_le.2 ?_) :
    (U.pre W).null M η (.inl r) ≤ (B.null (up M) (χ * ex η) r).comap (.fst k _ k)) h, fun h => ?_⟩
  · rintro _ ⟨e, c, g, m, s, rfl⟩
    refine (Submodule.smul_mem_iff (B.null (up M) (χ * ex η) r) (U.ne (g • r))).1
      (Submodule.mem_sup_right (Submodule.subset_span ⟨_, c.1, g, mem_up.2 m, Sum.inl.inj s, ?_⟩))
    simp [U.eig]; module
  rw [← Prod.fst_add_snd v]
  refine add_mem ((sup_le (fun _ j => Submodule.mem_sup_left (M := B.V × k) j) (Submodule.span_le.2 ?_) :
    B.null (up M) (χ * ex η) r ≤ ((U.pre W).null M η (.inl r)).comap (.inl k _ k)) h) (Submodule.mem_sup_left (B.junk r).zero_mem)
  rintro _ ⟨e, c, _, ⟨g, m, rfl⟩, s, rfl⟩
  refine (Submodule.smul_mem_iff ((U.pre W).null M η (.inl r)) (inv_ne_zero (U.ne (g • r)))).1
    (Submodule.mem_sup_right (Submodule.subset_span ⟨_, U.blk_mem c, g, m, congrArg Sum.inl s, ?_⟩))
  simp [U.eig]; match_scalars <;> field_simp

theorem null_inr {v} : v ∈ (U.pre W).null M η (.inr z) ↔ (SameAt M z η 1 → v.2 = 0) := by
  refine ⟨fun h a => (sup_le le_rfl (Submodule.span_le.2 ?_) : (U.pre W).null M η (.inr z) ≤ (LinearMap.snd k _ k).ker) h, fun h => ?_⟩
  · rintro _ ⟨e, c, g, m, s, rfl⟩
    replace s : g • z = z := Sum.inr.inj s
    simp [s, a g m s]
  by_contra n
  refine n (Submodule.mem_sup_left (h fun g m s => by_contra fun ne => n ?_))
  replace ne : (1 - η g : k) ≠ 0 := fun e => ne (Units.ext (sub_eq_zero.1 e).symm)
  rw [← Prod.fst_add_snd v]
  exact Submodule.add_mem_sup rfl (Submodule.subset_span ⟨_, U.lin_mem fun _ => v.2 / (1 - η g), g, m, congrArg Sum.inr s, by simp [lin]; field_simp⟩)

variable (W) in
abbrev ext : Blocks k K where
  toPreBlocks := U.pre W
  full M η fin c := by
    rintro (r | z) v
    · obtain ⟨e, h, n⟩ := B.full _ _ (fin_up.2 fin) ((U.char.mono up_le).mul (char_up c)) r (U.u r • v.1)
      exact ⟨_, U.col_blk h, U.null_inl.2 (by simpa [smul_sub, U.ne] using Submodule.smul_mem _ (U.u r)⁻¹ n)⟩
    by_cases h : SameAt M z η 1
    swap; · exact ⟨0, .zero, U.null_inr.2 fun a => (h a).elim⟩
    obtain ⟨t, e, o, on⟩ := exists_eig_on c h
    exact ⟨v.2 • lin B t, IsCol.smul (B := U.pre W) (e := lin B t) ⟨U.lin_mem t, fun g m => by simp [lin, e g m],
      Sum.forall.2 ⟨fun _ _ => rfl, fun r n => Prod.ext rfl (on r (mt inr_mem_orbit_inr_iff.2 n))⟩⟩ _, U.null_inr.2 (by simp [lin, o])⟩
  bound M fin := by
    obtain ⟨n, h⟩ := B.bound _ (fin_up.2 fin)
    refine ⟨n + 1, fun η c s => ?_⟩
    rw [show Submodule.span k {e | (U.pre W).IsCol M η s e} = _ from Submodule.span_eq ((U.pre W).colSpace M η s)]
    obtain s | z := s
    · refine le_trans ?_ ((h _ ((U.char.mono up_le).mul (char_up c)) s).trans (by simp))
      refine LinearMap.rank_le_of_injective ((DistribSMul.toLinearMap k B.Pt U.u ∘ₗ fst).restrict fun e h => Submodule.subset_span (col_fst h))
        ((injective_iff_map_eq_zero _).2 fun e z => Subtype.ext (funext (Sum.forall.2 ⟨fun r => ?_, fun _ => e.2.on _ inr_notMem_orbit_inl⟩)))
      exact Prod.ext ((smul_eq_zero_iff_right (U.ne r)).1 (congrFun (congrArg Subtype.val z) r)) (e.2.mem.2.1 r)
    refine (LinearMap.rank_le_of_injective (LinearMap.proj z ∘ₗ snd ∘ₗ ((U.pre W).colSpace M η (.inr z)).subtype) ((injective_iff_map_eq_zero _).2
      fun e o => Subtype.ext (funext (Sum.forall.2 ⟨fun _ => e.2.on _ orb_lr, fun r => ?_⟩)))).trans (by simp)
    by_cases m : r ∈ orb M z
    · obtain ⟨g, m, rfl⟩ := m
      exact (e.2.eig g m (.inr z)).trans (smul_eq_zero_of_right _ (Prod.ext (e.2.mem.2.2 z) o))
    exact e.2.on _ (mt inr_mem_orbit_inr_iff.1 m)

variable (W) in
def lines : Lines (U.ext W) where
  Q := .range .inr
  smul_mem g _ := fun ⟨z, e⟩ => ⟨g • z, e ▸ rfl⟩
  v := (0, 1)
  row := by rintro (r | r) (s | s) <;> simp
  col e h := by rintro (r | r) ⟨_, ⟨⟩⟩; exact ⟨snd e r, Prod.ext (by simpa using h.2.2 r) (by simp)⟩
  mem := by convert U.lin_mem (1 : W → k) using 1; ext (r | r) : 1 <;> simp [lin]

theorem unit_eq : (U.lines W).unit M (.inr z) = lin B ((orb M z).indicator 1) := by
  classical
  ext (r | r) : 1 <;> simp [lin, Lines.unit, Lines.slope, lines, Set.indicator_apply]
  split_ifs <;> rfl

variable {f : (W → k) → B.Pt → k}

abbrev _root_.ArtinSoluble.L.Purity₂.PurityLeadingForms.both (f : (W → k) → B.Pt → k) (x : B.X ⊕ W → B.V × k) : k := f (snd x) (fst x)

variable {U} in
theorem snd_on {e : B.X ⊕ W → B.V × k} (h : (U.pre W).VanishesOutsideSlots (orb M (.inl s)) e) : snd e = 0 := funext fun r => congrArg Prod.snd (h (.inr r) inr_notMem_orbit_inl)

theorem isForm (c : IsChar M η) (h : ∀ t, Inv M t → B.IsForm (up M) (χ * ex η) (f t))
    (congr : ∀ x t t', Inv (up M) x → Inv M t → Inv M t' → (∀ z, SameAt M z η 1 → t z = t' z) → f t x = f t' x)
    (aff : ∀ x t d z, Inv (up M) x → Inv M t → Inv M d → (∀ v, d v ≠ 0 → v ∈ orb M z) → ∀ c : k, f (t + c • d) x = f t x + c * (f (t + d) x - f t x)) :
    (U.pre W).IsForm M η (both f) := by
  refine ⟨fin_up.1 (h 0 .zero).finite, c, ?_, fun x y i j n => ((h _ (inv_snd i)).null _ _ (inv_fst i) (inv_fst j) fun r => U.null_inl.1 (n _)).trans
    (congr _ _ _ (inv_fst j) (inv_snd i) (inv_snd j) fun z s => sub_eq_zero.1 (U.null_inr.1 (n _) s))⟩
  rintro x (s | z) φ e i row col a
  · simp only [both, map_add, map_smul, snd_on (col.on.smul_left φ), smul_zero, add_zero, U.fst_smul]
    exact (h _ (inv_snd i)).affine _ s _ _ (inv_fst i) (row_fst row) (col_fst col) a
  have : fst (φ • e) = 0 := funext fun r => congrArg Prod.fst (col.on.smul_left φ (.inl r) orb_lr)
  simp only [both, map_add, map_smul, this, smul_zero, add_zero]
  exact aff _ _ _ z (inv_fst i) (inv_snd i) (inv_snd (row.inv_smul col))
    (fun v => Not.imp_symm fun n => congrArg Prod.snd (col.on.smul_left φ (.inr v) (mt inr_mem_orbit_inr_iff.1 n))) a

theorem coupled {s'} : (U.pre W).Coupled M (both f) (.inl s) (.inl s') → ∃ t, Inv M t ∧ B.Coupled (up M) (f t) s s' := fun ⟨x, y, y', a, b, c, d, e, n⟩ =>
  ⟨_, inv_snd a, _, _, _, inv_fst a, inv_fst b, inv_fst c, fun r n => congrArg Prod.fst (d (.inl r) (mt inl_mem_orbit_inl_iff.1 n)),
    fun r n => congrArg Prod.fst (e (.inl r) (mt inl_mem_orbit_inl_iff.1 n)), by simpa [mix, both, snd_on d, snd_on e] using n⟩

theorem gaussian {T : Set B.S} (s₀ : B.S) (h : ∀ t, Inv M t → B.Gaussian (up M) χ T (f t)) : (U.pre W).Gaussian M 1 (.inl '' T) (both f) := by
  intro x i n
  obtain ⟨G, l⟩ := h _ (inv_snd i) _ (inv_fst i) n
  refine pull l (Sum.elim id fun _ => s₀) (.mulRight k U.u⁻¹ ∘ₗ .funLeft k k .inl) (DistribSMul.toLinearMap k B.Pt U.u ∘ₗ fst) fst U.fst_smul ?_ fun d m => ?_
  · rintro _ ⟨s, m, rfl⟩ φ e a b
    have := And.intro (row_fst a) (col_fst b)
    rw [ex_one, mul_one] at this
    exact ⟨m, this⟩
  have : snd d = 0 := dirs_induction_row_smul_col (P := (snd (B := B) (W := W) · = 0)) m rfl (by simp +contextual) (by
    rintro _ ⟨s, m, rfl⟩ φ e _ b; exact snd_on (b.on.smul_left φ))
  simp [both, this]

variable {ψ : Γ → kˣ} (Φ : B.Deform (up M) ψ)

variable (W) in
def _root_.ArtinSoluble.L.Purity₂.PurityLeadingForms.move : Module.End k (B.X ⊕ W → B.V × k) := .pi fun r => (Sum.elim Φ.loc 0 r).prodMap .id ∘ₗ .proj r

theorem _root_.ArtinSoluble.L.Purity₂.PurityLeadingForms.move_inv {x} (h : Inv M x) : Inv M (move W Φ x) := fun g m r => by
  have : Sum.elim Φ.loc 0 (g • r) = Sum.elim Φ.loc 0 r := by cases r; exacts [Φ.inv g (mem_up.2 m) _, rfl]
  simp [move, h g m r, this]

theorem move_on {T x} (h : (U.pre W).VanishesOutsideSlots T x) : (U.pre W).VanishesOutsideSlots T (move W Φ x) := fun r n => by simp [move, h r n]

theorem deform (V : NonvanishingEigenfunction B K (χ * ψ)) {g x G} (l : (V.pre W).Lifts M 1 .univ g (move W Φ x) G) : ∃ G, (U.pre W).Lifts M 1 .univ (g ∘ move W Φ) x G := by
  let c : B.X ⊕ W → k := Sum.elim (Φ.u * U.u / V.u) 1
  have ne : ∀ r, c r ≠ 0 := by simp [c, Φ.u_ne, U.ne, V.ne]
  have inv : Inv M c := fun g m => Sum.forall.2 ⟨fun r => by
    simp [c, U.eig, V.eig, show Φ.u (g • r) = _ from Φ.u_eig g (mem_up.2 m) r]; field_simp, fun _ => rfl⟩
  refine pull l id (.mulRight k c⁻¹) (DistribSMul.toLinearMap k _ c ∘ₗ move W Φ) (move W Φ) (fun φ e => funext fun r => ?_)
    (fun s _ φ e a b => ⟨trivial, ⟨fun g m r => by simp [a.eig g m r, inv g m r], fun r n => by simp [a.on r n]⟩,
      ⟨?_, by simp [move, b.mem.2]⟩, fun g m r => ?_, (U.move_on Φ b.on).smul_left c⟩) fun d _ => congrArg g (map_add _ _ _)
  · simp [move, smul_smul, ← mul_assoc, ne]
  · convert Φ.mem _ b.mem.1 using 1
    ext r; simp [move, c, smul_smul, mul_div_cancel₀ _ (V.ne r)]
  · simp [inv g m r, move_inv Φ (x := e) (fun g m r => by simpa using b.eig g m r) g m r]

end NonvanishingEigenfunction
end ArtinSoluble.L.Purity₂.PurityLeadingForms
