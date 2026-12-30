import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main

namespace ArtinSoluble.R.ModelComparison₂
open Function DiscreteCohomology Dual

section Card
variable {X Y T : Type}

noncomputable def ln (X : Type) : ℝ := Real.log (Nat.card X)

theorem card_ne (X : Type) [Finite X] [Nonempty X] : (Nat.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'

theorem exp_ln_eq_card (X : Type) [Finite X] [Nonempty X] : Real.exp (ln X) = Nat.card X :=
  Real.exp_log (Nat.cast_pos.2 Nat.card_pos)

theorem logCard_congr (e : X ≃ Y) : ln X = ln Y := by simp only [ln, Nat.card_congr e]

theorem logCard_prod [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] : ln (X × Y) = ln X + ln Y := by
  simp only [ln, Nat.card_prod, Nat.cast_mul, Real.log_mul (card_ne X) (card_ne Y)]

theorem ln_fun_eq_card_mul [Finite X] : ln (X → Y) = Nat.card X * ln Y := by simp [ln, Nat.card_fun]

theorem logCard_le_of_injective [Nonempty X] [Finite Y] (f : X → Y) (hf : Injective f) : ln X ≤ ln Y :=
  have := Finite.of_injective f hf
  Real.log_le_log (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_le.2 (Nat.card_le_card_of_injective f hf))

variable [AddCommGroup X] [AddCommGroup Y]

theorem card_pairing [Finite X] [Finite Y] {N : ℕ} [NeZero N] (β : X →+ Y →+ ZMod N) :
    Nat.card β.ker * Nat.card Y = Nat.card β.flip.ker * Nat.card X := by
  classical
  have key : ∀ (X Y : Type) [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] (β : X →+ Y →+ ZMod N),
      ∑ x, ∑ y, ZMod.stdAddChar (β x y) = (Nat.card β.ker * Nat.card Y : ℕ) := by
    intro X Y _ _ _ _ β
    have : ∀ x, ∑ y, ZMod.stdAddChar (β x y) = if β x = 0 then (Fintype.card Y : ℂ) else 0 := fun x => by
      refine (AddChar.sum_eq_ite (ZMod.stdAddChar.compAddMonoidHom (β x))).trans (if_congr ?_ rfl rfl)
      simp only [DFunLike.ext_iff]
      exact forall_congr' fun y => ZMod.injective_stdAddChar.eq_iff' (AddChar.map_zero_eq_one _)
    simp [this, Finset.sum_ite, Fintype.card_subtype]
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact Nat.cast_injective ((key X Y β).symm.trans (Finset.sum_comm.trans (key Y X β.flip)))

end Card

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {R X X₁ ι : Type} [Ring R] [AddCommGroup X] [Module R X]
  [AddCommGroup X₁] [Module R X₁] [Fintype ι] {S : Set (Place p)} {v : ι → Place p} {n : ℕ}

section Defs
variable (ρ : Representation R K.toSubgroup X)

def Loc (w : Place p) (N : K.toSubgroup → Submodule R X) : Submodule R (K.toSubgroup → X) where
  carrier := {c | (c ∈ Z1 ρ w.D ∧ ∀ g : K.toSubgroup, (g : 𝔾 p) ∉ w.D → c g = 0) ∧ ∀ g, c g ∈ N g}
  zero_mem' := by simp
  add_mem' a b := ⟨⟨add_mem a.1.1 b.1.1, fun g h => by simp [a.1.2 g h, b.1.2 g h]⟩, fun g => add_mem (a.2 g) (b.2 g)⟩
  smul_mem' r _ a := ⟨⟨Submodule.smul_mem _ r a.1.1, fun g h => by simp [a.1.2 g h]⟩, fun g => (N g).smul_mem r (a.2 g)⟩

def SelmerCocyclePairs (S : Set (Place p)) (v : ι → Place p) (N : ι → K.toSubgroup → Submodule R X) :
    Submodule R (Z1S ρ S × (ι → X)) where
  carrier := {x | ∀ i (g : K.toSubgroup), (g : 𝔾 p) ∈ (v i).D → x.1.1 g - (ρ g (x.2 i) - x.2 i) ∈ N i g}
  zero_mem' := by simp
  add_mem' a b i g h := by convert add_mem (a i g h) (b i g h) using 1; simp; abel
  smul_mem' r _ a i g h := by convert Submodule.smul_mem _ r (a i g h) using 1; simp [smul_sub]

def Orth (ρ' : Representation ℤ K.toSubgroup (X →+ ZMod (p ^ n))) (S : Set (Place p)) (v : ι → Place p)
    (N : ι → K.toSubgroup → Submodule R X) (i₀ : ι) : Set (Z1S ρ' S) :=
  {h | (∀ i, ∀ c ∈ Loc ρ (v i) (N i), pair (v i) AddMonoidHom.eval c h.1 = 0) ∧
    ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ (v i₀).D → h.1 g = 0}

end Defs

variable {ρ : Representation R K.toSubgroup X} {ρ' : Representation ℤ K.toSubgroup (X →+ ZMod (p ^ n))}
  {ρ₁ : Representation R K.toSubgroup X₁} {ρ₁' : Representation ℤ K.toSubgroup (X₁ →+ ZMod (p ^ n))}

theorem card_loc_top {R' X' A : Type} [Ring R'] [AddCommGroup X'] [Module R' X'] [AddCommGroup A]
    {ρ' : Representation R' K.toSubgroup X'} {B : X →+ X' →+ A} (hB : IsDual ρ ρ' B) (w : Place p) :
    Nat.card (Loc ρ w ⊤) = Nat.card X ^ (1 + pDeg K w) * Nat.card (Z0 ρ' w.D) :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_iff_left fun _ => trivial)).trans (card_Z1_local_euler_characteristic hB w)

theorem finite_loc (hρ : IsFin p ρ) (w : Place p) (N) : Finite (Loc ρ w N) := by
  obtain ⟨n, hn⟩ := hρ.torsion
  obtain ⟨ρ', hB⟩ := exists_dual hρ hn
  have := hρ.finite
  have := hB.right.finite
  have : Finite (Loc ρ w ⊤) := Nat.finite_of_card_ne_zero (by
    rw [card_loc_top hB]; exact (Nat.mul_pos (pow_pos Nat.card_pos _) Nat.card_pos).ne')
  exact Finite.of_injective _ (Submodule.inclusion_injective (p := Loc ρ w N) (p' := Loc ρ w ⊤) fun _ h => ⟨h.1, fun _ => trivial⟩)

theorem ln_loc_top_eq_add (hB : IsDual ρ ρ' AddMonoidHom.eval) (w : Place p) :
    ln (Loc ρ w ⊤) = ln X + pDeg K w * ln X + ln (Z0 ρ' w.D) := by
  have := hB.left.finite
  have := hB.right.finite
  have := finite_loc hB.left w ⊤
  apply Real.exp_injective
  simp only [Real.exp_add, Real.exp_nat_mul, exp_ln_eq_card, card_loc_top hB]
  push_cast; ring

theorem dual_apply (hB : IsDual ρ ρ' AddMonoidHom.eval) (g : K.toSubgroup) (y x) :
    ρ' g y x = pmul (eps p g : ℤ_[p]) (y (ρ g⁻¹ x)) := by simpa using hB.equiv g (ρ g⁻¹ x) y

theorem dual_unram (hB : IsDual ρ ρ' AddMonoidHom.eval) {w : Place p} (hw : w ∉ pPlaces p) (h : TrivialOn ρ w.I) :
    TrivialOn ρ' w.I := fun g hg y => by
  ext x
  rw [dual_apply hB, h g⁻¹ (w.I.inv_mem hg), Place.eps_eq_one_of_mem_I hw hg, Units.val_one, pmul_one hB.tors]

omit [Fact p.Prime] in
theorem mem_Z1_of_eqOn {H : Subgroup (𝔾 p)} {c c' : K.toSubgroup → X} (h : c ∈ Z1 ρ H)
    (e : ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ H → c' g = c g) : c' ∈ Z1 ρ H := by
  obtain ⟨⟨U, hU⟩, h⟩ := h
  exact ⟨⟨U, fun a b ha hb hu => by rw [e a ha, e _ (H.mul_mem ha hb), hU a b ha hb hu]⟩,
    fun a b ha hb => by rw [e a ha, e b hb, e _ (H.mul_mem ha hb), h a b ha hb]⟩

theorem selmer_wiles_formula (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v)
    (hB : IsDual ρ ρ' AddMonoidHom.eval) (hu : ∀ w ∉ S, TrivialOn ρ w.I) (N : ι → K.toSubgroup → Submodule R X) (i₀ : ι) (h₀ : N i₀ = ⊤) :
    Nonempty (Orth ρ ρ' S v N i₀) ∧
    ln (SelmerCocyclePairs ρ S v N) + (∑ i, pDeg K (v i) : ℕ) * ln X + ln (Z0 ρ' (v i₀).D) =
      (K.toSubgroup.index / 2 : ℕ) * ln X + ∑ i, ln (Loc ρ (v i) (N i)) + (ln (Orth ρ ρ' S v N i₀) + ln X) := by
  classical
  have := hB.left.finite
  have := hB.right.finite
  have := fun i => finite_loc hB.left (v i) (N i)
  have := finite_Z1S hB.left hS.1
  have := finite_Z1S hB.right hS.1
  have hP := hB.toIsPairing
  have z' : ∀ (h : Z1S ρ' S) H, h.1 ∈ Z1 ρ' H := fun h _ => Z1_anti le_top h.2.1
  have z : ∀ (h : Z1S ρ S) H, h.1 ∈ Z1 ρ H := fun h _ => Z1_anti le_top h.2.1
  let β : (∀ i, Loc ρ (v i) (N i)) →+ Z1S ρ' S →+ ZMod (p ^ n) :=
    .mk' (fun l => .mk' (fun h => ∑ i, pair (v i) AddMonoidHom.eval (l i).1 h.1) fun a b =>
      (Finset.sum_congr rfl fun i _ => pair_add_right hP (l i).2.1.1 (z' a _) (z' b _)).trans Finset.sum_add_distrib)
      fun a b => AddMonoidHom.ext fun h =>
      (Finset.sum_congr rfl fun i _ => pair_add_left hP (a i).2.1.1 (b i).2.1.1 (z' h _)).trans Finset.sum_add_distrib
  have hβ : ∀ l h, β l h = ∑ i, pair (v i) AddMonoidHom.eval (l i).1 h.1 := fun _ _ => rfl
  clear_value β
  let loc : SelmerCocyclePairs ρ S v N →+ ∀ i, Loc ρ (v i) (N i) :=
    .mk' (fun x i => ⟨fun g => if (g : 𝔾 p) ∈ (v i).D then x.1.1.1 g - (ρ g (x.1.2 i) - x.1.2 i) else 0,
      ⟨mem_Z1_of_eqOn (sub_mem (z x.1.1 _) (B1_le_Z1 hB.left.smooth (x := fun g => ρ g (x.1.2 i) - x.1.2 i) ⟨_, fun _ _ => rfl⟩))
        fun g hg => if_pos hg, fun g hg => if_neg hg⟩, fun g => by
          dsimp only; split_ifs with hg
          exacts [x.2 i g hg, zero_mem _]⟩) fun a b => by
      ext i g; by_cases hg : (g : 𝔾 p) ∈ (v i).D <;> simp [hg]; abel
  have hloc : ∀ x l, loc x = l ↔ ∀ i (g : K.toSubgroup), (g : 𝔾 p) ∈ (v i).D →
      x.1.1.1 g - (ρ g (x.1.2 i) - x.1.2 i) = (l i).1 g := fun x l => by
    refine ⟨fun e i g hg => e ▸ (if_pos hg).symm, fun e => ?_⟩
    ext i g
    by_cases hg : (g : 𝔾 p) ∈ (v i).D
    exacts [(if_pos hg).trans (e i g hg), (if_neg hg).trans ((l i).2.1.2 g hg).symm]
  clear_value loc
  have e1 : loc.range = β.ker := by
    ext l
    constructor
    · rintro ⟨x, hx⟩
      rw [hloc] at hx
      refine AddMonoidHom.ext fun h => (hβ _ _).trans <| Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_pair hK hS hv hP x.1.1.2 h.2)
      have b : x.1.1.1 - (l i).1 ∈ B1 ρ (v i).D := ⟨x.1.2 i, fun g hg => by simp [← hx i g hg]⟩
      have := pair_add_left hP (B1_le_Z1 hB.left.smooth b) (l i).2.1.1 (z' h _)
      rwa [sub_add_cancel, pair_eq_zero_left hP b (z' h _), zero_add, eq_comm] at this
    · intro hl
      obtain ⟨h, hh, b⟩ := exists_global hK hS hv hB hu (fun i => (l i).1) (fun i => (l i).2.1.1)
        fun h hh => (hβ l ⟨h, hh⟩).symm.trans (by rw [AddMonoidHom.mem_ker.1 hl]; rfl)
      choose a ha using b
      have e : ∀ i (g : K.toSubgroup), (g : 𝔾 p) ∈ (v i).D → h g - (ρ g (a i) - a i) = (l i).1 g :=
        fun i g hg => by simp [← ha i g hg]
      exact ⟨⟨(⟨h, hh⟩, a), fun i g hg => e i g hg ▸ (l i).2.2 g⟩, (hloc _ _).2 e⟩
  have e2 : Nat.card loc.ker = Nat.card (Pairs ρ S v .univ) := Nat.card_congr
    { toFun x := ⟨(x.1.1.1.1, fun i => x.1.1.2 i), x.1.1.1.2, fun i g hg => sub_eq_zero.1 ((hloc _ _).1 x.2 i g hg)⟩
      invFun x := ⟨⟨(⟨_, x.2.1⟩, fun i => x.1.2 ⟨i, Finset.mem_univ _⟩), fun i g hg => by
        simp [x.2.2 ⟨i, Finset.mem_univ _⟩ g hg]⟩, (hloc _ _).2 fun i g hg => sub_eq_zero.2 (x.2.2 _ g hg)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have e3 : Nat.card (Pairs ρ' S v ∅) = Nat.card (Z1S ρ' S) := Nat.card_congr
    { toFun x := ⟨_, x.2.1⟩
      invFun x := ⟨(x.1, 0), x.2, isEmptyElim⟩
      left_inv _ := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
      right_inv _ := rfl }
  have hker : ∀ h, h ∈ β.flip.ker ↔ ∀ i, ∀ c ∈ Loc ρ (v i) (N i), pair (v i) AddMonoidHom.eval c h.1 = 0 := fun h => by
    refine ⟨fun e i c hc => ?_, fun e => AddMonoidHom.ext fun l => (hβ l h).trans <| Finset.sum_eq_zero fun i _ => e i _ (l i).2⟩
    refine Eq.trans ?_ ((hβ (Pi.single i ⟨c, hc⟩) h).symm.trans (DFunLike.congr_fun e _))
    refine ((Fintype.sum_eq_single i fun j hj => ?_).trans (by simp)).symm
    rw [Pi.single_eq_of_ne hj]; exact pair_eq_zero_left hP (zero_mem _) (z' h _)
  let δ (y : X →+ ZMod (p ^ n)) : β.flip.ker := ⟨⟨fun g => ρ' g y - y, B1_le_Z1 hB.right.smooth ⟨y, fun _ _ => rfl⟩,
    fun w hw g hg => sub_eq_zero.2 (dual_unram hB (fun h => hw (hS.2 h)) (hu w hw) g hg y)⟩,
    (hker _).2 fun i c hc => pair_eq_zero_right hP hc.1.1 ⟨y, fun _ _ => rfl⟩⟩
  have hδ : ∀ y g, (δ y).1.1 g = ρ' g y - y := fun _ _ => rfl
  clear_value δ
  have triv : ∀ h : β.flip.ker, h.1.1 ∈ B1 ρ' (v i₀).D := fun h => mem_B1_of_pair hB.flip (z' _ _) fun c hc => by
    rw [pair_flip hP hc (z' _ _), neg_eq_zero]
    refine (pair_map hP hc (z' h.1 _) hB.tors (.id _) AddMonoidHom.eval
      (fun g => if (g : 𝔾 p) ∈ (v i₀).D then c g else 0) h.1.1 fun a b ha _ => by simp [ha]).symm.trans ?_
    exact (hker _).1 h.2 i₀ _ ⟨⟨mem_Z1_of_eqOn hc fun g hg => if_pos hg, fun g hg => if_neg hg⟩, by simp [h₀]⟩
  choose t ht using triv
  let j (h : Orth ρ ρ' S v N i₀) : β.flip.ker := ⟨h.1, (hker _).2 h.2.1⟩
  have e4 : β.flip.ker × Z0 ρ' (v i₀).D ≃ Orth ρ ρ' S v N i₀ × (X →+ ZMod (p ^ n)) :=
    { toFun x := (⟨(x.1 - δ (t x.1 + x.2)).1, (hker _).1 (Subtype.prop _), fun g hg => by
        simp [hδ, ht x.1 g hg, x.2.2 g hg]⟩, t x.1 + x.2)
      invFun x := (j x.1 + δ x.2, ⟨x.2 - t (j x.1 + δ x.2), fun g hg => by
        have := ht (j x.1 + δ x.2) g hg
        rw [show (j x.1 + δ x.2).1.1 g = x.1.1.1 g + (δ x.2).1.1 g from rfl, hδ, x.1.2.2 g hg, zero_add] at this
        rw [map_sub]; exact sub_eq_sub_iff_sub_eq_sub.1 this⟩)
      left_inv x := by
        have := sub_add_cancel x.1 (δ (t x.1 + x.2))
        exact Prod.ext this (Subtype.ext ((congrArg (fun a => t x.1 + x.2.1 - t a) this).trans (add_sub_cancel_left _ _)))
      right_inv x := by simp only [add_sub_cancel, add_sub_cancel_right]; rfl }
  have e5 : Nat.card (X →+ ZMod (p ^ n)) = Nat.card X := by
    have := card_pairing (AddMonoidHom.eval : X →+ (X →+ ZMod (p ^ n)) →+ _)
    rwa [(AddSubgroup.eq_bot_iff_forall (AddMonoidHom.ker AddMonoidHom.eval)).2 fun x hx => hB.sepLeft x (DFunLike.congr_fun hx),
      (AddSubgroup.eq_bot_iff_forall (AddMonoidHom.ker AddMonoidHom.eval.flip)).2 fun x hx => hB.sepRight x (DFunLike.congr_fun hx),
      AddSubgroup.card_bot, AddSubgroup.card_bot, one_mul, one_mul] at this
  have ne : Nonempty (Orth ρ ρ' S v N i₀) := ⟨(e4 0).1⟩
  have e6 := Nat.card_congr e4
  rw [Nat.card_prod, Nat.card_prod, e5] at e6
  have e7 := card_pairs hK hS hv hB hu .univ
  rw [Finset.compl_univ, e3, ← e2] at e7
  have e8 := card_pairing β
  rw [Nat.card_pi] at e8
  refine ⟨ne, Real.exp_injective ?_⟩
  simp only [Real.exp_add, Real.exp_nat_mul, Real.exp_sum, exp_ln_eq_card]
  norm_cast
  rw [← e6, ← loc.ker.card_mul_index, AddSubgroup.index_ker, e1, mul_right_comm (Nat.card loc.ker), e7,
    mul_assoc _ (Nat.card (Z1S ρ' S)), mul_comm (Nat.card (Z1S ρ' S)), e8]
  ring

structure Onto (ρ : Representation R K.toSubgroup X) (ρ₁ : Representation R K.toSubgroup X₁) (π : X →ₗ[R] X₁) : Prop where
  fin : IsFin p ρ
  fin₁ : IsFin p ρ₁
  surj : Surjective π
  comm : ∀ g x, π (ρ g x) = ρ₁ g (π x)

variable {π : X →ₗ[R] X₁}

theorem Onto.dual (h : Onto ρ ρ₁ π) : ∃ (n : ℕ) (ρ' : Representation ℤ K.toSubgroup (X →+ ZMod (p ^ n)))
    (ρ₁' : Representation ℤ K.toSubgroup (X₁ →+ ZMod (p ^ n))) (j : (X₁ →+ ZMod (p ^ n)) →+ X →+ ZMod (p ^ n)),
    IsDual ρ ρ' AddMonoidHom.eval ∧ IsDual ρ₁ ρ₁' AddMonoidHom.eval ∧ Injective j ∧ (∀ y x, j y x = y (π x)) ∧
      ∀ g y, ρ' g (j y) = j (ρ₁' g y) := by
  obtain ⟨n, hn⟩ := h.fin.torsion
  obtain ⟨ρ', hB⟩ := exists_dual h.fin hn
  obtain ⟨ρ₁', hB₁⟩ := exists_dual h.fin₁ (n := n) (h.surj.forall.2 fun x => by rw [← map_nsmul, hn, map_zero])
  refine ⟨n, ρ', ρ₁', π.toAddMonoidHom.compHom', hB, hB₁, fun a b e => AddMonoidHom.ext
    (h.surj.forall.2 fun x => DFunLike.congr_fun e x), fun _ _ => rfl, fun g y => ?_⟩
  ext x
  simp [dual_apply hB, dual_apply hB₁, h.comm]

theorem Onto.loc (h : Onto ρ ρ₁ π) (w : Place p) :
    (1 + pDeg K w) * (ln X - ln X₁) ≤ ln (Loc ρ w ⊤) - ln (Loc ρ₁ w ⊤) := by
  obtain ⟨n, ρ', ρ₁', j, hB, hB₁, hj, -, hc⟩ := h.dual
  have := hB.right.finite
  have := logCard_le_of_injective (X := Z0 ρ₁' w.D) (Y := Z0 ρ' w.D) (fun y => ⟨j y, fun g hg => by rw [hc, y.2 g hg]⟩)
    fun a b e => Subtype.ext (hj (congrArg Subtype.val e))
  rw [ln_loc_top_eq_add hB, ln_loc_top_eq_add hB₁]
  linarith

theorem Onto.eulerChar_le_ln_selmer_sub (h : Onto ρ ρ₁ π) (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v)
    (hu : ∀ w ∉ S, TrivialOn ρ w.I) (N : ι → K.toSubgroup → Submodule R X) (N₁ : ι → K.toSubgroup → Submodule R X₁)
    (hN : ∀ i g, ∀ x ∈ N i g, π x ∈ N₁ i g) (i₀ : ι) (h₀ : N i₀ = ⊤)
    (h₁ : N₁ i₀ = ⊤) (e : ι → ℝ) (e₀ : e i₀ = ln X - ln X₁)
    (he : ∀ i, pDeg K (v i) * (ln X - ln X₁) + e i ≤ ln (Loc ρ (v i) (N i)) - ln (Loc ρ₁ (v i) (N₁ i))) :
    (1 + (K.toSubgroup.index / 2 : ℕ)) * (ln X - ln X₁) + ∑ i, e i ≤ ln (SelmerCocyclePairs ρ S v N) - ln (SelmerCocyclePairs ρ₁ S v N₁) := by
  obtain ⟨n, ρ', ρ₁', j, hB, hB₁, hj, hjx, hc⟩ := h.dual
  obtain ⟨-, a⟩ := selmer_wiles_formula hK hS hv hB hu N i₀ h₀
  obtain ⟨_, b⟩ := selmer_wiles_formula hK hS hv hB₁ (fun w hw g hg => h.surj.forall.2 fun x => by rw [← h.comm, hu w hw g hg]) N₁ i₀ h₁
  have := finite_Z1S hB.right hS.1
  have c := logCard_le_of_injective (X := Orth ρ₁ ρ₁' S v N₁ i₀) (Y := Orth ρ ρ' S v N i₀)
    (fun y => ⟨⟨fun g => j (y.1.1 g), ⟨y.1.2.1.1.comp₂ y.1.2.1.1 fun x _ => j x, fun a b ha hb => by
      simp [y.1.2.1.2 a b ha hb, hc]⟩, fun w hw g hg => by simp [y.1.2.2 w hw g hg]⟩, fun i c hc => by
        have m : (fun g => π (c g)) ∈ Loc ρ₁ (v i) (N₁ i) := ⟨⟨⟨hc.1.1.1.comp₂ hc.1.1.1 fun x _ => π x,
          fun a b ha hb => by simp [hc.1.1.2 a b ha hb, h.comm]⟩, fun g hg => by simp [hc.1.2 g hg]⟩,
          fun g => hN _ _ _ (hc.2 g)⟩
        exact (pair_map hB₁.toIsPairing m.1.1 (Z1_anti le_top y.1.2.1) hB.tors (.id _) _ _ _
          fun a b _ _ => hjx _ _).trans (y.2.1 i _ m), fun g hg => by simp [y.2.2 g hg]⟩)
    fun a b e => Subtype.ext (Subtype.ext (funext fun g => hj (congrArg (fun y => y.1.1 g) e)))
  have d := Finset.single_le_sum (fun i _ => sub_nonneg.2 (he i)) (Finset.mem_univ i₀)
  rw [h₀, h₁, e₀, ln_loc_top_eq_add hB, ln_loc_top_eq_add hB₁] at d
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at d
  rw [Nat.cast_sum] at a b
  linarith

variable {q : Marked p} {τ φ : K.toSubgroup}

theorem cocycle_eq_zero_of_tau_of_frobenius (hq : q.IsOver K) (hτ : ↑τ = q.τ) (hφ : ↑φ = q.φ) {c} (hc : c ∈ Z1 ρ q.w.D) (h1 : c τ = 0)
    (h2 : c φ = 0) (g : K.toSubgroup) (hg : (g : 𝔾 p) ∈ q.w.D) : c g = 0 := by
  let H : Subgroup K.toSubgroup :=
    { carrier := {g | (g : 𝔾 p) ∈ q.w.D ∧ c g = 0}
      one_mem' := ⟨q.w.D.one_mem, Z1.map_one hc⟩
      mul_mem' a b := ⟨q.w.D.mul_mem a.1 b.1, by simp [hc.2 _ _ a.1 b.1, a.2, b.2]⟩
      inv_mem' {g} a := ⟨q.w.D.inv_mem a.1, by
        simpa [Z1.map_one hc, a.2] using (hc.2 g⁻¹ g (q.w.D.inv_mem a.1) a.1).symm⟩ }
  have m := hq.D_le (H.map K.toSubgroup.subtype).isClosed_topologicalClosure
    (subset_closure ⟨τ, ⟨hτ ▸ q.w.I_le_D hq.isTau.1.1, h1⟩, hτ⟩) (subset_closure ⟨φ, ⟨hφ ▸ hq.isFrob.mem_D, h2⟩, hφ⟩)
    ⟨hg, g.2⟩
  obtain ⟨U, hU⟩ := hc.1
  obtain ⟨_, hx, x, hH, rfl⟩ := mem_closure_iff.1 m {x | (g : 𝔾 p)⁻¹ * x ∈ U}
    (U.isOpen.preimage (continuous_const.mul continuous_id)) (by simp [one_mem])
  rw [← hU g (g⁻¹ * x) hg (q.w.D.mul_mem (q.w.D.inv_mem hg) hH.1) hx, mul_inv_cancel_left, hH.2]

theorem mem_Z0_deep (hq : q.IsOver K) (hφ : ↑φ = q.φ) (hρ : Smooth ρ) (hu : TrivialOn ρ q.w.I) {x : X} (h : ρ φ x = x) :
    x ∈ Z0 ρ q.w.D := fun g hg =>
  sub_eq_zero.1 (cocycle_eq_zero_of_tau_of_frobenius (τ := ⟨q.τ, hq.isTau.1.2⟩) (c := fun g => ρ g x - x) hq rfl hφ (B1_le_Z1 hρ ⟨x, fun _ _ => rfl⟩)
    (sub_eq_zero.2 (hu _ hq.isTau.1.1 x)) (sub_eq_zero.2 h) g hg)

theorem exists_injective_singularFinite (hq : q.IsDeep K) (hτ : ↑τ = q.τ) (hu : TrivialOn ρ q.w.I) :
    ∃ f : Loc ρ q.w ⊤ → Z0 ρ q.w.D × X, Injective f ∧ ∀ c, (f c).1 = c.1 τ := by
  have hI : (τ : 𝔾 p) ∈ q.w.I := hτ ▸ hq.isTau.1.1
  have hD := q.w.I_le_D hI
  refine ⟨fun c => (⟨c.1 τ, fun g hg => ?_⟩, c.1 ⟨q.φ, hq.isFrob.1⟩), fun a b e => ?_, fun _ => rfl⟩
  · have := congrArg c.1 (show g * τ = τ * g from Subtype.ext (hq.deep.commute ⟨hg, g.2⟩ ⟨hD, τ.2⟩))
    rwa [c.2.1.1.2 _ _ hg hD, c.2.1.1.2 _ _ hD hg, hu τ hI, add_comm, add_left_inj] at this
  ext g
  by_cases hg : (g : 𝔾 p) ∈ q.w.D
  · exact sub_eq_zero.1 (cocycle_eq_zero_of_tau_of_frobenius (φ := ⟨q.φ, hq.isFrob.1⟩) hq.1 hτ rfl (a - b).2.1.1
      (sub_eq_zero.2 (congrArg (·.1.1) e)) (sub_eq_zero.2 (congrArg (·.2) e)) g hg)
  · rw [a.2.1.2 g hg, b.2.1.2 g hg]

theorem ln_loc_iInf_eq_add (hρ : IsFin p ρ) (hq : q.IsDeep K) (hτ : ↑τ = q.τ) (hu : TrivialOn ρ q.w.I) {L : Submodule R X}
    (hL : L ≤ Z0 ρ q.w.D) : ln (Loc ρ q.w fun g => ⨅ _ : g = τ, L) = ln L + ln X := by
  obtain ⟨n, hn⟩ := hρ.torsion
  obtain ⟨ρ', hB⟩ := exists_dual hρ hn
  have := hρ.finite
  have := hB.right.finite
  have hw := hq.moving.not_mem_pPlaces
  obtain ⟨f, hf, e⟩ := exists_injective_singularFinite hq hτ hu
  obtain ⟨f', hf', -⟩ := exists_injective_singularFinite hq hτ (dual_unram hB hw hu)
  have a := Nat.card_le_card_of_injective f' hf'
  rw [card_loc_top hB.flip, pDeg, if_neg hw, Nat.card_prod, add_zero, pow_one, mul_comm] at a
  have b := hf.bijective_of_nat_card_le (by
    rw [card_loc_top hB, pDeg, if_neg hw, Nat.card_prod, add_zero, pow_one, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right a Nat.card_pos))
  rw [← logCard_prod]
  refine logCard_congr (.ofBijective (fun c => (⟨c.1 τ, by simpa using c.2.2 τ⟩, (f ⟨c.1, c.2.1, fun _ => trivial⟩).2))
    ⟨fun c c' h => ?_, fun y => ?_⟩)
  · have := @hf ⟨c.1, c.2.1, fun _ => trivial⟩ ⟨c'.1, c'.2.1, fun _ => trivial⟩
      (Prod.ext (Subtype.ext (by rw [e, e]; exact congrArg (·.1.1) h)) (congrArg (·.2) h :))
    exact Subtype.ext (congrArg Subtype.val this :)
  · obtain ⟨c, hc⟩ := b.2 (⟨y.1, hL y.1.2⟩, y.2)
    have : c.1 τ = y.1 := by rw [← e, hc]
    exact ⟨⟨c.1, c.2.1, by simp [this, -Subtype.forall]⟩, Prod.ext (Subtype.ext this) (congrArg (·.2) hc :)⟩

end ArtinSoluble.R.ModelComparison₂
