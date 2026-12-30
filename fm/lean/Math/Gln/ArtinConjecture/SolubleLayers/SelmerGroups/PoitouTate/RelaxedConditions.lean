import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Pontryagin
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.PoitouTate₃
variable {G X M M' A : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] {ρ : G → M →+ M} {ρ' : G → M' →+ M'} {α : G → A →+ A} {H : Subgroup G} {B : M →+ M' →+ A}
  {ε : G →* ℤ_[p]ˣ} {J : Set G} {h : G → M} {h' : G → M'}

theorem IsDual.finiteA (d : IsDual ε H ρ ρ' B) : Finite A := by
  obtain ⟨g, hg⟩ := d.cyclic
  have : AddGroup.FG A := AddGroup.fg_of_surjective (f := zmultiplesHom A g) hg
  exact d.tors.finite

theorem IsDual.card_eq (d : IsDual ε H ρ ρ' B) : Nat.card M' = Nat.card M := by
  have := d.finiteA; have := d.cyclic; have := d.1.1; have := d.2.1
  have : Finite (M →+ A) := DFunLike.finite _
  have : Finite (M' →+ A) := DFunLike.finite _
  exact le_antisymm
    ((Nat.card_le_card_of_injective B.flip ((injective_iff_map_eq_zero _).2 fun y h => d.sepRight y (DFunLike.congr_fun h))).trans card_hom_le)
    ((Nat.card_le_card_of_injective B ((injective_iff_map_eq_zero _).2 fun y h => d.sepLeft y (DFunLike.congr_fun h))).trans card_hom_le)

theorem OneCoboundary.cup_left (x : OneCoboundary ρ H h) (y : Z1 ρ' H h') (hB : ∀ g ∈ H, ∀ x y, B (ρ g x) (ρ' g y) = α g (B x y)) :
    IsContinuousCoboundary2 α H (cupOneOne B h h') := by
  obtain ⟨m, x⟩ := x
  refine ⟨_, y.1.comp (B m), fun a ha b hb => ?_⟩
  simp only [y.cup_eq ha hb, d1, y.2 a ha b hb, x a ha, ← hB a ha, map_add, map_sub, AddMonoidHom.sub_apply]
  abel

theorem OneCoboundary.cup_right (b : OneCoboundary ρ' H h') (x : Z1 ρ H h) (y : Z1 ρ' H h')
    (hB : ∀ g ∈ H, ∀ x y, B (ρ g x) (ρ' g y) = α g (B x y)) : IsContinuousCoboundary2 α H (cupOneOne B h h') := by
  simpa using (x.cup_flip y hB).sub (b.cup_left (B := B.flip) x fun g hg x y => hB g hg y x)

theorem exists_test (H : Subgroup G) (N : OpenNormalSubgroup G) :
    ∃ r : G ⧸ N.toSubgroup → G, ∀ f : G → X, IsRightInvariantOneCochainOn H ↑(H ⊓ N.toSubgroup) f → ∀ a ∈ H, f (r a) = f a := by
  obtain ⟨r, rf, rH, re⟩ := exists_rep H N
  refine ⟨fun b => r b.out, fun f l a ha => ?_⟩
  simp only [rf.eq (Quotient.out_eq _)]
  simpa using l a ha (a⁻¹ * r a) ⟨H.mul_mem (inv_mem ha) (rH a), QuotientGroup.eq.1 (re a ha).symm⟩

theorem relax [IsTopologicalGroup G] [CompactSpace G] {ι : Type} [Fintype ι] {D : ι → Subgroup G} {inv : ι → InvMap G}
    (l : ∀ i, LocalDuality ε (D i) (inv i)) (le : ∀ i, D i ≤ H) (d : IsDual ε H ρ ρ' B) (N : OpenNormalSubgroup G)
    (fin : ∀ h', Z1 ρ' H h' → (∀ j ∈ J, h' j = 0) → IsRightInvariantOneCochainOn H ↑(H ⊓ N.toSubgroup) h') (Q : Set ι)
    (x : ι → G → M) (hx : ∀ i, Z1 ρ (D i) (x i))
    (h0 : ∀ h', Z1 ρ' H h' → (∀ j ∈ J, h' j = 0) → (∀ i ∈ Q, OneCoboundary ρ' (D i) h') → ∑ i, inv i A (cupOneOne B (x i) h') = 0) :
    ∃ y : ι → G → M, (∀ i, Z1 ρ (D i) (y i)) ∧ (∀ i ∉ Q, y i = x i) ∧
      ∀ h', Z1 ρ' H h' → (∀ j ∈ J, h' j = 0) → ∑ i, inv i A (cupOneOne B (y i) h') = 0 := by
  classical
  have := d.finiteA; have := d.cyclic; have := d.2.1
  let X : AddSubgroup (G → M') := .ofSub {h | Z1 ρ' H h ∧ ∀ j ∈ J, h j = 0} ⟨0, .zero, by simp⟩
    fun a ha b hb => ⟨ha.1.add hb.1.neg, fun j hj => by simp [ha.2 j hj, hb.2 j hj]⟩
  let Y : AddSubgroup (ι → G → M) := .ofSub {y | ∀ i, Z1 ρ (D i) (y i)} ⟨x, hx⟩ fun a ha b hb i => (ha i).add (hb i).neg
  let Y₀ : AddSubgroup Y := .ofSub {y | ∀ i ∉ Q, y.1 i = 0} ⟨0, by simp⟩ fun a ha b hb i hi => by simp [ha i hi, hb i hi]
  have e := fun i => (d.mono (le i)).equiv
  have zx : ∀ (h : X) i, Z1 ρ' (D i) h.1 := fun h i => h.2.1.mono (le i)
  have z := fun (y : Y) (h : X) i => (y.2 i).cup (zx h i) (e i)
  let β : Y →+ X →+ A := .mk' (fun y => .mk' (fun h => ∑ i, inv i A (cupOneOne B (y.1 i) h.1)) fun h k => by
    simp only [AddSubgroup.coe_add, cup_add_right, fun i => (l i).add d.tors (z y h i) (z y k i), Finset.sum_add_distrib])
    fun y y' => AddMonoidHom.ext fun h => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add, Pi.add_apply, cup_add_left,
        fun i => (l i).add d.tors (z y h i) (z y' h i), Finset.sum_add_distrib]
  have hβ : ∀ y h, β y h = ∑ i, inv i A (cupOneOne B (y.1 i) h.1) := fun _ _ => rfl
  obtain ⟨r, hr⟩ := exists_test (X := M') H N
  let T : X →+ G ⧸ N.toSubgroup → M' := .mk' (fun h b => h.1 (r b)) fun _ _ => rfl
  have : (β.comp Y₀.subtype).flip.ker.FiniteIndex := AddSubgroup.finiteIndex_of_le (H := T.ker) fun h hh =>
    AddMonoidHom.ext fun y => (hβ y.1 h).trans <| Finset.sum_eq_zero fun i _ => ((l i).eq_zero d.tors (z y.1 h i)).2 <|
      OneCoboundary.cup_right ⟨0, fun a ha => by
        rw [← hr _ (fin _ h.2.1 h.2.2) a (le i ha), map_zero, sub_zero]
        exact congrFun (show T h = 0 from hh) a⟩ (y.1.2 i) (zx h i) (e i)
  obtain ⟨y, hy⟩ := exists_of_ker (β.comp Y₀.subtype) (β ⟨x, hx⟩) fun h hh => h0 h.1 h.2.1 h.2.2 fun i hi => by
    refine (l i).one (d.mono (le i)).flip (zx h i) fun k hk => ?_
    let y : Y := ⟨Pi.single i k, fun j => by by_cases e : j = i <;> simp [e, hk, Z1.zero]⟩
    have h1 : β y h = 0 := hh ⟨y, fun j hj => by simp [y, (ne_of_mem_of_not_mem hi hj).symm]⟩
    rw [hβ, Fintype.sum_eq_single i fun j hj => ((l j).eq_zero d.tors (z y h j)).2 <|
      OneCoboundary.cup_left (by simpa [y, hj] using OneCoboundary.zero) (zx h j) (e j), (l i).eq_zero d.tors (z y h i)] at h1
    refine ((l i).eq_zero d.tors ((zx h i).cup hk (d.mono (le i)).flip.equiv)).2 ?_
    simpa [y] using (hk.cup_flip (zx h i) (e i)).sub h1
  refine ⟨x - y.1.1, fun i => (hx i).sub (y.1.2 i), fun i hi => by simp [y.2 i hi], fun h a b => ?_⟩
  exact DFunLike.congr_fun ((β.map_sub ⟨x, hx⟩ y.1).trans (sub_eq_zero.2 hy.symm)) ⟨h, a, b⟩

def resSet (H : Subgroup G) (C : Set (G → M)) : Set (H → M) := (fun h (a : H) => h a) '' C

theorem finite_resSet [IsTopologicalGroup G] [CompactSpace G] [Finite M] {C : Set (G → M)} (N : OpenNormalSubgroup G)
    (h : ∀ f ∈ C, IsRightInvariantOneCochainOn H ↑(H ⊓ N.toSubgroup) f) : (resSet H C).Finite := by
  obtain ⟨r, hr⟩ := exists_test (X := M) H N
  refine (Set.finite_range fun (T : G ⧸ N.toSubgroup → M) (a : H) => T (a : G)).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f ∘ r, funext fun a => hr f (h f hf) a a.2⟩

theorem numClasses_selmer_mul_card {ι : Type} (m : IsMod ρ H p) (t : Triv ρ J) (D : ι → Subgroup G) (Z : Finset ι) :
    numClasses ρ H (SelmerCocycles₃ ρ H J D Z) * Nat.card M = Nat.card (resSet H (SelmerCocycles₃ ρ H J D Z)) * Nat.card (H0 ρ H) := by
  let C : AddSubgroup (G → M) := .ofSub (SelmerCocycles₃ ρ H J D Z) ⟨0, .zero, by simp, fun _ _ => .zero⟩ fun a ha b hb =>
    ⟨ha.1.add hb.1.neg, fun j hj => by simp [ha.2.1 j hj, hb.2.1 j hj], fun i hi => (ha.2.2 i hi).add (hb.2.2 i hi).neg⟩
  let r : (G → M) →+ H → M := .mk' (fun h a => h a) fun _ _ => rfl
  let δ : M →+ C.map r := .mk' (fun x => ⟨fun a => ρ a x - x, fun a => ρ a x - x,
    ⟨⟨m.sm.comp fun f => f x - x, fun a ha b hb => by simp [m.act.mul a ha b hb]⟩, fun j hj => by simp [t j hj],
      fun _ _ => ⟨x, fun _ _ => rfl⟩⟩, rfl⟩) fun x y => by ext a; simp; abel
  have h0 : Nat.card (H0 ρ H) = Nat.card δ.ker := Nat.card_congr <| Equiv.subtypeEquivRight fun x => by
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff, funext_iff, Subtype.forall]
    exact forall₂_congr fun _ _ => sub_eq_zero.symm
  let q : SelmerCocycles₃ ρ H J D Z → C.map r ⧸ δ.range := fun h => (⟨r h.1, h.1, h.2, rfl⟩ : C.map r)
  have hq : ∀ x y, q x = q y ↔ OneCoboundary ρ H (x.1 - y.1) := fun x y => by
    refine QuotientAddGroup.eq_iff_sub_mem.trans (exists_congr fun z => ?_)
    rw [eq_comm, Subtype.ext_iff, funext_iff]; exact Subtype.forall
  have h1 : numClasses ρ H (SelmerCocycles₃ ρ H J D Z) = δ.range.index := by
    refine Nat.card_congr (Equiv.ofBijective (Quot.lift q fun x y => (hq x y).2) ⟨?_, ?_⟩)
    · rintro ⟨x⟩ ⟨y⟩ e; exact Quot.sound ((hq x y).1 e)
    · rintro ⟨_, h, hh, rfl⟩; exact ⟨Quot.mk _ ⟨h, hh⟩, rfl⟩
  rw [h0, h1, ← δ.ker.index_mul_card, AddSubgroup.index_ker, ← mul_assoc, AddSubgroup.index_mul_card]; rfl

end ArtinSoluble.PoitouTate₃
