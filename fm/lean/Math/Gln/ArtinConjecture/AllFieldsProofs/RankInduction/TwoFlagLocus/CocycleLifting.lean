import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingLocalDuality
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.L
open ArtinSoluble ArtinSoluble.Tate ArtinSoluble.Selmer Matrix Module

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {w : Place p} {A κ ι : Type} [CommRing A] [CA.IsCNL A] [Field κ] [Algebra A κ]
  [Fintype ι] [DecidableEq ι]

def subRep {G : Type} [Group G] (E : MatRep G ι κ) (T : ι → Prop) [DecidablePred T]
    (h : ∀ g g' i j k, T i → T j → ¬ T k → E g i k * E g' k j = 0) : MatRep G {i // T i} κ where
  toFun g := Matrix.of fun i j => E g i.1 j.1
  map_one' := by ext i j; simp [Matrix.one_apply, Subtype.ext_iff]
  map_mul' a b := by
    ext i j
    simp only [map_mul, Matrix.mul_apply, Matrix.of_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype T, Finset.sum_eq_zero (s := Finset.univ) (f := fun k : {k // ¬ T k} => E a i.1 k.1 * E b k.1 j.1)
      fun k _ => h a b _ _ _ i.2 j.2 k.2, add_zero]

theorem finrank_contCocycles_of_triangular (hp : (p : A) ∈ nonunits A) (E : MatRep (Loc K.toSubgroup w) ι κ) (c : E.Cont A) (rk : ι → ℤ)
    (tri : ∀ g i j, i ≠ j → ¬ rk i < rk j → E g i j = 0) (av : ∀ i, ∃ g : Loc K.toSubgroup w, ep A g.1 • E g⁻¹ i i ≠ 1) :
    FiniteDimensional κ (contCocycles A E.lin ∅) ∧
      finrank κ (contCocycles A E.lin ∅) = (1 + Dual.pDeg K w) * Fintype.card ι := by
  have t : IsTate A E (E.tate A) := ⟨hp, c, rfl⟩
  obtain ⟨fd, e⟩ := t.finrank_contCocycles
  have : (E.tate A).lin.invariants = ⊥ := by
    refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot κ).2 ?_
    classical
    by_contra ne
    obtain ⟨i, hi, mn⟩ := (Finset.univ.filter fun i => x i ≠ 0).exists_min_image rk
      (by obtain ⟨i, hi⟩ := Function.ne_iff.1 ne; exact ⟨i, by simpa using hi⟩)
    have hi : x i ≠ 0 := by simpa using hi
    obtain ⟨g, hg⟩ := av i
    have key := congrFun ((Representation.mem_invariants _ _).1 hx g) i
    rw [MatRep.lin_apply, t.apply, smul_mulVec, Pi.smul_apply, mulVec, dotProduct,
      Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)] at key
    · apply hg
      refine mul_right_cancel₀ hi ?_
      rw [smul_mul_assoc, one_mul]; exact key
    · by_cases z : x j = 0
      · simp [z]
      · have := mn j (by simpa using z)
        simp [tri _ j i hj (by omega)]
  rw [this, finrank_bot, zero_add] at e
  exact ⟨fd, e⟩

theorem tate_lift (hp : (p : A) ∈ nonunits A) (E : MatRep (Loc K.toSubgroup w) ι κ) (c : E.Cont A) (rk : ι → ℤ)
    (tri : ∀ g i j, i ≠ j → ¬ rk i < rk j → E g i j = 0) (av : ∀ i, ∃ g : Loc K.toSubgroup w, ep A g.1 • E g⁻¹ i i ≠ 1)
    (S : ι → Prop) [DecidablePred S] (blk : ∀ g i j, ¬ S i → S j → E g i j = 0)
    (m : Loc K.toSubgroup w → ι → κ) (mc : ∀ i, ¬ S i → IsCont A fun g => m g i)
    (mm : ∀ g h i, ¬ S i → m (g * h) i = m g i + ∑ j, E g i j * m h j) :
    ∃ N, IsContCocycle A E.lin ∅ N ∧ ∀ g i, ¬ S i → N g i = m g i := by
  let E1 := subRep E S fun g g' i j k _ hj hk => by rw [blk g' k j hk hj, mul_zero]
  let E2 := subRep E (fun i => ¬ S i) fun g g' i j k hi _ hk => by rw [blk g i k hi (not_not.1 hk), zero_mul]
  obtain ⟨f0, d0⟩ := finrank_contCocycles_of_triangular hp E c rk tri av
  obtain ⟨f1, d1⟩ := finrank_contCocycles_of_triangular hp E1 (fun i j => c i.1 j.1) (fun i => rk i.1)
    (fun g i j h => tri g i.1 j.1 fun e => h (Subtype.ext e)) fun i => av i.1
  obtain ⟨f2, d2⟩ := finrank_contCocycles_of_triangular hp E2 (fun i j => c i.1 j.1) (fun i => rk i.1)
    (fun g i j h => tri g i.1 j.1 fun e => h (Subtype.ext e)) fun i => av i.1
  have s2 (g) (x : ι → κ) (i : {i // ¬ S i}) : ∑ j, E g i.1 j * x j = E2.lin g (fun j => x j.1) i := by
    rw [← Fintype.sum_subtype_add_sum_subtype S, Finset.sum_eq_zero (s := Finset.univ) (f := fun k : {k // S k} => E g i.1 k.1 * x k.1)
      fun k _ => by rw [blk g _ _ i.2 k.2, zero_mul], zero_add]
    rfl
  have s1 (g) (x : ι → κ) (z : ∀ i, ¬ S i → x i = 0) (i : {i // S i}) : ∑ j, E g i.1 j * x j = E1.lin g (fun j => x j.1) i := by
    rw [← Fintype.sum_subtype_add_sum_subtype S, Finset.sum_eq_zero (s := Finset.univ) (f := fun k : {k // ¬ S k} => E g i.1 k.1 * x k.1)
      fun k _ => by rw [z _ k.2, mul_zero], add_zero]
    rfl
  let f : contCocycles A E.lin ∅ →ₗ[κ] contCocycles A E2.lin ∅ :=
    { toFun := fun y => ⟨fun g i => y.1 g i.1, ⟨fun g h => funext fun i => by
        rw [Pi.add_apply, ← s2, y.2.mul]; rfl, .pi fun i => y.2.cont.apply i.1, nofun⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have kz (y : LinearMap.ker f) (g i) (hi : ¬ S i) : y.1.1 g i = 0 := congrFun₂ (congrArg Subtype.val y.2) g ⟨i, hi⟩
  let j : LinearMap.ker f →ₗ[κ] contCocycles A E1.lin ∅ :=
    { toFun := fun y => ⟨fun g i => y.1.1 g i.1, ⟨fun g h => funext fun i => by
        rw [Pi.add_apply, ← s1 _ _ (kz y h), y.1.2.mul]; rfl, .pi fun i => y.1.2.cont.apply i.1, nofun⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ji : Function.Injective j := (injective_iff_map_eq_zero j).2 fun y hy => Subtype.ext (Subtype.ext (funext₂ fun g i => by
    by_cases hi : S i
    · exact congrFun₂ (congrArg Subtype.val hy) g ⟨i, hi⟩
    · exact kz y g i hi))
  have l1 := LinearMap.finrank_le_finrank_of_injective ji
  have l2 := f.finrank_range_add_finrank_ker
  have l3 : Fintype.card {i // S i} + Fintype.card {i // ¬ S i} = Fintype.card ι := by
    rw [Fintype.card_subtype_compl]; have := Fintype.card_subtype_le S; omega
  have l4 := Submodule.finrank_le (LinearMap.range f)
  have top : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← l3, mul_add] at d0; omega)
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 top ⟨fun g i => m g i.1, ⟨fun g h => funext fun i => by
    rw [Pi.add_apply, ← s2, mm _ _ _ i.2], .pi fun i => mc i.1 i.2, nofun⟩⟩
  exact ⟨y.1, y.2, fun g i hi => congrFun₂ (congrArg Subtype.val hy) g ⟨i, hi⟩⟩

end ArtinAllFieldsProofs.TwoFlagLocus.L
