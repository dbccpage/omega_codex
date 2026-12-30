import Gln.ArtinConjecture.AllFields.EveryField.Companions.TriangularRepresentations.LocalCocycles
noncomputable section
namespace ArtinAllFields.EF.Companions₂.TriangularRepresentations
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing MC Matrix
open Module (finrank)
variable {Γ ι κ σ τ Λ Λ' A k : Type} [Field k] [CommRing Λ] [CommRing Λ'] [CommRing A]
  [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {f : Λ →+* k} {N : ℕ}
  {e : κ → Fin N} {i : Fin N}

def Tri (r : MatRep Γ (Fin N) Λ) : Prop := ∀ g a b, b < a → r g a b = 0
def TriangularBlock (r : MatRep Γ ι Λ) (e : κ → ι) (r₁ : MatRep Γ κ Λ) : Prop := ∀ g a b, r₁ g a b = r g (e a) (e b)
variable (Λ) in
def ins (e : κ → ι) : Matrix ι κ Λ := of fun a b => if a = e b then 1 else 0

theorem ins_mulVec_apply {e : κ → ι} (h : e.Injective) (y a) : ((ins Λ e).map f *ᵥ y) (e a) = y a := by simp [ins, mulVec, dotProduct, h.eq_iff]
theorem ins_map_mulVec_injective {e : κ → ι} (h : e.Injective) : Function.Injective ((ins Λ e).map f).mulVec := fun x y k => funext fun a => by
  simpa only [ins_mulVec_apply h] using congrFun k (e a)

theorem TriangularBlock.hom {r : MatRep Γ ι Λ} {e : κ → ι} {r₁} (h : TriangularBlock r e r₁) (inj : e.Injective) (z : ∀ g a b, (∀ c, a ≠ e c) → r g a (e b) = 0) (g) :
    r g * ins Λ e = ins Λ e * r₁ g := by
  ext a b
  obtain ⟨a, rfl⟩ | n := exists_or_forall_not (a = e ·)
  · simp [ins, mul_apply, inj.eq_iff, h g]
  · simp [ins, mul_apply, n, z g a b n]

namespace Tri
variable {r : MatRep Γ (Fin N) Λ} (h : Tri r)
include h

variable (e) in
theorem exists_triangularBlock (inj : e.Injective) (cv : ∀ a b c, e a ≤ c → c ≤ e b → c ∈ Set.range e) : ∃ r₁, TriangularBlock r e r₁ := by
  refine ⟨⟨⟨fun g => (r g).submatrix e e, by rw [map_one, submatrix_one _ inj]⟩, fun g g' => ?_⟩, fun _ _ _ => rfl⟩
  ext a b
  simp only [map_mul, submatrix_apply, mul_apply]
  refine (Fintype.sum_of_injective e inj _ _ (fun c n => ?_) fun _ => rfl).symm
  obtain l | l := lt_or_ge c (e a)
  · rw [h g _ _ l, zero_mul]
  · rw [h g' _ _ (not_le.1 (mt (cv a b c l) n)), mul_zero]

theorem last {y : Fin N → k} (z : ∀ j, i < j → y j = 0) (g) : ((r g).map f *ᵥ y) i = f (r g i i) * y i :=
  Fintype.sum_eq_single i fun j n => by obtain l | l := n.lt_or_gt <;> simp [h g, z, l]

theorem triangularBlock_mulVec_apply {r₁ : MatRep Γ Unit Λ} (b : TriangularBlock r (fun _ => i) r₁) {y : Fin N → k} (z : ∀ j, i < j → y j = 0) (g) :
    (fun _ => ((r g).map f *ᵥ y) i) = (r₁ g).map f *ᵥ fun _ => y i := by rw [h.last z]; ext; simp [mulVec, b g]
end Tri

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [IsCNL Λ] [PComplete p Λ]

section
variable {r : MatRep K.fixingSubgroup ι Λ} {r₁ : MatRep K.fixingSubgroup κ Λ}

variable (f r) in
def GenericDiagonalCharacters : Prop := ∀ i, ∀ e ≤ 1, ∃ g, f (r g i i - padicIntHom p Λ (fixingCyclotomicCharacter g) ^ e) ≠ 0

theorem GenericDiagonalCharacters.regular (h : GenericDiagonalCharacters f r) {e : ι → Fin N} (inj : e.Injective) (tri : ∀ g a b, e b < e a → r g a b = 0) : Regular f r fun g => padicIntHom p Λ (fixingCyclotomicCharacter g) := by
  constructor <;> simp only [mem_nonunits_iff, isUnit_iff_ne_zero, not_not, Pi.sub_apply] <;> intro v H i
  · induction i using (InvImage.wf e wellFounded_gt).induction with | _ i ih
    obtain ⟨g, ne⟩ := h i 0 zero_le_one
    have : ((r g).map f *ᵥ v) i = f (r g i i) * v i := Fintype.sum_eq_single i fun j n =>
      (inj.ne n).lt_or_gt.elim (fun l => by simp [tri g _ _ l]) fun l => by simp [ih j l]
    exact (mul_eq_zero_iff_left ne).1 (by simpa [this, sub_mul] using H g i)
  · induction i using (InvImage.wf e wellFounded_lt).induction with | _ i ih
    obtain ⟨g, ne⟩ := h i 1 le_rfl
    have : (v ᵥ* (r g).map f) i = v i * f (r g i i) := Fintype.sum_eq_single i fun j n =>
      (inj.ne n).lt_or_gt.elim (fun l => by simp [ih j l]) fun l => by simp [tri g _ _ l]
    exact (mul_eq_zero_iff_left ne).1 (by simpa [this, sub_mul, mul_comm (v i)] using H g i)

variable [HasQuad K] [IsCNL A] {f : Λ →+* A} (a : A →+* k) {t : Bool} {j : Blk.Unr p →+* Λ} (hp : p ≠ 2) (h : AtEdge f r) (h₁ : AtEdge f r₁)
  {X : Matrix ι κ Λ} (hX : ∀ g, r g * X = X * r₁ g) {c : σ → Form K.fixingSubgroup ι A} {c₁ : τ → Form K.fixingSubgroup κ A}
  (pos : IsPos t j f r c) (pos₁ : IsPos t j f r₁ c₁) {z : K.fixingSubgroup → κ → k} (m : z ∈ Z (a.comp f) r₁)
include hp h h₁ hX pos pos₁ m

theorem preserve (o : vals (fun s => (c₁ s).map a) z = 0) : vals (fun s => (c s).map a) ((X.map (a.comp f)).mulVecLin.compLeft _ z) = 0 := by
  choose P H using fun s => (pos₁.isForm_iff hp h₁).1 ((pos.form s).comp hp h h₁ hX)
  refine (LinearMap.eqOn_span (f := vals (fun s => (c s).map a) ∘ₗ (X.map (a.comp f)).mulVecLin.compLeft _)
    (g := ((of P).map a).mulVecLin ∘ₗ vals fun s => (c₁ s).map a) ?_ m).trans (by rw [LinearMap.comp_apply, o, map_zero])
  rintro _ ⟨z, rfl⟩; ext s
  have := congrArg a (congrFun (H s) z)
  simp only [Form.on, Det.val_comp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Det.map_val, RingHom.map_mulVec] at this
  exact this

theorem reflect (inj : Function.Injective (X.map (a.comp f)).mulVec) (o : vals (fun s => (c s).map a) ((X.map (a.comp f)).mulVecLin.compLeft _ z) = 0) :
    vals (fun s => (c₁ s).map a) z = 0 := by
  obtain ⟨d, neg⟩ := h.exists_pos σ (!t) j hp pos.card
  obtain ⟨d₁, neg₁⟩ := h₁.exists_pos τ (!t) j hp pos₁.card
  obtain ⟨y, my, e⟩ := (onto (cond_map (pos₁.compl neg₁ hp h₁) a)).ge (Submodule.mem_top (x := Sum.elim (vals (fun s => (c₁ s).map a) z) 0))
  have e₁ : vals (fun s => (c₁ s).map a) y = vals (fun s => (c₁ s).map a) z := funext fun s => congrFun e (.inl s)
  have o₁ := preserve a hp h h₁ hX pos pos₁ (sub_mem my m) (by rw [map_sub, e₁, sub_self])
  rw [map_sub, map_sub, o, sub_zero] at o₁
  have o₂ := preserve a hp h h₁ hX neg neg₁ my (funext fun s => congrFun e (.inr s))
  have com (g v) : X.map (a.comp f) *ᵥ (r₁ g).map (a.comp f) *ᵥ v = (r g).map (a.comp f) *ᵥ X.map (a.comp f) *ᵥ v := by
    simp only [mulVec_mulVec, ← Matrix.map_mul, hX]
  obtain ⟨g, I⟩ : ∃ g, Function.Injective fun v => (r g).map (a.comp f) *ᵥ v - v := (CohomologyPosition.CocycleGenerators.exists_det h).imp fun g u v w e => by
    replace u : IsUnit (a.comp f _) := (u (padicIntHom p Λ) 1).map a
    rw [map_one, one_smul, RingHom.map_det, ← isUnit_iff_isUnit_det, map_sub, map_one] at u
    exact mulVec_injective_of_isUnit u (by simp only [sub_mulVec, one_mulVec]; exact e)
  have n := nice_edge h a
  have C := cond_map (pos.compl neg hp h) a
  have := n.fin
  have ker : (cobd (r.map (a.comp f)).lin).range = Z (a.comp f) r ⊓ (vals fun s => (Sum.elim c d s).map a).ker := by
    refine Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨v, rfl⟩; exact ⟨n.bd v, funext (C.cycle · v)⟩) ?_
    have := n.rank_ker C
    rw [Fintype.card_sum, add_mul, ← pos.card] at this
    rw [LinearMap.finrank_range_of_inj fun _ _ e => I (congrFun e g), Module.finrank_pi]; omega
  obtain ⟨v, hv⟩ := ker.ge ⟨(nice_edge h₁ a).mem n (X.map (a.comp f)).mulVecLin my fun _ _ => com .., funext (Sum.forall.2 ⟨congrFun o₁, congrFun o₂⟩)⟩
  replace hv (g) : (r g).map (a.comp f) *ᵥ v - v = X.map (a.comp f) *ᵥ y g := congrFun hv g
  obtain ⟨w, hw⟩ : ∃ w, (r₁ g).map (a.comp f) *ᵥ w - w = y g := LinearMap.surjective_of_injective (f := ((r₁ g).map (a.comp f)).mulVecLin - 1)
    (fun v w e => inj (I (by simp only [← com, ← mulVec_sub]; exact congrArg _ e))) _
  obtain rfl : v = X.map (a.comp f) *ᵥ w := I (by simp only [hv, ← hw, mulVec_sub, com])
  rw [← e₁, show y = fun g => (r₁ g).map (a.comp f) *ᵥ w - w from funext fun g => inj (by rw [← hv, mulVec_sub, com])]
  exact funext ((cond_map pos₁.1 a).cycle · w)
end

namespace Tri
variable {r : MatRep K.fixingSubgroup (Fin N) Λ} {r₁ : MatRep K.fixingSubgroup Unit Λ} (h : Tri r)
include h

theorem gr_le (b : TriangularBlock r (fun _ => i) r₁) (n : Nice f r) (n₁ : Nice f r₁) (c : σ → _) : GradedPiece₂ (Z f r) c i ≤ Z f r₁ := fun y m => by
  obtain ⟨z, mz, -, up, rfl⟩ := mem_Gr.1 m
  exact n.mem n₁ (.funLeft k k fun _ => i) mz fun g g' => h.triangularBlock_mulVec_apply b (up g') g

theorem bd_mem (b : TriangularBlock r (fun _ => i) r₁) (n : Nice f r) {c : σ → Form _ _ k} (cyc : ∀ s v, (c s).val (fun g => (r g).map f *ᵥ v - v) = 0) (v) :
    (fun g => (r₁ g).map f *ᵥ v - v) ∈ GradedPiece₂ (Z f r) c i := by
  refine mem_Gr.2 ⟨_, n.bd (Pi.single i (v ())), funext (cyc · _), fun g j l => by simp [l.ne', h g _ _ l], ?_⟩
  ext g; simp [mulVec, b g, mul_comm]

theorem gr_pos [HasQuad K] [IsCNL A] {f : Λ →+* A} (a : A →+* k) {t j} (hp : p ≠ 2) {q : MatRep K.fixingSubgroup {a // i ≤ a} Λ}
    (b : TriangularBlock r (fun _ => i) r₁) (bq : TriangularBlock r Subtype.val q) {c : σ → _} {c₁ : τ → _} {d : κ → _} (pos : AtEdge f r ∧ IsPos t j f r c)
    (pos₁ : AtEdge f r₁ ∧ IsPos t j f r₁ c₁) (pq : AtEdge f q ∧ IsPos t j f q d) :
    GradedPiece₂ (Z (a.comp f) r) (fun s => (c s).map a) i ≤ (vals fun s => (c₁ s).map a).ker := fun y m => by
  have m₁ := h.gr_le b (nice_edge pos.1 a) (nice_edge pos₁.1 a) _ m
  obtain ⟨z, mz, o, up, rfl⟩ := mem_Gr.1 m
  have b' : TriangularBlock q (fun _ => ⟨i, le_rfl⟩) r₁ := fun g _ _ => by rw [b, bq]
  refine reflect a hp pq.1 pos₁.1 (b'.hom (fun _ _ _ => rfl) fun g x _ n => (bq ..).trans (h g _ _ (x.2.lt_of_ne' fun e => n () (Subtype.ext e))))
    pq.2 pos₁.2 m₁ (ins_map_mulVec_injective fun _ _ _ => rfl) (.trans (congrArg _ ?_) (preserve (X := (ins Λ Subtype.val)ᵀ) a hp pq.1 pos.1 (fun g => ?_) pq.2 pos.2 mz o))
  · ext g ⟨x, l⟩
    obtain rfl | l := l.eq_or_lt
    · simp [ins, mulVec, dotProduct]
    · simp [ins, mulVec, dotProduct, l.ne', up g x l]
  · ext x y
    obtain ⟨y, rfl⟩ | n := exists_or_forall_not fun c : {a // i ≤ a} => y = c.1
    · simp [ins, mul_apply, Subtype.val_inj, bq g]
    · simp [ins, mul_apply, n, h g x y ((not_le.1 fun l => n ⟨y, l⟩ rfl).trans_le x.2)]

theorem count [NeZero N] {q : MatRep K.fixingSubgroup {a : Fin N // a ≠ ⊤} Λ} (b : TriangularBlock r Subtype.val q) (n : Nice f r) (nq : Nice f q) (c : σ → _) :
    finrank k ((Z f r ⊓ (coordinateRestriction₃ _ k fun _ : Unit => ⊤).ker).map (vals c)) + finrank ℚ_[p] K + 1 ≤ Fintype.card σ + finrank k (GradedPiece₂ (Z f r) c ⊤) := by
  have := n.fin
  have := nq.fin
  have a₁ := rank_add (Z f r ⊓ (coordinateRestriction₃ _ k fun _ : Unit => ⊤).ker) (vals c)
  have a₂ := rank_add (Z f r ⊓ (vals c).ker) (coordinateRestriction₃ _ k fun _ : Unit => ⊤)
  have a₃ := (rank_add (Z f r) (vals c)).trans n.rank
  have a₄ := ((Z f r).map (vals c)).finrank_le.trans_eq (Module.finrank_pi k)
  have a₅ : finrank k ↥(Z f r ⊓ (coordinateRestriction₃ _ k fun _ : Unit => ⊤).ker) ≤ finrank k (Z f q) := by
    refine LinearMap.finrank_le_finrank_of_injective (f := (coordinateRestriction₃ _ k Subtype.val).restrict fun z m => n.mem nq (.funLeft k k Subtype.val) m.1 fun g g' => ?_)
      fun x y e => Subtype.ext (funext₂ fun g a => ?_)
    · ext a; refine (Fintype.sum_eq_add_sum_subtype_ne (fun x => f (r g a.1 x) * z g' x) ⊤).trans ?_
      simp [show z g' ⊤ = 0 from congrFun₂ m.2 g' (), mulVec, dotProduct, b g]
    obtain rfl | ne := eq_or_ne a ⊤
    exacts [congrFun₂ (x.2.2.trans y.2.2.symm) g (), congrFun₂ (congrArg Subtype.val e) g ⟨a, ne⟩]
  rw [inf_right_comm] at a₂
  rw [← Fintype.card_congr (Equiv.optionSubtypeNe (⊤ : Fin N)), Fintype.card_option, mul_add, ← nq.rank] at a₃
  rw [GradedPiece₂, show (coordinateRestriction₃ K.fixingSubgroup k (Subtype.val (p := ((⊤ : Fin N) < ·)))).ker = ⊤ from top_unique fun _ _ => funext₂ fun _ a => (not_top_lt a.2).elim, inf_top_eq]
  omega
end Tri

end ArtinAllFields.EF.Companions₂.TriangularRepresentations
