import Gln.ArtinConjecture.GaloisFields.LFunctions.PolarDecomposition.ContourMembers
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourPairFactorBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def formMemKind (κ : Kind B) (q : B.Form) : Prop :=
  match κ with
  | .inl π => q = π
  | .inr (π, π', _) => q = π ∨ q = π'

def frm (κ : Kind B) : Finset B.Form :=
  match κ with
  | .inl π => {π, B.star π}
  | .inr (π, π', _) => {π, π', B.star π, B.star π'}

theorem memb_of_mem_mems {ξ : KindPoint B} {a : Ptc B} (ha : a ∈ kindPointMembers ξ) : formMemKind ξ.1 a.1 := by
  obtain ⟨κ, s⟩ := ξ
  cases κ with
  | inl π => simp only [kindPointMembers, List.mem_singleton] at ha; subst ha; rfl
  | inr x =>
    obtain ⟨π, π', z⟩ := x
    simp only [kindPointMembers, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem mem_frm_of_memb {κ : Kind B} {q : B.Form} (h : formMemKind κ q) : q ∈ frm κ := by
  cases κ with
  | inl π => simp only [formMemKind] at h; simp [frm, h]
  | inr x =>
    obtain ⟨π, π', z⟩ := x
    simp only [formMemKind] at h
    rcases h with rfl | rfl <;> simp [frm]

theorem frm_star (hst : ∀ π : B.Form, B.star (B.star π) = π) {κ : Kind B} {q : B.Form} (h : q ∈ frm κ) :
    B.star q ∈ frm κ := by
  cases κ with
  | inl π =>
    simp only [frm, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl <;> simp [hst]
  | inr x =>
    obtain ⟨π, π', z⟩ := x
    simp only [frm, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl | rfl <;> simp [hst]

theorem frm_card (κ : Kind B) : (frm κ).card ≤ 4 := by
  cases κ with
  | inl π =>
    have := Finset.card_insert_le π {B.star π}
    simp only [frm, Finset.card_singleton] at *
    omega
  | inr x =>
    obtain ⟨π, π', z⟩ := x
    have h1 := Finset.card_insert_le π ({π', B.star π, B.star π'} : Finset B.Form)
    have h2 := Finset.card_insert_le π' ({B.star π, B.star π'} : Finset B.Form)
    have h3 := Finset.card_insert_le (B.star π) ({B.star π'} : Finset B.Form)
    simp only [frm, Finset.card_singleton] at *
    omega

def dk (M : Set B.Form) (q : B.Form) : Kind B :=
  if h : ∃ κ, IsAdmissibleKind W c i M κ ∧ formMemKind κ q ∧ κ.isRight then Classical.choose h else .inl q

def NeighbourKinds (M : Set B.Form) (κ : Kind B) : Finset (Kind B) :=
  (frm κ).image (Sum.inl : B.Form → Kind B) ∪ (frm κ).image (dk W c i M)

theorem card_FF_le_eight (M : Set B.Form) (κ : Kind B) : (NeighbourKinds W c i M κ).card ≤ 8 := by
  have h1 := Finset.card_image_le (s := frm κ) (f := (Sum.inl : B.Form → Kind B))
  have h2 := Finset.card_image_le (s := frm κ) (f := dk W c i M)
  have h3 := Finset.card_union_le ((frm κ).image (Sum.inl : B.Form → Kind B)) ((frm κ).image (dk W c i M))
  have := frm_card κ
  unfold NeighbourKinds
  omega

def Uniq (M : Set B.Form) : Prop :=
  ∀ κ₁ κ₂ : Kind B, IsAdmissibleKind W c i M κ₁ → IsAdmissibleKind W c i M κ₂ → κ₁.isRight → κ₂.isRight →
    ∀ q, formMemKind κ₁ q → formMemKind κ₂ q → κ₁ = κ₂

theorem mem_neighbourKinds_of_formMemKind {M : Set B.Form} (hU : Uniq W c i M) {κ κ₁ : Kind B} (hK : IsAdmissibleKind W c i M κ₁) {q : B.Form}
    (hq : formMemKind κ₁ q) (hqf : q ∈ frm κ) : κ₁ ∈ NeighbourKinds W c i M κ := by
  unfold NeighbourKinds
  cases κ₁ with
  | inl π₁ =>
    simp only [formMemKind] at hq; subst hq
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨q, hqf, rfl⟩)
  | inr x =>
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, hqf, ?_⟩)
    have h : ∃ κ, IsAdmissibleKind W c i M κ ∧ formMemKind κ q ∧ κ.isRight := ⟨.inr x, hK, hq, rfl⟩
    unfold dk
    rw [dif_pos h]
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
    exact hU _ _ h1 hK h3 rfl q h2 hq

end ArtinGaloisProofs.ContourPairFactorBound
