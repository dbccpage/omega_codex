import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.Products
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.CanonicalLift
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum
open CategoryTheory Ch Function
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {I J K V W : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {A B D : I → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, AddCommGroup (B j)] [∀ j, Mean p (B j)] [∀ j, AddCommGroup (D j)] [∀ j, Mean p (D j)]
  {C : J → Type} [∀ j, AddCommGroup (C j)] [∀ j, Mean p (C j)] [∀ j, Module (ZMod p) (C j)]

abbrev MeanDiagram.restrict {R : Type} [Ring R] [∀ j, Module R (A j)] (X : MeanDiagram p A) (S : ∀ j, Submodule R (A j)) [∀ j, MeanClosed p (S j : Set (A j))]
    (h : ∀ {i j} (φ : i ⟶ j), ∀ a ∈ S i, X.map φ a ∈ S j) : MeanDiagram p fun j => S j where
  map φ := .mk' (fun a => ⟨_, h φ _ a.2⟩) fun a b => Subtype.ext (map_add (X.map φ) a.1 b.1)
  map_id _ _ := Subtype.ext (X.map_id ..)
  map_comp _ _ _ := Subtype.ext (X.map_comp ..)
  isMean φ _ := Subtype.ext (X.isMean φ _)

structure Act.IsBd (T : Act I V) (bd : List V → Prop) : Prop where
  anti : ∀ ⦃t s⦄, t ⊆ s → bd s → bd t
  act : ∀ {i j : I} (φ : i ⟶ j) s, bd s → bd (s.map (T.act φ))

variable {T : Act I V} {bd : List V → Prop}

abbrev Act.IsBd.fam (h : T.IsBd bd) (X : MeanDiagram p A) : Fam p V A where
  toAct := T
  toMeanDiagram := X
  sub _ _ := ⊤
  null _ s := ⨆ _ : bd s, ⊤
  sub_anti := by simp
  null_anti _ _ _ _ l := iSup_const_mono (h.anti l)
  sub_act := by simp
  null_act φ s := by by_cases b : bd s <;> simp +contextual [b, h.act]
  pair _ s _ := by
    by_cases b : bd s
    exacts [.top ⟨fun _ _ => trivial⟩ (by simp [b]), .bot ⟨fun _ _ => trivial⟩ (by simp [b])]

variable [∀ j, Module (ZMod p) (A j)] [∀ j, Module (ZMod p) (B j)] [∀ j, Module (ZMod p) (D j)] [StableData p] [Stable p] {L M : OrientedSphereDiagram p I} {n : ℕ} {e e' : ℤ}
  {Z : Cx p K} {b : Lift Z}

theorem Act.IsBd.cap (h : T.IsBd bd) {X : MeanDiagram p A} {Y : MeanDiagram p B} {c u η} (hc : (Fam.bar T X).Spherical Y M n c) (hη : (h.fam Y).SphCo (L * M) u b e η) :
    (h.fam X).SphCo L u b (e - n) fun j => cup n (η j) (c j) := by
  have pr : (h.fam X).IsProd (h.fam (.const p I (ZMod p))) (.bar T X) id id fun _ => .lsmul _ _ :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun φ => ZMod.map_smul (X.map φ), fun _ => .smul,
      fun j s _ => .top (TensorProduct.lid _ _).bijective (by by_cases b : bd s <;> simp [b])⟩
  have mul : (h.fam Y).IsMul (h.fam (.const p I (ZMod p))) Y id fun _ => .lsmul _ _ :=
    ⟨fun _ _ => rfl, fun φ => ZMod.map_smul (Y.map φ), fun _ => .smul, by simp, fun j s => by by_cases b : bd s <;> simp +contextual [b]⟩
  simpa only [id, List.map_id'] using pr.cap hc mul hη c hc.add fun j t l a _ x _ => by
    rw [List.map_id]; exact ZMod.map_smul (AddMonoidHom.mk' (c j t) fun x y => hc.add j t l x trivial y trivial) a x

namespace Fam

theorem Spherical.pre {X : MeanDiagram p A} {Y : MeanDiagram p B} {U : MeanDiagram p D} {c} (hc : (bar T Y).Spherical U M n c) {g : ∀ j, A j → B j} (h : Sph (𝟭 I) X.lift Y.lift 0 g) :
    (bar T X).Spherical U M n fun j s a => c j s (g j a) := by
  have := (spherical_of_sph (L := 1) (X := X) (Y := Y) (g := g) T (by rwa [one_smul])).comp hc id fun _ _ => rfl
  rw [one_mul] at this
  exact this.congr fun j s _ a _ => by simp [cup]

theorem Spherical.exists_tensor {X : MeanDiagram p A} {Y : MeanDiagram p B} {c} (hc : (bar T X).Spherical Y M n c) (U : MeanDiagram p D) (ν : ∀ j, D j →ₗ[ZMod p] B j →ₗ[ZMod p] D j)
    (nat : ∀ {i j} (φ : i ⟶ j) a b, U.map φ (ν i a b) = ν j (U.map φ a) (Y.map φ b)) (me : ∀ j, IsMean₂ p fun a b => ν j a b) :
    ∃ k, (bar T (U.tensor X)).Spherical U M n k ∧ ∀ j s, s.length = n + 1 → ∀ a b, k j s (a ⊗ₜ b) = ν j a (c j s b) := by
  have pr : (bar T (U.tensor X)).IsProd (.bar T U) (.bar T X) id id fun _ => TensorProduct.mk _ _ _ :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => .tmul, fun j s _ => .top (TensorProduct.isTensorProduct ..) (.inl rfl)⟩
  obtain ⟨k, s, e⟩ := pr.exists_cup (spherical_of_sph (L := 1) (X := U) (Y := U) (g := fun _ a => a) T (by rw [one_smul]; exact sph_id _)) hc ν nat me
  rw [one_mul, zero_add] at s
  exact ⟨k, s, fun j s l a b => by simpa using e j s (by omega) a trivial b trivial⟩

end ArtinAllFields.SphereSpectrum.Fam
