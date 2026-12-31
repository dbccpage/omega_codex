import Gln.GaussianModel.FormsAsCovers.FibrePowers.Canonical.Uniqueness
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Canonical.Extension

noncomputable section
namespace FormsAsCovers.Powers.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology

variable {K F Ω Ω' : Lin} [Tensor K] [Tensor F] [Tensor Ω] [Tensor Ω'] [Complete K] [Complete F] [Complete Ω] [Complete Ω'] {𝒲 : Ultrafilter ℕ} {J : Type} [Fintype J]
  {p : SitedFieldEmbedding F (FieldUltrapower 𝒲 K)} {b : SitedFieldEmbedding K Ω} {e : J → SitedFieldEmbedding F Ω} {b' : SitedFieldEmbedding K Ω'} {e' : J → SitedFieldEmbedding F Ω'}

variable (b e) in
def generated : SubField Ω := b.range ⊔ ⨆ j, (e j).range

variable (b e) in
def genBase : SitedFieldEmbedding K (generated b e).lin := b.codRestrict _ fun _ _ X => SubField.sup_left (b.range_self X)

variable (b e) in
def genCopy (j : J) : SitedFieldEmbedding F (generated b e).lin := (e j).codRestrict _ fun _ _ X => SubField.sup_right (SubField.mem_iSup j ((e j).range_self X))

omit [Complete Ω] [Fintype J] in
@[simp] theorem incl_genBase {ι : Type} [Finite ι] (C : K.Sub ι) : (generated b e).incl (genBase b e C) = b C := SitedFieldEmbedding.incl_codRestrict ..

omit [Complete Ω] [Fintype J] in
@[simp] theorem incl_genCopy {ι : Type} [Finite ι] (j) (X : F.Sub ι) : (generated b e).incl (genCopy b e j X) = e j X := SitedFieldEmbedding.incl_codRestrict ..

omit [Fintype J] [Complete Ω'] in
theorem generated_ext {σ τ : SitedFieldEmbedding (generated b e).lin Ω'} (base : ∀ {ι : Type} [Finite ι] (C : K.Sub ι), σ (genBase b e C) = τ (genBase b e C))
    (copy : ∀ {ι : Type} [Finite ι] (j) (X : F.Sub ι), σ (genCopy b e j X) = τ (genCopy b e j X)) : σ = τ := SitedFieldEmbedding.ext fun _ _ X => by
  have iff {ι : Type} [Finite ι] (X : (generated b e).lin.Sub ι) : (SubField.equalizer σ τ).image (generated b e).incl ((generated b e).incl X) ↔ σ X = τ X := by
    rw [← SubField.preimage_apply, SubField.preimage_image, SubField.equalizer_apply]
  refine (iff X).1 ((sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ C => ?_) (iSup_le fun j => (SitedFieldEmbedding.range_le _).2 fun _ _ Y => ?_) : generated b e ≤ _) (SubField.incl_mem _ X))
  exacts [incl_genBase (b := b) (e := e) C ▸ (iff _).2 (base C), incl_genCopy (b := b) (e := e) j Y ▸ (iff _).2 (copy j Y)]

namespace IsFree

omit [Complete Ω] in
theorem generated (h : IsFree p b e) : IsFree p (genBase b e) (genCopy b e) :=
  (map_iff (Canonical.generated b e).incl).1 (by convert h using 1; exacts [SitedFieldEmbedding.ext (by simp), funext fun _ => SitedFieldEmbedding.ext (by simp)])

theorem exists_emb (h : IsFree p b e) (h' : IsFree p b' e') : ∃ σ : SitedFieldEmbedding (Canonical.generated b e).lin Ω',
    ∀ {ι : Type} [Finite ι], (∀ C : K.Sub ι, σ (genBase b e C) = b' C) ∧ ∀ j (X : F.Sub ι), σ (genCopy b e j X) = e' j X := by
  classical
  obtain ⟨G, σ, all⟩ := Pairing.exists_emb (Ω := Ω) (Ω' := Ω')
    { pairs := fun ι _ => {q | ∃ X C, (meet b e X C, meet b' e' X C) = q}
      bot := ⟨⊥, ⊥, by simp [meet]⟩
      inf := by
        rintro _ _ _ _ ⟨X, C, rfl⟩ ⟨Y, D, rfl⟩
        refine ⟨X ⊓ Y, C ⊓ D, Prod.ext ?_ ?_⟩ <;> exact eq_of_forall_le_iff fun _ => by simp [meet, forall_and]; tauto
      comap := by
        rintro _ _ _ _ f _ ⟨X, C, rfl⟩
        refine ⟨fun j => (X j).comap f, C.comap f, Prod.ext ?_ ?_⟩ <;> exact eq_of_forall_le_iff fun _ => by simp [meet, ← Lin.Sub.map_le_iff]
      copy := by
        rintro ι _ g _ ⟨X, C, rfl⟩
        have (Ω : Lin) [Tensor Ω] (Y : J → Ω.Sub ι) := Finset.apply_inf_eq_inf_comp (s := .univ) (f := Y) (fun Z : Ω.Sub ι => perm g Z) (by simp) (by simp)
        exact ⟨fun j => perm g (X j), perm g C, by simp [meet, this, Function.comp_def]⟩
      rank := by rintro _ _ _ ⟨X, C, rfl⟩; exact h.rk_eq h' X C }
  have base {ι : Type} [Finite ι] (C : K.Sub ι) := all (b C, b' C) ⟨⊤, C, by simp [meet]⟩
  have copy {ι : Type} [Finite ι] (j) (X : F.Sub ι) := all (e j X, e' j X) ⟨fun i => if i = j then X else ⊤, ⊤, by
    refine Prod.ext ?_ ?_ <;> exact eq_of_forall_le_iff fun _ => by simp [meet, apply_ite]⟩
  have le : Canonical.generated b e ≤ G := sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ C => (base C).1) (iSup_le fun j => (SitedFieldEmbedding.range_le _).2 fun _ _ X => (copy j X).1)
  exact ⟨σ.after (Canonical.generated b e).incl fun _ _ X => le (SubField.incl_mem _ X), fun {_ _} =>
    ⟨fun C => (congrArg (σ ·) (incl_genBase C)).trans (base C).2, fun j X => (congrArg (σ ·) (incl_genCopy j X)).trans (copy j X).2⟩⟩

theorem exists_action (h : IsFree p b e) (π : Equiv.Perm J) {α : J → SitedFieldEmbedding F F} {β : SitedFieldEmbedding K K} (keeps : ∀ j, Keeps p (α j) β)
    (onto : ∀ {ι : Type} [Finite ι], Function.Surjective fun C : K.Sub ι => β C) : ∃ σ : SitedFieldEmbedding (Canonical.generated b e).lin (Canonical.generated b e).lin,
      ∀ {ι : Type} [Finite ι], (∀ C : K.Sub ι, σ (genBase b e C) = genBase b e (β C)) ∧ ∀ j (X : F.Sub ι), σ (genCopy b e j X) = genCopy b e (π j) (α j X) :=
  h.exists_emb ((h.generated.reindex π).twist keeps onto)

end IsFree
end FormsAsCovers.Powers.Canonical
