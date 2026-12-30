import Mathlib
noncomputable section
namespace ArtinAllFields.Tr.SimplicialKoszul
open CategoryTheory Limits Opposite Simplicial AlgebraicTopology
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [CommRing S]

abbrev SimplicialModule (S : Type) [CommRing S] := SimplicialObject (ModuleCat.{0} S)

structure Pres (S : Type) (D : SimplexCategoryᵒᵖ → Type) (face : ∀ m n, (m ⟶ n) → D m → D n) where
  Z : ∀ {n}, D n → Prop
  R : ∀ {n}, D n → S → D n → Prop
  Z_face : ∀ {m n} (φ : m ⟶ n) {a}, Z a → Z (face m n φ a)
  R_face : ∀ {m n} (φ : m ⟶ n) {a s b}, R a s b → R (face m n φ a) s (face m n φ b)
  face_id : ∀ n a, face n n (𝟙 n) a = a := by simp
  face_comp : ∀ l m n φ ψ a, face l n (φ ≫ ψ) a = face m n ψ (face l m φ a) := by intros; rfl

namespace Pres
variable {D : SimplexCategoryᵒᵖ → Type} {face : ∀ m n, (m ⟶ n) → D m → D n} (P : Pres S D face) (V : SimplicialModule S) {m n : SimplexCategoryᵒᵖ}
  {N : ModuleCat.{0} S} {U : SimplicialModule S}

theorem exists_obj (n) : ∃ (T : ModuleCat.{0} S) (ι : D n → (V.obj n ⟶ T)), (∀ a, P.Z a → ι a = 0) ∧ (∀ a s b, P.R a s b → ι a = s • ι b) ∧
    (∀ N (f g : T ⟶ N), (∀ a, ι a ≫ f = ι a ≫ g) → f = g) ∧
    ∀ N (w : D n → (V.obj n ⟶ N)), (∀ a, P.Z a → w a = 0) → (∀ a s b, P.R a s b → w a = s • w b) → ∃ f, ∀ a, ι a ≫ f = w a := by
  let K : Submodule S (D n →₀ V.obj n) :=
    .span S {x | (∃ a v, P.Z a ∧ x = .single a v) ∨ ∃ a s b v, P.R a s b ∧ x = Finsupp.single a v - s • Finsupp.single b v}
  refine ⟨.of S (_ ⧸ K), fun a => ModuleCat.ofHom (K.mkQ ∘ₗ Finsupp.lsingle a), fun a h => ?_, fun a s b h => ?_, fun N f g h => ?_,
    fun N w h h' => ⟨ModuleCat.ofHom (K.liftQ (Finsupp.lsum ℕ fun a => (w a).hom) (Submodule.span_le.2 ?_)), fun a => ?_⟩⟩
  · ext v; exact (Submodule.Quotient.mk_eq_zero K).2 (Submodule.subset_span (.inl ⟨a, v, h, rfl⟩))
  · ext v; exact (Submodule.Quotient.eq K).2 (Submodule.subset_span (.inr ⟨a, s, b, v, h, rfl⟩))
  · exact ModuleCat.hom_ext (K.linearMap_qext (Finsupp.lhom_ext' fun a => congrArg ModuleCat.Hom.hom (h a)))
  · rintro _ (⟨a, v, e, rfl⟩ | ⟨a, s, b, v, e, rfl⟩) <;> rw [SetLike.mem_coe, LinearMap.mem_ker]
    · simp [h a e]
    · rw [map_sub]; simp [h' a s b e]
  · ext v; simp

theorem exists_simplicialTensor_universal : ∃ (T : SimplicialModule S) (ι : ∀ n, D n → (V.obj n ⟶ T.obj n)),
    (∀ m n φ a, ι m a ≫ T.map φ = V.map φ ≫ ι n (face m n φ a)) ∧ (∀ n a, P.Z a → ι n a = 0) ∧
    (∀ n a s b, P.R a s b → ι n a = s • ι n b) ∧ (∀ n N (f g : T.obj n ⟶ N), (∀ a, ι n a ≫ f = ι n a ≫ g) → f = g) ∧
    ∀ n N (w : D n → (V.obj n ⟶ N)), (∀ a, P.Z a → w a = 0) → (∀ a s b, P.R a s b → w a = s • w b) → ∃ f, ∀ a, ι n a ≫ f = w a := by
  choose T ι h₁ h₂ h₃ h₄ h₅ using P.exists_obj V
  have (m n) (φ : m ⟶ n) : ∃ f, ∀ a, ι m a ≫ f = V.map φ ≫ ι n (face m n φ a) :=
    ⟨_, h₅ m _ _ (fun a h => by simp [h₁ _ _ (P.Z_face φ h)]) fun a s b h => by simp [h₂ _ _ _ _ (P.R_face φ h)]⟩
  choose f hf using this
  exact ⟨⟨T, f _ _, fun n => h₃ _ _ _ _ fun a => by simp [hf, P.face_id],
    fun φ ψ => h₃ _ _ _ _ fun a => by simp [hf, reassoc_of% hf, P.face_comp]⟩, ι, hf, h₁, h₂, h₃, fun n N w h h' => ⟨_, h₅ n N w h h'⟩⟩

@[irreducible] def simplicialTensor : SimplicialModule S := (P.exists_simplicialTensor_universal V).choose

section
unseal simplicialTensor
def ι (n) (a : D n) : V.obj n ⟶ (P.simplicialTensor V).obj n := (P.exists_simplicialTensor_universal V).choose_spec.choose n a

@[reassoc (attr := simp)] theorem ι_map (φ : m ⟶ n) (a : D m) : P.ι V m a ≫ (P.simplicialTensor V).map φ = V.map φ ≫ P.ι V n (face m n φ a) :=
  (P.exists_simplicialTensor_universal V).choose_spec.choose_spec.1 m n φ a

theorem ι_zero {a : D n} (h : P.Z a) : P.ι V n a = 0 := (P.exists_simplicialTensor_universal V).choose_spec.choose_spec.2.1 n a h

theorem ι_rel {a b : D n} {s : S} (h : P.R a s b) : P.ι V n a = s • P.ι V n b := (P.exists_simplicialTensor_universal V).choose_spec.choose_spec.2.2.1 n a s b h

variable {P V} in
theorem obj_ext {f g : (P.simplicialTensor V).obj n ⟶ N} (h : ∀ a, P.ι V n a ≫ f = P.ι V n a ≫ g) : f = g :=
  (P.exists_simplicialTensor_universal V).choose_spec.choose_spec.2.2.2.1 n N f g h

theorem obj_desc (w : D n → (V.obj n ⟶ N)) (h : ∀ a, P.Z a → w a = 0) (h' : ∀ a s b, P.R a s b → w a = s • w b) :
    ∃ f, ∀ a, P.ι V n a ≫ f = w a := (P.exists_simplicialTensor_universal V).choose_spec.choose_spec.2.2.2.2 n N w h h'
end
attribute [irreducible] ι

variable {P V} in
theorem hom_ext {f g : P.simplicialTensor V ⟶ U} (h : ∀ n a, P.ι V n a ≫ f.app n = P.ι V n a ≫ g.app n) : f = g :=
  NatTrans.ext (funext fun n => obj_ext (h n))

theorem desc (U : SimplicialModule S) (w : ∀ n, D n → (V.obj n ⟶ U.obj n)) (h : ∀ n a, P.Z a → w n a = 0)
    (h' : ∀ n a s b, P.R a s b → w n a = s • w n b) (nat : ∀ m n φ a, w m a ≫ U.map φ = V.map φ ≫ w n (face m n φ a)) :
    ∃ f : P.simplicialTensor V ⟶ U, ∀ n a, P.ι V n a ≫ f.app n = w n a := by
  choose f hf using fun n => P.obj_desc V (w n) (h n) (h' n)
  exact ⟨⟨f, fun m n φ => obj_ext fun a => by simp [hf, reassoc_of% hf, nat]⟩, hf⟩

end Pres

abbrev StandardSimplexRelations (S : Type) (q : ℕ) := Pres S (fun n => n.unop ⟶ ⦋q⦌) fun _ _ φ a => φ.unop ≫ a

def based (S : Type) (q : ℕ) : StandardSimplexRelations S q where
  Z a := a = SimplexCategory.const _ _ 0
  R _ _ _ := False
  Z_face _ _ h := by subst h; rfl
  R_face _ _ _ _ h := h

abbrev Hh {C : Type*} [Category C] [Abelian C] (i : ℕ) : SimplicialObject C ⥤ C :=
  alternatingFaceMapComplex C ⋙ HomologicalComplex.homologyFunctor _ _ i

theorem Hh_map_smul {U V : SimplicialModule S} (i : ℕ) (s : S) (f : U ⟶ V) : (Hh i).map (s • f) = s • (Hh i).map f :=
  ShortComplex.homologyMap_smul (φ := (HomologicalComplex.shortComplexFunctor _ _ i).map ((alternatingFaceMapComplex _).map f)) s

open SimplexCategory in
theorem isZero_based (V : SimplicialModule S) (q i : ℕ) : IsZero ((Hh i).obj ((based S q).simplicialTensor V)) := by
  classical
  let cut {n : SimplexCategory} (c : Fin (n.len + 1) →o Prop) (a : n ⟶ ⦋q⦌) : n ⟶ ⦋q⦌ :=
    Hom.mk ⟨fun x => if c x then a.toOrderHom x else 0, fun x y h => by
      dsimp only
      by_cases hx : c x
      · rw [if_pos hx, if_pos (c.mono h hx)]; exact a.toOrderHom.mono h
      · rw [if_neg hx]; exact Fin.zero_le _⟩
  have (m n : SimplexCategory) (φ : n ⟶ m) (c) := (based S q).obj_desc V (n := op m)
    (fun a => V.map φ.op ≫ (based S q).ι V (op n) (cut c (φ ≫ a))) (by
      rintro a rfl
      rw [Pres.ι_zero, comp_zero]
      exact Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ite_self _))) fun _ _ _ h => h.elim
  choose o ho using this
  have h₁ {l m n} (φ : m ⟶ l) (ψ : n ⟶ m) (c) : o _ _ φ c ≫ ((based S q).simplicialTensor V).map ψ.op = o _ _ (ψ ≫ φ) (c.comp ψ.toOrderHom) :=
    Pres.obj_ext fun a => by rw [reassoc_of% ho, ho, Pres.ι_map, op_comp, V.map_comp_assoc]; rfl
  have h₂ {l m m' n : SimplexCategory} {φ : m ⟶ l} {ψ : n ⟶ m} {φ' : m' ⟶ l} {ψ' : n ⟶ m'} {c c' : _ →o Prop} (h : ψ ≫ φ = ψ' ≫ φ')
      (hc : ∀ x, c (ψ.toOrderHom x) ↔ c' x) : o _ _ φ c ≫ ((based S q).simplicialTensor V).map ψ.op = ((based S q).simplicialTensor V).map φ'.op ≫ o _ _ ψ' c' := by
    rw [h₁, h, show c.comp ψ.toOrderHom = c' by ext x; exact hc x]
    exact Pres.obj_ext fun a => by rw [Pres.ι_map_assoc, ho, ho, op_comp, V.map_comp_assoc]; rfl
  let c (n j : ℕ) : Fin n →o Prop := ⟨fun x => j < x.1, fun x y h hx => lt_of_lt_of_le hx h⟩
  have hc (n j x) : c n j x ↔ j < x.1 := .rfl
  have hδ {n} (i : Fin (n + 2)) (x : Fin (n + 1)) : ((δ i).toOrderHom x).1 = if x.1 < i.1 then x.1 else x.1 + 1 := apply_ite Fin.val _ _ _
  have hσ {n} (i : Fin (n + 1)) (x : Fin (n + 2)) : ((σ i).toOrderHom x).1 = if i.1 < x.1 then x.1 - 1 else x.1 := apply_dite Fin.val _ _ _
  have H : SimplicialObject.Homotopy (0 : (based S q).simplicialTensor V ⟶ _) (𝟙 _) := by
    refine ⟨fun j => o _ _ (σ j) (c _ j), fun n => (h₁ ..).trans (Pres.obj_ext fun a => ?_), fun n => (h₁ ..).trans (Pres.obj_ext fun a => ?_),
      fun i j h => h₂ (δ_comp_σ_of_le h) fun x => ?_,
      fun j => (h₁ ..).trans (.trans (congrArg₂ _ ((δ_comp_σ_self (i := j.succ)).trans (δ_comp_σ_succ (i := j.castSucc)).symm)
        (OrderHom.ext _ _ (funext fun x => propext ?_))) (h₁ ..).symm),
      fun i j h => h₂ (δ_comp_σ_of_gt h) fun x => ?_, fun i j h => h₂ (σ_comp_σ h) fun x => ?_, fun i j h => h₂ (σ_comp_σ h).symm fun x => ?_⟩
    · rw [ho, δ_comp_σ_self' (by rfl), op_id, V.map_id, Category.id_comp, NatTrans.id_app, Category.comp_id]
      exact congrArg _ (Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => if_pos x.1.succ_pos)))
    · rw [ho, Pres.ι_zero, comp_zero]
      · exact comp_zero.symm
      refine Hom.ext _ _ (OrderHom.ext _ _ (funext fun x : Fin (n + 1) => if_neg ?_))
      show ¬ n < ((Fin.last _).succAbove x).1
      simp [x.is_le]
    all_goals simp only [OrderHom.comp_coe, Function.comp, hc, hδ, hσ]; clear ho h₁ h₂ hδ hσ hc; grind
  rw [IsZero.iff_id_eq_zero, ← (Hh i).map_id, ← (Hh i).map_zero]
  exact (H.map_homology_eq i).symm

theorem shortExact {U V W : SimplicialModule S} {f : U ⟶ V} {g : V ⟶ W} (h₀ : f ≫ g = 0) (hf : ∀ n, ∃ r, f.app n ≫ r = 𝟙 _) (hg : ∀ n, Epi (g.app n))
    (h : ∀ n N (k : V.obj n ⟶ N), f.app n ≫ k = 0 → ∃ l, g.app n ≫ l = k) :
    ((ShortComplex.mk f g h₀).map (alternatingFaceMapComplex _)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => .mk' ?_ (mono_of_mono_fac (hf (op ⦋n⦌)).choose_spec) (hg _)
  obtain ⟨l, hl⟩ := h (op ⦋n⦌) _ _ (cokernel.condition _)
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  show kernel.ι (g.app _) ≫ cokernel.π (f.app _) = 0
  rw [← hl, kernel.condition_assoc, zero_comp]

theorem Pres.shortExact {D face} {P Q : Pres S D face} {U V : SimplicialModule S} {f : U ⟶ P.simplicialTensor V} {g : P.simplicialTensor V ⟶ Q.simplicialTensor V} (h₀ : f ≫ g = 0)
    (hg : ∀ n a, P.ι V n a ≫ g.app n = Q.ι V n a) (hf : ∀ n, ∃ r, f.app n ≫ r = 𝟙 _)
    (h : ∀ n N (k : _ ⟶ N), f.app n ≫ k = 0 → (∀ a, Q.Z a → P.ι V n a ≫ k = 0) ∧ ∀ a s b, Q.R a s b → P.ι V n a ≫ k = s • P.ι V n b ≫ k) :
    ((ShortComplex.mk f g h₀).map (alternatingFaceMapComplex _)).ShortExact := by
  refine SimplicialKoszul.shortExact h₀ hf (fun n => ⟨fun u v e => obj_ext fun a => by simp [← hg, e]⟩) fun n N k hk => ?_
  obtain ⟨l, hl⟩ := Q.obj_desc V _ (h n N k hk).1 (h n N k hk).2
  exact ⟨l, obj_ext fun a => by rw [reassoc_of% hg, hl]⟩

end ArtinAllFields.Tr.SimplicialKoszul
