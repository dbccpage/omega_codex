import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmithTheoryCounting
open CategoryTheory Limits Opposite Simplicial

variable {κ : Type} [Field κ]

theorem finite_mid {A B C : ModuleCat.{0} κ} {f : A ⟶ B} {g : B ⟶ C} {w : f ≫ g = 0}
    (hE : (ShortComplex.mk f g w).Exact) (hA : Module.Finite κ A) (hC : Module.Finite κ C) :
    Module.Finite κ B := by
  have hr : LinearMap.range f.hom = LinearMap.ker g.hom := hE.moduleCat_range_eq_ker
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g.hom ?_ ?_⟩
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq, ← hr, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map f.hom

theorem subsingleton_mid {A B C : ModuleCat.{0} κ} {f : A ⟶ B} {g : B ⟶ C} {w : f ≫ g = 0}
    (hE : (ShortComplex.mk f g w).Exact) (hA : Subsingleton A) (hC : Subsingleton C) :
    Subsingleton B := by
  have hr : LinearMap.range f.hom = LinearMap.ker g.hom := hE.moduleCat_range_eq_ker
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ LinearMap.ker g.hom := by rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  have hy : y ∈ LinearMap.ker g.hom := by rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  rw [← hr] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [Subsingleton.elim a b]

variable {T D : ChainComplex (ModuleCat.{0} κ) ℕ}

theorem homologyMap_inr_injective (n : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap (biprod.inr : D ⟶ T ⊞ D) n).hom := by
  intro x y hxy
  have h : HomologicalComplex.homologyMap (biprod.inr : D ⟶ T ⊞ D) n ≫
      HomologicalComplex.homologyMap (biprod.snd : T ⊞ D ⟶ D) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, biprod.inr_snd, HomologicalComplex.homologyMap_id]
  have := congrArg (HomologicalComplex.homologyMap (biprod.snd : T ⊞ D ⟶ D) n).hom hxy
  simpa [← ModuleCat.comp_apply, h] using this

theorem homologyMap_inl_injective (n : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap (biprod.inl : T ⟶ T ⊞ D) n).hom := by
  intro x y hxy
  have h : HomologicalComplex.homologyMap (biprod.inl : T ⟶ T ⊞ D) n ≫
      HomologicalComplex.homologyMap (biprod.fst : T ⊞ D ⟶ T) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, biprod.inl_fst, HomologicalComplex.homologyMap_id]
  have := congrArg (HomologicalComplex.homologyMap (biprod.fst : T ⊞ D ⟶ T) n).hom hxy
  simpa [← ModuleCat.comp_apply, h] using this

theorem finite_of_biprod_right (n : ℕ) (h : Module.Finite κ ((T ⊞ D).homology n)) :
    Module.Finite κ (D.homology n) :=
  Module.Finite.of_injective _ (homologyMap_inr_injective (T := T) (D := D) n)

theorem finite_of_biprod_left (n : ℕ) (h : Module.Finite κ ((T ⊞ D).homology n)) :
    Module.Finite κ (T.homology n) :=
  Module.Finite.of_injective _ (homologyMap_inl_injective (T := T) (D := D) n)

theorem subsingleton_of_biprod_right (n : ℕ) (h : Subsingleton ((T ⊞ D).homology n)) :
    Subsingleton (D.homology n) :=
  (homologyMap_inr_injective (T := T) (D := D) n).subsingleton

theorem subsingleton_of_biprod_left (n : ℕ) (h : Subsingleton ((T ⊞ D).homology n)) :
    Subsingleton (T.homology n) :=
  (homologyMap_inl_injective (T := T) (D := D) n).subsingleton

theorem exactAt_iff_subsingleton (C : ChainComplex (ModuleCat.{0} κ) ℕ) (n : ℕ) :
    C.ExactAt n ↔ Subsingleton (C.homology n) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]

theorem down_induct {P : ℕ → Prop} (d : ℕ) (h0 : ∀ n, d ≤ n → P n) (hs : ∀ n, P (n + 1) → P n) :
    ∀ n, P n := by
  have key : ∀ k n, d ≤ n + k → P n := by
    intro k
    induction k with
    | zero => intro n hn; exact h0 n hn
    | succ k ih => intro n hn; exact hs n (ih (n + 1) (by omega))
  intro n; exact key d n (by omega)

theorem ModFin.of_iso {C D : ChainComplex (ModuleCat.{0} κ) ℕ} (e : C ≅ D) (h : ModFin C) : ModFin D := by
  obtain ⟨hf, d, hd⟩ := h
  refine ⟨fun i => ?_, d, fun i hi => ?_⟩
  · have := hf i
    exact Module.Finite.equiv (HomologicalComplex.homologyMapIso e i).toLinearEquiv
  · rw [exactAt_iff_subsingleton]
    have := (exactAt_iff_subsingleton C i).1 (hd i hi)
    exact (HomologicalComplex.homologyMapIso e i).symm.toLinearEquiv.injective.subsingleton

theorem acyclic_of_iso {C D : ChainComplex (ModuleCat.{0} κ) ℕ} (e : C ≅ D) (h : C.Acyclic) : D.Acyclic := by
  intro i
  have hi := h i
  rw [exactAt_iff_subsingleton] at hi ⊢
  exact (HomologicalComplex.homologyMapIso e i).symm.toLinearEquiv.injective.subsingleton

theorem finite_X₁ {X₁ X₂ X₃ : ChainComplex (ModuleCat.{0} κ) ℕ} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (n : ℕ) (h3 : Module.Finite κ (X₃.homology (n + 1)))
    (h2 : Module.Finite κ (X₂.homology n)) : Module.Finite κ (X₁.homology n) :=
  finite_mid (hS.homology_exact₁ (n + 1) n rfl) h3 h2

theorem subsingleton_X₁ {X₁ X₂ X₃ : ChainComplex (ModuleCat.{0} κ) ℕ} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (n : ℕ) (h3 : Subsingleton (X₃.homology (n + 1)))
    (h2 : Subsingleton (X₂.homology n)) : Subsingleton (X₁.homology n) :=
  subsingleton_mid (hS.homology_exact₁ (n + 1) n rfl) h3 h2

theorem SmithPair.modFin {C D : ChainComplex (ModuleCat.{0} κ) ℕ} (h : SmithPair C D) (hC : ModFin C) : ModFin D := by
  obtain ⟨S, T, d, hS, hT, ⟨f₁, g₁, w₁, h₁⟩, ⟨f₂, g₂, w₂, h₂⟩⟩ := h
  obtain ⟨hCf, dC, hCd⟩ := hC
  have hST : ∀ n, Module.Finite κ (S.homology n) ∧ Module.Finite κ (T.homology n) := by
    refine down_induct d (fun n hn => ?_) (fun n ih => ?_)
    · have hs := (exactAt_iff_subsingleton S n).1 (hS n hn)
      have ht := (exactAt_iff_subsingleton T n).1 (hT n hn)
      exact ⟨Module.Finite.of_injective (0 : S.homology n →ₗ[κ] PUnit) (fun a b _ => Subsingleton.elim a b),
        Module.Finite.of_injective (0 : T.homology n →ₗ[κ] PUnit) (fun a b _ => Subsingleton.elim a b)⟩
    · exact ⟨finite_of_biprod_left n (finite_X₁ h₂ n ih.2 (hCf n)),
        finite_of_biprod_left n (finite_X₁ h₁ n ih.1 (hCf n))⟩
  refine ⟨fun n => finite_of_biprod_right n (finite_X₁ h₁ n (hST (n + 1)).1 (hCf n)), max d dC, fun n hn => ?_⟩
  rw [exactAt_iff_subsingleton]
  refine subsingleton_of_biprod_right n (subsingleton_X₁ h₁ n ?_ ?_)
  · exact (exactAt_iff_subsingleton S (n + 1)).1 (hS (n + 1) (by omega))
  · exact (exactAt_iff_subsingleton C n).1 (hCd n (by omega))

theorem SmithPair.acyclic {C D : ChainComplex (ModuleCat.{0} κ) ℕ} (h : SmithPair C D) (hC : C.Acyclic) : D.Acyclic := by
  obtain ⟨S, T, d, hS, hT, ⟨f₁, g₁, w₁, h₁⟩, ⟨f₂, g₂, w₂, h₂⟩⟩ := h
  have hCs : ∀ n, Subsingleton (C.homology n) := fun n => (exactAt_iff_subsingleton C n).1 (hC n)
  have hST : ∀ n, Subsingleton (S.homology n) ∧ Subsingleton (T.homology n) := by
    refine down_induct d (fun n hn => ⟨(exactAt_iff_subsingleton S n).1 (hS n hn),
      (exactAt_iff_subsingleton T n).1 (hT n hn)⟩) (fun n ih => ?_)
    exact ⟨subsingleton_of_biprod_left n (subsingleton_X₁ h₂ n ih.2 (hCs n)),
      subsingleton_of_biprod_left n (subsingleton_X₁ h₁ n ih.1 (hCs n))⟩
  intro n
  rw [exactAt_iff_subsingleton]
  exact subsingleton_of_biprod_right n (subsingleton_X₁ h₁ n (hST (n + 1)).1 (hCs n))

end ArtinAllFieldsProofs.SmithTheoryCounting
