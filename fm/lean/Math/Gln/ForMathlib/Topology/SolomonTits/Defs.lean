import Gln.ForMathlib.Complements

open CategoryTheory Limits Simplicial Module

universe w w' v u v' u'

namespace Science.SolomonTits

abbrev Subspaces (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V] :
    Type v :=
  {W : Submodule K V // W ≠ ⊥ ∧ W ≠ ⊤}

abbrev building (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V] :
    SSet.{v} :=
  nerve (Subspaces K V)

section Reduced

variable {C : Type u'} [Category.{v'} C] [Preadditive C] [HasCoproducts.{w} C]

noncomputable def augmentation (X : SSet.{w}) (R : C) : (X.chainComplex R).X 0 ⟶ R :=
  Cofan.IsColimit.desc (X.isColimitChainComplexXCofan R 0) (fun _ ↦ 𝟙 R)

lemma ι_augmentation (X : SSet.{w}) (R : C) (x : X _⦋0⦌) :
    X.ιChainComplex x ≫ augmentation X R = 𝟙 R :=
  Cofan.IsColimit.fac (X.isColimitChainComplexXCofan R 0) (fun _ ↦ 𝟙 R) x

noncomputable def augmentedChainComplex (X : SSet.{w}) (R : C) : ChainComplex C ℕ :=
  (X.chainComplex R).augment (augmentation X R) (by
    ext x
    simp [ι_augmentation, Fin.sum_univ_two])

noncomputable abbrev reducedHomologySucc [CategoryWithHomology C] (X : SSet.{w}) (R : C) (i : ℕ) :
    C :=
  (augmentedChainComplex X R).homology i

noncomputable def augmentedChainComplexMap {X Y : SSet.{w}} (f : X ⟶ Y) (R : C) :
    augmentedChainComplex X R ⟶ augmentedChainComplex Y R where
  f
    | 0 => 𝟙 R
    | i + 1 => (SSet.chainComplexMap f R).f i
  comm' := by
    rintro _ (_ | i) rfl
    · change (SSet.chainComplexMap f R).f 0 ≫ augmentation Y R = augmentation X R ≫ 𝟙 R
      ext x
      simp [ι_augmentation]
    · exact (SSet.chainComplexMap f R).comm (i + 1) i

end Reduced

def Wedge {ι : Type w} (X : ι → Type w') (x : ∀ i, X i) : Type (max w w') :=
  Quot (fun a b : Unit ⊕ (Σ i, X i) ↦ ∃ i, a = Sum.inl () ∧ b = Sum.inr ⟨i, x i⟩)

instance {ι : Type w} (X : ι → Type w') (x : ∀ i, X i) [∀ i, TopologicalSpace (X i)] :
    TopologicalSpace (Wedge X x) :=
  inferInstanceAs (TopologicalSpace (Quot _))

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]

def OppositeChamber {n : ℕ} (b : Basis (Fin n) K V) : Type v :=
  {H : Fin (n + 1) → Submodule K V // Antitone H ∧ ∀ j, IsCompl (H j) (b.flag j)}

def chamber {m : ℕ} (b : Basis (Fin (m + 2)) K V) : building K V _⦋m⦌ :=
  Monotone.functor (f := fun j : Fin (m + 1) ↦
    (⟨b.flag j.succ.castSucc, by
      constructor
      · rw [← b.flag_zero]
        exact (b.flag_strictMono (by simp [Fin.lt_def])).ne'
      · rw [← b.flag_last]
        exact (b.flag_strictMono (Fin.castSucc_lt_last _)).ne⟩ : Subspaces K V))
    (fun _ _ h ↦ b.flag_mono (by simpa using h))

noncomputable def apartmentChain {C : Type u'} [Category.{v'} C] [Preadditive C]
    [HasCoproducts.{v} C] (R : C) {m : ℕ} (b : Basis (Fin (m + 2)) K V) :
    R ⟶ (augmentedChainComplex (building K V) R).X (m + 1) :=
  ∑ π : Equiv.Perm (Fin (m + 2)),
    (Equiv.Perm.sign π : ℤ) • (building K V).ιChainComplex (chamber (b.reindex π))

def buildingMap (g : V ≃ₗ[K] V) : building K V ⟶ building K V :=
  nerveMap (Monotone.functor (f := fun W : Subspaces K V ↦
    (⟨W.1.map g.toLinearMap, by simpa using W.2⟩ : Subspaces K V))
    (fun _ _ h ↦ Submodule.map_mono h))

def unitriangular {n : ℕ} (b : Basis (Fin n) K V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | ∀ i : Fin n, ∀ x ∈ b.flag i.succ, g x - x ∈ b.flag i.castSucc}
  one_mem' := by simp
  mul_mem' {g h} hg hh i x hx := by
    have h₁ : h x ∈ b.flag i.succ := by
      simpa using add_mem (b.flag_mono i.castSucc_le_succ (hh i x hx)) hx
    simpa using add_mem (hg i _ h₁) (hh i x hx)
  inv_mem' {g} hg i x hx := by
    have := Module.Finite.of_basis b
    have h₁ : (b.flag i.succ).map g.toLinearMap = b.flag i.succ := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq g _)
      rintro _ ⟨y, hy, rfl⟩
      simpa using add_mem (b.flag_mono i.castSucc_le_succ (hg i y hy)) hy
    obtain ⟨y, hy, rfl⟩ := h₁.ge hx
    simpa using neg_mem (hg i y hy)

end Science.SolomonTits
