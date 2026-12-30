import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

set_option linter.unusedSectionVars false

namespace PadicSections
namespace B

section Places
variable {k : Type} [Field k] {q : ℕ} [Fact q.Prime]

def PlaceDecompositionGroup₃ (j : AlgebraicClosure k →+* PadicAlgCl q) : Set (AbsGaloisGroup k) :=
  {σ | ∀ c, ‖j c‖ ≤ 1 → ‖j (σ c)‖ ≤ 1}

def SameResidueAction (j : AlgebraicClosure k →+* PadicAlgCl q) (σ σ' : AbsGaloisGroup k) : Prop :=
  ∀ c, ‖j c‖ ≤ 1 → ‖j (σ c - σ' c)‖ < 1

theorem mem_placeDecompositionGroup_of_actsAsResiduePower (j : AlgebraicClosure k →+* PadicAlgCl q) (n : ℕ) (σ : AbsGaloisGroup k)
    (h : ActsAsResiduePower n j σ) : σ ∈ PlaceDecompositionGroup₃ j := by
  intro c hc
  have h1 := h c hc
  have h2 : ‖j (c ^ n)‖ ≤ 1 := by
    rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc
  have e : j (σ c) = j (σ c - c ^ n) + j (c ^ n) := by rw [← map_add, sub_add_cancel]
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le h2)

end Places

section Data
variable (k : Type) [Field k] (S : Finset ℕ) (F : Type) [Group F] [TopologicalSpace F]
  (α : AbsGaloisGroup k →* MulAut F) (c : ℕ → AbsGaloisGroup k → F)

def GoodReductionOutside₂ : Prop :=
  ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure k →+* PadicAlgCl q), q ∉ S →
    ∀ σ ∈ PlaceDecompositionGroup₃ j, ∀ σ' ∈ PlaceDecompositionGroup₃ j, SameResidueAction j σ σ' →
      α σ = α σ' ∧ ∀ i, c i σ = c i σ'

def PointSpecialisationOutside (Y : Type) (pt : ℕ → Y) : Prop :=
  ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure k →+* PadicAlgCl q), q ∉ S →
    ∃ (R : Type) (_ : Finite R) (red : Y → R), ∀ i i', red (pt i) = red (pt i') →
      ∃ a : F, ∀ σ ∈ PlaceDecompositionGroup₃ j, c i' σ = a⁻¹ * c i σ * α σ a

def ConjugateSectionsKummerClassEq : Prop :=
  ∀ G : Subgroup (AbsGaloisGroup k), IsOpen (G : Set (AbsGaloisGroup k)) →
    ∃ (A : Type) (_ : AddCommGroup A) (aj : ℕ → A) (B : Type) (_ : AddCommGroup B)
      (δ : A →+ B), Function.Injective aj ∧ (δ.ker : Set A).Finite ∧
      ∀ i i', (∃ f : F, ∀ γ ∈ G, c i' γ = f⁻¹ * c i γ * α γ f) → δ (aj i') = δ (aj i)

end Data

section Glue
variable {k : Type} [Field k] {S : Finset ℕ} {F : Type} [Group F] [TopologicalSpace F]
  {α : AbsGaloisGroup k →* MulAut F} {c : ℕ → AbsGaloisGroup k → F}

theorem isCocycle_apply_one_absGalois {β : AbsGaloisGroup k →* MulAut F} {d : AbsGaloisGroup k → F}
    (h : IsCocycle β d) : d 1 = 1 := by
  have e := h 1 1
  rw [mul_one, map_one, MulAut.one_apply] at e
  exact (mul_eq_left.mp e.symm)

theorem unrStage_of_goodReductionOutside (hF : GoodReductionOutside₂ k S F α c) (hc : ∀ i, IsCocycle α (c i)) :
    UnrStage k S F α c := by
  intro σ hσ
  obtain ⟨q, hq, j, hqS, hpw⟩ := hσ
  have hd : σ ∈ PlaceDecompositionGroup₃ j := mem_placeDecompositionGroup_of_actsAsResiduePower j 1 σ hpw
  have h1 : (1 : AbsGaloisGroup k) ∈ PlaceDecompositionGroup₃ j := fun x hx => by simpa using hx
  have hs : SameResidueAction j σ 1 := fun x hx => by simpa using hpw x hx
  obtain ⟨ha, hci⟩ := hF q hq j hqS σ hd 1 h1 hs
  refine ⟨by rw [ha, map_one], fun i => ?_⟩
  rw [hci i]; exact isCocycle_apply_one_absGalois (hc i)

theorem specStage_of_pointSpecialisationOutside (Y : Type) (pt : ℕ → Y) (hR : PointSpecialisationOutside k S F α c Y pt) :
    SpecStage k S F α c Y pt := by
  intro q hq j σ hqS hpw
  obtain ⟨R, hRf, red, h⟩ := hR q hq j hqS
  exact ⟨R, hRf, red, fun i i' e => by
    obtain ⟨a, ha⟩ := h i i' e
    exact ⟨a, ha σ (mem_placeDecompositionGroup_of_actsAsResiduePower j q σ hpw)⟩⟩

theorem twistedSectionsFinitelyManyPoints_of_kummerClassEq (h : ConjugateSectionsKummerClassEq k F α c) : KummerTwistedSectionsFinitelyManyPoints k F α c := by
  intro G hG i
  obtain ⟨A, _, aj, B, _, δ, hinj, hfin, hk⟩ := h G hG
  refine ((hfin.image (fun x => x + aj i)).preimage hinj.injOn).subset ?_
  intro i' hi'
  refine ⟨aj i' - aj i, ?_, sub_add_cancel _ _⟩
  show δ (aj i' - aj i) = 0
  rw [map_sub, hk i i' hi', sub_self]

end Glue

theorem finite_pDivisible_of_torsionFree_finiteIndex (p : ℕ) (A : Type) [AddCommGroup A] (B : AddSubgroup A) (hB : B.FiniteIndex)
    (htf : ∀ b ∈ B, ∀ m : ℕ, 0 < m → m • b = 0 → b = 0)
    (hsep : ∀ b ∈ B, (∀ n : ℕ, ∃ b' ∈ B, b = p ^ n • b') → b = 0) :
    {a : A | ∀ n : ℕ, ∃ a', a = p ^ n • a'}.Finite := by
  have hm : 0 < B.index := Nat.pos_of_ne_zero hB.index_ne_zero
  have key : ∀ a ∈ {a : A | ∀ n : ℕ, ∃ a', a = p ^ n • a'}, B.index • a = 0 := by
    intro a ha
    refine hsep _ (B.nsmul_index_mem a) (fun n => ?_)
    obtain ⟨a', e⟩ := ha n
    refine ⟨B.index • a', B.nsmul_index_mem a', ?_⟩
    rw [e, smul_comm]
  refine Set.Finite.of_finite_image (f := (QuotientAddGroup.mk : A → A ⧸ B))
    (Set.toFinite _) ?_
  intro a ha a' ha' e
  have h1 : -a + a' ∈ B := QuotientAddGroup.eq.mp e
  have h2 : B.index • (-a + a') = 0 := by
    rw [smul_add, smul_neg, key a ha, key a' ha', neg_zero, add_zero]
  have h3 := htf _ h1 _ hm h2
  exact (neg_add_eq_zero.mp h3)

theorem finite_pDivisible_of_finite_torsion (p : ℕ) (A : Type) [AddCommGroup A] (B : AddSubgroup A)
    (htor : {a : A | B.index • a = 0}.Finite)
    (hsep : ∀ b ∈ B, (∀ n : ℕ, ∃ b' ∈ B, b = p ^ n • b') → b = 0) :
    {a : A | ∀ n : ℕ, ∃ a', a = p ^ n • a'}.Finite := by
  refine htor.subset (fun a ha => ?_)
  refine hsep _ (B.nsmul_index_mem a) (fun n => ?_)
  obtain ⟨a', e⟩ := ha n
  refine ⟨B.index • a', B.nsmul_index_mem a', ?_⟩
  show B.index • a = p ^ n • B.index • a'
  rw [e, smul_comm]

def KummerConjSectionsAbelJacobiDivisible (p : ℕ) (k : Type) [Field k] (F : Type) [Group F]
    (α : AbsGaloisGroup k →* MulAut F) (c : ℕ → AbsGaloisGroup k → F) : Prop :=
  ∀ G : Subgroup (AbsGaloisGroup k), IsOpen (G : Set (AbsGaloisGroup k)) →
    ∃ (A : Type) (_ : AddCommGroup A) (aj : ℕ → A), Function.Injective aj ∧
      {a : A | ∀ n : ℕ, ∃ a', a = p ^ n • a'}.Finite ∧
      ∀ i i', (∃ f : F, ∀ γ ∈ G, c i' γ = f⁻¹ * c i γ * α γ f) →
        ∀ n : ℕ, ∃ a', aj i' - aj i = p ^ n • a'

theorem kummer_twistedSectionsFinitelyManyPoints_of_abelJacobiDivisible (p : ℕ) {k : Type} [Field k] {F : Type} [Group F] [TopologicalSpace F]
    {α : AbsGaloisGroup k →* MulAut F} {c : ℕ → AbsGaloisGroup k → F} (h : KummerConjSectionsAbelJacobiDivisible p k F α c) :
    KummerTwistedSectionsFinitelyManyPoints k F α c := by
  intro G hG i
  obtain ⟨A, _, aj, hinj, hfin, hk⟩ := h G hG
  refine ((hfin.image (fun x => x + aj i)).preimage hinj.injOn).subset ?_
  intro i' hi'
  exact ⟨aj i' - aj i, hk i i' hi', sub_add_cancel _ _⟩

theorem unrStage_specStage_finitelyManyPoints (k : Type) [Field k] (S : Finset ℕ) (F : Type) [Group F] [TopologicalSpace F]
    (α : AbsGaloisGroup k →* MulAut F) (c : ℕ → AbsGaloisGroup k → F) (Y : Type) (pt : ℕ → Y)
    (hc : ∀ i, IsCocycle α (c i)) (hF : GoodReductionOutside₂ k S F α c) (hR : PointSpecialisationOutside k S F α c Y pt)
    (hK : ConjugateSectionsKummerClassEq k F α c) :
    UnrStage k S F α c ∧ SpecStage k S F α c Y pt ∧ KummerTwistedSectionsFinitelyManyPoints k F α c :=
  ⟨unrStage_of_goodReductionOutside hF hc, specStage_of_pointSpecialisationOutside Y pt hR, twistedSectionsFinitelyManyPoints_of_kummerClassEq hK⟩

end B
end PadicSections
