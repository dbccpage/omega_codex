import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.ExtraDegeneracyDefs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.ExtraDegeneracy

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces.GammaHomotopy₂
open CategoryTheory CategoryTheory.Limits SimplexCategory Simplicial Opposite AlgebraicTopology AlgebraicTopology.DoldKan

def orderHomSuccShift {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) : Fin (a + 2) →o Fin (b + 2) where
  toFun x := Fin.cases 0 (fun t => (f t).succ) x
  monotone' := by
    intro x y hxy
    induction x using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ x =>
      induction y using Fin.cases with
      | zero => exact absurd hxy (by simp)
      | succ y =>
        simp only [Fin.cases_succ, Fin.succ_le_succ_iff]
        exact f.monotone (Fin.succ_le_succ_iff.mp hxy)

@[simp] theorem orderHomSuccShift_zero {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) : orderHomSuccShift f 0 = 0 := rfl
@[simp] theorem orderHomSuccShift_succ {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) (t : Fin (a + 1)) :
    orderHomSuccShift f t.succ = (f t).succ := rfl

def plus {x y : SimplexCategory} (f : x ⟶ y) : ⦋x.len + 1⦌ ⟶ ⦋y.len + 1⦌ :=
  SimplexCategory.mkHom (orderHomSuccShift f.toOrderHom)

@[simp] theorem plus_zero {x y : SimplexCategory} (f : x ⟶ y) : (plus f).toOrderHom 0 = 0 := rfl
@[simp] theorem plus_succ {x y : SimplexCategory} (f : x ⟶ y) (t : Fin (x.len + 1)) :
    (plus f).toOrderHom t.succ = (f.toOrderHom t).succ := rfl

theorem plus_comp {x y z : SimplexCategory} (f : x ⟶ y) (g : y ⟶ z) : plus (f ≫ g) = plus f ≫ plus g := by
  ext1; ext t; induction t using Fin.cases with
  | zero => rfl
  | succ t => rfl

theorem plus_id (x : SimplexCategory) : plus (𝟙 x) = 𝟙 _ := by
  ext1; ext t; induction t using Fin.cases with
  | zero => rfl
  | succ t => rfl

theorem plus_δ {n : ℕ} (i : Fin (n + 2)) : plus (δ i) = δ i.succ := by
  ext1; ext t; induction t using Fin.cases with
  | zero => simp [δ, plus, Fin.succAbove, Fin.lt_def]
  | succ t =>
    change (((δ i).toOrderHom t).succ : ℕ) = ((δ i.succ).toOrderHom t.succ : ℕ)
    simp [δ, Fin.succ_succAbove_succ]

theorem plus_σ {n : ℕ} (i : Fin (n + 1)) : plus (σ i) = σ i.succ := by
  ext1; ext t; induction t using Fin.cases with
  | zero => simp [σ, plus, Fin.predAbove]
  | succ t =>
    change (((σ i).toOrderHom t).succ : ℕ) = ((σ i.succ).toOrderHom t.succ : ℕ)
    simp [σ, Fin.succ_predAbove_succ]

theorem δ_zero_comp_plus {x y : SimplexCategory} (f : x ⟶ y) :
    (δ 0 : ⦋x.len⦌ ⟶ _) ≫ plus f = f ≫ δ 0 := by
  ext1; ext t; rfl

theorem epi_plus {x y : SimplexCategory} (f : x ⟶ y) [hf : Epi f] : Epi (plus f) := by
  have hs := SimplexCategory.epi_iff_surjective.mp hf
  rw [SimplexCategory.epi_iff_surjective]
  intro u
  induction u using Fin.cases with
  | zero => exact ⟨0, rfl⟩
  | succ u =>
    obtain ⟨t, ht⟩ := hs u
    exact ⟨t.succ, by simp [ht]⟩

instance {x y : SimplexCategory} (f : x ⟶ y) [Epi f] : Epi (plus f) := epi_plus f

theorem mono_plus {x y : SimplexCategory} (f : x ⟶ y) [Mono f] : Mono (plus f) := by
  rw [SimplexCategory.mono_iff_injective]
  have hf := SimplexCategory.mono_iff_injective.mp (inferInstance : Mono f)
  intro u v huv
  induction u using Fin.cases with
  | zero =>
    induction v using Fin.cases with
    | zero => rfl
    | succ v => exact absurd huv (by simp only [plus_zero, plus_succ]; exact (Fin.succ_ne_zero _).symm)
  | succ u =>
    induction v using Fin.cases with
    | zero => exact absurd huv (by simp)
    | succ v => simp at huv; rw [hf huv]

instance {x y : SimplexCategory} (f : x ⟶ y) [Mono f] : Mono (plus f) := mono_plus f

section Gamma
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C] (K : ChainComplex C ℕ)

abbrev inj {n : ℕ} (A : SimplicialObject.Splitting.IndexSet (op ⦋n⦌)) :
    K.X A.1.unop.len ⟶ (Γ₀.obj K) _⦋n⦌ :=
  ((Γ₀.splitting K).cofan (op ⦋n⦌)).inj A

abbrev plusIdx {n : ℕ} (A : SimplicialObject.Splitting.IndexSet (op ⦋n⦌)) :
    SimplicialObject.Splitting.IndexSet (op ⦋n + 1⦌) :=
  ⟨op ⦋A.1.unop.len + 1⦌, ⟨plus A.e, inferInstance⟩⟩

def J (T : ∀ j, K.X j ⟶ K.X (j + 1)) (n : ℕ) : (Γ₀.obj K) _⦋n⦌ ⟶ (Γ₀.obj K) _⦋n + 1⦌ :=
  (Γ₀.splitting K).desc (op ⦋n⦌) (fun A => T A.1.unop.len ≫ inj K (plusIdx A))

def Sg (D : ∀ j, K.X j ⟶ K.X j) (n : ℕ) : (Γ₀.obj K) _⦋n⦌ ⟶ (Γ₀.obj K) _⦋n⦌ :=
  (Γ₀.splitting K).desc (op ⦋n⦌) (fun A => D A.1.unop.len ≫ inj K A)

variable {K}

@[reassoc (attr := simp)]
theorem inj_J (T : ∀ j, K.X j ⟶ K.X (j + 1)) {n : ℕ} (A : SimplicialObject.Splitting.IndexSet (op ⦋n⦌)) :
    inj K A ≫ J K T n = T _ ≫ inj K (plusIdx A) :=
  (Γ₀.splitting K).ι_desc _ _ _

@[reassoc (attr := simp)]
theorem inj_comp_summandwiseEnd (D : ∀ j, K.X j ⟶ K.X j) {n : ℕ} (A : SimplicialObject.Splitting.IndexSet (op ⦋n⦌)) :
    inj K A ≫ Sg K D n = D _ ≫ inj K A :=
  (Γ₀.splitting K).ι_desc _ _ _

theorem hom_ext_inj {n : ℕ} {Z : C} {f g : (Γ₀.obj K) _⦋n⦌ ⟶ Z}
    (h : ∀ A : SimplicialObject.Splitting.IndexSet (op ⦋n⦌), inj K A ≫ f = inj K A ≫ g) : f = g :=
  (Γ₀.splitting K).hom_ext' _ _ h

theorem J_δ_zero (T : ∀ j, K.X j ⟶ K.X (j + 1)) (n : ℕ) :
    J K T n ≫ (Γ₀.obj K).δ 0 = Sg K (fun j => T j ≫ K.d (j + 1) j) n := by
  apply hom_ext_inj
  intro A
  rw [inj_J_assoc, inj_comp_summandwiseEnd, Category.assoc]
  congr 1
  have fac : A.e ≫ (δ 0 : ⦋A.1.unop.len⦌ ⟶ ⦋A.1.unop.len + 1⦌) =
      (δ (0 : Fin (n + 2))).op.unop ≫ (plusIdx A).e := (δ_zero_comp_plus A.e).symm
  have := Γ₀.Obj.map_on_summand K (plusIdx A) (δ (0 : Fin (n + 2))).op fac
  refine this.trans ?_
  rw [Γ₀.Obj.Termwise.mapMono_δ₀]
  rfl

theorem gammaDegreewise_comp (D D' : ∀ j, K.X j ⟶ K.X j) (n : ℕ) :
    Sg K D n ≫ Sg K D' n = Sg K (fun j => D j ≫ D' j) n := by
  apply hom_ext_inj; intro A; simp

theorem summandwiseEnd_add (D D' : ∀ j, K.X j ⟶ K.X j) (n : ℕ) :
    Sg K (fun j => D j + D' j) n = Sg K D n + Sg K D' n := by
  apply hom_ext_inj; intro A; simp [Preadditive.comp_add, Preadditive.add_comp]

theorem gammaDegreewise_id (n : ℕ) : Sg K (fun j => 𝟙 _) n = 𝟙 _ := by
  apply hom_ext_inj; intro A; simp

theorem gammaDegreewise_zero (n : ℕ) : Sg K (fun j => 0) n = 0 := by
  apply hom_ext_inj; intro A; simp

theorem J_comp_J (T T' : ∀ j, K.X j ⟶ K.X (j + 1)) (h : ∀ j, T j ≫ T' (j + 1) = 0) (n : ℕ) :
    J K T n ≫ J K T' (n + 1) = 0 := by
  apply hom_ext_inj; intro A
  rw [inj_J_assoc, inj_J, reassoc_of% (h _), Limits.zero_comp, Limits.comp_zero]

theorem J_comp_summandwiseEnd (T : ∀ j, K.X j ⟶ K.X (j + 1)) (D : ∀ j, K.X j ⟶ K.X j) (n : ℕ) :
    J K T n ≫ Sg K D (n + 1) = J K (fun j => T j ≫ D (j + 1)) n := by
  apply hom_ext_inj; intro A
  rw [inj_J_assoc, inj_comp_summandwiseEnd, inj_J, Category.assoc]

theorem gammaDegreewise_comp_J (T : ∀ j, K.X j ⟶ K.X (j + 1)) (D : ∀ j, K.X j ⟶ K.X j) (n : ℕ) :
    Sg K D n ≫ J K T n = J K (fun j => D j ≫ T j) n := by
  apply hom_ext_inj; intro A
  rw [inj_comp_summandwiseEnd_assoc, inj_J, inj_J, Category.assoc]

theorem inj_σ {n : ℕ} (A : SimplicialObject.Splitting.IndexSet (op ⦋n⦌)) (i : Fin (n + 1)) :
    inj K A ≫ (Γ₀.obj K).σ i = inj K (A.epiComp (σ i).op) :=
  (Γ₀.splitting K).cofan_inj_epi_naturality A (σ i).op

@[reassoc]
theorem gammaDegreewise_comp_degeneracy (D : ∀ j, K.X j ⟶ K.X j) {n : ℕ} (i : Fin (n + 1)) :
    Sg K D n ≫ (Γ₀.obj K).σ i = (Γ₀.obj K).σ i ≫ Sg K D (n + 1) := by
  apply hom_ext_inj; intro A
  rw [inj_comp_summandwiseEnd_assoc, inj_σ, reassoc_of% (inj_σ A i)]
  exact (inj_comp_summandwiseEnd D (A.epiComp (σ i).op)).symm

@[reassoc]
theorem σ_J (T : ∀ j, K.X j ⟶ K.X (j + 1)) {n : ℕ} (i : Fin (n + 1)) :
    (Γ₀.obj K).σ i ≫ J K T (n + 1) = J K T n ≫ (Γ₀.obj K).σ i.succ := by
  apply hom_ext_inj; intro A
  rw [inj_J_assoc, inj_σ, reassoc_of% (inj_σ A i)]
  refine (inj_J T (A.epiComp (σ i).op)).trans ?_
  congr 2
  refine SimplicialObject.Splitting.IndexSet.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  change plus (σ i ≫ A.e) = σ i.succ ≫ plus A.e
  rw [plus_comp, plus_σ]

end Gamma

section ExtraDeg
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C] {K : ChainComplex C ℕ}

structure SContr (K : ChainComplex C ℕ) where
  t : ∀ j, K.X j ⟶ K.X (j + 1)
  D : ∀ j, K.X j ⟶ K.X j
  comm : ∀ j, t j ≫ K.d (j + 1) j + D j = 𝟙 _
  D_zero : D 0 = 0
  D_succ : ∀ j, D (j + 1) = K.d (j + 1) j ≫ t j
  tt : ∀ j, t j ≫ t (j + 1) = 0
  tD : ∀ j, t j ≫ D (j + 1) = t j
  CompEqZero : ∀ j, D j ≫ t j = 0
  DD : ∀ j, D j ≫ D j = D j

theorem J_zero (n : ℕ) : J K (fun j => (0 : K.X j ⟶ K.X (j + 1))) n = 0 := by
  apply hom_ext_inj; intro A; rw [inj_J, Limits.zero_comp, Limits.comp_zero]

def SContr.e (c : SContr K) (n : ℕ) : (Γ₀.obj K) _⦋n⦌ ⟶ (Γ₀.obj K) _⦋n + 1⦌ :=
  J K c.t n + Sg K c.D n ≫ (Γ₀.obj K).σ 0

theorem SContr.e_δ_zero (c : SContr K) (n : ℕ) : c.e n ≫ (Γ₀.obj K).δ 0 = 𝟙 _ := by
  have h1 : (Γ₀.obj K).σ (0 : Fin (n + 1)) ≫ (Γ₀.obj K).δ 0 = 𝟙 _ :=
    (Γ₀.obj K).δ_comp_σ_self (i := 0)
  rw [SContr.e, Preadditive.add_comp, J_δ_zero, Category.assoc, h1, Category.comp_id, ← summandwiseEnd_add]
  rw [show (fun j => c.t j ≫ K.d (j + 1) j + c.D j) = (fun j => 𝟙 (K.X j)) from funext c.comm, gammaDegreewise_id]

theorem SContr.e_zero_δ_one (c : SContr K) : c.e 0 ≫ (Γ₀.obj K).δ 1 = 0 := by
  have hS : Sg K c.D 0 = 0 := by
    apply hom_ext_inj; intro A
    rw [inj_comp_summandwiseEnd, Limits.comp_zero]
    have hlen : A.1.unop.len = 0 := Nat.le_zero.mp (SimplexCategory.len_le_of_epi A.e)
    have : c.D A.1.unop.len = 0 := by rw [hlen]; exact c.D_zero
    rw [this, Limits.zero_comp]
  rw [SContr.e, Preadditive.add_comp, hS, Limits.zero_comp, Limits.zero_comp, add_zero]
  apply hom_ext_inj; intro A
  rw [inj_J_assoc, Limits.comp_zero]
  rcases A with ⟨Δ', α, hα⟩
  induction Δ' using Opposite.rec with | op Δa => ?_
  have hlen : Δa.len = 0 := Nat.le_zero.mp (SimplexCategory.len_le_of_epi α)
  obtain rfl : Δa = ⦋0⦌ := SimplexCategory.ext hlen
  obtain rfl : α = 𝟙 _ := SimplexCategory.eq_id_of_epi α
  have fac : (𝟙 ⦋0⦌) ≫ (δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌) =
      (δ (1 : Fin 2)).op.unop ≫ (plusIdx (⟨op ⦋0⦌, 𝟙 ⦋0⦌, hα⟩ : SimplicialObject.Splitting.IndexSet (op ⦋0⦌))).e := by
    change _ = δ 1 ≫ plus (𝟙 ⦋0⦌)
    rw [plus_id]; rfl
  have := Γ₀.Obj.map_on_summand K (plusIdx ⟨op ⦋0⦌, 𝟙 ⦋0⦌, hα⟩) (δ (1 : Fin 2)).op fac
  have key : inj K (plusIdx (⟨op ⦋0⦌, 𝟙 ⦋0⦌, hα⟩ : SimplicialObject.Splitting.IndexSet (op ⦋0⦌))) ≫
      (Γ₀.obj K).δ 1 = 0 := by
    refine this.trans ?_
    rw [Γ₀.Obj.Termwise.mapMono_eq_zero K]
    · exact Limits.zero_comp
    · intro h; exact absurd (congrArg SimplexCategory.len h) (by simp)
    · rw [Isδ₀.iff]; exact Fin.one_pos.ne'
  rw [key, Limits.comp_zero]

theorem SContr.e_σ_zero (c : SContr K) (n : ℕ) :
    c.e n ≫ (Γ₀.obj K).σ 0 = c.e n ≫ c.e (n + 1) := by
  have h1 : J K c.t n ≫ J K c.t (n + 1) = 0 := J_comp_J _ _ c.tt n
  have h2 : J K c.t n ≫ Sg K c.D (n + 1) = J K c.t n := by
    rw [J_comp_summandwiseEnd]; congr 1; funext j; exact c.tD j
  have h3 : Sg K c.D n ≫ J K c.t n = 0 := by
    rw [gammaDegreewise_comp_J, show (fun j => c.D j ≫ c.t j) = (fun j => (0 : K.X j ⟶ K.X (j + 1))) from funext c.CompEqZero,
      J_zero]
  have h4 : Sg K c.D n ≫ Sg K c.D n = Sg K c.D n := by
    rw [gammaDegreewise_comp]; congr 1; funext j; exact c.DD j
  have t2 : J K c.t n ≫ Sg K c.D (n + 1) ≫ (Γ₀.obj K).σ 0 = J K c.t n ≫ (Γ₀.obj K).σ 0 := by
    rw [reassoc_of% h2]
  have t3 : Sg K c.D n ≫ (Γ₀.obj K).σ 0 ≫ J K c.t (n + 1) = 0 := by
    rw [σ_J, reassoc_of% h3, Limits.zero_comp]
  have t4 : Sg K c.D n ≫ (Γ₀.obj K).σ 0 ≫ Sg K c.D (n + 1) ≫ (Γ₀.obj K).σ 0 =
      Sg K c.D n ≫ (Γ₀.obj K).σ 0 ≫ (Γ₀.obj K).σ 0 := by
    rw [← gammaDegreewise_comp_degeneracy_assoc, reassoc_of% h4]
  simp only [SContr.e, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  rw [h1, t2, t3, t4]
  abel

theorem SContr.e_σ_succ (c : SContr K) (n : ℕ) (i : Fin (n + 1)) :
    c.e n ≫ (Γ₀.obj K).σ i.succ = (Γ₀.obj K).σ i ≫ c.e (n + 1) := by
  have hσ : (Γ₀.obj K).σ (0 : Fin (n + 1)) ≫ (Γ₀.obj K).σ i.succ = (Γ₀.obj K).σ i ≫ (Γ₀.obj K).σ 0 := by
    have := (Γ₀.obj K).σ_comp_σ (i := 0) (j := i) (Fin.zero_le _)
    exact this.symm
  simp only [SContr.e, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  rw [σ_J, hσ, gammaDegreewise_comp_degeneracy_assoc]

end ExtraDeg

section ExtraDeg2
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C] {K : ChainComplex C ℕ}

theorem epi_apply_zero {x y : SimplexCategory} (f : x ⟶ y) [hf : Epi f] : f.toOrderHom 0 = 0 := by
  obtain ⟨a, ha⟩ := SimplexCategory.epi_iff_surjective.mp hf (0 : Fin (y.len + 1))
  exact le_antisymm (ha ▸ f.toOrderHom.monotone (Fin.zero_le a)) (Fin.zero_le _)

theorem mapMono_self {Δ : SimplexCategory} (i : Δ ⟶ Δ) [Mono i] : Γ₀.Obj.Termwise.mapMono K i = 𝟙 _ := by
  obtain rfl := SimplexCategory.eq_id_of_mono i
  exact Γ₀.Obj.Termwise.mapMono_id K Δ

@[reassoc]
theorem mapMono_plus_comm (T : ∀ j, K.X j ⟶ K.X (j + 1)) {Δ'' Δ : SimplexCategory} (m : Δ'' ⟶ Δ) [Mono m]
    (hm : ¬ Isδ₀ m) :
    T Δ.len ≫ Γ₀.Obj.Termwise.mapMono K (plus m) = Γ₀.Obj.Termwise.mapMono K m ≫ T Δ''.len := by
  by_cases h : Δ = Δ''
  · subst h
    obtain rfl := SimplexCategory.eq_id_of_mono m
    rw [mapMono_self, Γ₀.Obj.Termwise.mapMono_id, Category.comp_id, Category.id_comp]
  · rw [Γ₀.Obj.Termwise.mapMono_eq_zero K m h hm, Γ₀.Obj.Termwise.mapMono_eq_zero K (plus m),
      Limits.comp_zero, Limits.zero_comp]
    · intro h'
      apply h
      ext
      have := congrArg SimplexCategory.len h'
      simpa using this
    · intro h'
      exact h'.2 (plus_zero m)

@[reassoc]
theorem mapMono_comm_D (D : ∀ j, K.X j ⟶ K.X j) {Δ'' Δ : SimplexCategory} (m : Δ'' ⟶ Δ) [Mono m]
    (hm : ¬ Isδ₀ m) :
    D Δ.len ≫ Γ₀.Obj.Termwise.mapMono K m = Γ₀.Obj.Termwise.mapMono K m ≫ D Δ''.len := by
  by_cases h : Δ = Δ''
  · subst h
    obtain rfl := SimplexCategory.eq_id_of_mono m
    rw [Γ₀.Obj.Termwise.mapMono_id, Category.comp_id, Category.id_comp]
  · rw [Γ₀.Obj.Termwise.mapMono_eq_zero K m h hm, Limits.comp_zero, Limits.zero_comp]

theorem SContr.d_D (c : SContr K) (j : ℕ) : K.d (j + 1) j ≫ c.D j = 0 := by
  cases j with
  | zero => rw [c.D_zero, Limits.comp_zero]
  | succ j => rw [c.D_succ, ← Category.assoc, HomologicalComplex.d_comp_d, Limits.zero_comp]

theorem SContr.inj_e_delta_succ_succ (c : SContr K) (n : ℕ) (i : Fin (n + 1))
    (A : SimplicialObject.Splitting.IndexSet (op ⦋n + 1⦌)) :
    inj K A ≫ c.e (n + 1) ≫ (Γ₀.obj K).δ i.succ.succ = inj K A ≫ (Γ₀.obj K).δ i.succ ≫ c.e n := by
  have hσδ : (Γ₀.obj K).σ 0 ≫ (Γ₀.obj K).δ i.succ.succ = (Γ₀.obj K).δ i.succ ≫ (Γ₀.obj K).σ 0 := by
    have := (Γ₀.obj K).δ_comp_σ_of_gt (i := i.succ) (j := (0 : Fin (n + 1)))
      (by rw [Fin.castSucc_zero]; exact Fin.succ_pos _)
    simpa using this
  let θ : op ⦋n + 1⦌ ⟶ op ⦋n⦌ := (δ i.succ).op
  have h1 : inj K A ≫ (Γ₀.obj K).δ i.succ =
      Γ₀.Obj.Termwise.mapMono K (image.ι (θ.unop ≫ A.e)) ≫ inj K (A.pull θ) :=
    Γ₀.Obj.map_on_summand' K A θ
  haveI : Epi (A.pull θ).e := (A.pull θ).2.2
  haveI : Epi (plus (A.pull θ).e) := epi_plus _
  have fac2 : plus (A.pull θ).e ≫ plus (image.ι (θ.unop ≫ A.e)) = (δ i.succ.succ).op.unop ≫ (plusIdx A).e :=
    ((plus_comp _ _).symm.trans ((congrArg plus (A.fac_pull θ)).trans (plus_comp _ _))).trans
      (congrArg (· ≫ plus A.e) (plus_δ i.succ))
  have h2 : inj K (plusIdx A) ≫ (Γ₀.obj K).δ i.succ.succ =
      Γ₀.Obj.Termwise.mapMono K (plus (image.ι (θ.unop ≫ A.e))) ≫ inj K (plusIdx (A.pull θ)) :=
    @Γ₀.Obj.map_on_summand _ _ _ K _ _ _ (plusIdx A) (δ i.succ.succ).op _ _ _ (epi_plus _) (mono_plus _) fac2
  have hm : ¬ Isδ₀ (image.ι (θ.unop ≫ A.e)) := by
    intro h
    apply h.2
    have h0 := congrArg (fun f => f.toOrderHom 0) (A.fac_pull θ)
    change (image.ι (θ.unop ≫ A.e)).toOrderHom ((A.pull θ).e.toOrderHom 0) =
      A.e.toOrderHom (θ.unop.toOrderHom 0) at h0
    rw [epi_apply_zero (A.pull θ).e] at h0
    rw [h0]
    change A.e.toOrderHom ((δ i.succ).toOrderHom 0) = 0
    have h0 : (δ i.succ).toOrderHom 0 = 0 := by
      simp [δ, Fin.succAbove, Fin.lt_def]
    rw [h0, epi_apply_zero]
  have L : inj K A ≫ c.e (n + 1) ≫ (Γ₀.obj K).δ i.succ.succ =
      c.t _ ≫ Γ₀.Obj.Termwise.mapMono K (plus (image.ι (θ.unop ≫ A.e))) ≫ inj K (plusIdx (A.pull θ)) +
      c.D _ ≫ Γ₀.Obj.Termwise.mapMono K (image.ι (θ.unop ≫ A.e)) ≫ inj K (A.pull θ) ≫ (Γ₀.obj K).σ 0 := by
    rw [SContr.e, Preadditive.add_comp, Preadditive.comp_add, inj_J_assoc, Category.assoc, inj_comp_summandwiseEnd_assoc, h2,
      hσδ, reassoc_of% h1]
  have R : inj K A ≫ (Γ₀.obj K).δ i.succ ≫ c.e n =
      Γ₀.Obj.Termwise.mapMono K (image.ι (θ.unop ≫ A.e)) ≫ c.t _ ≫ inj K (plusIdx (A.pull θ)) +
      Γ₀.Obj.Termwise.mapMono K (image.ι (θ.unop ≫ A.e)) ≫ c.D _ ≫ inj K (A.pull θ) ≫ (Γ₀.obj K).σ 0 := by
    rw [SContr.e, Preadditive.comp_add, Preadditive.comp_add, reassoc_of% h1, reassoc_of% h1]
    congr 1
    · exact congrArg (fun x => Γ₀.Obj.Termwise.mapMono K (image.ι (θ.unop ≫ A.e)) ≫ x) (inj_J c.t (A.pull θ))
    · exact congrArg (fun x => Γ₀.Obj.Termwise.mapMono K (image.ι (θ.unop ≫ A.e)) ≫ x)
        (inj_comp_summandwiseEnd_assoc c.D (A.pull θ) _)
  rw [L, R]
  congr 1
  · exact mapMono_plus_comm_assoc c.t _ hm _
  · exact mapMono_comm_D_assoc c.D _ hm _

end ExtraDeg2

section ExtraDeg3
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C] {K : ChainComplex C ℕ}

theorem SContr.e_δ_one (c : SContr K) (n : ℕ) (A : SimplicialObject.Splitting.IndexSet (op ⦋n + 1⦌)) :
    inj K A ≫ c.e (n + 1) ≫ (Γ₀.obj K).δ (0 : Fin (n + 2)).succ = inj K A ≫ (Γ₀.obj K).δ 0 ≫ c.e n := by
  have hσδ : (Γ₀.obj K).σ (0 : Fin (n + 2)) ≫ (Γ₀.obj K).δ (0 : Fin (n + 2)).succ = 𝟙 _ :=
    (Γ₀.obj K).δ_comp_σ_succ (i := 0)
  rw [SContr.e, Preadditive.add_comp, Preadditive.comp_add, inj_J_assoc, Category.assoc, inj_comp_summandwiseEnd_assoc, hσδ,
    Category.comp_id]
  rcases A with ⟨Δ', α, hα⟩
  induction Δ' using Opposite.rec with | op Δa => ?_
  by_cases h1 : α.toOrderHom 1 = 0
  · have hsurj : Function.Surjective (δ (0 : Fin (n + 2)) ≫ α).toOrderHom := by
      intro y
      obtain ⟨x, hx⟩ := SimplexCategory.epi_iff_surjective.mp hα y
      induction x using Fin.cases with
      | zero =>
        have hδ01 : (δ (0 : Fin (n + 2))).toOrderHom 0 = 1 := by ext; simp [δ, Fin.succAbove]
        refine ⟨0, ?_⟩
        rw [← hx, epi_apply_zero α]
        change α.toOrderHom ((δ (0 : Fin (n + 2))).toOrderHom 0) = 0
        rw [hδ01, h1]
      | succ x => exact ⟨x, by rw [← hx]; rfl⟩
    haveI : Epi (δ (0 : Fin (n + 2)) ≫ α) := SimplexCategory.epi_iff_surjective.mpr hsurj
    have fac0 : (δ 0 ≫ α) ≫ 𝟙 Δa = (δ (0 : Fin (n + 2))).op.unop ≫ α := Category.comp_id _
    have hA0 : inj K ⟨op Δa, α, hα⟩ ≫ (Γ₀.obj K).δ 0 =
        inj K (SimplicialObject.Splitting.IndexSet.mk (δ (0 : Fin (n + 2)) ≫ α)) := by
      refine (Γ₀.Obj.map_on_summand K ⟨op Δa, α, hα⟩ (δ (0 : Fin (n + 2))).op fac0).trans ?_
      rw [Γ₀.Obj.Termwise.mapMono_id, Category.id_comp]
    have fac1 : plus (δ (0 : Fin (n + 2)) ≫ α) ≫ plus (𝟙 Δa) = (δ (0 : Fin (n + 2)).succ).op.unop ≫ plus α := by
      rw [plus_id, Category.comp_id, plus_comp, plus_δ]; rfl
    have hA1 : inj K (plusIdx ⟨op Δa, α, hα⟩) ≫ (Γ₀.obj K).δ (0 : Fin (n + 2)).succ =
        inj K (plusIdx (SimplicialObject.Splitting.IndexSet.mk (δ (0 : Fin (n + 2)) ≫ α))) := by
      refine (@Γ₀.Obj.map_on_summand _ _ _ K _ _ _ (plusIdx ⟨op Δa, α, hα⟩) (δ (0 : Fin (n + 2)).succ).op _ _ _
        (epi_plus _) (mono_plus _) fac1).trans ?_
      rw [mapMono_self, Category.id_comp]
      rfl
    have hσ : inj K (SimplicialObject.Splitting.IndexSet.mk (δ (0 : Fin (n + 2)) ≫ α)) ≫ (Γ₀.obj K).σ 0 =
        inj K ⟨op Δa, α, hα⟩ := by
      rw [inj_σ]
      congr 1
      refine SimplicialObject.Splitting.IndexSet.ext _ _ rfl ?_
      simp only [eqToHom_refl, Category.comp_id]
      change σ 0 ≫ δ 0 ≫ α = α
      ext1; ext x
      induction x using Fin.cases with
      | zero =>
        change ((α.toOrderHom 1 : Fin _) : ℕ) = (α.toOrderHom 0 : ℕ)
        rw [h1, epi_apply_zero α]
      | succ x => rfl
    rw [hA1, reassoc_of% hA0, SContr.e, Preadditive.comp_add, inj_J, inj_comp_summandwiseEnd_assoc, hσ]
    rfl
  · have hpos : 0 < Δa.len := by
      by_contra h
      apply h1
      apply Fin.ext
      have := (α.toOrderHom 1).isLt
      change _ < Δa.len + 1 at this
      simp only [Fin.val_zero]
      omega
    obtain ⟨j', hj'⟩ : ∃ j', Δa.len = j' + 1 := ⟨Δa.len - 1, by omega⟩
    obtain rfl : Δa = ⦋j' + 1⦌ := SimplexCategory.ext hj'
    have hne : ∀ t : Fin (n + 1), α.toOrderHom t.succ ≠ 0 := by
      intro t h
      apply h1
      apply le_antisymm _ (Fin.zero_le _)
      rw [← h]
      exact α.toOrderHom.monotone (by simp [Fin.le_def])
    let αOH : Fin (n + 1) →o Fin (j' + 1) :=
      ⟨fun t => (α.toOrderHom t.succ).pred (hne t), by
        intro x y hxy
        rw [Fin.pred_le_pred_iff]
        exact α.toOrderHom.monotone (Fin.succ_le_succ_iff.mpr hxy)⟩
    obtain ⟨α', rfl⟩ : ∃ α' : ⦋n⦌ ⟶ ⦋j'⦌, α = plus α' := by
      refine ⟨SimplexCategory.mkHom αOH, ?_⟩
      ext1; ext x
      induction x using Fin.cases with
      | zero => rw [epi_apply_zero α]; rfl
      | succ x =>
        change ((α.toOrderHom x.succ : Fin _) : ℕ) = (((α.toOrderHom x.succ).pred (hne x)).succ : ℕ)
        rw [Fin.succ_pred]
    haveI : Epi α' := by
      rw [SimplexCategory.epi_iff_surjective]
      intro y
      obtain ⟨x, hx⟩ := SimplexCategory.epi_iff_surjective.mp hα y.succ
      induction x using Fin.cases with
      | zero => exact absurd hx (by rw [plus_zero]; exact (Fin.succ_ne_zero y).symm)
      | succ x => exact ⟨x, Fin.succ_injective _ (by rw [← hx]; rfl)⟩
    have fac0 : α' ≫ (δ 0 : ⦋j'⦌ ⟶ ⦋j' + 1⦌) = (δ (0 : Fin (n + 2))).op.unop ≫ plus α' :=
      (δ_zero_comp_plus α').symm
    have hA0 : inj K ⟨op ⦋j' + 1⦌, plus α', hα⟩ ≫ (Γ₀.obj K).δ 0 =
        K.d (j' + 1) j' ≫ inj K (SimplicialObject.Splitting.IndexSet.mk α') := by
      refine (Γ₀.Obj.map_on_summand K ⟨op ⦋j' + 1⦌, plus α', hα⟩ (δ (0 : Fin (n + 2))).op fac0).trans ?_
      rw [Γ₀.Obj.Termwise.mapMono_δ₀]
    have fac1 : plus α' ≫ (δ 1 : ⦋j' + 1⦌ ⟶ ⦋j' + 2⦌) =
        (δ (0 : Fin (n + 2)).succ).op.unop ≫ plus (plus α') := by
      change _ = δ (0 : Fin (n + 2)).succ ≫ plus (plus α')
      rw [← plus_δ, ← plus_comp, δ_zero_comp_plus, plus_comp, plus_δ]
      rfl
    have hA1 : inj K (plusIdx ⟨op ⦋j' + 1⦌, plus α', hα⟩) ≫ (Γ₀.obj K).δ (0 : Fin (n + 2)).succ = 0 := by
      refine (@Γ₀.Obj.map_on_summand _ _ _ K _ _ _ (plusIdx ⟨op ⦋j' + 1⦌, plus α', hα⟩)
        (δ (0 : Fin (n + 2)).succ).op _ _ _ (epi_plus _) inferInstance fac1).trans ?_
      rw [Γ₀.Obj.Termwise.mapMono_eq_zero K, Limits.zero_comp]
      · intro h
        have := congrArg SimplexCategory.len h
        simp at this
      · rw [Isδ₀.iff]; exact Fin.one_pos.ne'
    rw [hA1, Limits.comp_zero, zero_add, reassoc_of% hA0, SContr.e, Preadditive.comp_add,
      Preadditive.comp_add, inj_J, inj_comp_summandwiseEnd_assoc]
    change c.D (j' + 1) ≫ _ = K.d (j' + 1) j' ≫ c.t j' ≫ _ + K.d (j' + 1) j' ≫ c.D j' ≫ _
    rw [reassoc_of% (c.d_D j'), Limits.zero_comp, add_zero, c.D_succ, Category.assoc]
    rfl

theorem SContr.e_δ_succ (c : SContr K) (n : ℕ) (i : Fin (n + 2)) :
    c.e (n + 1) ≫ (Γ₀.obj K).δ i.succ = (Γ₀.obj K).δ i ≫ c.e n := by
  apply hom_ext_inj
  intro A
  induction i using Fin.cases with
  | zero => exact c.e_δ_one n A
  | succ i => exact c.inj_e_delta_succ_succ n i A

def SContr.zeroExtraDeg (c : SContr K) : ZeroExtraDeg (Γ₀.obj K) where
  e := c.e
  e_δ_zero := c.e_δ_zero
  e_zero_δ_one := c.e_zero_δ_one
  e_δ_succ := c.e_δ_succ
  e_σ_zero := c.e_σ_zero
  e_σ_succ := c.e_σ_succ

end ExtraDeg3

section Cone
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]

attribute [local instance] HasBinaryBiproducts.of_hasBinaryCoproducts

variable (K : ChainComplex C ℕ)

abbrev identityConeTerm (n : ℕ) : C :=
  match n with
  | 0 => K.X 0
  | m + 1 => K.X (m + 1) ⊞ K.X m

def identityConeDifferential (n : ℕ) : identityConeTerm K (n + 1) ⟶ identityConeTerm K n :=
  match n with
  | 0 => biprod.desc (K.d 1 0) (𝟙 _)
  | m + 1 => biprod.lift (biprod.desc (K.d (m + 2) (m + 1)) (𝟙 _)) (biprod.snd ≫ (-K.d (m + 1) m))

theorem identityConeDifferential_comp_eq_zero (n : ℕ) : identityConeDifferential K (n + 1) ≫ identityConeDifferential K n = 0 := by
  cases n with
  | zero =>
    apply biprod.hom_ext'
    · simp [identityConeDifferential]
    · simp [identityConeDifferential]
  | succ m =>
    apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp [identityConeDifferential]
    · apply biprod.hom_ext <;> simp [identityConeDifferential]

def cone : ChainComplex C ℕ := ChainComplex.of (identityConeTerm K) (identityConeDifferential K) (identityConeDifferential_comp_eq_zero K)

theorem cone_d (n : ℕ) : (cone K).d (n + 1) n = identityConeDifferential K n := by
  simp [cone]

def identityConeContraction (n : ℕ) : (cone K).X n ⟶ (cone K).X (n + 1) :=
  match n with
  | 0 => (biprod.inr : K.X 0 ⟶ K.X 1 ⊞ K.X 0)
  | m + 1 => (biprod.fst ≫ biprod.inr : K.X (m + 1) ⊞ K.X m ⟶ K.X (m + 2) ⊞ K.X (m + 1))

def coneSContr : SContr (cone K) where
  t := identityConeContraction K
  D j := match j with
    | 0 => 0
    | m + 1 => (cone K).d (m + 1) m ≫ identityConeContraction K m
  comm j := by
    cases j with
    | zero =>
      rw [cone_d]
      simp [identityConeContraction, identityConeDifferential]
      rfl
    | succ m =>
      show identityConeContraction K (m + 1) ≫ (cone K).d (m + 2) (m + 1) + (cone K).d (m + 1) m ≫ identityConeContraction K m = 𝟙 (identityConeTerm K (m + 1))
      rw [cone_d, cone_d]
      cases m with
      | zero =>
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp [identityConeContraction, identityConeDifferential]
        · apply biprod.hom_ext <;> simp [identityConeContraction, identityConeDifferential]
      | succ m =>
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp [identityConeContraction, identityConeDifferential]
        · apply biprod.hom_ext <;> simp [identityConeContraction, identityConeDifferential]
  D_zero := rfl
  D_succ j := rfl
  tt j := by
    cases j with
    | zero => simp [identityConeContraction]
    | succ m => simp [identityConeContraction]
  tD j := by
    show identityConeContraction K j ≫ (cone K).d (j + 1) j ≫ identityConeContraction K j = identityConeContraction K j
    rw [cone_d]
    cases j with
    | zero =>
      simp [identityConeContraction, identityConeDifferential]
      exact Category.id_comp _
    | succ m =>
      apply biprod.hom_ext'
      · apply biprod.hom_ext <;> simp [identityConeContraction, identityConeDifferential]
      · apply biprod.hom_ext <;> simp [identityConeContraction, identityConeDifferential]
  CompEqZero j := by
    cases j with
    | zero => exact Limits.zero_comp
    | succ m =>
      show ((cone K).d (m + 1) m ≫ identityConeContraction K m) ≫ identityConeContraction K (m + 1) = 0
      rw [Category.assoc]
      cases m with
      | zero => simp [identityConeContraction]
      | succ m => simp [identityConeContraction]
  DD j := by
    cases j with
    | zero => exact Limits.zero_comp
    | succ m =>
      show ((cone K).d (m + 1) m ≫ identityConeContraction K m) ≫ ((cone K).d (m + 1) m ≫ identityConeContraction K m) =
        (cone K).d (m + 1) m ≫ identityConeContraction K m
      rw [cone_d]
      cases m with
      | zero =>
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp [identityConeContraction, identityConeDifferential] <;> exact Category.comp_id _
        · apply biprod.hom_ext <;> simp [identityConeContraction, identityConeDifferential] <;> exact Category.comp_id _
      | succ m =>
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp [identityConeContraction, identityConeDifferential]
        · apply biprod.hom_ext <;> simp [identityConeContraction, identityConeDifferential]

end Cone

section Final
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]

attribute [local instance] HasBinaryBiproducts.of_hasBinaryCoproducts

def castSimplicialHomotopy {X Y : SimplicialObject C} {f g f' g' : X ⟶ Y} (H : SimplicialObject.Homotopy f g) (hf : f = f')
    (hg : g = g') : SimplicialObject.Homotopy f' g' := by
  subst hf; subst hg; exact H

def homOf (P Q : ChainComplex C ℕ) (f : ∀ n, P.X n ⟶ Q.X n)
    (h : ∀ n, f (n + 1) ≫ Q.d (n + 1) n = P.d (n + 1) n ≫ f n) : P ⟶ Q where
  f := f
  comm' := by
    rintro i j (rfl : j + 1 = i)
    exact h j

variable (K : ChainComplex C ℕ) {L : ChainComplex C ℕ}

def coneIncl : K ⟶ cone K :=
  homOf K (cone K) (fun n => match n with
      | 0 => (𝟙 (K.X 0) : K.X 0 ⟶ identityConeTerm K 0)
      | m + 1 => (biprod.inl : K.X (m + 1) ⟶ identityConeTerm K (m + 1))) (by
    intro n
    rw [cone_d]
    cases n with
    | zero => simp [identityConeDifferential]
    | succ m => apply biprod.hom_ext <;> simp [identityConeDifferential])

variable {K}

def conePsi (φ : K ⟶ L) (h : Homotopy φ 0) : cone K ⟶ L :=
  homOf (cone K) L (fun n => match n with
      | 0 => (φ.f 0 : identityConeTerm K 0 ⟶ L.X 0)
      | m + 1 => (biprod.desc (φ.f (m + 1)) (h.hom m (m + 1)) : identityConeTerm K (m + 1) ⟶ L.X (m + 1))) (by
    intro n
    rw [cone_d]
    cases n with
    | zero =>
      have h0 := h.comm 0
      rw [dNext_eq_zero _ _ (by simp), prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by simp)] at h0
      apply biprod.hom_ext'
      · simp [identityConeDifferential]
      · simp [identityConeDifferential, h0]
    | succ m =>
      have h1 := h.comm (m + 1)
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m by simp),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) by simp)] at h1
      apply biprod.hom_ext'
      · simp [identityConeDifferential]
      · simp [identityConeDifferential, h1])

theorem coneIncl_conePsi (φ : K ⟶ L) (h : Homotopy φ 0) : coneIncl K ≫ conePsi φ h = φ := by
  ext n
  cases n with
  | zero => exact Category.id_comp _
  | succ m => exact biprod.inl_desc _ _

theorem Γ₀_map_add {K L : ChainComplex C ℕ} (a b : K ⟶ L) :
    (Γ₀ : ChainComplex C ℕ ⥤ _).map (a + b) = (Γ₀ : ChainComplex C ℕ ⥤ _).map a + (Γ₀ : ChainComplex C ℕ ⥤ _).map b := by
  ext Δ : 2
  apply (Γ₀.splitting K).hom_ext'
  intro A
  simp only [NatTrans.app_add, Preadditive.comp_add]
  simp [Γ₀.splitting]

def gammaNullHomotopy (φ : K ⟶ L) (h : Homotopy φ 0) :
    SimplicialObject.Homotopy 0 ((Γ₀ : ChainComplex C ℕ ⥤ _).map φ) :=
  castSimplicialHomotopy (((coneSContr K).zeroExtraDeg.homotopy.precomp ((Γ₀ : ChainComplex C ℕ ⥤ _).map (coneIncl K))).postcomp
      ((Γ₀ : ChainComplex C ℕ ⥤ _).map (conePsi φ h)))
    (by simp)
    (by rw [Category.comp_id, ← Functor.map_comp, coneIncl_conePsi])

def gammaHomotopy {a b : K ⟶ L} (h : Homotopy a b) :
    SimplicialObject.Homotopy ((Γ₀ : ChainComplex C ℕ ⥤ _).map a) ((Γ₀ : ChainComplex C ℕ ⥤ _).map b) :=
  castSimplicialHomotopy (hAdd (gammaNullHomotopy (b - a) (Homotopy.equivSubZero h.symm))
      (SimplicialObject.Homotopy.refl ((Γ₀ : ChainComplex C ℕ ⥤ _).map a)))
    (zero_add _) (by rw [← Γ₀_map_add, sub_add_cancel])

end Final

end ArtinAllFieldsProofs.DoldKanSimplicialTraces.GammaHomotopy₂

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces
open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.DoldKan

universe v u

def gammaHomotopy {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]
    {K L : ChainComplex C ℕ} {a b : K ⟶ L} (h : Homotopy a b) :
    SimplicialObject.Homotopy ((Γ₀ : ChainComplex C ℕ ⥤ SimplicialObject C).map a)
      ((Γ₀ : ChainComplex C ℕ ⥤ SimplicialObject C).map b) :=
  GammaHomotopy₂.gammaHomotopy h

end ArtinAllFieldsProofs.DoldKanSimplicialTraces
