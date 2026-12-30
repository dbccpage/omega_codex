import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open Ch
section
variable {p N n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}

def Oper.lin (T : Oper N R X S) (π : Submodule R (GA K N → W)) (A) : Module.End R (X.sys (coef S (cong p K N) π) A).Ch :=
  Classical.epsilon fun F => IsHom 0 F ∧ T.on π A = IsDifferentialGraded.toHom _ _ F

variable (X S) in
def HasCen (π : Submodule R (GA K N → W)) (𝒵 : Set ((Af K)ˣ × R)) : Prop :=
  ∀ z ∈ 𝒵, ∀ f ∈ π, ∀ a, z.2 • f (a * part S (X.nat (diag fun _ => z.1))) = f a

def Oper.HasBd (b : Bool) (𝒵₁ 𝒵₂ : Set ((Af K)ˣ × R)) (T : Oper (n + n') R X S) (len : ℕ) (T₁ : ℕ → Oper n R X S) (T₂ : ℕ → Oper n' R X S) : Prop :=
  ∀ (A W W₁ W₂ : Type) [CommRing A] [Algebra ℤ_[p] A] [AddCommGroup W] [Module A W] [AddCommGroup W₁] [Module A W₁] [AddCommGroup W₂] [Module A W₂] (φ : R →+* A)
    (π : Submodule A (GA K (n + n') → W)) σ (μ : W₁ →ₗ[A] W₂ →ₗ[A] W) (π₀ π₁ : Submodule A (GA K n → W₁)) (π₂ : Submodule A (GA K n' → W₂))
    (tw : (GA K n → W₁) → GA K n → W₁), Face.IsStep X S π σ → Face.IsProd p S σ μ π₁ π₂ → tw = X.twist (fun z => (eps p .univ A z : A) ^ n') →
    Set.BijOn tw (coef S (cong p K n) π₁) (coef S (cong p K n) π₀) → HasCen X S π₀ (Prod.map id φ '' 𝒵₁) → HasCen X S π₂ (Prod.map id φ '' 𝒵₂) →
    let e := ((Face.low X S π₁).map (Face.low X S π₀) id tw).rTensor (Face.low X S π₂).Ch ∘ₗ Face.endMap X S b π σ μ π₁ π₂ {b}
    let i := (Face.ends X S π {b}).map (Face.high X S π {b}) id id
    ∀ F, i ∘ₗ F = (T.push φ S).lin π _ ∘ₗ i → Htpy A (-(deg K * (n * n') : ℕ)) (e ∘ₗ F)
      ((∑ a ∈ Finset.range len, TensorProduct.map (((T₁ a).push φ S).lin π₀ ∅) (((T₂ a).push φ S).lin π₂ ∅)) ∘ₗ e)

variable (n n' R X S) in
abbrev BdVal := ℕ × (ℕ → Oper n R X S) × (ℕ → Oper n' R X S)

variable (X S) in
inductive Face.IsStdProd : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂],
    Submodule R (Face.LeviGroup n n' (Af K) → W) → (W₁ →ₗ[R] W₂ →ₗ[R] W) → Submodule R (GA K n → W₁) → Submodule R (GA K n' → W₂) → Prop
  | left (τ : Submodule R (GA K n → W)) {δ : Fin n' → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) :
    Face.IsStdProd (Face.pair τ (X.principalSeriesAt W S δ)) (LinearMap.lsmul R W).flip τ (X.principalSeriesAt R S δ)
  | right {δ : Fin n → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) (τ : Submodule R (GA K n' → W)) :
    Face.IsStdProd (Face.pair (X.principalSeriesAt W S δ) τ) (LinearMap.lsmul R W) (X.principalSeriesAt R S δ) τ

def Oper.HasBdLoc (b : Bool) (𝒵₁ 𝒵₂ : Set ((Af K)ˣ × R)) (T : Oper (n + n') R X S) (𝔉 : Filter (BdVal n n' R X S)) : Prop :=
  ∀ (A W W₁ W₂ : Type) [CommRing A] [Algebra ℤ_[p] A] [AddCommGroup W] [Module A W] [AddCommGroup W₁] [Module A W₁] [AddCommGroup W₂] [Module A W₂] (φ : R →+* A)
    (π : Submodule A (GA K (n + n') → W)) σ (μ : W₁ →ₗ[A] W₂ →ₗ[A] W) (π₀ π₁ : Submodule A (GA K n → W₁)) (π₂ : Submodule A (GA K n' → W₂))
    (tw : (GA K n → W₁) → GA K n → W₁), Face.IsStep X S π σ → Face.IsProd p S σ μ π₁ π₂ → Face.IsStdProd X S σ μ π₁ π₂ →
    tw = X.twist (fun z => (eps p .univ A z : A) ^ n') →
    Set.BijOn tw (coef S (cong p K n) π₁) (coef S (cong p K n) π₀) → HasCen X S π₀ (Prod.map id φ '' 𝒵₁) → HasCen X S π₂ (Prod.map id φ '' 𝒵₂) →
    let e := ((Face.low X S π₁).map (Face.low X S π₀) id tw).rTensor (Face.low X S π₂).Ch ∘ₗ Face.endMap X S b π σ μ π₁ π₂ {b}
    let i := (Face.ends X S π {b}).map (Face.high X S π {b}) id id
    ∀ F, i ∘ₗ F = (T.push φ S).lin π _ ∘ₗ i → ∃ G : Module.End A _, Htpy A (-(deg K * (n * n') : ℕ)) (e ∘ₗ F) (G ∘ₗ e) ∧ ∀ c, ∀ᶠ t in 𝔉,
      (∑ a ∈ Finset.range t.1, TensorProduct.map (((t.2.1 a).push φ S).lin π₀ ∅) (((t.2.2 a).push φ S).lin π₂ ∅)) c = G c

def Oper.HasBdAt (b : Bool) (δ : Fin (n + n') → (Af K)ˣ →* Rˣ) (δ₁ : Fin n → (Af K)ˣ →* Rˣ) (δ₂ : Fin n' → (Af K)ˣ →* Rˣ) (T : Oper (n + n') R X S) (len : ℕ)
    (T₁ : ℕ → Oper n R X S) (T₂ : ℕ → Oper n' R X S) : Prop :=
  let π₁ := X.principalSeriesAt R S fun i => eps p .univ R ^ n' * δ₁ i
  let π₂ := X.principalSeriesAt R S δ₂
  let e := ((Face.low X S π₁).map (Face.low X S (X.principalSeriesAt R S δ₁)) id (X.twist fun z => (eps p .univ R z : R) ^ n')).rTensor (Face.low X S π₂).Ch ∘ₗ
    Face.endMap X S b (X.principalSeriesAt R S δ) (Face.pair π₁ π₂) (LinearMap.lsmul R R).flip π₁ π₂ {b}
  let i := (Face.ends X S (X.principalSeriesAt R S δ) {b}).map (Face.high X S (X.principalSeriesAt R S δ) {b}) id id
  ∀ F, i ∘ₗ F = T.lin (X.principalSeriesAt R S δ) _ ∘ₗ i → Htpy R (-(deg K * (n * n') : ℕ)) (e ∘ₗ F)
    ((∑ a ∈ Finset.range len, TensorProduct.map ((T₁ a).lin (X.principalSeriesAt R S δ₁) ∅) ((T₂ a).lin π₂ ∅)) ∘ₗ e)
end

variable {p N M n n' : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

structure Datum.IsSum (y : Datum (n + n') A S) (y₁ : Datum n A S) (y₂ : Datum n' A S) : Prop where
  δ : y.δ = Fin.append y₁.δ y₂.δ
  nb : y.Numbered
  nb₁ : y₁.Numbered
  nb₂ : y₂.Numbered

namespace Num
variable (n n' S R) in
structure OperatorTensorSum where
  len : StageIndex₂ → ℕ
  fst : ℕ → D.Ops n S R
  snd : ℕ → D.Ops n' S R

variable {D} (t : D.OperatorTensorSum n n' S R)

def OperatorTensorSum.at_ (i : StageIndex₂) : BdVal n n' (R i.1) D.X (D.lev S i.2) := (t.len i, (t.fst · i), (t.snd · i))

def OperatorTensorSum.swap : D.OperatorTensorSum n' n S R := ⟨t.len, t.snd, t.fst⟩

def OperatorTensorSum.comb (c : ℕ → StageRingProduct R) : D.Ops n S R := fun i => ∑ a ∈ Finset.range (t.len i), c a i • t.fst a i

def OperatorTensorSum.pick (s : StageIndex₂ → ℕ) : D.Ops n' S R := fun i => t.snd (s i) i

def OperatorTensorSum.Expands {M₂ : Type*} [AddCommGroup M₂] [Module A M₂] (x : StageRingProduct R →+* A) (F₂ : D.Ops n' S R → M₂) {r : ℕ} (c : Fin r → ℕ → StageRingProduct R) (m : Fin r → M₂) : Prop :=
  ∀ s, F₂ (t.pick s) = ∑ k, x (fun i => c k (s i) i) • m k

def OperatorTensorSum.Sums {M₂ V : Type*} [AddCommGroup M₂] [Module A M₂] [AddCommGroup V] (x : StageRingProduct R →+* A) (F₂ : D.Ops n' S R → M₂) (β : D.Ops n S R → M₂ → V) (v : V) : Prop :=
  ∀ (r : ℕ) (c : Fin r → _) m, t.Expands x F₂ c m → v = ∑ k, β (t.comb (c k)) (m k)

variable (D R) in
abbrev CentralCharacters := ∀ i : StageIndex₂, Set ((Af D.K)ˣ × R i.1)

def OperatorTensorSum.IsBd (b : Bool) (𝒵₁ 𝒵₂ : D.CentralCharacters R) (T : D.Ops (n + n') S R) : Prop := ∀ᶠ i in StageUltrafilter₃, (T i).HasBd b (𝒵₁ i) (𝒵₂ i) (t.len i) (t.fst · i) (t.snd · i)

def OperatorTensorSum.IsBdAt (b : Bool) (y : Datum (n + n') (StageRingProduct R) S) (y₁ : Datum n (StageRingProduct R) S) (y₂ : Datum n' (StageRingProduct R) S) (T : D.Ops (n + n') S R) : Prop :=
  ∀ᶠ i in StageUltrafilter₃, (T i).HasBdAt b (D.stageCharacter₂ y i) (D.stageCharacter₂ y₁ i) (D.stageCharacter₂ y₂ i) (t.len i) (t.fst · i) (t.snd · i)

variable (D)

def ordinaryCentralChars (y : Datum N (StageRingProduct R) S) : D.CentralCharacters R := fun i => {z | HasCen D.X (D.lev S i.2) (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) {z}}

def blockCentralChars (y : Datum N (StageRingProduct R) S) (B : Blk N M D.K) (π : Tower M D.K R) : D.CentralCharacters R := fun i =>
  {z | ∀ k, HasCen D.X (D.lev S i.2) (indSub (parRel D.X (D.lev S i.2) (D.stageCharacter₂ y i) B) ((π i).X k)) {z}}

variable (n n' S) in
def faces (𝔈 : Set Bool) (m : ℕ) : Set (Pos D.K) := D.X.allow (D.lev S m) (Face.types n n' 𝔈)

abbrev _root_.ArtinAllFields.EF.Sh.hoAt {C : Type} [CommRing C] (g : A →+* C) := (ArtinAllFields.OperatorCalculus.tens g).cx ⋙ HomotopyCategory.quotient (ModuleCat.{0} C) (.up ℤ)

variable {Y Y' Y₁ Y₂ : ArtinAllFields.OperatorCalculus.Cx A} in
structure IsFaceOf (x : StageRingProduct R →+* A) (u : A) (res : Y ⟶ Y') (op : D.Ops (n + n') S R → (Y ⟶ Y)) (op₁ : D.Ops n S R → (Y₁ ⟶ Y₁))
    (op₂ : D.Ops n' S R → (Y₂ ⟶ Y₂)) (Bd : D.Ops (n + n') S R → D.OperatorTensorSum n n' S R → Prop) (e : (Y₁ ⊗ Y₂)⟦(deg D.K * (n * n') : ℤ)⟧ ⟶ Limits.kernel res) : Prop where
  split : ∀ k, IsSplitEpi (res.f k)
  cone : Betti u (CochainComplex.mappingCone e) 0
  betti : ∃ r, Betti u (Limits.kernel res) r
  bd : ∀ (C : Type) [CommRing C] (g : A →+* C), IsUnit (p * g u) → ∀ T (t : D.OperatorTensorSum n n' S R), Bd T t →
    ∃ f, f ≫ Limits.kernel.ι res = Limits.kernel.ι res ≫ op T ∧ ∃ (r : ℕ) (c : Fin r → ℕ → StageRingProduct R) (s : Fin r → StageIndex₂ → ℕ),
      t.Expands (g.comp x) (fun U => (hoAt g).map (op₂ U)) c (fun k => (hoAt g).map (op₂ (t.pick (s k)))) ∧
      ArtinAllFields.OperatorCalculus.Null g (e ≫ f - (∑ k, op₁ (t.comb (c k)) ⊗ₘ op₂ (t.pick (s k)))⟦(deg D.K * (n * n') : ℤ)⟧' ≫ e)

variable {Y Y' Y₁ Y₂ : ArtinAllFields.OperatorCalculus.Cx A} in
structure IsFace (x : StageRingProduct R →+* A) (u : A) (b : Bool) (res : Y ⟶ Y') (op : D.Ops (n + n') S R → (Y ⟶ Y)) (op₁ : D.Ops n S R → (Y₁ ⟶ Y₁))
    (op₂ : D.Ops n' S R → (Y₂ ⟶ Y₂)) (𝒵₁ 𝒵₂ : D.CentralCharacters R) (e : (Y₁ ⊗ Y₂)⟦(deg D.K * (n * n') : ℤ)⟧ ⟶ Limits.kernel res) : Prop
    extends IsFaceOf D x u res op op₁ op₂ (fun T t => t.IsBd b 𝒵₁ 𝒵₂ T) e where
  loc : ∀ (T : D.Ops (n + n') S R) (𝔉 : ∀ i : StageIndex₂, Filter (BdVal n n' (R i.1) D.X (D.lev S i.2))), (∀ᶠ i in StageUltrafilter₃, (T i).HasBdLoc b (𝒵₁ i) (𝒵₂ i) (𝔉 i)) →
    ∃ s : ∀ i : StageIndex₂, Set (BdVal n n' (R i.1) D.X (D.lev S i.2)), (∀ i, s i ∈ 𝔉 i) ∧
      D.IsFaceOf x u res op op₁ op₂ (fun T' t => T' = T ∧ ∀ᶠ i in StageUltrafilter₃, t.at_ i ∈ s i) e

end ArtinAllFields.EF.Sh.Num
