import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass

open NumberField Filter Topology RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Weil2
variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [Field E] [NumberField E] {p m : ℕ} [Fact p.Prime]

abbrev IdeleClass (E : Type) [Field E] [NumberField E] : Type := IdeleClassGroup (𝓞 E) E
def atPlace (v : Pl E) (x : (v.adicCompletion E)ˣ) : IdeleClass E := IdeleClassGroup.ofAdicCompletion (𝓞 E) E v x
def modulus (x : (Ad E)ˣ) : ℝ := (∏ w : InfinitePlace E, ‖x.val.1 w‖ ^ w.mult) * ∏ᶠ v : Pl E, ‖x.val.2 v‖
def Induces (f : E →+* N) (A : Ad E →+* Ad N) : Prop :=
  Continuous A ∧ (∀ a, A (algebraMap E (Ad E) a) = algebraMap N (Ad N) (f a)) ∧ A (1, 0) = (1, 0)
def IsCharacter (χ : IdeleClass E →ₜ* Circle) (π : CuspidalRep E) : Prop :=
  π.n = 1 ∧ (fun g => (χ (QuotientGroup.mk (GeneralLinearGroup.det g)) : ℂ)) ∈ π.vectors
def PlaceOf (t : E →+* PadicAlgCl p) (v : Pl E) : Prop := ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖t x‖ < 1
def FrobeniusAt (Q : Pl N) (σ : Gal(N/K)) : Prop := ∀ x : 𝓞 N, σ • x - x ^ Ideal.absNorm (Q.under (𝓞 K)).asIdeal ∈ Q.asIdeal

structure Candidate : Type 1 where
  W : Type
  [group : Group W]
  [topology : TopologicalSpace W]
  [isGroup : IsTopologicalGroup W]
  [separated : T2Space W]
  gal : W →ₜ* (Qbar ≃ₐ[ℚ] Qbar)
  artin {E : Type} [Field E] [NumberField E] : (E →+* Qbar) → W → IdeleClass E
attribute [instance] Candidate.group Candidate.topology Candidate.isGroup Candidate.separated

namespace Candidate
variable (F : Candidate)
def act (w : F.W) (i : E →+* Qbar) : E →+* Qbar := (F.gal w : Qbar →+* Qbar).comp i
def sub (i : E →+* Qbar) : Subgroup F.W := (⨅ x, MulAction.stabilizer (Qbar ≃ₐ[ℚ] Qbar) (i x)).comap F.gal.toMonoidHom
def Over (i : N →+* Qbar) (w : F.W) (σ : Gal(N/K)) : Prop := ∀ x, i (σ x) = F.gal w (i x)
def Kills (i : E →+* Qbar) (w : F.W) : Prop := w ∈ F.sub i ∧ F.artin i w = 1
def height (w : F.W) : ℝ := -Real.log (modulus (F.artin (algebraMap ℚ Qbar) w).out)
structure Abelianises (i : E →+* Qbar) : Prop where
  mul : ∀ w ∈ F.sub i, ∀ w' ∈ F.sub i, F.artin i (w * w') = F.artin i w * F.artin i w'
  proper : IsProperMap fun w : F.sub i => F.artin i w
  onto : ∀ c, ∃ w ∈ F.sub i, F.artin i w = c
  ker : ∀ w, F.Kills i w ↔ w ∈ (⁅F.sub i, F.sub i⁆ : Subgroup F.W).topologicalClosure
  move : ∀ y, ∀ w ∈ F.sub i, F.artin (F.act y i) (y * w * y⁻¹) = F.artin i w
variable (K) in
def ArtinLaw (i : N →+* Qbar) (Q : Pl N) : Prop := ∀ w (σ : Gal(N/K)) ϖ, Unif (Q.under (𝓞 K)) ϖ → F.Over i w σ →
  F.artin (i.comp (algebraMap K N)) w = atPlace (Q.under (𝓞 K)) ϖ → FrobeniusAt Q σ
structure IsWeil : Prop where
  onto : Function.Surjective F.gal
  abelian (E : Type) [Field E] [NumberField E] (i : E →+* Qbar) : F.Abelianises i
  law (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (i : N →+* Qbar) :
    (∀ σ τ : Gal(N/K), σ * τ = τ * σ) → ∀ᶠ Q : Pl N in cofinite, F.ArtinLaw K i Q
  transfer (E N : Type) [Field E] [NumberField E] [Field N] [NumberField N] (f : E →+* N) (A : Ad E →+* Ad N) (i : N →+* Qbar) (y : (N →+* Qbar) → F.W) :
    Induces f A → (∀ j, F.act (y j) i = j) → ∀ w ∈ F.sub (i.comp f), ∀ x : (Ad E)ˣ, F.artin (i.comp f) w = QuotientGroup.mk x →
      QuotientGroup.mk (Units.map (A : Ad E →* Ad N) x) = ∏ j : N →+* Qbar with j.comp f = i.comp f, F.artin i ((y (F.act w j))⁻¹ * w * y j)
  limit : ∀ w, (∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar), F.Kills i w) → w = 1
def Keeps (F' : Candidate) (θ : F.W → F'.W) : Prop :=
  (∀ w, F'.gal (θ w) = F.gal w) ∧ ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar), ∀ w ∈ F.sub i, F'.artin i (θ w) = F.artin i w
def IsLocal (e : Qbar →+* PadicAlgCl p) (c : ℝ) (w : F.W) : Prop := ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar) (v : Pl E), w ∈ F.sub i → PlaceOf (e.comp i) v →
  ∃ x : (v.adicCompletion E)ˣ, F.artin i w = atPlace v x ∧ ‖x.val‖ = c⁻¹
structure AtPrime (e : Qbar →+* PadicAlgCl p) (l : WeilDeligne p →ₜ* F.W) : Prop where
  gal (g x) : e (F.gal (l g) x) = g.1.val.1 (e x)
  classes (E : Type) [Field E] [NumberField E] (i : E →+* Qbar) (v : Pl E) (d : ℕ) (c) : PlaceOf (e.comp i) v →
    ((∃ g, l g ∈ F.sub i ∧ g.1.val.2.toAdd = d ∧ F.artin i (l g) = c) ↔ ∃ x : (v.adicCompletion E)ˣ, c = atPlace v x ∧ ‖x.val‖ = ((p : ℝ) ^ d)⁻¹)
def Gives {i : K →+* Qbar} (r : UnitaryRep (F.sub i) m) (P : Isobaric K) : Prop := P.rank = m ∧ ∀ (p : ℕ) [Fact p.Prime] (e : Qbar →+* PadicAlgCl p) (v : Pl K) (w : F.sub i),
  PlaceOf (e.comp i) v → F.IsLocal e (q v) w → ∀ b, Satake P v b ↔ b = unitaryMatrixEigenvalues (r w) ∧ ∀ u : F.sub i, F.IsLocal e 1 u → r u = 1
def Matches (L : Langlands) (z : L.Z) (w : F.W) : Prop := F.gal w = L.gal z ∧ ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar) (χ : IdeleClass E →ₜ* Circle) (π : CuspidalRep E),
  IsCharacter χ π → w ∈ F.sub i → (χ (F.artin i w) : ℂ) = L.χ i {π} z
structure IsQuotient (L : Langlands) (θ : L.Z →ₜ* F.W) : Prop where
  onto : Function.Surjective θ
  proper : IsProperMap θ
  ker (z) : θ z = 1 ↔ ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar), z ∈ (⁅L.sub i, L.sub i⁆ : Subgroup L.Z).topologicalClosure
  characters (z) : F.Matches L z (θ z)
  finite (p : ℕ) [Fact p.Prime] : F.AtPrime (L.padic p) (θ.comp (L.fin p))
  infinite (w) : F.height (θ (L.inf w)) = logNorm w
end Candidate

variable (K N) in
structure Datum : Type 1 where
  ι : Type
  [finite : Fintype ι]
  E : ι → Type
  [field : ∀ k, Field (E k)]
  [numberField : ∀ k, NumberField (E k)]
  X : ι → Type
  [finiteX : ∀ k, Fintype (X k)]
  [action : ∀ k, MulAction Gal(N/K) (X k)]
  em : ∀ k, X k → E k →+* N
  equivariant : ∀ k (σ : Gal(N/K)) x y, em k (σ • x) y = σ (em k x y)
  P : ∀ k, Isobaric (E k)
  d : ι → ℕ
  rank : ∀ k, (P k).rank = d k
attribute [instance] Datum.finite Datum.field Datum.numberField Datum.finiteX Datum.action

def below (φ : E →+* N) (Q : Pl N) : Pl E := letI := φ.toAlgebra; Q.under (𝓞 E)

namespace Datum
variable (D : Datum K N)
abbrev Hat : Type := ∀ k, D.X k → ComplexUnitaryGroup₂ (D.d k)
def shift : Gal(N/K) →* MulAut D.Hat where
  toFun σ := ⟨⟨fun U k x => U k (σ⁻¹ • x), fun U k x => U k (σ • x), fun U => by simp, fun U => by simp⟩, fun _ _ => rfl⟩
  map_one' := MulEquiv.ext fun U => funext₂ fun k x => by simp
  map_mul' σ τ := MulEquiv.ext fun U => funext₂ fun k x => by simp [mul_smul]
abbrev GaloisForm : Type := D.Hat ⋊[D.shift] Gal(N/K)
def Unramified (Q : Pl N) : Prop := ∀ k x, (D.P k).conductor (below (D.em k x) Q) = 0
def weilForm (F : Candidate) (i : N →+* Qbar) : Subgroup (D.GaloisForm × F.W) where
  carrier := {G | F.Over i G.2 G.1.right}
  one_mem' x := by simp
  mul_mem' {G G'} h h' x := by simp [h _, h' x]
  inv_mem' {G} h x := (F.gal G.2).injective (by rw [← h _]; simp)
instance (F : Candidate) (i : N →+* Qbar) : TopologicalSpace (D.weilForm F i) := .induced (fun G => (G.1.1.left, G.1.2)) inferInstance
variable {D} {F : Candidate} {i : N →+* Qbar}
def cycle (G : D.weilForm F i) (k : D.ι) (x : D.X k) (j : ℕ) : ℂ := ((G.1.1 ^ j).left k x).val.trace
def IsSatake (e : Qbar →+* PadicAlgCl p) (Q : Pl N) (G : D.weilForm F i) : Prop :=
  PlaceOf (e.comp i) Q ∧ D.Unramified Q ∧ FrobeniusAt Q G.1.1.right ∧ F.IsLocal e (q (Q.under (𝓞 K))) G.1.2 ∧ ∀ k (x : D.X k) (j n : ℕ), G.1.1.right ^ j • x = x →
    q (Q.under (𝓞 K)) ^ j = q (below (D.em k x) Q) ^ n → cycle G k x j = powerSum n ((D.P k).roots (below (D.em k x) Q))
def IsInertia (e : Qbar →+* PadicAlgCl p) (G : D.weilForm F i) : Prop := G.1.1.left = 1 ∧ F.IsLocal e 1 G.1.2
def SatakeOf (r : D.weilForm F i → Matrix (Fin m) (Fin m) ℂ) (S : Pl K → Multiset ℂ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : Qbar →+* PadicAlgCl p) Q G, IsSatake e Q G → ∀ b, S (Q.under (𝓞 K)) b ↔ b = (r G).charpoly.roots ∧ ∀ J, IsInertia e J → r J = 1
def IsLift (r : UnitaryRep (D.weilForm F i) m) (Y : Isobaric K) : Prop := Y.rank = m ∧ SatakeOf (fun G => (r G).val) (Satake Y)
def Value (L : Langlands) (z : L.Z) (G : D.weilForm F i) : Prop := F.Matches L z G.1.2 ∧
  ∀ k (x : D.X k) (j : ℕ), G.1.1.right ^ j • x = x → cycle G k x j = L.χ (i.comp (D.em k x)) (D.P k) (z ^ j)
variable (D F i)
structure Lifts : Prop where
  satake (p : ℕ) [Fact p.Prime] (e : Qbar →+* PadicAlgCl p) (Q) : PlaceOf (e.comp i) Q → D.Unramified Q → ∃ G : D.weilForm F i, IsSatake e Q G
  lift (m : ℕ) (r : UnitaryRep (D.weilForm F i) m) : ∃! Y, IsLift r Y
  cuspidal : ∃ S : Subgroup (D.weilForm F i), (∀ w ∈ F.sub (i.comp (algebraMap K N)), ∃ G ∈ S, G.1.2 = w) ∧
    ∀ (m : ℕ) (r : UnitaryRep (D.weilForm F i) m) Y, IsLift r Y → (Y.card = 1 ↔ Simple fun G : S => (r G).val)
  unbounded (m : ℕ) (r : D.weilForm F i →ₜ* GL (Fin m) ℂ) :
    (∃ s : Multiset (ℝ × (d : ℕ) × UnitaryRep (D.weilForm F i) d), ∀ G, (r G).val.charpoly.roots = s.bind fun x => (unitaryMatrixEigenvalues (x.2.2 G)).map (· * (Real.exp (-x.1 * F.height G.1.2) : ℂ))) ∧
    ∃ Y : Shifted K, (Y.map (·.1.n)).sum = m ∧ SatakeOf (fun G => (r G).val) fun v b => (∀ y ∈ Y, y.1.conductor v = 0) ∧ Y.roots v = b
def Parameter (L : Langlands) : Prop := ∃ Ψ : L.sub (i.comp (algebraMap K N)) →ₜ* D.weilForm F i, (∀ z, Value L z.val (Ψ z)) ∧
  (∀ w ∈ F.sub (i.comp (algebraMap K N)), ∃ z, (Ψ z).1.2 = w) ∧
  ∀ (m : ℕ) (r : UnitaryRep (D.weilForm F i) m) Y, IsLift r Y → ∀ z G, Value L z G → L.χ (i.comp (algebraMap K N)) Y z = (r G).val.trace
end Datum

structure Free : Prop where
  adeles (E N : Type) [Field E] [NumberField E] [Field N] [NumberField N] (f : E →+* N) : ∃! A, Induces f A
  product (E : Type) [Field E] [NumberField E] (x : (Ad E)ˣ) : modulus (QuotientGroup.mk x : IdeleClass E).out = modulus x
  characters (E : Type) [Field E] [NumberField E] : (∀ χ : IdeleClass E →ₜ* Circle, ∃! π, IsCharacter χ π) ∧ ∀ π : CuspidalRep E, π.n = 1 → ∃! χ, IsCharacter χ π
  existence : ∃ F : Candidate, F.IsWeil
  unique (F F' : Candidate) : F.IsWeil → F'.IsWeil → ∃ θ : F.W ≃ₜ* F'.W, F.Keeps F' θ
  places (F : Candidate) : F.IsWeil → (∀ (p : ℕ) [Fact p.Prime] (e : Qbar →+* PadicAlgCl p), ∃ l, F.AtPrime e l) ∧
    ∀ e : Qbar →+* ℂ, ∃ l : WeilReal →ₜ* F.W, ∀ g, F.height (l g) = logNorm g ∧ ∀ x, e (F.gal (l g) x) = if phase g = 0 then conj (e x) else e x
  law (F : Candidate) (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (i : N →+* Qbar) (Q) :
    F.IsWeil → (∀ σ τ : Gal(N/K), σ * τ = τ * σ) → F.ArtinLaw K i Q

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  characters (χ : IdeleClass K →ₜ* Circle) (π : CuspidalRep K) (v ϖ a) : IsCharacter χ π → Unif v ϖ →
    (Satake {π} v a ↔ (∀ x : (v.adicCompletion K)ˣ, ‖x.val‖ = 1 → χ (atPlace v x) = 1) ∧ a = {(χ (atPlace v ϖ) : ℂ)})
  artinWeil (F : Candidate) (i : K →+* Qbar) (m : ℕ) (r : UnitaryRep (F.sub i) m) : F.IsWeil → (∃! P, F.Gives r P) ∧ ∀ P, F.Gives r P → (P.card = 1 ↔ Simple fun w => (r w).val)
  lifts (F : Candidate) (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) (i : N →+* Qbar) : F.IsWeil → (∀ k, 𝒢 (D.E k)) → D.Lifts F i

structure Shape (L : Langlands) : Prop where
  quotient (F : Candidate) : F.IsWeil → ∃ θ, F.IsQuotient L θ

structure Group (𝒢 : FieldClass) (L : Langlands) (K : Type) [Field K] [NumberField K] : Prop where
  artinWeil (F : Candidate) (i : K →+* Qbar) (m : ℕ) (r : UnitaryRep (F.sub i) m) (P z) (w : F.sub i) : F.IsWeil → F.Gives r P → F.Matches L z w → L.χ i P z = (r w).val.trace
  lifts (F : Candidate) (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) (i : N →+* Qbar) : F.IsWeil → (∀ k, 𝒢 (D.E k)) → D.Parameter F i L

end GeneralLinearForms.MainStatements₂.Weil2
