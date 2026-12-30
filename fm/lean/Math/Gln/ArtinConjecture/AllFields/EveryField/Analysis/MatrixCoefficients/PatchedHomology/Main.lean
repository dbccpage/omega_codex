import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.OperatorDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Places
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.CentralEigenvalue
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2 Weight algHom algHom_apply)
open ArtinSoluble.L.Op (Witt)
open scoped MC
open MC (𝕆)
open Sh (StageRingProduct)
open Pat (StageIndex₂)
variable {p n N : ℕ} [Fact p.Prime] [NeZero N] {D : Setting p} {𝔫 : Sh.Num D.K} {S : D.K.Lev} {A B : Type} [CommRing A] [Ring B]

variable (𝔫) in
structure Std where
  ι : Type
  [fin : Fintype ι]
  pr : ι → D.B.PrimesAboveP D.K.K
  pl : ι ↪ ArtinAllFields.Cx.Pl 𝔫.K
  π : ∀ u, ArtinAllFields.Cx.Af 𝔫.K →+* (pr u).K
  cont : ∀ u, Continuous (π u)
  onto : ∀ u, Function.Surjective (π u)
  ker : ∀ u x, π u x = 0 ↔ ArtinAllFields.Cx.ev (pl u) x = 0
  ϖ : ∀ u, (pr u).Kˣ
  q : ι → ℕ
  unif : ∀ u, IsUnif (ϖ u) (q u)
  s : ι → Bool
  s_eq : ∀ u, s u = inP (pr u)
  pl_eq : ∀ u m, 𝔫.pl (D.K.prime (D.B.place (pr u).emb)) m = pl u
  π_eq : ∀ u (x : 𝔫.fld), (π u (algebraMap 𝔫.K _ x) : PadicAlgCl p) = D.B.j (toAbsoluteGalois p (pr u).emb x.1)

abbrev Std.V (U : Std 𝔫) : An.Places p 𝔫.K := { U with 𝒦 := fun u => (U.pr u).K }

section
variable {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [Algebra (NormalClosureIntegers K)[X] B] (F : Model 𝔈 K) (P : Par N) (ρ : GL (Fin N) K → B)

def Acts (M : LocalMonoidModule N A K) (k : ℤ) (j : NormalClosureIntegers K →+* A) (w : A) : Prop := ∃ β : B →+* Module.End A M.M,
  (∀ Q : (NormalClosureIntegers K)[X], β (algebraMap _ B Q) = Q.eval₂ j w • 1) ∧ ∀ x ∈ mon K N, M.A x = j (normUnitPart (x.val.det ^ k)) • β (ρ x)

variable [Fact (7 ≤ p)] [IsCNL A] [PComplete p A] [Algebra (Z2 p) A] [Algebra (NormalClosureIntegers K)[X] (𝕆 A)] (𝒯 : Torus K)

structure HasEigs (eig : GL (Fin N) K → ℕ → A → Prop) (Z : (𝒯.G → ArtinSoluble.C.Rec.Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] 𝕆 A) : Prop where
  hk : ∀ y ∈ mon K N, ∀ n a, eig y n a → Eig F P ρ 𝒯.S Z (P.hk ρ y) n (algebraMap A _ a)
  ctr : ∀ z : Kˣ, ‖z.val‖ ≤ 1 → ∀ Q : (NormalClosureIntegers K)[X], ρ (dg N 0 z) = algebraMap _ B Q → ∀ (n : ℕ) (c : A) (ω : Aˣ), algebraMap _ (𝕆 A) Q = algebraMap A _ c → IsRegular (n * c) →
    eig (dg N 0 z) n (n * c * ω) → Eig F P ρ 𝒯.S Z (P.ctr ρ z) 1 (algebraMap A _ (algebraMap _ A (cycPow (-(N * P.k)) z.val) * (cond P.o ω ω⁻¹).val))

def HasForm (φ : GL (Fin N) K → A) (eig : GL (Fin N) K → ℕ → A → Prop) (Θ : MC.𝔸 A 𝒯.G) : Prop :=
  ∃ (ε : 𝒯.Ext F P.s φ Θ) (Z : _), HasBdry F P ρ 𝒯.S Z (ε.m.edge ε.θ) ∧ HasEigs F P ρ 𝒯 eig Z
end

variable [Fact (7 ≤ p)] [IsCNL A] (U : Std 𝔫) (u : U.ι) [Algebra (NormalClosureIntegers (U.pr u).K)[X] A] [Algebra (NormalClosureIntegers (U.pr u).K)[X] B] (ρ : GL (Fin (n + 1)) (U.pr u).K → B)
  (eig : GL (Fin (n + 1)) (U.pr u).K → ℕ → A → Prop) (𝔷 : MC.OperatorMeasure 𝔫) (T : D.K.Lev) (Θ : MC.Sys D.K A)

variable (S) in
structure Coef (k : ℤ) (I : Ideal A) where
  R : ℕ → Type
  [ring : ∀ j, CommRing (R j)] [zp : ∀ j, Algebra ℤ_[p] (R j)] [wi : ∀ j, Algebra (Witt p) (R j)]
  y : Sh.Datum (n + 1) (StageRingProduct R) S
  ok : y.Ok
  x : StageRingProduct R →+* A ⧸ I
  ae : Sh.FactorsThroughGerm x
  M : LocalModuleFamily (n + 1) R U.V
  good : ∀ i, U.V.Good (M i)
  free : ∀ (i : StageIndex₂) u, Module.Free (R i.1) (M i u).M
  j : ∀ i : StageIndex₂, NormalClosureIntegers (U.pr u).K →+* R i.1
  w : StageRingProduct R
  witt : ∀ i (a : NormalClosureIntegers (U.pr u).K) (b : Witt p), (a.1 : ℂ_[p]) = b → j i a = algebraMap _ _ b
  al : ∀ Q : (NormalClosureIntegers (U.pr u).K)[X], Ideal.Quotient.mk I (algebraMap _ A Q) = x fun i => Q.eval₂ (j i) (w i)
  acts : ∀ i, Acts ρ (M i u) k (j i) (w i)
  h : ℕ
  nil : ∀ j, (p : R j) ^ h = 0
  fin : ∀ l a, y.δ l a ^ p ^ h = 1
  lev : ∀ i u, ∀ g ∈ An.lev _ (n + 1) h, (M i u).A g = 1
  d : ℤ
  v : ((cx U.V y x).obj (ind M)).homology d
  φ : ((cx U.V y x).obj (ind M)).homology d →ₗ[A ⧸ I] A ⧸ I
  sys : ∀ c : MC.ThetaCoefficientIndex D.K, c.S = T → (∀ a, IsOfFinOrder a → a ∈ c.U) →
    ∃ c', c.Terms c' ∧ Ideal.Quotient.mk I (c.of Θ) = φ (hmap ((op U.V y x fun i => 𝔷.op _ n _ (c' i.2)).app (ind M)) d v)
  eig : ∀ g m b, eig g m b → ∀ h, m * φ (onInd y x M d (fun i => U.V.hecke (M i) u (.T g)) h) = Ideal.Quotient.mk I b * φ h

variable {U u ρ eig 𝔷 T Θ}

set_option maxHeartbeats 500000 in
theorem Coef.diag [PComplete p A] {P : Par (n + 1)} {I} (c : Coef S U u ρ eig 𝔷 T Θ (cond (U.s u) P.𝒱.shift P.𝒱.low) I) (sub : P.IsSub ρ) {𝔨 : MC.GlobalChoices₂ D.B} {𝔬 : MC.FieldChoices 𝔨 𝔫} {dual}
    (kind : IsKind 𝔬 dual 𝔷) (hs : P.s = 𝔨.s) (ho : P.o = (U.s u == dual)) (hk : P.k = cond P.o P.𝒱.low (-P.𝒱.shift)) (le : 𝔷.X ⊔ S ≤ T) {𝒯 : Torus (U.pr u).K} {π}
    (at_ : 𝒯.IsGlobalTwistAt T π) : ∃ Z, Diag.HasDiag (I := I) 𝒯 (𝔬.M (U.pr u)) P ρ Z (push _ π (Θ T)) ∧ ∀ y ∈ mon _ (n + 1), ∀ m b, eig y m b → ∀ i t,
      IsTest (𝔬.M (U.pr u)) P ρ 𝒯.S t → m * Z i (conv (𝔬.M (U.pr u)) (integersToAlgebraHom (U.pr u).K B) 𝒯.S.π (P.J _) (P.hk ρ y) t) = b • Z i t := by
  let := c.ring; let := c.zp; let := c.wi
  choose β hβ using c.acts
  have side : U.V.pl u ∈ 𝔫.X.P ↔ U.s u := by
    rw [U.s_eq, inP, decide_eq_true_iff]
    change U.pl u ∈ _ ↔ _
    rw [← U.pl_eq u 0, (𝔫.stagePlace_wild _ 0).2.1, ← D.K.mover_smul]; exact (D.E.isPrimeSet_P (K := D.K.G) D.K.le).1.smul_mem_iff (D.K.mover_mem _)
  obtain ⟨Z, lin, pole, hecke, co⟩ := Core.exists_diag 𝔬 (v := U.pr u) (S := S) (x := c.x) (BlockExistence.isCpl U.V u) (U.π_eq u) (U.pl_eq u 0) at_ (by cases kind <;> exact le) sub hs c.nil (β := β)
    (fun i z => ((hβ i).1 _).trans (congrArg (· • 1) ((Polynomial.eval₂_C _ _).trans (c.witt i _ _ rfl))))
    fun e L l => Core.val_par (V := U.V) (u := u) (by have : 7 ≤ p := Fact.out; omega) c.ok c.ae c.good c.nil c.fin c.lev c.v c.φ side ho hk hβ e L l
  refine ⟨Z, ⟨fun i Q t t' a b => ?_, pole.mono fun _ h t _ => h t, fun V g k => ?_⟩, fun y my m b e i t ht =>
    (hecke y my m _ ⟨my, c.eig y m b e⟩ i t ht).trans (Algebra.smul_def b _).symm⟩
  · rw [lin i Q (fun i => Q.eval₂ (c.j i) (c.w i)) (fun i => (hβ i).1 Q) t t' a b, ← c.al, Algebra.smul_def]; rfl
  by_cases! ex : ∀ a, π a / g ∉ V
  · rw [(Core.co_push π _ V g k).2 ex, map_zero]; exact (co V g k).2 ex
  obtain ⟨a, m⟩ := ex
  obtain ⟨c', t, e⟩ := c.sys ⟨T, V.comap π.toMonoidHom π.continuous, a, k⟩ rfl fun a f => (congrArg (· ∈ V) (π.toMonoidHom.isOfFinOrder f).eq_one').mpr (one_mem V)
  rw [(Core.co_push π _ V g k).1 a m, ← (co V g k).1 a c' m t]
  exact e.trans (congrArg (Core.inductionMatrixCoefficient c.v c.φ) (by cases kind <;> rfl))

theorem core [PComplete p A] [Algebra (Z2 p) A] [IsAddTorsionFree A] [IsScalarTower (Z2 p) (NormalClosureIntegers (U.pr u).K)[X] A]
    [Algebra (NormalClosureIntegers (U.pr u).K)[X] (𝕆 A)] [IsScalarTower (NormalClosureIntegers (U.pr u).K)[X] A (𝕆 A)] {P : Par (n + 1)} (sub : P.IsSub ρ)
    {m : ℕ} (nil : algebraMap (NormalClosureIntegers (U.pr u).K)[X] B (.X ^ (m + 1)) = 0) {a w : A} (hw : algebraMap (NormalClosureIntegers (U.pr u).K)[X] A .X = w) (nil' : w ^ (m + 1) = 0)
    (flat : ∀ b, w ^ m * b = 0 → w ∣ a * b) {𝔨 : MC.GlobalChoices₂ D.B} {𝔬 : MC.FieldChoices 𝔨 𝔫} {dual} (kind : IsKind 𝔬 dual 𝔷) (hs : P.s = 𝔨.s) (ho : P.o = (U.s u == dual))
    (hk : P.k = cond P.o P.𝒱.low (-P.𝒱.shift)) (le : 𝔷.X ⊔ S ≤ T) {𝒯 : Torus (U.pr u).K} {π} (at_ : 𝒯.IsGlobalTwistAt T π)
    (coef : ∀ e : ℕ, Nonempty (Coef S U u ρ eig 𝔷 T Θ (cond (U.s u) P.𝒱.shift P.𝒱.low) (maximalIdeal A ^ (e + 1)))) :
    HasForm (𝔬.M (U.pr u)) P ρ 𝒯 (P.hiIn A) eig (a ^ (m + 1) • push _ π (Θ T)) := by
  subst hw
  obtain ⟨Z, θ, bd, e, ext⟩ := Diag.exists_form 𝒯 (𝔬.M (U.pr u)) sub (Θ := push _ π (Θ T)) ((map_pow _ _ _).symm.trans nil) flat
    (ι := {j : _ × ℕ × A // j.1 ∈ mon (U.pr u).K (n + 1) ∧ eig j.1 j.2.1 j.2.2}) (fun j => sub.isHecke_heckeFunction₂ j.2.1) (·.1.2.1) (·.1.2.2) fun e => by
      obtain _ | e := e
      · have : Subsingleton (A ⧸ maximalIdeal A ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
        exact ⟨0, ⟨fun _ _ _ _ _ _ => this.elim _ _, .of_forall fun _ _ _ => rfl, fun _ _ _ => this.elim _ _⟩, fun _ _ _ _ => this.elim _ _⟩
      · exact ((coef e).some.diag sub kind hs ho hk le at_).imp fun _ => And.imp_right fun h j => h _ j.2.1 _ _ j.2.2
  obtain ⟨ε, rfl⟩ := ext _ (Diag.isCen_hi _ A P)
  exact ⟨ε, Z, bd, fun y m n b h => e ⟨(y, n, b), m, h⟩, fun z l Q hQ n c ω hc reg h => Core.eigenvalue_central_translation sub l hQ hc reg fun m => e ⟨(_, _, _), m, h⟩⟩

end ArtinAllFields.EF.An.Find
