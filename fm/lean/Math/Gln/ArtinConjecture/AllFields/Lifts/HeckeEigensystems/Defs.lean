import Gln.ArtinConjecture.AllFields.Lifts.HeckeEigensystems.AlgebraDefs
import Gln.ArtinConjecture.AllFields.Lifts.WordAlgebra.Defs
import Gln.ArtinConjecture.AllFields.Lifts.DirectSummands.WordForms
import Gln.ArtinConjecture.AllFields.Lifts.HeckeEigensystems.Parameters.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
noncomputable section
namespace ArtinAllFields.GaloisLifts.FlatEigensystems
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules
open WordAlgebraLifts (form mon chg)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S₁ S : F.Lev} {N n : ℕ} {O Γ B R K : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing B] [IsCNL B] [CommRing R] [Field K] {Pa : Patched E O} {o : Pt O Γ B}
variable (Pa S₁)

variable (S) in
abbrev HeckeCoefficientIndex : Type := {w : F.Prime // w.place ∉ S ∧ w.place.IsFixed} × ℕ

section
variable (δ : S.Tor N →ₜ* Γ) (o : Pt O Γ B)

def mod : WordAlgebraLifts.Mod B (Letter S O Γ) (HeckeCoefficientIndex S) :=
  ⟨fun i => (coh o i).obj ((Pa.ch δ).Y .univ), fun l i => ((coh o i).map (levelZetaOperators Pa δ S l)).hom,
    fun t i => ((coh o i).map ((Pa.ch δ).hecke .univ t.1 t.2)).hom⟩

abbrev sph : S₁.Tor N →ₜ* Γ := δ.comp (S₁.toTor S N le_rfl)

abbrev onSph (w : FreeMonoid (Letter S O Γ)) := Pa.on (sph S₁ δ) (fun _ => true) (w.toList.map Subtype.val)

structure Seed (z : FreeMonoid (Letter S O Γ)) (s : FreeMonoid (Letter S O Γ) → B) (h : F.Prime → ℕ → B) : Prop where
  le : S₁ ≤ S
  polar : S.Polar
  polar₁ : S₁.Polar
  fixed : ∀ w ∈ S, w ∉ S₁ → w.IsFixed
  par : IsPar δ
  stalk : IsStalk p o (residue B)
  closed : IsAlgClosed (ResidueField B)
  chart : InChart δ (o.map (residue B))
  seed : S₁.IsSeedPt (o.pull (sph S₁ δ)).centre
  df : ∃ z₁ v, Pa.IsAdapted (sph S₁ δ) ((S₁.eis O N).map (push O (sph S₁ δ))) o.centre z₁ ∧ List.Forall₂ (fun l l' => WordAlgebraLifts.IsLift δ le l l'.1) z₁ z.toList ∧
    OperatorCalculus.OneModule o (Pa.on (sph S₁ δ) (fun _ => true) z₁) (CyclicPatchedModules.topDeg F N) ∧
    OperatorCalculus.Defines o (maximalIdeal B) (Pa.on (sph S₁ δ) (fun _ => true) z₁) (CyclicPatchedModules.topDeg F N) (Pa.toEnds.hat (fun _ => true) (o.pull (sph S₁ δ))) v ∧
    (∀ w, s w = v (onSph S₁ Pa δ w)) ∧ ∀ w i, h w i = v ((Pa.ch (sph S₁ δ)).hecke _ w i)

def sheet (h : F.Prime → ℕ → B) : Ideal B :=
  Pa.toEnds.hat (fun _ => true) (o.pull (sph S₁ δ)) ⊔ Ideal.span {(p : B)} ⊔ (tors O Γ).map o ⊔
    .span {a | ∃ w ∈ S, w ∉ S₁ ∧ ∃ φ, w.IsFrob F.G φ ∧ ∃ k, a = h (F.prime w) k - (∏ i, (1 - Polynomial.C (o (dl O δ w φ i)) * .X)).coeff k}

def Sep [IsLocalRing R] (z : FreeMonoid (Letter S O Γ)) (s : FreeMonoid (Letter S O Γ) → B) (h : F.Prime → ℕ → B) (r : B →+* R) : Prop :=
  ∃ (I : Ideal R) (gs : List (Letter S O Γ × Letter S O Γ × R)), IsCyc S ((o.map r).pull δ) I ∧ I ≤ (sheet S₁ Pa δ o h).map r ∧
    (∀ e, WordAlgebraLifts.IsFit B ((mod Pa δ o).act (mon B z)) ((mod Pa δ o).act e) → DirectSummands.IsForm (mod Pa δ o) e ((residue R).comp r) (residue R ∘ r ∘ s)) ∧
    (∀ g ∈ gs, IsUnit (r (s (.of g.1))) ∧ ¬ IsUnit (r (s (.of g.2.1)))) ∧
    ∀ {R' : Type} [CommRing R'] [IsCNL R'] (t : R →+* R') [IsLocalHom t] {M} (X : (mod Pa δ o).Ext M (t.comp r)) {Z e ε},
      (∀ g ∈ gs, ∃ f f' μ, μ - t g.2.2 ∈ maximalIdeal R' ∧ Z = f * (FreeAlgebra.ι R' g.1 + μ • .ι R' g.2.1) * f') →
      WordAlgebraLifts.IsFit B ((mod Pa δ o).act (mon B z)) e → X.hom e * M.act Z * X.hom e = M.act Z → IsUnit (form (.id R') (t ∘ r ∘ s) Z) → WordAlgebraLifts.IsFit R' (M.act Z) ε →
      M.Line (CyclicPatchedModules.topDeg F N) ε (I.map t) ∧ ∀ w, ∃ c : R', WordAlgebraLifts.Val ε (M.act (mon R' w)) c ∧ c - t (r (s w)) ∈ (sheet S₁ Pa δ o h).map (t.comp r)

def Seen (k : B →+* K) (θ : HeckeCoefficientIndex S → K) : Prop := EigensystemParameters.Seen Pa δ o k θ
end

variable (δ : S.Tor (N + 1) →ₜ* Γ) (o : Pt O Γ B)

open scoped PolarWords in
def dn (l : Letter S O Γ) : Letter S O Γ := ⟨conv (shift (δ.comp (S.glob (.last N))) (Pa.katz S)) l.1, l.2.conv _⟩

structure Link (z : FreeMonoid (Letter S O Γ)) (s : FreeMonoid (Letter S O Γ) → B) (h : F.Prime → ℕ → B) (𝔵 : Ideal B) : Prop where
  low : Seed S₁ Pa (δ.comp (S.trunc N)) o z s h
  prime : 𝔵.IsPrime
  par : IsPar δ
  chart : InChart δ (o.map (residue B))
  seed : S₁.IsSeedPt (o.pull (sph S₁ δ)).centre
  on : sheet S₁ Pa (δ.comp (S.trunc N)) o h ≤ 𝔵
  interior : S.IsInterior ((o.map (Ideal.Quotient.mk 𝔵)).pull (δ.comp (S.trunc N))).chr
  global : (S.GlobalCharacterIdeal O (.last N)).map (o.pull δ) ≤ 𝔵
  apart : ∀ w ∈ S, w ∉ S₁ → ∀ φ, w.IsFrob F.G φ → ∀ i : Fin N, o (dl O δ w φ (.last N) - dl O δ w φ i.castSucc) ∉ 𝔵
  zeros : ∀ (l : Letter S O Γ) f, f = 1 ∨ f = F.dε → l.1 = divBy O (δ.comp (S.glob (.last N))) f → s (.of l) ∈ 𝔵

def FlatLinkConclusion (𝔵 : Ideal B) (u : FreeMonoid (Letter S O Γ) → B) (b : B) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (r : B →+* R) (c : Bˣ) (k : ℕ) (f I θ v : _), r.Flat ∧ (maximalIdeal R).comap r = 𝔵 ∧
    IsUnit (form (.id R) (r ∘ u) f) ∧ Bound ((mod Pa δ o).map r) (r b ^ k) (((mod Pa δ o).map r).act f) I θ v ∧
    ∀ {K : Type} [Field K] (g : R →+* K), I ≤ RingHom.ker g → (∀ t, IsOfFinOrder t → g (r (o (of O (δ t)))) = 1) →
      (∀ a ∈ S₁.U, g (r (o (of O (sph S₁ δ (S₁.emb (.last N) a))))) = 1) →
      ∃ θ' v', Eigen (mod Pa (δ.comp (S.trunc N)) o) (g.comp r) θ' v' ∧ Seen Pa (δ.comp (S.trunc N)) o (g.comp r) θ' ∧
        (∀ w : FreeMonoid _, v' (w.map (dn Pa δ)) = g (r c) ^ w.length * g (v w)) ∧
        ∀ w, θ' (w, 0) = 1 ∧ ∀ φ : F.G, w.1.place.IsFrob F.G φ → ∀ i,
          g (θ (w, i + 1)) = θ' (w, i + 1) - g (r (o (of O (sph S₁ δ (S₁.glob (.last N) (S₁.toCl φ)))))) * θ' (w, i)

end ArtinAllFields.GaloisLifts.FlatEigensystems
