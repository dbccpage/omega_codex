import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.LocalLanglands
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)

namespace DefiniteUnitaryGroup
section forms
variable {Γ : Type} [Group Γ] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def piHom {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ} (τ : ∀ j, Γ →* Mat (d j) ℂ) :
    Γ →* Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ where
  toFun g := Matrix.of fun a b => ∏ j, τ j g (a j) (b j)
  map_one' := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      simp only [map_one, Matrix.of_apply, Matrix.one_apply_ne h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
  map_mul' g h := by
    ext a b
    simp only [map_mul, Matrix.of_apply, Matrix.mul_apply, Finset.prod_univ_sum,
      Fintype.piFinset_univ, Finset.prod_mul_distrib]

noncomputable def act (τ : Γ →* Matrix ι ι ℂ) : Representation ℂ Γ (Γ → ι → ℂ) where
  toFun g :=
    { toFun := fun f h => τ g *ᵥ f (h * g)
      map_add' := fun f f' => by ext h; simp [Matrix.mulVec_add]
      map_smul' := fun c f => by ext h; simp [Matrix.mulVec_smul] }
  map_one' := by ext f h; simp
  map_mul' g g' := by ext f h; simp [mul_assoc]

variable [TopologicalSpace Γ]
noncomputable def SmoothAlgebraicForms (Δ : Subgroup Γ) (τ : Γ →* Matrix ι ι ℂ) : Submodule ℂ (Γ → ι → ℂ) :=
  Submodule.span ℂ {f | (∀ γ ∈ Δ, ∀ x, f (γ * x) = f x) ∧ ∃ V : Subgroup Γ, IsOpen (V : Set Γ) ∧
    IsCompact (V : Set Γ) ∧ ∀ u ∈ V, act τ u f = f}

def Const (Δ : Subgroup Γ) (τ : Γ →* Matrix ι ι ℂ) (π : Submodule ℂ (Γ → ι → ℂ)) : Prop :=
  π ≤ SmoothAlgebraicForms Δ τ ∧ π ≠ ⊥ ∧ (∀ g, ∀ f ∈ π, act τ g f ∈ π) ∧
    ∀ π' ≤ π, (∀ g, ∀ f ∈ π', act τ g f ∈ π') → π' = ⊥ ∨ π' = π

omit [TopologicalSpace Γ] in
def HasNonzeroFixedVector (τ : Γ →* Matrix ι ι ℂ) (π : Submodule ℂ (Γ → ι → ℂ)) (H : Set Γ) : Prop :=
  ∃ f ∈ π, f ≠ 0 ∧ ∀ u ∈ H, act τ u f = f
end forms

def IsHighestWeightRep {n d : ℕ} (a : Fin n → ℤ) (ξ : GL (Fin n) ℂ →* Mat d ℂ) : Prop :=
  (∃ (N : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ), ∀ g i j,
    ξ g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j)) ∧
  WeilDeligneTheory.Irred ξ ∧ ∃ v ≠ 0, ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id →
    ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v

section chars
variable {H : Type} [Group H] [TopologicalSpace H]
def HasChar (σ : Rp H) (g : H) (c : ℂ) : Prop := ∃ N ∈ 𝓝 (1 : H), ∀ J : Subgroup H, IsOpen (J : Set H) →
  IsCompact (J : Set H) → (J : Set H) ⊆ N →
  FiniteDimensional ℂ (Representation.invariants (σ.π.comp J.subtype)) ∧
  ∃ T : Module.End ℂ (Representation.invariants (σ.π.comp J.subtype)), LinearMap.trace ℂ _ T = c ∧
    ∀ x, (T x : σ.Y) - σ.π g x ∈ Submodule.span ℂ {z | ∃ k ∈ J, ∃ y, z = σ.π k y - y}
end chars

section loc
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}
def EssSq (σ : Rp (AutomorphicComparison.GLv (Fin n) w)) : Prop :=
  ∃ (δ : SymplecticTransfer.SqInt w (Fin n)) (x : ℝ), AutomorphicRepresentationsGL.IsIsomorphicRep σ ((AutomorphicComparison.squareIntegrableRep δ).tw x)
def IsUnramifiedTwist (σ σ' : Rp (AutomorphicComparison.GLv (Fin n) w)) : Prop :=
  ∃ χ : (Ew E w)ˣ →* ℂˣ, (∀ u : (Ew E w)ˣ, Valued.v (u : Ew E w) = 1 → χ u = 1) ∧
    AutomorphicRepresentationsGL.IsIsomorphicRep σ (AutomorphicRepresentationsGL.twC σ' (χ.comp Matrix.GeneralLinearGroup.det))
variable {D : Type} [Ring D] [Algebra (Ew E w) D] [Module.Free (Ew E w) D] [Module.Finite (Ew E w) D]
def Match (g : AutomorphicComparison.GLv (Fin n) w) (g' : Dˣ) : Prop :=
  g.val.charpoly.Separable ∧ IsPrd n (Ew E w) (g' : D) g.val.charpoly
def IsJacquetLanglandsTransfer₂ (θ : Dˣ → ℂ) (σ : Rp (AutomorphicComparison.GLv (Fin n) w)) : Prop :=
  EssSq σ ∧ ∀ g g', Match g g' → HasChar σ g ((-1) ^ (n - 1) * θ g')
end loc

section glob
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] {n : ℕ}
abbrev Spl (B : Type) [DivisionRing B] [Algebra E B] (n : ℕ) (w : Pl E) : Type :=
  LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)
noncomputable def splitPlaceProjection (C : AdConj E) {w : Pl E} (ψ : Spl B n w) : FiniteAdelicUnitaryGroup₄ B C →* GL (Fin n) (Ew E w) :=
  (Units.map ψ.toRingEquiv.toRingHom.toMonoidHom).comp (prG C w)
def Comp {C : AdConj E} {ι : Type} [Fintype ι] [DecidableEq ι] (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ)
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)) {w : Pl E} (ψ : Spl B n w) (σ : Rp (AutomorphicComparison.GLv (Fin n) w)) : Prop :=
  σ.Good ∧ ∃ φ : σ.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ), φ ≠ 0 ∧ (∀ y, φ y ∈ π) ∧
    ∀ g ∈ LocalUnitarySubgroup₂ B C w, ∀ y, φ (σ.π (splitPlaceProjection C ψ g) y) = act τ g (φ y)

structure Coef (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] (n : ℕ)
    (C : AdConj E) (S : Finset (Pl E)) (l : ℕ) [Fact l.Prime] where
  St : Finset (Pl E)
  St_spec : ∀ w, w ∈ S ↔ w ∈ St ∨ conjPlace E w ∈ St
  St_disj : ∀ w ∈ St, conjPlace E w ∉ St
  Sl : Set (Pl E)
  Sl_spec : ∀ w : Pl E, (l : 𝓞 E) ∈ w.asIdeal ↔ w ∈ Sl ∨ conjPlace E w ∈ Sl
  Sl_disj : ∀ w ∈ Sl, conjPlace E w ∉ Sl
  pl : (E →+* Ql l) → Pl E
  ext : ∀ τ, Ew E (pl τ) →+* Ql l
  ext_cont : ∀ τ, Continuous (ext τ)
  ext_eq : ∀ τ x, ext τ (algebraMap E _ x) = τ x
  sp : ∀ τ, Spl B n (pl τ)
  a : (E →+* Ql l) → Fin n → ℤ
  a_anti : ∀ τ, Antitone (a τ)
  a_conj : ∀ τ i, a (τ.comp (starRingEnd E)) i = -a τ i.rev
  da : (E →+* Ql l) → ℕ
  ξ : ∀ τ, GL (Fin n) ℂ →* Mat (da τ) ℂ
  hw : ∀ τ, IsHighestWeightRep (a τ) (ξ τ)
  dρ : Pl E → ℕ
  ρ : ∀ w, FiniteAdelicUnitaryGroup₄ B C →* Mat (dρ w) (Ol l)
  ρ_loc : ∀ w ∈ St, ∀ g, prG C w g = 1 → ρ w g = 1
  ρ_open : ∀ w ∈ St, IsOpen {g | ρ w g = 1}
  ρ_irr : ∀ w ∈ St, WeilDeligneTheory.Irred ((RingHom.mapMatrix (algebraMap (Ol l) (Ql l))).toMonoidHom.comp (ρ w))

variable {C : AdConj E} {S : Finset (Pl E)} {l : ℕ} [Fact l.Prime] (c : Coef B n C S l) (ι : Ql l ≃+* ℂ)
abbrev Coef.J : Type := {τ : E →+* Ql l // c.pl τ ∈ c.Sl} ⊕ c.St
def Coef.d : c.J → ℕ
  | .inl τ => c.da τ.1
  | .inr w => c.dρ w.1
noncomputable def Coef.ρC (w : Pl E) : FiniteAdelicUnitaryGroup₄ B C →* Mat (c.dρ w) ℂ :=
  (RingHom.mapMatrix (ι.toRingHom.comp (algebraMap (Ol l) (Ql l)))).toMonoidHom.comp (c.ρ w)
noncomputable def Coef.fac : ∀ j : c.J, FiniteAdelicUnitaryGroup₄ B C →* Mat (c.d j) ℂ
  | .inl τ => (c.ξ τ.1).comp ((Matrix.GeneralLinearGroup.map (ι.toRingHom.comp (c.ext τ.1))).comp
      (splitPlaceProjection C (c.sp τ.1)))
  | .inr w => c.ρC ι w.1
noncomputable def Coef.τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix (∀ j, Fin (c.d j)) (∀ j, Fin (c.d j)) ℂ := piHom (c.fac ι)
def Coef.IsCh (u w : Pl E) (θ : (LocalAlgebraAt B w)ˣ → ℂ) : Prop := ∀ g, θ (prG C w g) = (c.ρC ι u g⁻¹).trace
noncomputable def Coef.wt (τ : E →+* ℂ) : Fin n → ℤ := c.a (ι.symm.toRingHom.comp τ)
end glob
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

namespace DefiniteUnitaryGroup

def DivisionAlgebraInvolutionExists : Prop := ∀ (n l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E] [IsCMField E]
  (C : AdConj E) (S : Finset (Pl E)), 2 ≤ n → n < l → Odd n → HasSplitImaginaryQuadratic E l → S.Nonempty →
  (∀ w ∈ S, conjPlace E w ≠ w ∧ conjPlace E w ∈ S ∧ (l : 𝓞 E) ∉ w.asIdeal) →
  ∃ (B : Type) (_ : DivisionRing B) (_ : Algebra E B) (_ : StarRing B) (_ : StarModule E B),
    Datum B n C S

def KneserNormOneLemma : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E), Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ∀ z : E, z * star z = 1 →
  (∃ x : FiniteAdelicUnitaryGroup₄ B C, reducedNorm₂ n (Ad E) (x.1 : Ad E ⊗[E] B) = algebraMap E _ z) →
  (∀ φ : E →+* ℂ, letI := φ.toAlgebra; ∀ c : Conj E ℂ, (∀ y, c.c y = star y) →
    ∃ x ∈ U B c, reducedNorm₂ n ℂ (x : ℂ ⊗[E] B) = φ z) →
  ∃ x : B, x * star x = 1 ∧ reducedNorm₂ n E x = z

def StrongApproximationSpecialUnitary : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (w : Pl E), 2 ≤ n → Algebra.IsCentral E B → Module.finrank E B = n ^ 2 →
  ¬ IsCompact {s : FiniteAdelicUnitaryGroup₄ B C | s ∈ LocalUnitarySubgroup₂ B C w ∧ reducedNorm₂ n (Ad E) (s.1 : Ad E ⊗[E] B) = 1} →
  ∀ x : FiniteAdelicUnitaryGroup₄ B C, reducedNorm₂ n (Ad E) (x.1 : Ad E ⊗[E] B) = 1 → x ∈ closure {y : FiniteAdelicUnitaryGroup₄ B C | ∃ γ ∈ RationalPoints B C,
    ∃ s ∈ LocalUnitarySubgroup₂ B C w, reducedNorm₂ n (Ad E) (γ.1 : Ad E ⊗[E] B) = 1 ∧ reducedNorm₂ n (Ad E) (s.1 : Ad E ⊗[E] B) = 1 ∧
      y = γ * s}

def LocalJacquetLanglands : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] (w : Pl E) (D : Type) [Ring D]
  [Algebra (Ew E w) D] [FiniteDimensional (Ew E w) D] [TopologicalSpace D] [IsModuleTopology (Ew E w) D],
  0 < n → (∀ x : D, x ≠ 0 → IsUnit x) → Algebra.IsCentral (Ew E w) D → Module.finrank (Ew E w) D = n ^ 2 →
  ∀ (d : ℕ) (ρ : Dˣ →* Mat d ℂ), IsOpen {g | ρ g = 1} → WeilDeligneTheory.Irred ρ →
    ∃ σ : Rp (AutomorphicComparison.GLv (Fin n) w), IsJacquetLanglandsTransfer₂ (fun g => (ρ g).trace) σ ∧
      ∀ σ' : Rp (AutomorphicComparison.GLv (Fin n) w), IsJacquetLanglandsTransfer₂ (fun g => (ρ g).trace) σ' → AutomorphicRepresentationsGL.IsIsomorphicRep σ σ'

def SteinbergJacquetLanglands : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] (w : Pl E) (D : Type) [Ring D]
  [Algebra (Ew E w) D] [FiniteDimensional (Ew E w) D], 0 < n → (∀ x : D, x ≠ 0 → IsUnit x) →
  Algebra.IsCentral (Ew E w) D →
  Module.finrank (Ew E w) D = n ^ 2 → ∀ σ : Rp (AutomorphicComparison.GLv (Fin n) w), σ.Good →
  AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun _ => AutomorphicRepresentationsGL.triv _) fun i : Fin n => -AutomorphicRepresentationsGL.rhoB n i) σ →
  IsJacquetLanglandsTransfer₂ (D := D) (fun _ => 1) σ

def IsConjugateRep {H : Type} [Group H] (s : ℂ ≃+* ℂ) (σ σ' : Rp H) : Prop :=
  ∃ e : σ.Y ≃+ σ'.Y, (∀ (z : ℂ) y, e (z • y) = s z • e y) ∧ ∀ g y, e (σ.π g y) = σ'.π g (e y)

def HenniartGaloisEquivariance : Prop := ∀ (x : Pt) (n : ℕ) (s : ℂ ≃+* ℂ) (π σ σ' π' : Rp (AutomorphicComparison.GLv (Fin n) x.v)), 0 < n →
  π.Good → AutomorphicRepresentationsGL.SCusp π → IsConjugateRep s π π' → σ = π.tw ((1 - (n : ℂ)) / 2) → σ' = π'.tw ((1 - (n : ℂ)) / 2) →
  ∀ g, WeilDeligneTheory.chP x (AutomorphicRepresentationsGL.rec' x _ σ') g = s (WeilDeligneTheory.chP x (AutomorphicRepresentationsGL.rec' x _ σ) g)

section
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l : ℕ} [Fact l.Prime] (c : Coef B n C S l) (ι : Ql l ≃+* ℂ)
abbrev pt (w : Pl k) (P : Ideal CharactersWithLocalConditions.Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = w.asIdeal) : Pt :=
  ⟨k, inferInstance, w, P, hP, ho⟩

def IsCuspidalBaseChange (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (∀ j, Fin (c.d j)) → ℂ)) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) : Prop :=
  Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual ∧
  (∀ w ∉ S, conjPlace k w ≠ w → ∀ ψ : Spl B n w, ∃ σ, Comp (c.τ ι) π ψ σ ∧ Pi.IsLoc w σ) ∧
  Pi.Wt (c.wt ι) ∧
  (∀ w, conjPlace k w = w → IsUnramifiedOverRat w → (∃ H, Hyp B n C w H ∧ HasNonzeroFixedVector (c.τ ι) π H) → ∃ σ, Pi.IsLoc w σ ∧ σ.Sph) ∧
  ∀ u ∈ c.St, ∀ w, w = u ∨ w = conjPlace k u → ∀ θ, c.IsCh ι u w θ → ∀ σ', IsJacquetLanglandsTransfer₂ θ σ' →
    ∃ σ, Pi.IsLoc w σ ∧ IsUnramifiedTwist σ' σ

def C3more (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (∀ j, Fin (c.d j)) → ℂ)) (m n' : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n')) :
    Prop :=
  (∀ w ∉ S, conjPlace k w ≠ w → ∀ ψ : Spl B n w, ∃ σ σ₀, Comp (c.τ ι) π ψ σ ∧ Pi.IsLoc w σ₀ ∧ ∀ P hP ho,
    AutomorphicRepresentationsGL.rec' (pt w P hP ho) _ σ =
      ∑ i ∈ Finset.range m, SymmetricPowerDeduction.Loc.shift (i : ℝ) (AutomorphicRepresentationsGL.rec' (pt w P hP ho) _ σ₀)) ∧
  ∀ u ∈ c.St, ∀ w, w = u ∨ w = conjPlace k u → ∀ θ, c.IsCh ι u w θ →
    ∀ σ' : Rp (AutomorphicComparison.GLv (Fin n) w), IsJacquetLanglandsTransfer₂ θ σ' → ∃ σ₀ σ, Pi.IsLoc w σ₀ ∧ AutomorphicRepresentationsGL.SCusp σ₀ ∧ σ.Good ∧ IsUnramifiedTwist σ' σ ∧
      ∀ P hP ho a t, AutomorphicRepresentationsGL.rec' (pt w P hP ho) _ σ₀ = {((a, 0), t)} →
        AutomorphicRepresentationsGL.rec' (pt w P hP ho) _ σ = {((a, m - 1), t + ((m : ℝ) - 1) / 2)}

structure ClozelHarrisTaylorBaseChangeAt : Prop where
  one : SmoothAlgebraicForms (RationalPoints B C) (c.τ ι) ≤ sSup {π | Const (RationalPoints B C) (c.τ ι) π}
  three : ∀ π, Const (RationalPoints B C) (c.τ ι) π → (∀ u ∈ c.St, HasNonzeroFixedVector (c.τ ι) π (LocalReducedNormUnitSet B n C u)) →
    (∃ Pi, IsCuspidalBaseChange c ι π Pi) ∨ ∃ m n', 1 < m ∧ n = m * n' ∧ ∃ Pi, C3more c ι π m n' Pi
  four : ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin n), Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual →
    Pi.Wt (c.wt ι) →
    (∀ u ∈ c.St, ∀ w, w = u ∨ w = conjPlace k u → ∃ θ σ σ', c.IsCh ι u w θ ∧ IsJacquetLanglandsTransfer₂ θ σ' ∧ Pi.IsLoc w σ ∧ IsUnramifiedTwist σ σ') →
    ∃ π, Const (RationalPoints B C) (c.τ ι) π ∧ (∀ u ∈ c.St, HasNonzeroFixedVector (c.τ ι) π (LocalReducedNormUnitSet B n C u)) ∧
      (∀ w ∉ S, conjPlace k w ≠ w → ∀ ψ : Spl B n w, ∃ σ, Comp (c.τ ι) π ψ σ ∧ Pi.IsLoc w σ) ∧
      ∀ w, conjPlace k w = w → IsUnramifiedOverRat w → (∃ σ, Pi.IsLoc w σ ∧ σ.Sph) → ∃ H, Hyp B n C w H ∧ HasNonzeroFixedVector (c.τ ι) π H
end

def ClozelHarrisTaylorBaseChange : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k]
  (B : Type) [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B]
  (C : AdConj k) (S : Finset (Pl k)) (c : Coef B n C S l) (ι : Ql l ≃+* ℂ), 2 ≤ n → n < l → Odd n →
  HasSplitImaginaryQuadratic k l → (∀ w ∈ S, (l : 𝓞 k) ∉ w.asIdeal) → Datum B n C S → ClozelHarrisTaylorBaseChangeAt c ι

end DefiniteUnitaryGroup
end
