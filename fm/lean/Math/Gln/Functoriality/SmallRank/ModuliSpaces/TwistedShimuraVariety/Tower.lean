import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.InfiniteLevelPoints
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (IsExp)
open AbS
variable (c : TwistedCommonSetting)
abbrev AdelicTowerGroup : Type := UnitaryTraceComparison.FiniteAdelicUnits c.k c.B
def emb (x : AdelicTowerGroup c) (y : c.B) : c.D.V := c.b.eV.symm ((x⁻¹).val * (1 ⊗ₜ[c.k] y))
def frm (β y y' : c.B) : ℚ := trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * β * y'))
structure Lat (β : c.B) (x : AdelicTowerGroup c) (q : ℚ) : Prop where
  dens : ∀ w, ∃ y, w - emb c x y ∈ c.D.Λ
  ne : q ≠ 0
  int : ∀ y y', emb c x y ∈ c.D.Λ → emb c x y' ∈ c.D.Λ → ∃ n : ℤ, q * frm c β y y' = n
structure AbelianVarietyWithLevel (i : Lev c.D) : Type 1 where
  X : AbS ℂ c.D.g
  ι : c.D.O →+* End X
  M : X.A.Modules
  inv : Inv M
  P : Fin (2 * c.D.g) → (Sp ℂ ⟶ X.A)
  Q : Fin i.r → (Sp ℂ ⟶ X.A)
variable {c} {i : Lev c.D}
abbrev ob (o : NaiveModuliObject₂ i ℂ) : AbelianVarietyWithLevel c i :=
  ⟨o.X, o.ι, o.u.pol, o.u.pol_isInvertible, fun j => (o.u.P j).1, fun s => (o.Q s).1⟩
structure Pr0 (O : AbelianVarietyWithLevel c i) (d : O.X.Lie) (ex : d.V →+ O.X.P ℂ) (β : c.B) (x : AdelicTowerGroup c) (J : c.B →+ d.V) (q : ℚ) :
    Prop where
  exp : IsExp O.X d ex
  lat : Lat c β x q
  inj : Function.Injective J
  ker : ∀ y, ex (J y) = 0 ↔ emb c x y ∈ c.D.Λ
  onto : ∀ v, ex v = 0 → ∃ y, J y = v
  lin : ∀ (b : c.D.O) y, ex (J (y * (c.b.eO b).unop)) = orderActionOnPoints O.ι b (ex (J y))
  P : ∀ j y, emb c x y - (i.n : ℚ)⁻¹ • c.D.e j ∈ c.D.Λ → (ex (J y)).1 = O.P j
  Q : ∀ s y, emb c x y - i.x s ∈ c.D.Λ → (ex (J y)).1 = O.Q s
  weil : ∀ (m : ℕ) y y', 0 < m → m • emb c x y ∈ c.D.Λ → m • emb c x y' ∈ c.D.Λ →
    Lvc.W O.X O.M m (ex (J y)) (ex (J y')) (Complex.exp (2 * π * Complex.I * ((m * (q * frm c β y y') : ℚ) : ℂ)))
def uu (τ : c.Tri) : Fin c.D.N → ℂ := star τ.v ᵥ* c.I.ψ τ.β
abbrev aC (c : TwistedCommonSetting) : ℂ := sC c.k c.I.φ (c.D.τ c.D.a)
abbrev aC' (c : TwistedCommonSetting) : ℂ := sC c.k c.I.φ (c.D.τ c.D.a')
abbrev aB (c : TwistedCommonSetting) : c.B := (c.b.eO c.D.a).unop
structure IsTriplePresentation (O : AbelianVarietyWithLevel c i) (d : O.X.Lie) (ex : d.V →+ O.X.P ℂ) (τ : c.Tri) (J : c.B →+ d.V) (q : ℚ)
    (κ : (Fin c.D.N → ℂ) →ₗ[ℂ] d.V) : Prop extends Pr0 O d ex τ.β τ.x J q where
  injectivePresentation₂ : Function.Injective κ
  kap : ∀ y, J (y * aB c) - aC' c • J y = κ (uu τ ᵥ* c.I.ψ y)
def AbelianVarietyWithLevel.Iso (O O' : AbelianVarietyWithLevel c i) (θ : Hom O.X O'.X) : Prop := IsIso (Hom.m θ) ∧ IsOrderLinearHom O.ι O'.ι θ ∧
  LocallyIsomorphicOnBase O.X (pb (Hom.m θ) O'.M) O.M ∧ (∀ j, O.P j ≫ Hom.m θ = O'.P j) ∧ ∀ s, O.Q s ≫ Hom.m θ = O'.Q s

def PresentationIsomorphism : Prop := ∀ (c : TwistedCommonSetting) (i : Lev c.D) (O O' : AbelianVarietyWithLevel c i) (θ : Hom O.X O'.X) (d : O.X.Lie) (d' : O'.X.Lie)
  ex ex' (D : d.V →ₗ[ℂ] d'.V) (τ : c.Tri) J q κ, O.Iso O' θ → Lie.IsDifferentialOf d d' θ D → IsExp O'.X d' ex' →
  IsTriplePresentation O d ex τ J q κ → IsTriplePresentation O' d' ex' τ (D.toAddMonoidHom.comp J) q (D.comp κ)
def UniformizationPresentation : Prop := ∀ (c : TwistedCommonSetting) (i : Lev c.D) (p : c.ComplexTowerPoint) (τ : c.Tri) (o : NaiveModuliObject₂ i ℂ) (d : o.X.Lie) ex,
  c.Un p τ → IsImageAtLevel₂ i p o → IsExp o.X d ex → ∃ J q κ, IsTriplePresentation (ob o) d ex τ J q κ

def EquivalentVia (i : Lev c.D) (β : c.B) (x : AdelicTowerGroup c) (β' : c.B) (x' : AdelicTowerGroup c) (γ : c.Bˣ) (r : ℚ) : Prop :=
  0 < r ∧ β = algebraMap c.k c.B r * (star (γ : c.B) * β' * γ) ∧ ∃ δ ∈ c.b.K i, UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x = x' * δ.1
def Cmp : Prop := ∀ (c : TwistedCommonSetting) (i : Lev c.D) (O : AbelianVarietyWithLevel c i) (d : O.X.Lie) ex (τ₀ τ' : c.Tri) J J' q q' κ',
  Pr0 O d ex τ₀.β τ₀.x J q → IsTriplePresentation O d ex τ' J' q' κ' →
  ∃ (γ : c.Bˣ) (r : ℚ), EquivalentVia i τ₀.β τ₀.x τ'.β τ'.x γ r ∧ ∀ y, J' (γ * y) = J y
def Cnt : Prop := ∀ (c : TwistedCommonSetting) (i : Lev c.D), (∀ τ : c.Tri, ∃ q, Lat c τ.β τ.x q) →
  ∃ (A : Type) (_ : Countable A) (F : c.Tri → A), ∀ τ τ', F τ = F τ' → ∃ γ r, EquivalentVia i τ.β τ.x τ'.β τ'.x γ r
def One : Prop := ∀ (c : TwistedCommonSetting) (i : Lev c.D) (β : c.Bˣ) x q γ r, Lat c β x q → EquivalentVia i β x β x γ r → r = 1
def Disc : Prop := ∀ (c : TwistedCommonSetting) (i : Lev c.D) (τ : c.Tri) q (R : ℝ), Lat c τ.β τ.x q →
  {γ : c.Bˣ | EquivalentVia i τ.β τ.x τ.β τ.x γ 1 ∧ ∀ a b, ‖c.I.ψ γ a b‖ ≤ R}.Finite
def SpanPsi : Prop := ∀ c : TwistedCommonSetting, Submodule.span ℂ (Set.range c.I.ψ) = ⊤
def PresentationTransport : Prop := ∀ (c : TwistedCommonSetting) (i : Lev c.D) (O : AbelianVarietyWithLevel c i) (d : O.X.Lie) ex (β β' : c.B) x x' J' q' γ r,
  EquivalentVia i β x β' x' γ r → Pr0 O d ex β' x' J' q' → Pr0 O d ex β x (J'.comp (AddMonoidHom.mulLeft (γ : c.B))) (q' / r)


end TwistedShimuraGeometry.ComplexPointPresentation

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (h_conj lor_perp neg_ne)
open AbS
section
variable {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
end
variable {c : TwistedCommonSetting}
theorem psi_mul_inv (γ : c.Bˣ) : c.I.ψ γ * c.I.ψ (γ⁻¹ : c.Bˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
theorem psi_inv_mul (γ : c.Bˣ) : c.I.ψ (γ⁻¹ : c.Bˣ) * c.I.ψ γ = 1 := by rw [← map_mul, Units.inv_mul, map_one]
theorem psi_star (y : c.B) : c.I.ψ (star y) = (c.I.ψ y)ᴴ := c.I.arch.2 y
theorem psi_rat (r : ℚ) : c.I.ψ (algebraMap c.k c.B r) = Matrix.scalar _ (r : ℂ) := by
  rw [c.I.arch.1, map_ratCast]
theorem herm (τ : c.Tri) : (c.I.ψ τ.β)ᴴ = c.I.ψ τ.β := by rw [← psi_star, τ.herm]
theorem herm_inv (τ : c.Tri) : (c.I.ψ (τ.β⁻¹ : c.Bˣ))ᴴ = c.I.ψ (τ.β⁻¹ : c.Bˣ) := by
  rw [← psi_star, Units.val_inv_eq_inv_val, star_inv₀, τ.herm]
def NegInverseTranspose (τ : c.Tri) : Matrix (Fin c.D.N) (Fin c.D.N) ℂ := -(c.I.ψ (τ.β⁻¹ : c.Bˣ))ᵀ
def vv (τ : c.Tri) (u : Fin c.D.N → ℂ) : Fin c.D.N → ℂ := star (u ᵥ* c.I.ψ (τ.β⁻¹ : c.Bˣ))
theorem star_vector_vecMul (τ : c.Tri) (u) : star (vv τ u) ᵥ* c.I.ψ τ.β = u := by
  rw [vv, star_star, Matrix.vecMul_vecMul, psi_inv_mul, Matrix.vecMul_one]
theorem vector_covector (τ : c.Tri) : vv τ (uu τ) = τ.v := by
  rw [vv, uu, Matrix.vecMul_vecMul, psi_mul_inv, Matrix.vecMul_one, star_star]
theorem negInverseTranspose_form (τ : c.Tri) (u y) : star y ⬝ᵥ (NegInverseTranspose τ *ᵥ u) = -(star (vv τ u) ⬝ᵥ (c.I.ψ τ.β *ᵥ vv τ y)) := by
  rw [Matrix.dotProduct_mulVec (star (vv τ u)), star_vector_vecMul, NegInverseTranspose, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_transpose,
    vv, Matrix.star_vecMul, herm_inv, Matrix.dotProduct_mulVec, dotProduct_comm]
theorem neg_iff (τ : c.Tri) (u) : u ∈ UnitarySimilitudeShimura.Neg (NegInverseTranspose τ) ↔ 0 < (star (vv τ u) ⬝ᵥ (c.I.ψ τ.β *ᵥ vv τ u)).re := by
  show (star u ⬝ᵥ (NegInverseTranspose τ *ᵥ u)).re < 0 ↔ _
  rw [negInverseTranspose_form, Complex.neg_re, neg_lt_zero]
theorem covector_mem_neg (τ : c.Tri) : uu τ ∈ UnitarySimilitudeShimura.Neg (NegInverseTranspose τ) := by rw [neg_iff, vector_covector]; exact τ.line
theorem covector_ne_zero (τ : c.Tri) : uu τ ≠ 0 := neg_ne (covector_mem_neg τ)
theorem lor (τ : c.Tri) : UnitarySimilitudeShimura.Lor (NegInverseTranspose τ) := by
  refine ⟨?_, uu τ, covector_mem_neg τ, fun y hy h => ?_⟩
  · have := herm_inv τ
    rw [NegInverseTranspose]; refine Matrix.IsHermitian.neg (Matrix.IsHermitian.transpose this)
  · rw [negInverseTranspose_form, vector_covector, neg_eq_zero] at h
    have h2 : star τ.v ⬝ᵥ (c.I.ψ τ.β *ᵥ vv τ y) = 0 := by rw [← h_conj (herm τ), h, star_zero]
    have := τ.perp _ (fun e => hy (by rw [← star_vector_vecMul τ y, e]; simp)) h2
    rw [negInverseTranspose_form, Complex.neg_re]; linarith
def mkT (τ : c.Tri) (u : Fin c.D.N → ℂ) (h : u ∈ UnitarySimilitudeShimura.Neg (NegInverseTranspose τ)) : c.Tri where
  β := τ.β
  v := vv τ u
  x := τ.x
  herm := τ.herm
  line := (neg_iff τ u).1 h
  perp := fun _ hy ho => lor_perp (herm τ) τ.perp ((neg_iff τ u).1 h) hy ho
  defn := τ.defn
  sim := τ.sim
theorem covector_mk (τ : c.Tri) (u h) : uu (mkT τ u h) = u := star_vector_vecMul τ u
theorem psi_rel {β β' : c.B} {γ : c.Bˣ} {r : ℚ} (h : β = algebraMap c.k c.B r * (star (γ : c.B) * β' * γ)) :
    c.I.ψ β = (r : ℂ) • ((c.I.ψ γ)ᴴ * c.I.ψ β' * c.I.ψ γ) := by
  rw [h, map_mul, psi_rat, map_mul, map_mul, psi_star, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
theorem covector_eq_smul_of_similar {τ τ' : c.Tri} {γ : c.Bˣ} {r : ℚ}
    (h : (τ.β : c.B) = algebraMap c.k c.B r * (star (γ : c.B) * τ'.β * γ)) :
    uu τ = (r : ℂ) • (star (c.I.ψ γ *ᵥ τ.v) ᵥ* c.I.ψ τ'.β ᵥ* c.I.ψ γ) := by
  rw [uu, psi_rel h, Matrix.star_mulVec, Matrix.vecMul_smul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    Matrix.mul_assoc]
theorem vecMul_cancel (γ : c.Bˣ) {u u' : Fin c.D.N → ℂ} (h : u ᵥ* c.I.ψ γ = u' ᵥ* c.I.ψ γ) : u = u' := by
  have := congrArg (· ᵥ* c.I.ψ (γ⁻¹ : c.Bˣ)) h
  simpa only [Matrix.vecMul_vecMul, psi_mul_inv, Matrix.vecMul_one] using this
variable (i : Lev c.D)
def GiveSameLevelPoint (τ τ' : c.Tri) : Prop :=
  ∃ γ r, EquivalentVia i τ.β τ.x τ'.β τ'.x γ r ∧ ∃ s : ℂ, uu τ = s • (uu τ' ᵥ* c.I.ψ γ)
theorem hom_of {τ τ' : c.Tri} {γ r} (h : EquivalentVia i τ.β τ.x τ'.β τ'.x γ r) {s : ℂ}
    (hs : uu τ = s • (uu τ' ᵥ* c.I.ψ γ)) : ∃ δ ∈ i.K, ∃ lam, τ.Hom τ' γ lam (c.b.eG δ).1 := by
  obtain ⟨h0, h1, δ, ⟨δ', hδ, rfl⟩, h2⟩ := h
  refine ⟨δ', hδ, star (s / r), ⟨r, h0, h1⟩, ?_, h2⟩
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [covector_eq_smul_of_similar h1, uu] at hs
  simp only [← Matrix.smul_vecMul] at hs
  have h3 := vecMul_cancel γ hs
  have h4 := congrArg (fun w => star ((r : ℂ)⁻¹ • w)) (vecMul_cancel τ'.β h3)
  simp only [smul_smul, inv_mul_cancel₀ hr, one_smul, star_star, star_smul] at h4
  rw [h4, div_eq_inv_mul]
theorem giveSameLevelPoint_iff {τ τ' : c.Tri} : GiveSameLevelPoint i τ τ' ↔ ∃ δ ∈ i.K, ∃ γ lam, τ.Hom τ' γ lam (c.b.eG δ).1 := by
  constructor
  · rintro ⟨γ, r, h, s, hs⟩
    obtain ⟨δ, h1, lam, h2⟩ := hom_of i h hs
    exact ⟨δ, h1, γ, lam, h2⟩
  · rintro ⟨δ, hδ, γ, lam, ⟨r, h0, h1⟩, h2, h3⟩
    refine ⟨γ, r, ⟨h0, h1, _, ⟨δ, hδ, rfl⟩, h3⟩, r * star lam, ?_⟩
    rw [covector_eq_smul_of_similar h1, h2, star_smul, Matrix.smul_vecMul, Matrix.smul_vecMul, smul_smul, uu]
theorem neg_rel {τ τ' : c.Tri} {γ r} (h : EquivalentVia i τ.β τ.x τ'.β τ'.x γ r) : uu τ' ᵥ* c.I.ψ γ ∈ UnitarySimilitudeShimura.Neg (NegInverseTranspose τ) := by
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hv : vv τ (uu τ' ᵥ* c.I.ψ γ) = (r : ℂ)⁻¹ • (c.I.ψ (γ⁻¹ : c.Bˣ) *ᵥ τ'.v) := by
    apply star_injective
    apply vecMul_cancel τ.β
    rw [star_vector_vecMul, psi_rel h.2.1, star_smul, Matrix.star_mulVec, Matrix.smul_vecMul, Matrix.vecMul_smul, smul_smul,
      Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, psi_mul_inv,
      uu, Matrix.vecMul_vecMul]
    simp [hr]
  rw [neg_iff, Matrix.dotProduct_mulVec, star_vector_vecMul, hv, dotProduct_smul, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, psi_mul_inv, Matrix.vecMul_one, uu, ← Matrix.dotProduct_mulVec, smul_eq_mul,
    show ((r : ℂ))⁻¹ = ((r⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  exact mul_pos (inv_pos.2 (by exact_mod_cast h.1)) τ'.line
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (cj)
namespace TwistedShimuraTower
open _root_.UnitaryShimuraModels.Tw
export _root_.UnitaryShimuraModels.Tw (conj_conj conj_conj' conj_inv)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B} {I : UnitarySimilitudeShimura.Inf k B N}
  {T : TwistedShimuraCohomology.Tower C I} {E₀ : Fld} {K : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)} {w : Pl k} {ψ ψ' : Spl B N w} {h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C}

theorem actsTriviallyOnIgusa_conj_splitting (hc' : ∀ δ, TwistedShimuraCohomology.cw ψ' (h * δ * h⁻¹) = TwistedShimuraCohomology.cw ψ δ) (δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) (hδ : TwistedShimuraCohomology.TwistedActsTriviallyOnIgusa ψ E₀ δ) :
    TwistedShimuraCohomology.TwistedActsTriviallyOnIgusa ψ' E₀ (h * δ * h⁻¹) := by
  have := actsTriviallyOnIgusa_conj₂ (ψ := ψ') (ψ' := ψ) (h := h⁻¹) (by simpa using hc') δ hδ
  simpa using this

def conjugateModel₂ (M : TwistedShimuraCohomology.Model T E₀ K ψ) (hK : T.sm K) (hc : ∀ δ, TwistedShimuraCohomology.cw ψ (h⁻¹ * δ * h) = TwistedShimuraCohomology.cw ψ' δ)
    (hc' : ∀ δ, TwistedShimuraCohomology.cw ψ' (h * δ * h⁻¹) = TwistedShimuraCohomology.cw ψ δ) : TwistedShimuraCohomology.Model T E₀ (cj h K) ψ' where
  X := M.X
  f := M.f
  sp := M.sp
  j := conjugateLevelMapToModel M h hK
  pb := isPullback_conjLevel_model M hK
  corr := fun g K' h₁ h₂ h₃ h₄ => correspondence_conjLevel M hK g K' h₁ h₂ h₃ h₄
  red := fun v p => M.red v (T.act p h)
  red_spec := fun v p x hx => M.red_spec v _ x (by
    rw [hx, conjugateLevelMapToModel, ← Category.assoc, T.pt_t])
  red_surj := fun v z => by
    obtain ⟨p, hp⟩ := M.red_surj v z
    exact ⟨T.act p h⁻¹, by show M.red v (T.act (T.act p h⁻¹) h) = z; rw [act_back, hp]⟩
  W := fun v p => M.W v (T.act p h)
  W_act := fun v p δ => by rw [act_conj, M.W_act, hc]
  W_ne := fun v p => M.W_ne v _
  W_red := fun v p p' e => M.W_red v _ _ e
  frob := fun v p δ c a hA hI hy hd hz => by
    have e : T.act (T.act p (δ * c)) h = T.act (T.act p h) ((h⁻¹ * δ * h) * c) := by
      rw [act_conj]; congr 1
      rw [mul_assoc h⁻¹ δ h, mul_assoc h⁻¹ (δ * c) h, mul_assoc h⁻¹ (δ * h) c, mul_assoc δ c h,
        oppositeCentral_mul_comm hz h, mul_assoc δ h c]
    show v.Fr a (M.red v (T.act p h)) (M.red v (T.act (T.act p (δ * c)) h))
    rw [e]
    exact M.frob v _ _ c a (localAtPlace_conj h δ hA) (by rwa [conj_inv, hc]) (by rw [hc]; exact hy) (by rwa [hc]) hz
  Ig := fun v p p' => M.Ig v (T.act p h) (T.act p' h)
  igusa_standard_line := fun v p p' H => M.igusa_standard_line v _ _ H
  ig_N := fun v p δ hW hN => by
    show M.Ig v _ (T.act (T.act p δ) h)
    rw [act_conj]
    exact M.ig_N v _ _ hW (actsTriviallyOnIgusa_conj₂ hc δ hN)
  ig_symm := fun v p p' H => M.ig_symm v _ _ H
  ig_trans := fun v p p' p'' H H' => M.ig_trans v _ _ _ H H'
  ig_act := fun v p p' δ H hP => by
    show M.Ig v (T.act (T.act p δ) h) (T.act (T.act p' δ) h)
    rw [act_conj T p h δ, act_conj T p' h δ]
    exact M.ig_act v _ _ _ H ((conj_mem_parabolic_iff hc δ).2 hP)
  ig_red := fun v p p' H H' => (M.ig_red v _ _ H H').trans (by
    constructor
    · rintro ⟨a, ha, hP, hI⟩
      refine ⟨h * a * h⁻¹, conj_mem_conjLevel₂ a ha, (conj_mem_parabolic_iff hc _).1 (by rwa [conj_conj]), ?_⟩
      show M.Ig v (T.act (T.act p (h * a * h⁻¹)) h) _
      rwa [act_conj, conj_conj]
    · rintro ⟨a, ha, hP, hI⟩
      refine ⟨h⁻¹ * a * h, cjK a ha, (conj_mem_parabolic_iff hc a).2 hP, ?_⟩
      rw [← act_conj]; exact hI)
  ig_free := fun v p a ha H => by
    have H' : M.Ig v (T.act p h) (T.act (T.act p h) (h⁻¹ * a * h)) := by rw [← act_conj]; exact H
    have := actsTriviallyOnIgusa_conj_splitting hc' _ (M.ig_free v _ _ (cjK a ha) H')
    rwa [conj_conj'] at this
  lift := fun v p δ hS H => by
    have H' : M.Ig v (T.act p h) (T.act (T.act p h) (h⁻¹ * δ * h)) := by rw [← act_conj]; exact H
    obtain ⟨q, n, h1, h2, h3⟩ := M.lift v _ _ ((slope_iff hc δ).2 hS) H'
    refine ⟨T.act q h⁻¹, h * n * h⁻¹, ?_, actsTriviallyOnIgusa_conj_splitting hc' n h2, ?_⟩
    · show M.Ig v _ (T.act (T.act q h⁻¹) h)
      rwa [act_back]
    · conv_rhs => rw [← h3]
      rw [← T.act_mul, ← T.act_mul]; congr 1; group
  lift_uniq := fun v p p' δ n n' hS H hn hn' e e' => by
    have e1 : T.act (T.act p h) ((h⁻¹ * δ * h) * (h⁻¹ * n * h)) = T.act p h := by
      conv_rhs => rw [← e]
      rw [← T.act_mul, ← T.act_mul]; congr 1; group
    have e2 : T.act (T.act p' h) ((h⁻¹ * δ * h) * (h⁻¹ * n' * h)) = T.act p' h := by
      conv_rhs => rw [← e']
      rw [← T.act_mul, ← T.act_mul]; congr 1; group
    obtain ⟨m, h1, h2⟩ := M.lift_uniq v _ _ _ _ _ ((slope_iff hc δ).2 hS) H (actsTriviallyOnIgusa_conj₂ hc n hn)
      (actsTriviallyOnIgusa_conj₂ hc n' hn') e1 e2
    refine ⟨h * m * h⁻¹, actsTriviallyOnIgusa_conj_splitting hc' m h1, ?_⟩
    have e3 : p' = T.act (T.act p' h) h⁻¹ := by rw [← T.act_mul, mul_inv_cancel, T.act_one]
    rw [e3, h2, ← T.act_mul, ← T.act_mul]
    simp only [mul_assoc]
  lie := fun v p τ γ lam δ hU hH hS => by
    have hH' : (shift τ h).Hom (shift τ h) γ (I.φ lam) (h⁻¹ * δ * h).1 := by
      refine ⟨hH.1, hH.2.1, ?_⟩
      show UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * (τ.x * h.1) = (τ.x * h.1) * ((h.1)⁻¹ * δ.1 * h.1)
      rw [← mul_assoc, hH.2.2, mul_assoc τ.x, mul_assoc τ.x, mul_assoc (h.1)⁻¹, mul_inv_cancel_left]
    have := M.lie v _ _ γ lam _ (twistedUniformisation_act_shift T hU h) hH' ((slope_iff hc δ).2 hS)
    rwa [hc] at this

theorem aff_C (M : TwistedShimuraCohomology.Model T E₀ K ψ) (hK : T.sm K) (hc : ∀ δ, TwistedShimuraCohomology.cw ψ (h⁻¹ * δ * h) = TwistedShimuraCohomology.cw ψ' δ)
    (hc' : ∀ δ, TwistedShimuraCohomology.cw ψ' (h * δ * h⁻¹) = TwistedShimuraCohomology.cw ψ δ) (H : M.Aff) : (conjugateModel₂ M hK hc hc').Aff := fun v => by
  obtain ⟨U, h1, h2⟩ := H v
  exact ⟨U, h1, fun p hp => h2 (T.act p h) hp⟩
end TwistedShimuraTower

theorem model_conjugation_holds : ModelConj := by
  intro k E₀ _ _ B _ _ _ _ N _ C I T K w ψ ψ' h M hK hψ
  have hc : ∀ δ, TwistedShimuraCohomology.cw ψ (h⁻¹ * δ * h) = TwistedShimuraCohomology.cw ψ' δ := fun δ => by
    rw [← hψ, Tw.conj_conj']
  exact ⟨TwistedShimuraTower.goodAt_conj hc, TwistedShimuraTower.conjugateModel₂ M hK hc hψ, TwistedShimuraTower.aff_C M hK hc hψ⟩
end TwistedShimuraGeometry

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Act Entry Glue HeckeMap Lev IsImageAtLevel₂ LevelStructureCalculus NaiveModuliObject₂ Rel RelCalc Sh ShEx Sp InfiniteLevelPoint₂ TowerPointCalculus sQ)
namespace TwistedShimuraTower
open _root_.UnitaryShimuraModels.Tw
structure Hy : Prop where
  se : ShEx
  hm : HeckeMap
  gf : GenFib
  gs : GenSmooth
  gl : Glue
  rc : RelCalc
  ac : Act
  en : Entry
  lc : LevelStructureCalculus
  bd : PELDatumDictionary
  tc : TowerPointCalculus
  ue : UniformisationExists
  ui : UniformisationRelIffHom
  um : CMPointsAlgebraic

variable (c : TwistedCommonSetting) (H : Hy)
abbrev s0 : 𝓞 c.k →+* c.k := algebraMap _ _
theorem s0_inj : Function.Injective (s0 c) := FaithfulSMul.algebraMap_injective _ _
abbrev φk : c.k →+* Qb := algebraMap c.k Qb
abbrev GenericTowerPoint : Type 1 := InfiniteLevelPoint₂ c.D (sQ c.k)
def ChosenShimuraVariety (i : Lev c.D) : Sh i (s0 c) := Classical.choice (HeckeMaps.nonempty_shimuraModel H.se (s0_inj c) i)
variable {c}
theorem un0 : IsUnit ((sQ c.k) c.D.dis) := HeckeMaps.isUnit_comp_discriminant (s0_inj c) (φk c)
section
include H
theorem r_refl (p : GenericTowerPoint c) : Rel 1 p p := (H.rc c.k c.D Qb (sQ c.k)).1 p
theorem r_trans {δ δ' : c.D.G} {p p' p'' : GenericTowerPoint c} (h : Rel δ p p') (h' : Rel δ' p' p'') : Rel (δ * δ') p p'' :=
  (H.rc c.k c.D Qb (sQ c.k)).2.1 _ _ _ _ _ h h'
theorem r_inv {δ : c.D.G} {p p' : GenericTowerPoint c} (h : Rel δ p p') : Rel δ⁻¹ p' p :=
  (H.rc c.k c.D Qb (sQ c.k)).2.2.1 _ _ _ h
theorem r_free (i : Lev c.D) {a : c.D.G} {p : GenericTowerPoint c} (ha : a ∈ i.K) (h : Rel a p p) : a = 1 :=
  (H.rc c.k c.D Qb (sQ c.k)).2.2.2.2.2 i a p ha h
theorem r_ex (p : GenericTowerPoint c) (δ : c.D.G) : ∃ p', Rel δ p p' := H.ac c.k c.D Qb (sQ c.k) p δ un0
theorem levelObject_iso_iff {i : Lev c.D} {p p' : GenericTowerPoint c} {u u' : NaiveModuliObject₂ i Qb} (h : IsImageAtLevel₂ i p u) (h' : IsImageAtLevel₂ i p' u') :
    u.Iso u' ↔ ∃ a ∈ i.K, Rel a p p' := (H.lc c.k c.D Qb (sQ c.k) i un0).2.2 p p' u u' h h'
theorem lift' (i : Lev c.D) (p : GenericTowerPoint c) :
    ∃ (u : NaiveModuliObject₂ i Qb) (x : Sp Qb ⟶ (ChosenShimuraVariety c H i).X), IsImageAtLevel₂ i p u ∧ x ≫ (ChosenShimuraVariety c H i).c = (ChosenShimuraVariety c H i).pt (φk c) u :=
  HeckeMaps.lift _ (s0_inj c) H.lc H.en (φk c) p
end
def LevelPoint₃ (p : GenericTowerPoint c) (i : Lev c.D) : UnitarySimilitudeShimura.Pts (ChosenShimuraVariety c H i).f (φk c) :=
  ⟨(lift' H i p).choose_spec.choose,
    HeckeMaps.ovr _ _ _ _ (lift' H i p).choose_spec.choose_spec.2⟩
theorem levelPoint_spec (p : GenericTowerPoint c) (i : Lev c.D) :
    ∃ u : NaiveModuliObject₂ i Qb, IsImageAtLevel₂ i p u ∧ (LevelPoint₃ H p i).1 ≫ (ChosenShimuraVariety c H i).c = (ChosenShimuraVariety c H i).pt (φk c) u :=
  ⟨_, (lift' H i p).choose_spec.choose_spec⟩
theorem levelPoint_eq_iff {p p' : GenericTowerPoint c} {i : Lev c.D} : LevelPoint₃ H p i = LevelPoint₃ H p' i ↔ ∃ a ∈ i.K, Rel a p p' := by
  obtain ⟨u, h1, h2⟩ := levelPoint_spec H p i
  obtain ⟨u', h3, h4⟩ := levelPoint_spec H p' i
  have := HeckeMaps.mono_c (ChosenShimuraVariety c H i)
  rw [← levelObject_iso_iff H h1 h3, ← (ChosenShimuraVariety c H i).pt_iff (φk c) u u', ← h2, ← h4]
  constructor
  · intro e; rw [e]
  · intro e; exact Subtype.ext ((cancel_mono _).1 e)
theorem eq_levelPoint {p : GenericTowerPoint c} {i : Lev c.D} {u : NaiveModuliObject₂ i Qb} {x : Sp Qb ⟶ (ChosenShimuraVariety c H i).X} (hu : IsImageAtLevel₂ i p u)
    (hx : x ≫ (ChosenShimuraVariety c H i).c = (ChosenShimuraVariety c H i).pt (φk c) u) : x = (LevelPoint₃ H p i).1 := by
  obtain ⟨u', h1, h2⟩ := levelPoint_spec H p i
  have := HeckeMaps.mono_c (ChosenShimuraVariety c H i)
  have e : u.Iso u' := (levelObject_iso_iff H hu h1).2 ⟨1, one_mem _, r_refl H p⟩
  rw [← cancel_mono (ChosenShimuraVariety c H i).c, hx, h2]
  exact ((ChosenShimuraVariety c H i).pt_iff (φk c) u u').2 e

variable (c) in
def i0 : Lev c.D := ⟨3, 4, 0, 1, Fin.elim0, by norm_num, by norm_num, one_pos, fun s => s.elim0⟩
def iy (y : c.D.V) : Lev c.D :=
  ⟨3, 4, 1, (c.D.tors y).choose, fun _ => y, by norm_num, by norm_num, (c.D.tors y).choose_spec.1,
    fun _ => (c.D.tors y).choose_spec.2⟩
theorem mem_baseLevel_of_mem (y : c.D.V) {a : c.D.G} (h : a ∈ (iy y).K) : a ∈ (i0 c).K := ⟨h.1, h.2.1, fun s => s.elim0⟩

def PtT : Type := Set.range (fun (p : GenericTowerPoint c) (i : Lev c.D) => LevelPoint₃ H p i)
def cls (p : GenericTowerPoint c) : PtT (c := c) H := ⟨fun i => LevelPoint₃ H p i, p, rfl⟩
theorem cls_eq {p p' : GenericTowerPoint c} : cls H p = cls H p' ↔ Rel 1 p p' := by
  constructor
  · intro e
    have e' : ∀ i, LevelPoint₃ H p i = LevelPoint₃ H p' i := fun i => congrFun (congrArg Subtype.val e) i
    obtain ⟨a, ha, hr⟩ := (levelPoint_eq_iff H).1 (e' (i0 c))
    suffices a = 1 by rwa [this] at hr
    refine c.D.G_faith a fun y => ?_
    obtain ⟨b, hb, hr'⟩ := (levelPoint_eq_iff H).1 (e' (iy y))
    have h1 : b * a⁻¹ = 1 := r_free H (i0 c) (mul_mem (mem_baseLevel_of_mem y hb) (inv_mem ha)) (r_trans H hr' (r_inv H hr))
    have h2 : b = a := mul_inv_eq_one.1 h1
    rw [← h2]; exact hb.2.2 (show Fin (iy y).r from (0 : Fin 1))
  · intro h
    exact Subtype.ext (funext fun i => (levelPoint_eq_iff H).2 ⟨1, one_mem _, h⟩)
def rep (P : PtT (c := c) H) : GenericTowerPoint c := P.2.choose
theorem cls_rep (P : PtT (c := c) H) : cls H (rep H P) = P := Subtype.ext P.2.choose_spec
theorem cls_surj : Function.Surjective (cls (c := c) H) := fun P => ⟨_, cls_rep H P⟩
def towerPointAction (P : PtT (c := c) H) (δ : c.D.G) : PtT (c := c) H := cls H (r_ex H (rep H P) δ).choose
theorem rel_iff (p p' : GenericTowerPoint c) (δ : c.D.G) : cls H p' = towerPointAction H (cls H p) δ ↔ Rel δ p p' := by
  have h0 : Rel 1 p (rep H (cls H p)) := (cls_eq H).1 (cls_rep H _).symm
  have h1 := (r_ex H (rep H (cls H p)) δ).choose_spec
  set q := (r_ex H (rep H (cls H p)) δ).choose
  show cls H p' = cls H q ↔ _
  rw [cls_eq]
  constructor
  · intro h
    have := r_trans H (r_trans H h0 h1) (r_inv H h)
    simpa using this
  · intro h
    have := r_trans H (r_trans H (r_inv H h) h0) h1
    simpa using this
theorem act_cls {p q : GenericTowerPoint c} {δ : c.D.G} (h : Rel δ p q) : towerPointAction H (cls H p) δ = cls H q :=
  ((rel_iff H p q δ).2 h).symm
theorem towerPointAction_one (P : PtT (c := c) H) : towerPointAction H P 1 = P := by
  obtain ⟨p, rfl⟩ := cls_surj H P
  exact act_cls H (r_refl H p)
theorem towerPointAction_mul (P : PtT (c := c) H) (δ δ' : c.D.G) : towerPointAction H P (δ * δ') = towerPointAction H (towerPointAction H P δ) δ' := by
  obtain ⟨p, rfl⟩ := cls_surj H P
  obtain ⟨q, hq⟩ := r_ex H p δ
  obtain ⟨r, hr⟩ := r_ex H q δ'
  rw [act_cls H hq, act_cls H hr, act_cls H (r_trans H hq hr)]
end TwistedShimuraTower
end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (IsHeckeMap₂ Lev Rel Sh)
namespace TwistedShimuraTower
open _root_.UnitaryShimuraModels.Tw
variable {c : TwistedCommonSetting} (H : Hy)
section
include H
theorem proper' {i : Lev c.D} (S : Sh i (s0 c)) : IsProper S.f := by
  obtain ⟨m, j, hj, e⟩ := H.gf c c.k (s0 c) (s0_inj c) i S
  rw [← e]
  infer_instance
theorem hm' {i j : Lev c.D} (S : Sh i (s0 c)) (S' : Sh j (s0 c)) {δ : c.D.G}
    (hc : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) :
    ∃ a, IsHeckeMap₂ S S' δ a ∧ IsFinite a ∧ Etale a ∧ Surjective a ∧ ∀ a', IsHeckeMap₂ S S' δ a' → a' = a :=
  H.hm c.k c.D c.k (s0 c) (s0_inj c) (fun _ S => proper' H S) i j δ S S' hc
theorem isHeckeMap_id {i : Lev c.D} (S : Sh i (s0 c)) {δ : c.D.G} (hδ : δ ∈ i.K) :
    IsHeckeMap₂ S S δ (𝟙 _) := by
  refine ⟨Category.id_comp _, fun Ω _ _ _ s p p' u u' x hr hu hu' hx => ?_⟩
  have h1 : u.Iso u' := ((H.lc c.k c.D Ω (s.comp (s0 c)) i (HeckeMaps.isUnit_comp_discriminant (s0_inj c) s)).2.2 p p' u u' hu hu').2
    ⟨δ, hδ, hr⟩
  rw [Category.id_comp, hx]
  exact (S.pt_iff s u u').2 h1
theorem exists_iso_isHeckeMap {i j : Lev c.D} (S : Sh i (s0 c)) (S' : Sh j (s0 c)) {δ : c.D.G}
    (c1 : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) (c2 : ∀ a ∈ j.K, δ * a * δ⁻¹ ∈ i.K) :
    ∃ e : S.X ≅ S'.X, IsHeckeMap₂ S S' δ e.hom := by
  obtain ⟨a, ha, -⟩ := hm' H S S' c1
  obtain ⟨b, hb, -⟩ := hm' H S' S (δ := δ⁻¹) (by simpa using c2)
  have h1 := HeckeMaps.comp (s0_inj c) H.en H.ac H.rc ha hb
  have h2 := HeckeMaps.comp (s0_inj c) H.en H.ac H.rc hb ha
  rw [mul_inv_cancel] at h1
  rw [inv_mul_cancel] at h2
  have e1 : a ≫ b = 𝟙 _ := HeckeMaps.uniq (s0_inj c) H.lc H.en H.ac H.gl (proper' H S) (proper' H S) h1
    (isHeckeMap_id H S (one_mem _))
  have e2 : b ≫ a = 𝟙 _ := HeckeMaps.uniq (s0_inj c) H.lc H.en H.ac H.gl (proper' H S') (proper' H S') h2
    (isHeckeMap_id H S' (one_mem _))
  exact ⟨⟨a, b, e1, e2⟩, ha⟩
end
def hk (i j : Lev c.D) (δ : c.D.G) (hc : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) : (ChosenShimuraVariety c H i).X ⟶ (ChosenShimuraVariety c H j).X :=
  (hm' H (ChosenShimuraVariety c H i) (ChosenShimuraVariety c H j) hc).choose
theorem heckeMap_spec (i j : Lev c.D) (δ : c.D.G) (hc : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) :
    IsHeckeMap₂ (ChosenShimuraVariety c H i) (ChosenShimuraVariety c H j) δ (hk H i j δ hc) ∧ IsFinite (hk H i j δ hc) ∧ Etale (hk H i j δ hc) :=
  ⟨(hm' H _ _ hc).choose_spec.1, (hm' H _ _ hc).choose_spec.2.1, (hm' H _ _ hc).choose_spec.2.2.1⟩
theorem eq_heckeMap {i j : Lev c.D} {δ : c.D.G} (hc : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K)
    {a : (ChosenShimuraVariety c H i).X ⟶ (ChosenShimuraVariety c H j).X} (h : IsHeckeMap₂ (ChosenShimuraVariety c H i) (ChosenShimuraVariety c H j) δ a) : a = hk H i j δ hc :=
  (hm' H _ _ hc).choose_spec.2.2.2.2 a h
theorem heckeMap_comp {i j l : Lev c.D} {δ δ' δ'' : c.D.G} (e : δ * δ' = δ'')
    (h₁ : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) (h₂ : ∀ a ∈ j.K, δ'⁻¹ * a * δ' ∈ l.K)
    (h₃ : ∀ a ∈ i.K, δ''⁻¹ * a * δ'' ∈ l.K) : hk H i j δ h₁ ≫ hk H j l δ' h₂ = hk H i l δ'' h₃ := by
  subst e
  exact eq_heckeMap H h₃ (HeckeMaps.comp (s0_inj c) H.en H.ac H.rc (heckeMap_spec H _ _ _ h₁).1 (heckeMap_spec H _ _ _ h₂).1)
theorem hk_mem {i : Lev c.D} {δ : c.D.G} (hδ : δ ∈ i.K) (h₁ : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ i.K) :
    hk H i i δ h₁ = 𝟙 _ := (eq_heckeMap H h₁ (isHeckeMap_id H _ hδ)).symm
theorem levelPoint_comp_heckeMap {i j : Lev c.D} {δ : c.D.G} (hc : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) {p q : GenericTowerPoint c} (hr : Rel δ p q) :
    (LevelPoint₃ H p i).1 ≫ hk H i j δ hc = (LevelPoint₃ H q j).1 := by
  obtain ⟨u, hu, hx⟩ := levelPoint_spec H p i
  obtain ⟨u', hu', -⟩ := levelPoint_spec H q j
  have := (heckeMap_spec H i j δ hc).1.2 Qb (φk c) p q u u' _ hr hu hu' hx
  exact eq_levelPoint H hu' (by simpa only [Category.assoc] using this)
theorem levelPoint_surjective {i : Lev c.D} (x : UnitarySimilitudeShimura.Pts (ChosenShimuraVariety c H i).f (φk c)) : ∃ p, LevelPoint₃ H p i = x := by
  obtain ⟨u, p, hu, hp⟩ := HeckeMaps.pts (ChosenShimuraVariety c H i) (s0_inj c) H.lc (φk c) x.1 x.2
  exact ⟨p, Subtype.ext (eq_levelPoint H hp hu.symm).symm⟩
end TwistedShimuraTower
end TwistedShimuraGeometry

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Lev Rel cj)
namespace TwistedShimuraTower
open _root_.UnitaryShimuraModels.Tw
export _root_.UnitaryShimuraModels.Tw (conjSubgroup_conjSubgroup₂ conjSubgroup_one₂ mem_conjSubgroup_iff₉)
variable {c : TwistedCommonSetting} (H : Hy)
abbrev GG (c : TwistedCommonSetting) : Type := TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup c.B c.C
theorem mem_levelSubgroup_iff {i : Lev c.D} {x : GG c} : x ∈ c.b.K i ↔ c.b.eG.symm x ∈ i.K := Subgroup.mem_map_equiv
theorem mem_bK' {i : Lev c.D} {a : c.D.G} : c.b.eG a ∈ c.b.K i ↔ a ∈ i.K := by simp [mem_levelSubgroup_iff]
variable (c) in
def SmP (K : Subgroup (GG c)) : Prop := ∃ (i : Lev c.D) (h : GG c), K = cj h (c.b.K i)
theorem isSmall_levelSubgroup (i : Lev c.D) : SmP c (c.b.K i) := ⟨i, 1, (conjSubgroup_one₂ _).symm⟩
theorem isSmall_conj (K : Subgroup (GG c)) (g : GG c) (h : SmP c K) : SmP c (K.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨i, a, rfl⟩ := h
  exact ⟨i, g * a, conjSubgroup_conjSubgroup₂ g a _⟩
def ch (K : Subgroup (GG c)) : Lev c.D × GG c :=
  if h : SmP c K then (h.choose, h.choose_spec.choose) else (i0 c, 1)
abbrev lv (K : Subgroup (GG c)) : Lev c.D := (ch K).1
abbrev hh (K : Subgroup (GG c)) : GG c := (ch K).2
theorem eq_conj_levelSubgroup_of_isSmall {K : Subgroup (GG c)} (h : SmP c K) : K = cj (hh K) (c.b.K (lv K)) := by
  simp only [lv, hh, ch, dif_pos h]
  exact h.choose_spec.choose_spec
theorem mem_K {K : Subgroup (GG c)} (h : SmP c K) {a : GG c} : a ∈ K ↔ (hh K)⁻¹ * a * hh K ∈ c.b.K (lv K) :=
  (SetLike.ext_iff.1 (eq_conj_levelSubgroup_of_isSmall h) a).trans mem_conjSubgroup_iff₉
def dt (g : GG c) (K' K : Subgroup (GG c)) : c.D.G := c.b.eG.symm ((hh K')⁻¹ * g * hh K)
theorem transitionElement_image (g : GG c) (K' K : Subgroup (GG c)) : c.b.eG (dt g K' K) = (hh K')⁻¹ * g * hh K := by simp [dt]
theorem transitionElement_conj_mem {g : GG c} {K' K : Subgroup (GG c)} (h₁ : SmP c K') (h₂ : SmP c K)
    (h₃ : ∀ a ∈ K', g⁻¹ * a * g ∈ K) : ∀ a ∈ (lv K').K, (dt g K' K)⁻¹ * a * dt g K' K ∈ (lv K).K := by
  intro a ha
  rw [← mem_bK', map_mul, map_mul, map_inv, transitionElement_image]
  have m1 : hh K' * c.b.eG a * (hh K')⁻¹ ∈ K' := (mem_K h₁).2 (by simpa [mul_assoc] using mem_bK'.2 ha)
  have m3 := (mem_K h₂).1 (h₃ _ m1)
  convert m3 using 1
  group
theorem transitionElement_mul (g g' : GG c) (K'' K' K : Subgroup (GG c)) : dt g K'' K' * dt g' K' K = dt (g * g') K'' K := by
  apply c.b.eG.injective
  rw [map_mul, transitionElement_image, transitionElement_image, transitionElement_image]
  group
theorem transitionElement_mem {g : GG c} {K : Subgroup (GG c)} (h : SmP c K) (hg : g ∈ K) : dt g K K ∈ (lv K).K := by
  rw [← mem_bK', transitionElement_image]
  exact (mem_K h).1 hg

def act (P : PtT (c := c) H) (g : GG c) : PtT (c := c) H := towerPointAction H P (c.b.eG.symm g)
theorem act_one (P : PtT (c := c) H) : act H P 1 = P := by rw [act, map_one, towerPointAction_one]
theorem act_mul (P : PtT (c := c) H) (g h : GG c) : act H P (g * h) = act H (act H P g) h := by
  rw [act, map_mul, towerPointAction_mul]; rfl
theorem act_inv (P : PtT (c := c) H) (h : GG c) : act H (act H P h⁻¹) h = P := by
  rw [← act_mul, inv_mul_cancel, act_one]
theorem act_inv' (P : PtT (c := c) H) (h : GG c) : act H (act H P h) h⁻¹ = P := by
  rw [← act_mul, mul_inv_cancel, act_one]
def pt (K : Subgroup (GG c)) (P : PtT (c := c) H) : UnitarySimilitudeShimura.Pts (ChosenShimuraVariety c H (lv K)).f (φk c) := (act H P (hh K)).1 (lv K)
theorem pt_cls {K : Subgroup (GG c)} {P : PtT (c := c) H} {p : GenericTowerPoint c} (e : cls H p = act H P (hh K)) :
    pt H K P = LevelPoint₃ H p (lv K) := by
  rw [pt, ← e]; rfl
theorem rel_act (p p' : GenericTowerPoint c) (g : GG c) : cls H p' = act H (cls H p) g ↔ Rel (c.b.eG.symm g) p p' :=
  rel_iff H p p' _
end TwistedShimuraTower
end TwistedShimuraGeometry

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Rel cj)
namespace TwistedShimuraTower
open _root_.UnitaryShimuraModels.Tw
export _root_.UnitaryShimuraModels.Tw (mem_conjSubgroup_iff₉)
variable {c : TwistedCommonSetting} (H : Hy)

theorem tg : IsTopologicalGroup (GG c) := by
  have : IsModuleTopology (Ad c.k) (Ad c.k ⊗[c.k] c.B) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing (Ad c.k) (Ad c.k ⊗[c.k] c.B)
  infer_instance
theorem isOpen_conjSubgroup₃ {U : Subgroup (GG c)} (h : GG c) (hU : IsOpen (U : Set (GG c))) :
    IsOpen (cj h U : Set (GG c)) := by
  have := tg (c := c)
  have e : (cj h U : Set (GG c)) = (fun a => h⁻¹ * a * h) ⁻¹' (U : Set (GG c)) := by
    ext a; exact mem_conjSubgroup_iff₉
  rw [e]
  exact hU.preimage (by fun_prop)
theorem isCompact_conjSubgroup₂ {U : Subgroup (GG c)} (h : GG c) (hU : IsCompact (U : Set (GG c))) :
    IsCompact (cj h U : Set (GG c)) := by
  have := tg (c := c)
  have e : (cj h U : Set (GG c)) = (fun a => h * a * h⁻¹) '' (U : Set (GG c)) := by
    ext a; simp [cj, MulAut.conj_apply]
  rw [e]
  exact hU.image (by fun_prop)
section
include H
theorem isOpen_isCompact_of_isSmall (K : Subgroup (GG c)) (hK : SmP c K) : IsOpen (K : Set (GG c)) ∧ IsCompact (K : Set (GG c)) := by
  obtain ⟨i, h, rfl⟩ := hK
  have := (H.bd c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base).1 i
  exact ⟨isOpen_conjSubgroup₃ h this.1, isCompact_conjSubgroup₂ h this.2⟩
theorem exists_isSmall_normal_le_inf (K U : Subgroup (GG c)) (hK : SmP c K) (hU : IsOpen (U : Set (GG c))) :
    ∃ K' ≤ K ⊓ U, SmP c K' ∧ ∀ a ∈ K, ∀ b ∈ K', a * b * a⁻¹ ∈ K' := by
  obtain ⟨i, h, rfl⟩ := hK
  obtain ⟨j, h1, h2⟩ := (H.bd c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base).2.1 i (cj h⁻¹ U) (isOpen_conjSubgroup₃ _ hU)
  refine ⟨cj h (c.b.K j), fun a ha => ?_, ⟨j, h, rfl⟩, fun a ha b hb => mem_conjSubgroup_iff₉.2 ?_⟩
  · have m := h1 (mem_conjSubgroup_iff₉.1 ha)
    refine ⟨mem_conjSubgroup_iff₉.2 m.1, ?_⟩
    have := mem_conjSubgroup_iff₉.1 m.2
    simpa [mul_assoc] using this
  · have ma := mem_levelSubgroup_iff.1 (mem_conjSubgroup_iff₉.1 ha)
    have mb := mem_levelSubgroup_iff.1 (mem_conjSubgroup_iff₉.1 hb)
    have := h2 _ ma.1 _ mb
    rw [← mem_bK'] at this
    convert this using 1
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
    group
end

theorem pt_surj' (K : Subgroup (GG c)) (x : UnitarySimilitudeShimura.Pts (ChosenShimuraVariety c H (lv K)).f (φk c)) : ∃ P, pt H K P = x := by
  obtain ⟨p, hp⟩ := levelPoint_surjective H x
  exact ⟨act H (cls H p) (hh K)⁻¹, by rw [pt_cls H (act_inv H _ _).symm, hp]⟩

theorem pt_eq' (K : Subgroup (GG c)) (P P' : PtT (c := c) H) (hK : SmP c K) :
    pt H K P = pt H K P' ↔ ∃ a ∈ K, P' = act H P a := by
  obtain ⟨p, e⟩ := cls_surj H (act H P (hh K))
  obtain ⟨p', e'⟩ := cls_surj H (act H P' (hh K))
  rw [pt_cls H e, pt_cls H e', levelPoint_eq_iff]
  constructor
  · rintro ⟨a, ha, hr⟩
    refine ⟨hh K * c.b.eG a * (hh K)⁻¹, (mem_K hK).2 (by simpa [mul_assoc] using mem_bK'.2 ha), ?_⟩
    have h1 : cls H p' = act H (cls H p) (c.b.eG a) := (rel_act H p p' _).2 (by simpa using hr)
    rw [e, e', ← act_mul] at h1
    rw [← act_inv' H P' (hh K), h1, ← act_mul]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨c.b.eG.symm ((hh K)⁻¹ * a * hh K), mem_levelSubgroup_iff.1 ((mem_K hK).1 ha), ?_⟩
    refine (rel_act H p p' _).1 ?_
    rw [e, e', ← act_mul, ← act_mul]
    congr 1; group

theorem pt_free' (K : Subgroup (GG c)) (P : PtT (c := c) H) (a : GG c) (hK : SmP c K) (ha : a ∈ K)
    (hf : act H P a = P) : a = 1 := by
  obtain ⟨p, e⟩ := cls_surj H (act H P (hh K))
  have hr : Rel (c.b.eG.symm ((hh K)⁻¹ * a * hh K)) p p := by
    refine (rel_act H p p _).1 ?_
    rw [e, ← act_mul]
    have : hh K * ((hh K)⁻¹ * a * hh K) = a * hh K := by group
    rw [this, act_mul, hf]
  have h1 := r_free H (lv K) (mem_levelSubgroup_iff.1 ((mem_K hK).1 ha)) hr
  have h2 : (hh K)⁻¹ * a * hh K = 1 := by
    have := congrArg c.b.eG h1
    rwa [MulEquiv.apply_symm_apply, map_one] at this
  have h3 : a = hh K * ((hh K)⁻¹ * a * hh K) * (hh K)⁻¹ := by group
  rw [h3, h2]; group

theorem pt_t' (g : GG c) (K' K : Subgroup (GG c)) (h₁ : SmP c K') (h₂ : SmP c K)
    (h₃ : ∀ a ∈ K', g⁻¹ * a * g ∈ K) (P : PtT (c := c) H) :
    (pt H K' P).1 ≫ hk H (lv K') (lv K) (dt g K' K) (transitionElement_conj_mem h₁ h₂ h₃) = (pt H K (act H P g)).1 := by
  obtain ⟨p, e⟩ := cls_surj H (act H P (hh K'))
  obtain ⟨q, hr⟩ := r_ex H p (dt g K' K)
  have e' : cls H q = act H (act H P g) (hh K) := by
    have : cls H q = act H (cls H p) ((hh K')⁻¹ * g * hh K) := (rel_act H p q _).2 hr
    rw [this, e, ← act_mul, ← act_mul]
    congr 1; group
  rw [pt_cls H e, pt_cls H e']
  exact levelPoint_comp_heckeMap H _ hr
end TwistedShimuraTower
end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Act Entry Glue HeckeMap Lev IsImageAtLevel₂ LevelStructureCalculus Rel RelCalc Sh ShEx InfiniteLevelPoint₂ TowerPointCalculus sC sQ)
namespace TwistedShimuraTower
open _root_.UnitaryShimuraModels.Tw
variable {c : TwistedCommonSetting} (H : Hy)
def UnT (P : PtT (c := c) H) (τ : TwistedShimuraCohomology.Tri c.C c.I) : Prop :=
  ∃ (p : GenericTowerPoint c) (p' : c.ComplexTowerPoint), cls H p = P ∧ InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ p p' ∧ c.Un p' τ
section
include H
theorem exists_baseChange_point (p : GenericTowerPoint c) : ∃ p' : c.ComplexTowerPoint, InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ p p' :=
  (H.tc c.k c.D Qb ℂ (sQ c.k) (sC c.k c.I.φ) c.I.φ rfl un0).1 p
theorem rel_iff_rel_baseChange {p q : GenericTowerPoint c} {p' q' : c.ComplexTowerPoint} (δ : c.D.G) (h : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ p p') (h' : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ q q') :
    Rel δ p q ↔ Rel δ p' q' :=
  (H.tc c.k c.D Qb ℂ (sQ c.k) (sC c.k c.I.φ) c.I.φ rfl un0).2.1 p q p' q' δ h h'
theorem exists_tower_uniformisation (P : PtT (c := c) H) : ∃ τ, UnT H P τ := by
  obtain ⟨p, rfl⟩ := cls_surj H P
  obtain ⟨p', hp⟩ := exists_baseChange_point H p
  obtain ⟨τ, hτ⟩ := H.ue c p'
  exact ⟨τ, p, p', rfl, hp, hτ⟩
theorem tower_uniformisation_iff (P : PtT (c := c) H) (τ) (P' : PtT (c := c) H) (τ') (δ : GG c) (h : UnT H P τ)
    (h' : UnT H P' τ') : P = act H P' δ ↔ ∃ γ lam, TwistedShimuraCohomology.Tri.Hom τ τ' γ lam δ.1 := by
  obtain ⟨p, q, rfl, b, u⟩ := h
  obtain ⟨p', q', rfl, b', u'⟩ := h'
  have e := (H.ui c).1 q q' τ τ' (c.b.eG.symm δ) u u'
  rw [MulEquiv.apply_symm_apply] at e
  rw [← e, ← rel_iff_rel_baseChange H _ b' b]
  exact rel_act H p' p δ
theorem tower_uniformisation_hom (P : PtT (c := c) H) (τ τ') (γ lam) (h : UnT H P τ) (hh : TwistedShimuraCohomology.Tri.Hom τ τ' γ lam 1) :
    UnT H P τ' := by
  obtain ⟨p, q, e, b, u⟩ := h
  exact ⟨p, q, e, b, (H.ui c).2.1 q τ τ' γ lam u hh⟩
theorem exists_uniformisation_of_cm (τ : TwistedShimuraCohomology.Tri c.C c.I) (γ lam δ) (h : TwistedShimuraCohomology.Tri.Hom τ τ γ lam δ)
    (hd : (minpoly c.k (γ : c.B)).natDegree = c.D.N) : ∃ P, UnT H P τ := by
  obtain ⟨p, p', b, u⟩ := H.um c τ γ lam δ h hd
  exact ⟨cls H p, p, p', rfl, b, u⟩
theorem uniformisation_cls_iff (p : GenericTowerPoint c) (τ) : UnT H (cls H p) τ ↔ ∃ p' : c.ComplexTowerPoint, InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ p p' ∧ c.Un p' τ := by
  constructor
  · rintro ⟨p₁, q, e, b, u⟩
    obtain ⟨p', hp⟩ := exists_baseChange_point H p
    exact ⟨p', hp, (H.ui c).2.2.1 q p' τ u ((rel_iff_rel_baseChange H 1 b hp).1 ((cls_eq H).1 e))⟩
  · rintro ⟨p', b, u⟩
    exact ⟨p, p', rfl, b, u⟩
end

def TT : TwistedShimuraCohomology.Tower c.C c.I where
  sm := SmP c
  small_isOpen_isCompact := isOpen_isCompact_of_isSmall H
  sm_conj := isSmall_conj
  small_cofinal := exists_isSmall_normal_le_inf H
  S K := (ChosenShimuraVariety c H (lv K)).X
  f K := (ChosenShimuraVariety c H (lv K)).f
  sp K _ := ⟨H.gs c _ _, H.gf c c.k (s0 c) (s0_inj c) _ _⟩
  t g K' K h₁ h₂ h₃ := hk H _ _ (dt g K' K) (transitionElement_conj_mem h₁ h₂ h₃)
  t_over g K' K h₁ h₂ h₃ := (heckeMap_spec H _ _ _ _).1.1
  transition_finiteEtale₂ g K' K h₁ h₂ h₃ := ⟨(heckeMap_spec H _ _ _ _).2.1, (heckeMap_spec H _ _ _ _).2.2⟩
  t_comp g h K'' K' K h₀ h₁ h₂ h₃ h₄ h₅ := heckeMap_comp H (transitionElement_mul g h K'' K' K) _ _ _
  t_mem g K h₁ h₃ hg := hk_mem H (transitionElement_mem h₁ hg) _
  Pt := PtT H
  act := act H
  act_one := act_one H
  act_mul := act_mul H
  pt K P := pt H K P
  pt_surj K _ := pt_surj' H K
  pt_eq K P P' hK := pt_eq' H K P P' hK
  pt_free K P a hK ha hf := pt_free' H K P a hK ha hf
  pt_t g K' K h₁ h₂ h₃ P := pt_t' H g K' K h₁ h₂ h₃ P
  Un := UnT H
  un_ex := exists_tower_uniformisation H
  un_iff := tower_uniformisation_iff H
  hom_property := tower_uniformisation_hom H
  cmPoint_algebraic := exists_uniformisation_of_cm H

theorem iso' (i : Lev c.D) (S : Sh i (algebraMap (𝓞 c.k) c.k)) :
    ∃ e : (TT H).S (c.b.K i) ≅ S.X, e.hom ≫ S.f = (TT H).f _ ∧ ∀ p u, IsImageAtLevel₂ i p u →
      ((TT H).pt (c.b.K i) (cls H p)).1 ≫ e.hom ≫ S.c = S.pt (algebraMap c.k Qb) u := by
  have hS := isSmall_levelSubgroup (c := c) i
  set δ : c.D.G := c.b.eG.symm (hh (c.b.K i))⁻¹ with hδ
  have eδ : c.b.eG δ = (hh (c.b.K i))⁻¹ := by simp [hδ]
  have c1 : ∀ a ∈ (lv (c.b.K i)).K, δ⁻¹ * a * δ ∈ i.K := fun a ha => by
    rw [← mem_bK', map_mul, map_mul, map_inv, eδ, inv_inv]
    exact (mem_K hS).2 (by simpa [mul_assoc] using mem_bK'.2 ha)
  have c2 : ∀ a ∈ i.K, δ * a * δ⁻¹ ∈ (lv (c.b.K i)).K := fun a ha => by
    rw [← mem_bK', map_mul, map_mul, map_inv, eδ, inv_inv]
    exact (mem_K hS).1 (mem_bK'.2 ha)
  obtain ⟨e, he⟩ := exists_iso_isHeckeMap H (ChosenShimuraVariety c H (lv (c.b.K i))) S c1 c2
  refine ⟨e, he.1, fun p u hu => ?_⟩
  obtain ⟨p₁, hp₁⟩ := r_ex H p δ⁻¹
  have e' : cls H p₁ = act H (cls H p) (hh (c.b.K i)) := by
    refine (rel_act H p p₁ _).2 ?_
    have : c.b.eG.symm (hh (c.b.K i)) = δ⁻¹ := by simp [hδ]
    rwa [this]
  show (pt H (c.b.K i) (cls H p)).1 ≫ e.hom ≫ S.c = _
  rw [pt_cls H e']
  obtain ⟨u₁, a, b⟩ := levelPoint_spec H p₁ (lv (c.b.K i))
  have hr : Rel δ p₁ p := by simpa using r_inv H hp₁
  exact he.2 Qb (φk c) p₁ p u₁ u _ hr a hu b

def LL : ShimuraTowerIdentification c (TT H) where
  cls := cls H
  surj := cls_surj H
  rel p p' δ := (rel_act H p p' _).trans (by simp)
  sm _ := Iff.rfl
  iso := iso' H
  un := uniformisation_cls_iff H
end TwistedShimuraTower

theorem exists_tower₂ (se : ShEx) (hm : HeckeMap) (gf : GenFib) (gs : GenSmooth) (gl : Glue) (rc : RelCalc)
    (ac : Act) (en : Entry) (lc : LevelStructureCalculus) (bd : PELDatumDictionary) (tc : TowerPointCalculus) (ue : UniformisationExists) (ui : UniformisationRelIffHom) (um : CMPointsAlgebraic) :
    TowerEx := fun c =>
  have H : TwistedShimuraTower.Hy := ⟨se, hm, gf, gs, gl, rc, ac, en, lc, bd, tc, ue, ui, um⟩
  ⟨TwistedShimuraTower.TT H, ⟨TwistedShimuraTower.LL H⟩⟩
end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
