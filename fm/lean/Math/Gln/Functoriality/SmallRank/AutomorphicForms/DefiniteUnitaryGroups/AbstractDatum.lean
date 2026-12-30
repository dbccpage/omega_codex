import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.SteinbergCondition
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Defs
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.CongruenceSubgroupCharacter
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ}
def PrincipalCongruenceSubgroup₅ {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a m : ℕ) : Subgroup (Gv v a) :=
  Subgroup.closure {g | g ∈ Kx v a ∧ ∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(m : ℤ))}
section
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
  (D : Fac F L T a Γ U) {n : Type} [Fintype n] [DecidableEq n]
def Fac.act {m d : ℕ} (ξ : Γ →* Matrix (Fin d) (Fin d) (Ql l)) (w : Pl L) (h : Gv w a) :
    Module.End (Ql l) (Γ → Fin m × Fin d → Ql l) :=
  sh (fun g => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) (Ql l)) (ξ g)) (D.i w h) 1
def Fac.levelAtPlaces (Q : Finset (Pl L)) (J : ∀ w : Pl L, Subgroup (Gv w a)) : Subgroup Γ :=
  U ⊓ ⨅ w ∈ Q, (J w).comap (D.p w)
def Fac.CharacterIsotypicForms (Δ : Subgroup Γ) (τ : Γ → Matrix n n (Ql l)) (Q : Finset (Pl L))
    (J : ∀ w : Pl L, Subgroup (Gv w a)) (η : ∀ w : Pl L, Gv w a → Ql l) : Submodule (Ql l) (Γ → n → Ql l) :=
  AlgebraicForms₃ Δ (D.levelAtPlaces Q J) fun g => (∏ w ∈ Q, η w (D.p w g⁻¹)) • τ g
def IsAdmissibleOpenLevel (F : Fld) (T : Finset (Ideal Zb)) (Q : Finset (Pl L)) (J : ∀ w : Pl L, Subgroup (Gv w a))
    (η : ∀ w : Pl L, Gv w a → Ql l) : Prop :=
  (∀ w ∈ Q, Gd F T w ∧ J w ≤ Kx w a ∧ η w 1 = 1 ∧ (∀ x ∈ J w, ∀ y ∈ J w, η w (x * y) = η w x * η w y) ∧
    ∃ m, PrincipalCongruenceSubgroup₅ w a m ≤ J w ∧ ∀ x ∈ PrincipalCongruenceSubgroup₅ w a m, η w x = 1) ∧ ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart F w w'
end
structure HasPrescribedLocalTypes {K : Fld} [NumberField K] (T : Finset (Ideal Zb)) (wt : (K →+* ℂ) → Fin a → ℤ)
    (π' π : Cusp K (Fin a)) : Prop where
  conjSelfDual₂ : PolarisedDeformation.IsUnitaryConjSelfDual π
  wt : π.Wt wt
  inert : ∀ P : Ideal Zb, P.IsMaximal → ¬ PolarisedDeformation.Spl K P → PolarisedDeformation.Sph π P
  ut : ∀ P : Ideal Zb, P.IsMaximal → ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → PolarisedDeformation.IsUnramifiedTwistAt π π' P

structure DefiniteUnitaryGroupDatum (l : ℕ) [Fact l.Prime] (a : ℕ) (K : Fld) [NumberField K] (T : Finset (Ideal Zb)) : Type 1 where
  Γ : Type
  [grp : Group Γ]
  Δ : Subgroup Γ
  U : Subgroup Γ
  D : Fac (PolarisedDeformation.kp K) K T a Γ U
  n : ℕ
  ρ : Γ → Matrix (Fin n) (Fin n) (Ql l)
  rep : RepOn U ρ
  inv : ∀ w, Gd (PolarisedDeformation.kp K) T w → ∀ g h, ρ (g * D.i w h) = ρ g
  int : ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ g i j, ρ g i j ∈ OE E
  cls : ∃ X : Finset Γ, ∀ x, ∃ δ ∈ Δ, ∃ y ∈ X, ∃ u ∈ U, x = δ * y * u
  fin : ∀ x, Finite ↥(U ⊓ Δ.map (MulAut.conj x).toMonoidHom)
  emb : ∀ w, Gd (PolarisedDeformation.kp K) T w → ∀ δ ∈ Δ, D.p w δ = 1 → δ = 1
  tors : ∀ δ ∈ Δ, ∀ p : ℕ, p.Prime → orderOf δ = p → (Gal (cyc p)).relIndex (Gal K) ≤ a
attribute [instance] DefiniteUnitaryGroupDatum.grp
def DefiniteUnitaryGroupDatum.τ {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} (𝒢 : DefiniteUnitaryGroupDatum l a K T) {d : ℕ}
    (ξ : 𝒢.Γ →* Matrix (Fin d) (Fin d) (Ql l)) (g : 𝒢.Γ) : Matrix (Fin 𝒢.n × Fin d) (Fin 𝒢.n × Fin d) (Ql l) :=
  Matrix.kroneckerMap (· * ·) (𝒢.ρ g) (ξ g)
structure UnitaryFormsDatum {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} (𝒢 : DefiniteUnitaryGroupDatum l a K T) (ι : Ql l ≃+* ℂ)
    (wt : (K →+* ℂ) → Fin a → ℤ) (π' : Cusp K (Fin a)) : Type 1 where
  d : ℕ
  pos : 0 < d
  ξ : 𝒢.Γ →* Matrix (Fin d) (Fin d) (Ql l)
  zero : wt = 0 → d = 1 ∧ ξ = 1
  ξ1 : ∀ w, Gd (PolarisedDeformation.kp K) T w → (l : 𝓞 K) ∉ w.asIdeal → ∀ h, ξ (𝒢.D.i w h) = 1
  int : ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ u ∈ 𝒢.U, ∀ i j, ξ u i j ∈ OE E
  deep : ∃ m, ∀ u ∈ 𝒢.U, (∀ w : Pl K, (l : 𝓞 K) ∈ w.asIdeal →
    ∃ w', ¬ Apart (PolarisedDeformation.kp K) w w' ∧ 𝒢.D.p w' u ∈ PrincipalCongruenceSubgroup₅ w' a m) → ∀ i j, ‖(ξ u - 1) i j‖ < 1
  X : Type
  V : X → Submodule (Ql l) (𝒢.Γ → Fin 𝒢.n × Fin d → Ql l)
  π : X → Cusp K (Fin a)
  mem : ∀ x, HasPrescribedLocalTypes T wt π' (π x)
  desc : ∀ σ, HasPrescribedLocalTypes T wt π' σ → ∃ x, π x = σ
  stab : ∀ x w, Gd (PolarisedDeformation.kp K) T w → ∀ h, ∀ f ∈ V x, 𝒢.D.act ξ w h f ∈ V x
  span : ∀ Q J η, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η →
    𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ ξ) Q J η ≤ ⨆ x, V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ ξ) Q J η
  loc : ∀ x w, Gd (PolarisedDeformation.kp K) T w → V x ≤ Submodule.span (Ql l)
    {f | ∃ φ : ((π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin d → Ql l), (∀ y, φ y ∈ V x) ∧
      (∀ h y, φ (((π x).loc w).π h y) = 𝒢.D.act ξ w h (φ y)) ∧ ∃ y, f = φ y}
  glob : ∀ x Q J η, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η →
    (∀ w ∈ Q, Iso ((π x).loc w).π (J w) (fun g => ι (η w g)) ≠ ⊥) →
    (∀ w, Gd (PolarisedDeformation.kp K) T w → (∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') → ((π x).loc w).Sph) →
    V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ ξ) Q J η ≠ ⊥

def IsDominantConjSelfDualWeight {K : Fld} (wt : (K →+* ℂ) → Fin a → ℤ) : Prop := ∀ φ, Antitone (wt φ) ∧
  ∀ i, wt (NumberField.ComplexEmbedding.conjugate φ) i = -wt φ i.rev

namespace T
def DefiniteUnitaryDatumExists : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (π' : Cusp K (Fin a)), Odd a → 1 < a → PolarisedDeformation.Fd K → PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T →
  T.Nonempty → PolarisedDeformation.IsUnitaryConjSelfDual π' → (∀ P ∈ T, PolarisedDeformation.Spl K P ∧ (l : Zb) ∉ P ∧ PolarisedDeformation.IsSupercuspidalAt₂ π' P) →
  ∃ 𝒢 : DefiniteUnitaryGroupDatum l a K T, ∀ wt, IsDominantConjSelfDualWeight wt →
    (wt = 0 ∨ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P) → Nonempty (UnitaryFormsDatum 𝒢 ι wt π')
end T
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (supp)

namespace TameTaylorWilesSystems
namespace T
def GaloisWeilCompatibility : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (R : Rep n (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal)
  (ξ : Fin n → BaseChangeAndInduction.Chr (PolarisedDeformation.pt K P hP)), PolarisedDeformation.Rg π → π.Wt 0 → PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) R →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) → PolarisedDeformation.HasOtherSupercuspidalPlace l π P → (l : Zb) ∉ P → (∀ i, Continuous (ξ i)) →
  supp (PolarisedDeformation.clP π P hP) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) → (∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu _ 1) →
  (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal K, R g ^ e = 1) ∧ ∀ g : (PolarisedDeformation.pt K P hP).W,
    ι (gen R g).val.trace = ∑ i, WeilDeligneTheory.chQ (PolarisedDeformation.pt K P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (n : ℂ)) / 2)) g
def AutOf : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (T₀ T : Finset (Ideal Zb)) (π' : Cusp K (Fin a)) (𝒢 : DefiniteUnitaryGroupDatum l a K T₀) (𝒟 : UnitaryFormsDatum 𝒢 ι 0 π')
  (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a)) (E : Cf l), Odd a → 1 < a → PolarisedDeformation.Fd K →
  π'.Unitary → (∀ P ∈ T₀, P.IsMaximal ∧ PolarisedDeformation.Spl K P ∧ (l : Zb) ∉ P ∧ PolarisedDeformation.IsSupercuspidalAt₂ π' P) →
  (∃ P ∈ T₀, ∃ P' ∈ T₀, PolarisedDeformation.Far P P') →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₀ P ∧ (l : Zb) ∉ P ∧
    ∀ w ∈ Q, ¬ Ov w P) → (∀ P ∈ T, P.IsMaximal) →
  FiniteDimensional ℚ_[l] E → (∀ g i j, 𝒢.ρ g i j ∈ OE E) → Small (OE E) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) →
  (∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T₀ w) →
  ∃ D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J), D'.i = 𝒢.D.i ∧ D'.p = 𝒢.D.p ∧
    ∀ η : ∀ w : Pl K, Gv w a → OE E, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T₀ Q J (fun w g => (η w g : Ql l)) →
    ∃ (τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)) (𝒜 : Aut D' 𝒢.Δ E τ)
      (e : 𝒜.X ≃ 𝒟.X), (∀ g i j, (τ g i j : Ql l) =
        (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) * 𝒢.τ 𝒟.ξ g i j) ∧
      ∀ x, 𝒜.V x = 𝒟.V (e x) ∧ PolarisedDeformation.IsAttachedIntegerExponent (𝒟.π (e x)) ι (PolarisedDeformation.hf a) (𝒜.r x) ∧
        AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen (𝒜.r x)) ∧ PolarisedDeformation.Cmp (𝒟.π (e x)) ι (𝒜.r x)
end T
end TameTaylorWilesSystems
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers

theorem mem_Gal_bot (g : G) : g ∈ Gal (⊥ : Fld) := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q

theorem split_place (K : Fld) [FiniteDimensional ℚ K] (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ P) ∧ Dec P ≤ Gal K := by
  have hC : CharactersWithLocalConditions.Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨N, hNf, hKN, hN⟩ := CharactersWithLocalConditions.exists_normal K
  have := hNf
  obtain ⟨P, hP, hBP, hI, φ', hF, hg⟩ := hC ⊥ N hNf ⟨bot_le, fun g _ h hh => hN g h hh⟩ 1 (mem_Gal_bot 1) B hB
  have := hP
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have hφN : φ' ∈ Gal N := by simpa using hg
  have hD : Dec P ≤ Gal N := fun g hg' => by
    obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc N bot_le hF (mem_Gal_bot g) hg'
    exact mul_mem (mul_mem (pow_mem hφN j) (hI hi)) hn
  exact ⟨P, hP, hBP, hD.trans (CharactersWithLocalConditions.Gal_anti hKN)⟩

theorem same_nat {F : Fld} {P P' : Ideal Zb} (h : Same F P P') (p : ℕ) : (p : Zb) ∈ P ↔ (p : Zb) ∈ P' := by
  rw [← CharactersWithLocalConditions.nat_mem_under F P p, ← CharactersWithLocalConditions.nat_mem_under F P' p, h.under]

theorem same_symm {F : Fld} {P P' : Ideal Zb} (h : Same F P P') : Same F P' P := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, inv_mem hg, by rw [inv_smul_smul]⟩

theorem not_same_of_far {F : Fld} {P P' : Ideal Zb} (hP : P.IsMaximal) (h : PolarisedDeformation.Far P P') : ¬ Same F P P' := by
  intro hs
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  exact h p hp hpP ((same_nat hs p).1 hpP)

theorem liesOver_iff_place_eq {K : Fld} [NumberField K] (w : Pl K) {P : Ideal Zb} (hP : P.IsMaximal) :
    Ov w P ↔ (PolarisedDeformation.pt K P hP).v = w :=
  ⟨fun h => HeightOneSpectrum.ext h.2, fun h => ⟨hP, by rw [← h]; rfl⟩⟩

theorem liesOver_place₂ {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) : Ov (PolarisedDeformation.pt K P hP).v P :=
  (liesOver_iff_place_eq _ hP).2 rfl

theorem not_apart_self {F K : Fld} [NumberField K] (w : Pl K) : ¬ Apart F w w := by
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over K w
  exact fun h => h P P ⟨hP, e⟩ ⟨hP, e⟩ ⟨1, one_mem _, by rw [one_smul]⟩

theorem apart_symm {F K : Fld} [NumberField K] {w w' : Pl K} (h : Apart F w w') : Apart F w' w :=
  fun P P' hP hP' hs => h P' P hP' hP (same_symm hs)

theorem exists_maximal_pairwise_subset {α : Type} (C : Finset α) (R : α → α → Prop) (hR : ∀ x y, R x y → R y x) :
    ∃ Q ⊆ C, (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → R x y) ∧ ∀ c ∈ C, c ∉ Q → ∃ q ∈ Q, ¬ R c q := by
  let S := C.powerset.filter fun Q => ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → R x y
  have hS : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨Q, hQ, hmax⟩ := S.exists_max_image Finset.card hS
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hQ
  refine ⟨Q, hQ.1, hQ.2, fun c hc hcQ => ?_⟩
  by_contra hn
  push Not at hn
  have hmem : insert c Q ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hc hQ.1, fun x hx y hy hxy => ?_⟩
    rcases Finset.mem_insert.1 hx with hx' | hx' <;> rcases Finset.mem_insert.1 hy with hy' | hy'
    · exact absurd (hx'.trans hy'.symm) hxy
    · subst hx'; exact hn y hy'
    · subst hy'; exact hR _ _ (hn x hx')
    · exact hQ.2 x hx' y hy' hxy
  have := hmax _ hmem
  rw [Finset.card_insert_of_notMem hcQ] at this
  omega

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IntermediateField
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems.A2
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem lies {k : Fld} [NumberField k] {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    (P.under (𝓞 k)).LiesOver (Ideal.span {(l : ℤ)}) := by
  refine ⟨?_⟩
  have hm : (Ideal.span {(l : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.1 (Fact.out : l.Prime)).irreducible
  refine hm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
  rw [Ideal.span_le]
  intro x hx
  obtain rfl := Set.mem_singleton_iff.1 hx
  simpa [Ideal.under, Ideal.mem_comap, nat_mem_under] using (nat_mem_under k P l).2 hl

theorem conj_dec {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) {z z' : Qb}
    (hz : IsPrimitiveRoot z l) (hz' : IsPrimitiveRoot z' l) : ∃ g ∈ Dec P, g z = z' := by
  have lpos : 0 < l := (Fact.out : l.Prime).pos
  let k : Fld := ℚ⟮z⟯
  haveI : IsCyclotomicExtension {l} ℚ k := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  haveI : NumberField k := IsCyclotomicExtension.numberField {l} ℚ k
  have hc : IsConjRoot ℚ z' z := by
    rw [IsConjRoot, ← Polynomial.cyclotomic_eq_minpoly_rat hz lpos,
      ← Polynomial.cyclotomic_eq_minpoly_rat hz' lpos]
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.1 hc
  have hσP : (σ • P).IsMaximal := WeilDeligneTheory.max_smul σ hP
  have hlσ : (l : Zb) ∈ σ • P :=
    (UnitaryFormTowers.same_nat (F := ⊥) ⟨σ, UnitaryFormTowers.mem_Gal_bot σ, rfl⟩ l).1 hl
  let zk : k := ⟨z, mem_adjoin_simple_self ℚ z⟩
  have hzk : IsPrimitiveRoot zk l := IsPrimitiveRoot.of_map_of_injective (f := k.val) (by
    simpa [zk] using hz) (k.val.toRingHom.injective)
  have e1 := @IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' l _ k _ _ _ zk hzk
    (P.under (𝓞 k)) inferInstance (lies hP hl)
  have e2 := @IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' l _ k _ _ _ zk hzk
    ((σ • P).under (𝓞 k)) inferInstance (lies hσP hlσ)
  obtain ⟨g, hg, e⟩ := trans_primes k (σ • P) P (e2.trans e1.symm)
  refine ⟨g * σ, ?_, ?_⟩
  · change (g * σ) • P = P
    rw [mul_smul, ← e]
  · obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hz'.pow_eq_one
    have hm : z ^ i ∈ k := pow_mem (mem_adjoin_simple_self ℚ z) i
    change g (σ z) = _
    rw [hσ]
    exact mem_Gal.1 hg _ hm

theorem relIndex_cyc {K : Fld} (hK : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K) :
    l - 1 ≤ (Gal (cyc l)).relIndex (Gal K) := by
  have hp : l.Prime := Fact.out
  have lpos : 0 < l := hp.pos
  haveI : NeZero (l : Qb) := ⟨by exact_mod_cast hp.ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l Qb)
    (Polynomial.degree_cyclotomic_pos l Qb lpos).ne.symm
  have hz' : IsPrimitiveRoot z l := (Polynomial.isRoot_cyclotomic_iff).1 hz
  obtain ⟨P, hP, hl⟩ := AutomorphyLiftingStatement.exists_over hp
  have hst : MulAction.stabilizer (Gal K) z = (Gal (cyc l)).subgroupOf (Gal K) := by
    ext g
    rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, mem_Gal_cyc]
    constructor
    · intro h y hy
      obtain ⟨i, -, rfl⟩ := hz'.eq_pow_of_pow_eq_one hy
      rw [map_pow]
      exact congrArg (· ^ i) h
    · intro h
      exact h z hz'.pow_eq_one
  have hfin : (MulAction.orbit (Gal K) z).Finite := by
    refine (Polynomial.nthRootsFinset l (1 : Qb)).finite_toSet.subset ?_
    rintro _ ⟨g, rfl⟩
    have : ((g : G) z) ^ l = 1 := by rw [← map_pow, hz'.pow_eq_one, map_one]
    exact (Polynomial.mem_nthRootsFinset lpos 1).2 this
  rw [Subgroup.relIndex, ← hst, MulAction.index_stabilizer]
  have hsub : (↑(primitiveRoots l Qb) : Set Qb) ⊆ MulAction.orbit (Gal K) z := by
    intro y hy
    have hy' : IsPrimitiveRoot y l := (mem_primitiveRoots lpos).1 hy
    obtain ⟨g, hg, e⟩ := conj_dec hP hl hz' hy'
    exact ⟨⟨g, hK P hP hl hg⟩, e⟩
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, hz'.card_primitiveRoots, Nat.totient_prime hp] at this
  exact this
end
end TameTaylorWilesSystems.A2
end
section

open scoped Matrix NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers
open CharactersWithLocalConditions
variable {K : Fld} [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem norm_le_one_iff_valued_le_one₃ (x : Fv v) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff
theorem norm_lt_one_iff_valued_lt_one₂ (x : Fv v) : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff

theorem norm_le_of_v {x : Fv v} {m : ℕ} (h : Valued.v x ≤ WithZero.exp (-(m : ℤ))) :
    ‖x‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m := by
  by_cases hx : x = 0
  · simp only [hx, norm_zero]; exact pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le) m
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v x = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩
  rw [SymplecticTransfer.norm_of_val v hk]
  rw [hk, WithZero.exp_le_exp] at h
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ v).le h

theorem maximalCompact_eq_integralGL₃ : Kx v a = SymplecticTransfer.IntegralGLSubgroup v (Fin a) := by
  unfold Kx Par SymplecticTransfer.IntegralGLSubgroup
  congr 1; ext g
  simp [SymplecticTransfer.IsIntegralMatrix₃]
  constructor
  · intro h; exact ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩
  · intro h i j; exact ⟨h.1 i j, h.2 i j⟩

theorem mem_maximalCompact_iff₃ {g : Gv v a} : g ∈ Kx v a ↔ (∀ i j, Valued.v (g.val i j) ≤ 1) ∧ ∀ i j, Valued.v (g⁻¹.val i j) ≤ 1 := by
  rw [maximalCompact_eq_integralGL₃, SymplecticTransfer.mem_integralGLSubgroup]; simp [SymplecticTransfer.IsIntegralMatrix₃]

theorem parahoric_le_integral (b : Fin a → ℕ) : Par v b ≤ Kx v a :=
  Subgroup.closure_mono fun _ hg => ⟨hg.1, fun _ _ h => absurd h (lt_irrefl 0)⟩

theorem principalCongruence_le_parahoric {m : ℕ} (hm : 1 ≤ m) (b : Fin a → ℕ) : PrincipalCongruenceSubgroup₅ v a m ≤ Par v b := by
  refine (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ⟨fun i j => ?_, fun i j hij => ?_⟩
  · exact ⟨(mem_maximalCompact_iff₃.1 hg.1).1 i j, (mem_maximalCompact_iff₃.1 hg.1).2 i j⟩
  · have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    have h := hg.2 i j
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h
    refine h.trans_lt (lt_of_le_of_lt (WithZero.exp_le_exp.2 (by omega : (-(m : ℤ)) ≤ -1)) ?_)
    exact WithZero.exp_lt_exp.2 (by norm_num)

theorem principalCongruence_le_principalCongruenceGL (m : ℕ) : PrincipalCongruenceSubgroup₅ v a m ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) m := by
  refine (Subgroup.closure_le _).2 fun g hg => (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff (v := v)).2 ⟨?_, fun i j => ?_⟩
  · have := hg.1; rwa [maximalCompact_eq_integralGL₃] at this
  · exact norm_le_of_v (hg.2 i j)

theorem principalCongruenceSubgroupGL_le_Kx (m : ℕ) : SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) m ≤ Kx v a := by
  rw [maximalCompact_eq_integralGL₃]; exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ (v := v) m

theorem parahoric_blocks_eq (β : SymplecticTransfer.Blocks a) : AutomorphicTensorProduct.Par v β = Par v fun i => (β.blk i : ℕ) := by
  unfold AutomorphicTensorProduct.Par Par
  congr 1; ext g
  simp only [Set.mem_ofPred_eq, SymplecticTransfer.mem_integralGLSubgroup, SymplecticTransfer.IsIntegralMatrix₃, norm_le_one_iff_valued_le_one₃, norm_lt_one_iff_valued_lt_one₂, Fin.lt_def]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun i j => ⟨h1 i j, h2 i j⟩, fun i j h => h3 i j h⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨fun i j => (h1 i j).1, fun i j => (h1 i j).2⟩, fun i j h => h3 i j h⟩

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped Matrix
open AutomorphyLiftingStatement IsLocalRing

namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {d : ℕ}

abbrev gM (A : Matrix (Fin d) (Fin d) (Ol l)) : Matrix (Fin d) (Fin d) (Ql l) :=
  A.map (algebraMap (Ol l) (Ql l))
abbrev rM (A : Matrix (Fin d) (Fin d) (Ol l)) : Matrix (Fin d) (Fin d) (kl l) :=
  A.map (residue (Ol l))

theorem gM_prod (L : List (Matrix (Fin d) (Fin d) (Ol l))) : gM L.prod = (L.map gM).prod := by
  rw [show (gM : _ → Matrix (Fin d) (Fin d) (Ql l)) =
    ((algebraMap (Ol l) (Ql l)).mapMatrix : Matrix (Fin d) (Fin d) (Ol l) →+* _) from rfl]
  exact map_list_prod _ L

theorem rM_list_prod (L : List (Matrix (Fin d) (Fin d) (Ol l))) : rM L.prod = (L.map rM).prod := by
  rw [show (rM : _ → Matrix (Fin d) (Fin d) (kl l)) =
    ((residue (Ol l)).mapMatrix : Matrix (Fin d) (Fin d) (Ol l) →+* _) from rfl]
  exact map_list_prod _ L

theorem prod_mulVec {R : Type} [CommRing R] (L : List (Matrix (Fin d) (Fin d) R)) (s : Matrix (Fin d) (Fin d) R → R)
    (v : Fin d → R) (h : ∀ S ∈ L, S *ᵥ v = s S • v) : L.prod *ᵥ v = (L.map s).prod • v := by
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.prod_cons, ← Matrix.mulVec_mulVec, ih fun S' h' => h S' (List.mem_cons_of_mem _ h'),
      Matrix.mulVec_smul, h S (List.mem_cons_self), List.map_cons, List.prod_cons, smul_smul, mul_comm]

theorem prod_mulVec' {R X : Type} [CommRing R] (L : List X) (M : X → Matrix (Fin d) (Fin d) R) (s : X → R)
    (v : Fin d → R) (h : ∀ y ∈ L, M y *ᵥ v = s y • v) : (L.map M).prod *ᵥ v = (L.map s).prod • v := by
  induction L with
  | nil => simp
  | cons y L ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih fun y' h' => h y' (List.mem_cons_of_mem _ h'),
      Matrix.mulVec_smul, h y (List.mem_cons_self), List.map_cons, List.prod_cons, smul_smul, mul_comm]

theorem eq_zero_of_gM {A : Matrix (Fin d) (Fin d) (Ol l)} (h : ∀ v, gM A *ᵥ v = 0) : A = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at this
  simpa using this

def fac {J : Type} (A : J → Matrix (Fin d) (Fin d) (Ol l)) (a : J → Ol l) (j : J) (c : Ol l) :
    Matrix (Fin d) (Fin d) (Ol l) := 1 - c • (A j - a j • 1)

theorem fac_r {J : Type} (A : J → Matrix (Fin d) (Fin d) (Ol l)) (a : J → Ol l) (j : J) (c : Ol l)
    {w : Fin d → kl l} (h : rM (A j) *ᵥ w = residue _ (a j) • w) : rM (fac A a j c) *ᵥ w = w := by
  have e : rM (fac A a j c) = 1 - residue _ c • (rM (A j) - residue _ (a j) • 1) := by
    ext i k; simp [fac, Matrix.one_apply]; split_ifs <;> simp
  rw [e, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, h,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_self, smul_zero, sub_zero]

theorem fac_g {J : Type} (A : J → Matrix (Fin d) (Fin d) (Ol l)) (a : J → Ol l) (j : J) (c : Ol l)
    {v : Fin d → Ql l} {lam : Ql l} (h : gM (A j) *ᵥ v = lam • v) :
    gM (fac A a j c) *ᵥ v = (1 - (c : Ql l) * (lam - a j)) • v := by
  have e : gM (fac A a j c) = 1 - (c : Ql l) • (gM (A j) - (a j : Ql l) • 1) := by
    ext i k; simp [fac, Matrix.one_apply]; split_ifs <;> simp
  rw [e, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, h,
    Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul, smul_smul, sub_smul, one_smul]

theorem ds {X J : Type} (F : Finset X) (A : J → Matrix (Fin d) (Fin d) (Ol l))
    (W : X → Submodule (Ql l) (Fin d → Ql l)) (lam : X → J → Ql l) (a : J → Ol l)
    (hspan : ∀ v, v ∈ ⨆ x ∈ F, W x) (hW : ∀ x ∈ F, ∀ j, ∀ v ∈ W x, gM (A j) *ᵥ v = lam x j • v)
    (w : Fin d → kl l) (hw : w ≠ 0) (he : ∀ j, rM (A j) *ᵥ w = residue _ (a j) • w) :
    ∃ x ∈ F, W x ≠ ⊥ ∧ ∀ j, ‖lam x j - a j‖ < 1 := by
  classical
  by_contra hc
  push Not at hc
  let jj : ∀ y, y ∈ F ∧ W y ≠ ⊥ → J := fun y h => (hc y h.1 h.2).choose
  have hjj : ∀ y h, 1 ≤ ‖lam y (jj y h) - a (jj y h)‖ := fun y h => (hc y h.1 h.2).choose_spec
  have hne : ∀ y h, lam y (jj y h) - a (jj y h) ≠ 0 := fun y h e => by
    have := hjj y h; rw [e, norm_zero] at this; linarith
  let cc : ∀ y, y ∈ F ∧ W y ≠ ⊥ → Ol l := fun y h => ⟨(lam y (jj y h) - a (jj y h))⁻¹, by
    rw [mem_padicClosureIntegers_iff_norm_le_one₂, norm_inv]; exact inv_le_one_of_one_le₀ (hjj y h)⟩
  let S : X → Matrix (Fin d) (Fin d) (Ol l) := fun y =>
    if h : y ∈ F ∧ W y ≠ ⊥ then fac A a (jj y h) (cc y h) else 1
  let P := (F.toList.map S).prod
  have hr : ∀ y, rM (S y) *ᵥ w = w := fun y => by
    by_cases h : y ∈ F ∧ W y ≠ ⊥
    · simp only [S, dif_pos h]; exact fac_r A a _ _ (he _)
    · simp [S, dif_neg h]
  have hP : rM P *ᵥ w = w := by
    rw [rM_list_prod, List.map_map, prod_mulVec' _ _ (fun _ => 1) w fun y _ => by simpa using hr y]
    simp
  have hg : ∀ x ∈ F, ∀ v ∈ W x, gM P *ᵥ v = 0 := fun x hx v hv => by
    by_cases h0 : W x = ⊥
    · rw [h0] at hv; rw [(Submodule.mem_bot _).1 hv, Matrix.mulVec_zero]
    let s : X → Ql l := fun y => if h : y ∈ F ∧ W y ≠ ⊥ then
      1 - ((cc y h : Ol l) : Ql l) * (lam x (jj y h) - a (jj y h)) else 1
    have hs : ∀ y, gM (S y) *ᵥ v = s y • v := fun y => by
      by_cases h : y ∈ F ∧ W y ≠ ⊥
      · simp only [S, s, dif_pos h]; exact fac_g A a _ _ (hW x hx _ v hv)
      · simp only [S, s, dif_neg h, gM]
        rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, one_smul]
    have hsx : s x = 0 := by
      have h : x ∈ F ∧ W x ≠ ⊥ := ⟨hx, h0⟩
      simp only [s, dif_pos h, cc]
      rw [inv_mul_cancel₀ (hne x h), sub_self]
    rw [gM_prod, List.map_map, prod_mulVec' _ (gM ∘ S) s v fun y _ => hs y,
      List.prod_eq_zero (List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, hsx⟩), zero_smul]
  have hP0 : P = 0 := eq_zero_of_gM fun v => by
    have hv := hspan v
    let K : Submodule (Ql l) (Fin d → Ql l) := LinearMap.ker (Matrix.mulVecLin (gM P))
    have : (⨆ x ∈ F, W x) ≤ K := iSup₂_le fun x hx u hu => hg x hx u hu
    exact this hv
  apply hw
  rw [← hP, hP0]
  simp [rM]
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix NumberField
open IsDedekindDomain CharactersWithLocalConditions

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers
variable {K : Fld} [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem mnorm_sum_le {s : Finset ℕ} (f : ℕ → Matrix (Fin a) (Fin a) (Fv v)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, AdelicSymplecticBasics.matrixEntrySupNorm (f i) ≤ r) : AdelicSymplecticBasics.matrixEntrySupNorm (∑ i ∈ s, f i) ≤ r :=
  (SymplecticTransfer.mnorm_le_iff hr).2 fun i j => by
    rw [Matrix.sum_apply]
    exact SymplecticTransfer.norm_sum_le_of_le_local _ _ hr fun k hk => (SymplecticTransfer.le_mnorm _ i j).trans (h k hk)

theorem mnorm_pow_le {M : Matrix (Fin a) (Fin a) (Fv v)} (hM : AdelicSymplecticBasics.matrixEntrySupNorm M ≤ 1) (j : ℕ) :
    AdelicSymplecticBasics.matrixEntrySupNorm (M ^ j) ≤ 1 := by
  induction j with
  | zero =>
    refine (SymplecticTransfer.mnorm_le_iff zero_le_one).2 fun i k => ?_
    rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ]
    exact (SymplecticTransfer.mnorm_mul_le_nonarchimedean _ _).trans (by nlinarith [SymplecticTransfer.mnorm_nonneg' (M ^ j), SymplecticTransfer.mnorm_nonneg' M])

theorem no_tors {g : GL (Fin a) (Fv v)} (hg : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) 1) {q : ℕ}
    (hqv : (q : 𝓞 K) ∉ v.asIdeal) (h : g ^ q = 1) : g = 1 := by
  obtain ⟨M, hMdef⟩ : ∃ M, M = g.val := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X, X = M - 1 := ⟨_, rfl⟩
  have hX : AdelicSymplecticBasics.matrixEntrySupNorm X ≤ (SymplecticTransfer.qv v)⁻¹ := by
    refine (SymplecticTransfer.mnorm_le_iff (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le)).2 fun i j => ?_
    have := hg.1 i j
    rw [pow_one] at this
    rw [hXdef, hMdef]; exact this
  have hM : AdelicSymplecticBasics.matrixEntrySupNorm M ≤ 1 := hMdef ▸ SymplecticTransfer.integralMatrix_iff_mnorm_le_one.1 hg.1.integralMatrix_of_congruent
  set t : ℝ := AdelicSymplecticBasics.matrixEntrySupNorm X with ht_def
  have ht0 : (0 : ℝ) ≤ t := SymplecticTransfer.mnorm_nonneg' _
  have hq1 : ‖(q : Fv v)‖ = 1 := by
    have h1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) (q : 𝓞 K)
    have h2 := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := v) (q : 𝓞 K)).not.2 hqv
    simp only [map_natCast] at h1 h2
    exact le_antisymm h1 (not_lt.1 h2)
  have hMq : M ^ q = 1 := by rw [hMdef, ← Units.val_pow_eq_pow_val, h]; rfl
  set E := ∑ i ∈ Finset.range q, (M ^ i - 1)
  have hE : AdelicSymplecticBasics.matrixEntrySupNorm E ≤ t := by
    refine mnorm_sum_le _ ht0 fun i _ => ?_
    rw [← geom_sum_mul, ← hXdef]
    exact (SymplecticTransfer.mnorm_mul_le_nonarchimedean _ _).trans (mul_le_of_le_one_left ht0
      (mnorm_sum_le _ zero_le_one fun j _ => mnorm_pow_le hM j))
  have hS : (∑ i ∈ Finset.range q, M ^ i) * X = 0 := by
    rw [hXdef, geom_sum_mul, hMq, sub_self]
  have hS' : (q : Fv v) • X + E * X = 0 := by
    rw [← hS]
    have : ∑ i ∈ Finset.range q, M ^ i = (q : Fv v) • (1 : Matrix (Fin a) (Fin a) (Fv v)) + E := by
      simp only [E, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul (Fv v)]; abel
    rw [this, add_mul, smul_mul_assoc, one_mul]
  have hbound : t ≤ t * t := by
    refine (SymplecticTransfer.mnorm_le_iff (mul_nonneg ht0 ht0)).2 fun i j => ?_
    have e := congrFun (congrFun hS' i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e
    have : ‖X i j‖ = ‖(E * X) i j‖ := by
      rw [← one_mul ‖X i j‖, ← hq1, ← norm_mul, eq_neg_of_add_eq_zero_left e, norm_neg]
    rw [this]
    exact (SymplecticTransfer.le_mnorm _ i j).trans ((SymplecticTransfer.mnorm_mul_le_nonarchimedean _ _).trans (mul_le_mul_of_nonneg_right hE ht0))
  have hlt : t < 1 := hX.trans_lt (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v))
  have ht : t = 0 := by nlinarith
  apply Units.ext; refine Matrix.ext fun i j => ?_
  have h0 : ‖X i j‖ ≤ 0 := by rw [← ht]; exact SymplecticTransfer.le_mnorm X i j
  have := norm_le_zero_iff.1 h0
  rw [hXdef, hMdef, Matrix.sub_apply, sub_eq_zero] at this
  exact this

theorem not_dvd_card (H : Subgroup (GL (Fin a) (Fv v))) [Finite H] (hH : H ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) 1)
    {q : ℕ} (hq : q.Prime) (hqv : (q : 𝓞 K) ∉ v.asIdeal) : ¬ q ∣ Nat.card H := by
  intro hd
  have := Fact.mk hq
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) q hd
  have h1 : (x : GL (Fin a) (Fv v)) ^ q = 1 := by
    rw [← Subgroup.coe_pow, ← hx, pow_orderOf_eq_one]; rfl
  have := no_tors (hH x.2) hqv h1
  have : x = 1 := Subtype.ext this
  rw [this, orderOf_one] at hx
  exact hq.one_lt.ne' hx.symm

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T₀ : Finset (Ideal Zb)}

theorem mem_levelAtPlaces {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
    (D : Fac F L T a Γ U) (Q : Finset (Pl L)) (J : ∀ w : Pl L, Subgroup (Gv w a)) (x : Γ) :
    x ∈ D.levelAtPlaces Q J ↔ x ∈ U ∧ ∀ w ∈ Q, D.p w x ∈ J w := by
  simp [Fac.levelAtPlaces, Subgroup.mem_iInf]

theorem card_unit (E : Cf l) {N : ℕ} (h : ¬ l ∣ N) : IsUnit ((N : ℕ) : OE E) := by
  have hN : ‖(N : ℚ_[l])‖ = 1 :=
    le_antisymm (by simpa using Padic.norm_int_le_one (p := l) N) (not_lt.1 fun h' => h (Padic.norm_natCast_lt_one_iff.1 h'))
  have hN' : ‖(N : Ql l)‖ = 1 := by
    have := PadicAlgCl.norm_extends (p := l) (N : ℚ_[l])
    simpa using this.trans hN
  have h0 : (N : Ql l) ≠ 0 := fun e => by simp [e] at hN'
  have hmem : ((N : ℚ_[l])⁻¹ : Ql l) ∈ OE E := by
    refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨by rw [← map_inv₀]; exact E.algebraMap_mem _, ?_⟩
    have := PadicAlgCl.norm_extends (p := l) (N : ℚ_[l])⁻¹
    rw [← map_inv₀, this, norm_inv, hN, inv_one]
  refine IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext ?_)
  simp [h0]

theorem small (𝒢 : DefiniteUnitaryGroupDatum l a K T₀) (E : Cf l) (Q : Finset (Pl K)) (hQ : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T₀ w)
    {m : ℕ} (hm : 1 ≤ m) {w₀ : Pl K} (hw₀ : w₀ ∈ Q) (hl₀ : (l : 𝓞 K) ∉ w₀.asIdeal) :
    Small (OE E) 𝒢.Δ (𝒢.D.levelAtPlaces Q fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) m) := by
  set V := 𝒢.D.levelAtPlaces Q fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) m
  have hVU : V ≤ 𝒢.U := fun x hx => ((mem_levelAtPlaces _ _ _ x).1 hx).1
  refine ⟨?_, fun x => ?_⟩
  ·
    obtain ⟨X₀, hX₀⟩ := 𝒢.cls
    let C := ∀ w : Q, (SymplecticTransfer.IntegralGLSubgroup w.1 (Fin a)) ⧸ (SymplecticTransfer.PrincipalCongruenceSubgroupGL w.1 (Fin a) m).subgroupOf (SymplecticTransfer.IntegralGLSubgroup w.1 (Fin a))
    have : Finite C := Pi.finite
    have := Fintype.ofFinite C
    have hK : ∀ w ∈ Q, ∀ u ∈ 𝒢.U, 𝒢.D.p w u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin a) := fun w hw u hu => by
      rw [← maximalCompact_eq_integralGL₃]; exact 𝒢.D.pU w (hQ w hw) u hu
    let f : 𝒢.U → C := fun u w => QuotientGroup.mk ⟨𝒢.D.p w.1 u, hK w.1 w.2 u u.2⟩
    let rep : C → 𝒢.U := Function.invFun f
    have hrep : ∀ u : 𝒢.U, ((rep (f u) : 𝒢.Γ))⁻¹ * (u : 𝒢.Γ) ∈ V := by
      intro u
      have e : f (rep (f u)) = f u := Function.invFun_eq ⟨u, rfl⟩
      refine (mem_levelAtPlaces _ _ _ _).2 ⟨mul_mem (inv_mem (rep (f u)).2) u.2, fun w hw => ?_⟩
      have e' := congrFun e ⟨w, hw⟩
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at e'
      simpa [map_mul, map_inv] using e'
    refine ⟨X₀ * Finset.univ.image fun c => (rep c : 𝒢.Γ), fun x => ?_⟩
    obtain ⟨δ, hδ, y, hy, u, hu, rfl⟩ := hX₀ x
    refine ⟨δ, hδ, y * rep (f ⟨u, hu⟩), Finset.mul_mem_mul hy (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      ((rep (f ⟨u, hu⟩) : 𝒢.Γ))⁻¹ * u, hrep ⟨u, hu⟩, ?_⟩
    simp [mul_assoc]
  · set H := V ⊓ 𝒢.Δ.map (MulAut.conj x).toMonoidHom
    have hHU : H ≤ 𝒢.U ⊓ 𝒢.Δ.map (MulAut.conj x).toMonoidHom := inf_le_inf_right _ hVU
    have := 𝒢.fin x
    have hfin : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hHU)
    refine ⟨?_, hfin⟩
    apply card_unit
    have hinj : Function.Injective ((𝒢.D.p w₀).comp H.subtype) := by
      rw [injective_iff_map_eq_one]
      intro h hh
      obtain ⟨δ, hδ, e⟩ := Subgroup.mem_map.1 h.2.2
      have : 𝒢.D.p w₀ δ = 1 := by
        have hh' : 𝒢.D.p w₀ (x * δ * x⁻¹) = 1 := by
          simpa [← e, MulAut.conj_apply] using hh
        simpa [map_mul, map_inv] using hh'
      have := 𝒢.emb w₀ (hQ w₀ hw₀) δ hδ this
      apply Subtype.ext
      simp [← e, this, MulAut.conj_apply]
    set H' := H.map (𝒢.D.p w₀)
    have hc : Nat.card H' = Nat.card H := by
      have : H' = ((𝒢.D.p w₀).comp H.subtype).range := by
        ext y; simp [H', Subgroup.mem_map]
      rw [this]; exact Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm
    have hfin' : Finite H' := by
      have : H' = ((𝒢.D.p w₀).comp H.subtype).range := by
        ext y; simp [H', Subgroup.mem_map]
      rw [this]; exact Finite.of_equiv _ (MonoidHom.ofInjective hinj).toEquiv
    rw [← hc]
    refine not_dvd_card H' ?_ (Fact.out : l.Prime) hl₀
    rintro _ ⟨h, hh, rfl⟩
    have := ((mem_levelAtPlaces _ _ _ h).1 hh.1).2 w₀ hw₀
    exact SymplecticTransfer.principalCongruenceSubgroupGL_anti hm this

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T₀ : Finset (Ideal Zb)}

theorem levelAtPlaces_insert {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
    (D : Fac F L T a Γ U) (Q : Finset (Pl L)) (J : ∀ w : Pl L, Subgroup (Gv w a)) {w : Pl L} (hw : w ∉ Q)
    (H : Subgroup (Gv w a)) :
    D.levelAtPlaces (insert w Q) (Function.update J w H) = D.levelAtPlaces Q J ⊓ H.comap (D.p w) := by
  ext x
  simp only [Subgroup.mem_inf, mem_levelAtPlaces, Subgroup.mem_comap, Finset.mem_insert]
  constructor
  · rintro ⟨hU, h⟩
    refine ⟨⟨hU, fun w' hw' => ?_⟩, by simpa using h w (Or.inl rfl)⟩
    have := h w' (Or.inr hw')
    rwa [Function.update_of_ne (fun e : w' = w => hw (e ▸ hw'))] at this
  · rintro ⟨⟨hU, h⟩, hH⟩
    refine ⟨hU, fun w' hw' => ?_⟩
    rcases hw' with rfl | hw'
    · simpa using hH
    · rw [Function.update_of_ne (fun e : w' = w => hw (e ▸ hw'))]; exact h w' hw'

theorem occurs_of_inf_ne_bot {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} (𝒢 : DefiniteUnitaryGroupDatum l a K T₀) (𝒟 : UnitaryFormsDatum 𝒢 ι 0 π')
    {T : Finset (Ideal Zb)} (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a)) {w : Pl K} (hw : w ∉ Q)
    (b : Fin a → ℕ) (D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J)) (hDp : D'.p = 𝒢.D.p) {E : Cf l}
    {τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)} (𝒜 : Aut D' 𝒢.Δ E τ)
    (e : 𝒜.X ≃ 𝒟.X) (hτ : ∀ g i j, (τ g i j : Ql l) = 𝒢.τ 𝒟.ξ g i j) (hV : ∀ x, 𝒜.V x = 𝒟.V (e x))
    (x : 𝒜.X) (hg : 𝒟.V (e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (insert w Q) (Function.update J w (Par w b)) 1 ≠ ⊥) :
    𝒜.OccursAtLevel₂ {w} (fun _ => b) 1 x := by
  unfold Aut.OccursAtLevel₂
  rw [hV]
  convert hg using 2
  unfold Fac.S Fac.CharacterIsotypicForms
  rw [levelAtPlaces_insert 𝒢.D Q J hw]
  have hl : D'.lev {w} (fun _ => b) = 𝒢.D.levelAtPlaces Q J ⊓ (Par w b).comap (𝒢.D.p w) := by
    simp [Fac.lev, hDp]
  rw [hl]
  congr 1
  funext g
  simp only [Finset.prod_singleton, Pi.one_apply, Finset.prod_const_one, one_smul]
  have : chB w b (1 : Fin a → Fv w → Ql l) (D'.p w g⁻¹) = 1 := by simp [chB]
  rw [this, one_smul]
  ext i j
  simp [hτ]

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers
variable {K : Fld} [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem iso_ne_bot {ρ : AutomorphicComparison.Rp (Gv v a)} {U : Subgroup (Gv v a)} {y : ρ.Y} (hy : y ≠ 0)
    (h : ∀ k ∈ U, ρ.π k y = y) (ψ : Gv v a → ℂ) (hψ : ∀ g, ψ g = 1) : Iso ρ.π U ψ ≠ ⊥ := by
  intro e
  have : y ∈ Iso ρ.π U ψ := by
    simp only [Iso, Submodule.mem_iInf, LinearMap.mem_ker]
    intro u hu
    simp [hψ, h u hu]
  rw [e] at this
  exact hy ((Submodule.mem_bot ℂ).1 this)

theorem iso_par {ρ : AutomorphicComparison.Rp (Gv v a)} (β : SymplecticTransfer.Blocks a) (h : AutomorphicRepresentationsGL.Fixes ρ (AutomorphicTensorProduct.Par v β))
    (ψ : Gv v a → ℂ) (hψ : ∀ g, ψ g = 1) : Iso ρ.π (Par v fun i => (β.blk i : ℕ)) ψ ≠ ⊥ := by
  obtain ⟨y, hy, hfix⟩ := h
  rw [parahoric_blocks_eq] at hfix
  exact iso_ne_bot hy hfix ψ hψ

theorem iso_deep {ρ : AutomorphicComparison.Rp (Gv v a)} (hρ : ρ.Good) :
    ∃ m, ∀ m', m ≤ m' → ∀ ψ : Gv v a → ℂ, (∀ g, ψ g = 1) → Iso ρ.π (SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) m') ψ ≠ ⊥ := by
  have := hρ.2.1
  obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
  have ho := hρ.1 y
  have hn : {h | ρ.π h y = y} ∈ nhds (1 : Gv v a) := ho.mem_nhds (by simp)
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL hn
  exact ⟨m, fun m' hm' ψ hψ => iso_ne_bot hy (fun k hk => hm k (SymplecticTransfer.principalCongruenceSubgroupGL_anti hm' hk)) ψ hψ⟩

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem subfield_le_self (K : Fld) : PolarisedDeformation.kp K ≤ K := inf_le_left

theorem finiteDimensional_realSubfield₂ (K : Fld) [FiniteDimensional ℚ K] : FiniteDimensional ℚ (PolarisedDeformation.kp K) :=
  FiniteDimensional.of_injective (IntermediateField.inclusion (subfield_le_self K)).toLinearMap
    (IntermediateField.inclusion_injective (subfield_le_self K))

theorem same_trans {F : Fld} {P P' P'' : Ideal Zb} (h : Same F P P') (h' : Same F P' P'') : Same F P P'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, mul_mem hg' hg, by rw [mul_smul]⟩

theorem same_mono {F F' : Fld} (h : F' ≤ F) {P P' : Ideal Zb} (hs : Same F P P') : Same F' P P' := by
  obtain ⟨g, hg, rfl⟩ := hs
  exact ⟨g, CharactersWithLocalConditions.Gal_anti h hg, rfl⟩

theorem same_place_of_liesOver {w : Pl K} {P P' : Ideal Zb} (h : Ov w P) (h' : Ov w P') : Same K P P' := by
  have := h.1; haveI := h'.1
  exact CharactersWithLocalConditions.trans_primes K P P' (h.2.trans h'.2.symm)

theorem mem_D_of_same {D : Set (Ideal Zb)} (hD : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K D) {P P' : Ideal Zb} (hP : P ∈ D)
    (h : Same (PolarisedDeformation.kp K) P P') : P' ∈ D := by
  obtain ⟨g, hg, rfl⟩ := h
  exact hD.inv P hP g hg

theorem spl_conj {P : Ideal Zb} (h : PolarisedDeformation.Spl K P) {g : G} (hg : g ∈ Gal K) : PolarisedDeformation.Spl K (g • P) := by
  intro x hx
  have hgk : g ∈ Gal (PolarisedDeformation.kp K) := CharactersWithLocalConditions.Gal_anti (subfield_le_self K) hg
  have hx1 : x • g • P = g • P := CharactersWithLocalConditions.mem_Dec.1 (Subgroup.mem_inf.1 hx).1
  have h1 : g⁻¹ * x * g ∈ loc (PolarisedDeformation.kp K) P := by
    refine Subgroup.mem_inf.2 ⟨CharactersWithLocalConditions.mem_Dec.2 ?_, mul_mem (mul_mem (inv_mem hgk) (Subgroup.mem_inf.1 hx).2) hgk⟩
    rw [mul_smul, mul_smul, hx1, inv_smul_smul]
  have := h h1
  have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [e]; exact mul_mem (mul_mem hg this) (inv_mem hg)

theorem natCast_mem_iff_of_liesOver {w : Pl K} {P : Ideal Zb} (h : Ov w P) (p : ℕ) : (p : Zb) ∈ P ↔ (p : 𝓞 K) ∈ w.asIdeal := by
  rw [← CharactersWithLocalConditions.nat_mem_under K P p, h.2]

theorem reps_D {D : Set (Ideal Zb)} (hD : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K D) (hT : PolarisedDeformation.Two D ∅) :
    ∃ T₀ : Finset (Ideal Zb), PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T₀ ∧ (∀ P ∈ T₀, P ∈ D) ∧
      (∀ P ∈ D, ∃ P' ∈ T₀, Same (PolarisedDeformation.kp K) P' P) ∧ ∃ P₁ ∈ T₀, ∃ P₂ ∈ T₀, PolarisedDeformation.Far P₁ P₂ := by
  have : FiniteDimensional ℚ K := inferInstance
  have := finiteDimensional_realSubfield₂ K
  obtain ⟨B, hB⟩ := hD.fin
  obtain ⟨T₀, h1, h2, h3⟩ := AutomorphyLiftingStatement.reps (finiteDimensional_realSubfield₂ K) (fun P => P ∈ D) B fun P hP => ⟨hD.max P hP, hB P hP⟩
  obtain ⟨P₁, hP₁, P₂, hP₂, hf, -, -⟩ := hT
  obtain ⟨Q₁, hQ₁, e₁⟩ := h3 P₁ hP₁
  obtain ⟨Q₂, hQ₂, e₂⟩ := h3 P₂ hP₂
  refine ⟨T₀, ⟨fun P hP => hD.max P (h1 P hP), h2⟩, h1, h3, Q₁, hQ₁, Q₂, hQ₂, fun p hp hp1 hp2 => ?_⟩
  exact hf p hp ((same_nat e₁ p).1 hp1) ((same_nat e₂ p).1 hp2)

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers

structure Setup (l : ℕ) (K : Fld) [NumberField K] (D : Set (Ideal Zb)) (P : Ideal Zb) (hP : P.IsMaximal)
    (B : Finset ℕ) where
  T₀ : Finset (Ideal Zb)
  Q : Finset (Pl K)
  w₀ : Pl K
  T : Finset (Ideal Zb)
  reps : PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T₀
  sub : ∀ P' ∈ T₀, P' ∈ D
  far : ∃ P₁ ∈ T₀, ∃ P₂ ∈ T₀, PolarisedDeformation.Far P₁ P₂
  w₀Q : w₀ ∈ Q
  l₀ : (l : 𝓞 K) ∉ w₀.asIdeal
  gd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T₀ w
  pw : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w'
  apP : ∀ w ∈ Q, Apart (PolarisedDeformation.kp K) w (PolarisedDeformation.pt K P hP).v
  sph : ∀ w'' : Pl K, Gd (PolarisedDeformation.kp K) T₀ w'' → Apart (PolarisedDeformation.kp K) w'' (PolarisedDeformation.pt K P hP).v →
    (∀ q ∈ Q, Apart (PolarisedDeformation.kp K) w'' q) → ∀ P'', Ov w'' P'' → Off B P''
  out : ∀ P'' : Ideal Zb, P''.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P'' →
    PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₀ P'' ∧ (l : Zb) ∉ P'' ∧ ∀ w ∈ Q, ¬ Ov w P''
  maxT : ∀ P' ∈ T, P'.IsMaximal
  gdP : Gd (PolarisedDeformation.kp K) T (PolarisedDeformation.pt K P hP).v
  good_basePlace : Gd (PolarisedDeformation.kp K) T₀ (PolarisedDeformation.pt K P hP).v

theorem not_off {B : Finset ℕ} {P : Ideal Zb} : ¬ Off B P ↔ ∃ p ∈ B, p.Prime ∧ (p : Zb) ∈ P := by
  simp [Off]

variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem setup_ex {D : Set (Ideal Zb)} (hD : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K D) (hT : PolarisedDeformation.Two D ∅) {P : Ideal Zb} (hP : P.IsMaximal)
    (hPD : P ∉ D) (hlP : (l : Zb) ∉ P) (hsP : PolarisedDeformation.Spl K P) (B : Finset ℕ) : Nonempty (Setup l K D P hP B) := by
  have hfk : FiniteDimensional ℚ K := inferInstance
  obtain ⟨T₀, hreps, hsub, hcov, hfar⟩ := reps_D hD hT
  obtain ⟨Bd, hBd⟩ := hD.fin
  obtain ⟨pP, hpP, hpPP⟩ := CharactersWithLocalConditions.exists_prime_under P
  set B₀ := (B ∪ Bd ∪ {l, pP}).filter Nat.Prime
  obtain ⟨P₀, hP₀, hav, hdec⟩ := split_place K B₀ (fun p hp => (Finset.mem_filter.1 hp).2)
  have av : ∀ p, p.Prime → p ∈ B ∪ Bd ∪ {l, pP} → (p : Zb) ∉ P₀ := fun p hp hm =>
    hav p (Finset.mem_filter.2 ⟨hm, hp⟩)
  obtain ⟨p₀, hp₀, hp₀P⟩ := CharactersWithLocalConditions.exists_prime_under P₀
  set w₀ := (PolarisedDeformation.pt K P₀ hP₀).v
  set wP := (PolarisedDeformation.pt K P hP).v
  have sameP : ∀ P'', Ov wP P'' → Same K P P'' := fun P'' h => same_place_of_liesOver (liesOver_place₂ hP) h
  have same0 : ∀ P'', Ov w₀ P'' → Same K P₀ P'' := fun P'' h => same_place_of_liesOver (liesOver_place₂ hP₀) h
  have spl0 : PolarisedDeformation.Spl K P₀ := fun x hx => hdec (Subgroup.mem_inf.1 hx).1
  have gd0 : Gd (PolarisedDeformation.kp K) T₀ w₀ := by
    intro P'' h
    obtain ⟨g, hg, rfl⟩ := same0 P'' h
    refine ⟨fun P' hP' hs => ?_, spl_conj spl0 hg⟩
    obtain ⟨p, hp, hpr, hpP'⟩ := not_off.1 (hBd P' (hsub P' hP'))
    have h1 := (same_nat hs p).1 hpP'
    have h2 := (same_nat (same_symm ⟨g, hg, rfl⟩ : Same K (g • P₀) P₀) p).1 h1
    exact av p hpr (by simp [hp]) h2
  have l0 : (l : 𝓞 K) ∉ w₀.asIdeal := fun h =>
    av l (Fact.out) (by simp) ((natCast_mem_iff_of_liesOver (liesOver_place₂ hP₀) l).2 h)
  have ap0 : Apart (PolarisedDeformation.kp K) w₀ wP := by
    intro P1 P2 h1 h2 hs
    have e1 := (same_nat (same_mono (subfield_le_self K) (sameP P2 h2)) pP).1 hpPP
    have e2 := (same_nat (same_symm hs) pP).1 e1
    have e3 := (same_nat (same_symm (same0 P1 h1)) pP).1 e2
    exact av pP hpP (by simp) e3
  have good_basePlace : Gd (PolarisedDeformation.kp K) T₀ wP := by
    intro P'' h
    obtain ⟨g, hg, rfl⟩ := sameP P'' h
    refine ⟨fun P' hP' hs => hPD ?_, spl_conj hsP hg⟩
    have h1 := mem_D_of_same hD (hsub P' hP') hs
    exact mem_D_of_same hD h1 (same_symm (same_mono (subfield_le_self K) ⟨g, hg, rfl⟩))
  obtain ⟨S, hS⟩ := CharactersWithLocalConditions.exists_places K (B.filter Nat.Prime) (fun p hp => (Finset.mem_filter.1 hp).2)
  have hCf : Set.Finite {w | w ∈ S ∧ Gd (PolarisedDeformation.kp K) T₀ w ∧ Apart (PolarisedDeformation.kp K) w wP ∧ Apart (PolarisedDeformation.kp K) w w₀} :=
    S.finite_toSet.subset fun w hw => hw.1
  set C := hCf.toFinset
  have hCm : ∀ w, w ∈ C ↔ w ∈ S ∧ Gd (PolarisedDeformation.kp K) T₀ w ∧ Apart (PolarisedDeformation.kp K) w wP ∧ Apart (PolarisedDeformation.kp K) w w₀ :=
    fun w => hCf.mem_toFinset
  obtain ⟨Q₁, hQ₁C, hQ₁pw, hQ₁max⟩ := exists_maximal_pairwise_subset C (Apart (PolarisedDeformation.kp K)) fun _ _ h => apart_symm h
  have hC : ∀ w ∈ Q₁, Gd (PolarisedDeformation.kp K) T₀ w ∧ Apart (PolarisedDeformation.kp K) w wP ∧ Apart (PolarisedDeformation.kp K) w w₀ := fun w hw =>
    ((hCm w).1 (hQ₁C hw)).2
  set Q := insert w₀ Q₁
  have hQgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T₀ w := by
    intro w hw; rcases Finset.mem_insert.1 hw with rfl | hw
    · exact gd0
    · exact (hC w hw).1
  have hQap : ∀ w ∈ Q, Apart (PolarisedDeformation.kp K) w wP := by
    intro w hw; rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ap0
    · exact (hC w hw).2.1
  set BT := Bd ∪ B ∪ {l, p₀}
  let A : Ideal Zb → Prop := fun P'' => P''.IsMaximal ∧
    ((l : Zb) ∈ P'' ∨ ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₀ P'' ∨ ∃ w ∈ Q, Ov w P'')
  have hA : ∀ P'', A P'' → P''.IsMaximal ∧ ¬ Off BT P'' := by
    rintro P'' ⟨hm, h | h | ⟨w, hw, hov⟩⟩
    · exact ⟨hm, not_off.2 ⟨l, by simp [BT], Fact.out, h⟩⟩
    · simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at h
      obtain ⟨P', hP', hs⟩ := h
      obtain ⟨p, hp, hpr, hpP'⟩ := not_off.1 (hBd P' (hsub P' hP'))
      exact ⟨hm, not_off.2 ⟨p, by simp [BT, hp], hpr, (same_nat hs p).1 hpP'⟩⟩
    · refine ⟨hm, ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact not_off.2 ⟨p₀, by simp [BT], hp₀, (same_nat (same0 P'' hov) p₀).1 hp₀P⟩
      · obtain ⟨p, hp, hpw⟩ := (hS w).1 ((hCm w).1 (hQ₁C hw)).1
        exact not_off.2 ⟨p, by simp [BT, (Finset.mem_filter.1 hp).1], (Finset.mem_filter.1 hp).2,
          (natCast_mem_iff_of_liesOver hov p).2 hpw⟩
  obtain ⟨T, hTA, -, hTcov⟩ := AutomorphyLiftingStatement.reps (finiteDimensional_realSubfield₂ K) A BT hA
  refine ⟨⟨T₀, Q, w₀, T, hreps, hsub, hfar, Finset.mem_insert_self _ _, l0, hQgd, ?_, hQap, ?_, ?_,
    fun P' hP' => (hTA P' hP').1, ?_, good_basePlace⟩⟩
  · intro w hw w' hw' hne
    rcases Finset.mem_insert.1 hw with rfl | hw <;> rcases Finset.mem_insert.1 hw' with rfl | hw'
    · exact absurd rfl hne
    · exact apart_symm (hC w' hw').2.2
    · exact (hC w hw).2.2
    · exact hQ₁pw w hw w' hw' hne
  · intro w'' hgd hap hall P'' hov p hpB hp hpP''
    have hw''S : w'' ∈ S := (hS w'').2 ⟨p, Finset.mem_filter.2 ⟨hpB, hp⟩, (natCast_mem_iff_of_liesOver hov p).1 hpP''⟩
    have hw''C : w'' ∈ C := by
      exact (hCm w'').2 ⟨hw''S, hgd, hap, hall w₀ (Finset.mem_insert_self _ _)⟩
    have hnot : w'' ∉ Q₁ := fun h => not_apart_self w'' (hall w'' (Finset.mem_insert_of_mem h))
    obtain ⟨q, hq, hnq⟩ := hQ₁max w'' hw''C hnot
    exact hnq (hall q (Finset.mem_insert_of_mem hq))
  · intro P'' hm hout
    have hnA : ¬ A P'' := fun hA' => by
      obtain ⟨P', hP', hs⟩ := hTcov P'' hA'
      exact hout P' hP' hs
    simp only [A, not_and, not_or, not_not, not_exists] at hnA
    obtain ⟨h1, h2, h3⟩ := hnA hm
    exact ⟨h2, h1, fun w hw hov => h3 w hw hov⟩
  · intro P'' hov
    obtain ⟨g, hg, rfl⟩ := sameP P'' hov
    refine ⟨fun P' hP' hs => ?_, spl_conj hsP hg⟩
    have hsP' : Same (PolarisedDeformation.kp K) P P' := same_trans (same_mono (subfield_le_self K) ⟨g, hg, rfl⟩) (same_symm hs)
    rcases (hTA P' hP').2 with h | h | ⟨w, hw, hov'⟩
    · exact hlP ((same_nat hsP' l).2 h)
    · simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at h
      obtain ⟨P₁, hP₁, hs₁⟩ := h
      exact hPD (mem_D_of_same hD (mem_D_of_same hD (hsub P₁ hP₁) hs₁) (same_symm hsP'))
    · exact hQap w hw P' (g • P) hov' hov hs

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers

theorem q_mod {l : ℕ} [Fact l.Prime] {K : Fld} {P : Ideal Zb} (hK : FiniteDimensional ℚ K) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (h : loc K P ≤ Gal (cyc l)) : TameTaylorWilesSystems.residueFieldCard₃ K P ≡ 1 [MOD l] := by
  have : NumberField K := ⟨⟩
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob K P
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have : NeZero (l : Qb) := ⟨by exact_mod_cast (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l Qb)
    (Polynomial.degree_cyclotomic_pos l Qb (Fact.out : l.Prime).pos).ne.symm
  have hz' : IsPrimitiveRoot z l := (Polynomial.isRoot_cyclotomic_iff).1 hz
  have h1 : φ z = z ^ TameTaylorWilesSystems.residueFieldCard₃ K P :=
    LocalLiftingRing.B.pow_fix hP hp hpP (LocalLiftingRing.B.cop_l hl hp hpP) hz'.pow_eq_one hφ.2
  have h2 : φ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1
    (h (LocalLiftingRing.B.frob_loc hK hP hφ)) z (IntermediateField.subset_adjoin _ _ hz'.pow_eq_one)
  have hz0 : z ≠ 0 := hz'.ne_zero (Fact.out : l.Prime).ne_zero
  have hz1 : z ≠ 1 := fun e => by
    have := hz'.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    exact (Fact.out : l.Prime).one_lt.ne' (Nat.dvd_one.1 (this.1 e))
  have hq : 1 ≤ TameTaylorWilesSystems.residueFieldCard₃ K P := by
    by_contra h0
    rw [Nat.lt_one_iff.1 (not_le.1 h0), pow_zero] at h1
    exact hz1 (h2.symm.trans h1)
  have h3 : z ^ (TameTaylorWilesSystems.residueFieldCard₃ K P - 1) = 1 := by
    have e : z ^ (TameTaylorWilesSystems.residueFieldCard₃ K P - 1) * z = 1 * z := by
      rw [← pow_succ, Nat.sub_add_cancel hq, ← h1, h2, one_mul]
    exact mul_right_cancel₀ hz0 e
  exact ((Nat.modEq_iff_dvd' hq).2 (hz'.dvd_of_pow_eq_one _ h3)).symm

theorem pow_mod {l q : ℕ} (h : q ≡ 1 [MOD l]) (j : ℕ) : q ^ l ^ j ≡ 1 [MOD l ^ (j + 1)] := by
  have h' : ((l : ℤ)) ∣ (q : ℤ) - 1 := by
    have := (Nat.modEq_iff_dvd.1 h.symm)
    simpa using this
  have := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := l) (a := (q : ℤ)) (b := 1) (by simpa using h') j
  rw [one_pow] at this
  refine (Nat.modEq_iff_dvd.2 ?_).symm
  push_cast; exact_mod_cast this

theorem residueCard_le_of_frobenius_mem {k k' : Fld} {P : Ideal Zb} (hk : FiniteDimensional ℚ k) (hk' : FiniteDimensional ℚ k')
    (hP : P.IsMaximal) {φ : G} (hφ : IsFrob k' P φ) (hφk : φ ∈ Gal k) : GaloisComparison.qq k P ≤ GaloisComparison.qq k' P := by
  have := nf k
  haveI := hP
  set q' := GaloisComparison.qq k' P
  have hq' : 2 ≤ q' := GaloisComparison.two_le_residueCard₄ hk' hP
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  let _ := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
  let _ := Ideal.Quotient.field (P.under (𝓞 k))
  set F := 𝓞 k ⧸ P.under (𝓞 k)
  have hroot : ∀ x : F, x ^ q' = x := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : φ • (algebraMap (𝓞 k) Zb a) - (algebraMap (𝓞 k) Zb a) ^ q' ∈ P := hφ.2 _
    have hfix : φ • (algebraMap (𝓞 k) Zb a) = algebraMap (𝓞 k) Zb a := by
      apply Subtype.ext
      have e : ((algebraMap (𝓞 k) Zb a : Zb) : Qb) = (((a : k) : Qb)) := rfl
      exact (CharactersWithLocalConditions.mem_Gal.1 hφk) _ (e ▸ (a : k).2)
    rw [hfix] at h1
    rw [← map_pow, Ideal.Quotient.eq, Ideal.under, Ideal.mem_comap, map_sub, map_pow]
    have := P.neg_mem_iff.2 h1; simpa [neg_sub] using this
  have hp0 : (Polynomial.X ^ q' - Polynomial.X : Polynomial F) ≠ 0 := by
    intro e
    have := congrArg Polynomial.natDegree e
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)] at this
    simp at this; omega
  have hsub : (Finset.univ : Finset F).val ⊆ (Polynomial.X ^ q' - Polynomial.X : Polynomial F).roots :=
    fun x _ => (Polynomial.mem_roots hp0).2 (by simp [hroot x])
  have := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)] at this
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one, Finset.card_univ] at this
  rw [GaloisComparison.qq, Nat.card_eq_fintype_card]; exact this

theorem residueCard_eq_of_localGroup_eq {k k' : Fld} {P : Ideal Zb} (hk : FiniteDimensional ℚ k) (hk' : FiniteDimensional ℚ k')
    (hP : P.IsMaximal) (h : loc k P = loc k' P) : GaloisComparison.qq k P = GaloisComparison.qq k' P := by
  have := nf k; have := nf k'; haveI := hP
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob k P
  obtain ⟨φ', hφ'⟩ := CharactersWithLocalConditions.exists_frob k' P
  refine le_antisymm (residueCard_le_of_frobenius_mem hk hk' hP hφ' ?_) (residueCard_le_of_frobenius_mem hk' hk hP hφ ?_)
  · exact (h ▸ LocalLiftingRing.B.frob_loc hk' hP hφ' : φ' ∈ loc k P).2
  · exact (h.symm ▸ LocalLiftingRing.B.frob_loc hk hP hφ : φ ∈ loc k' P).2

theorem Gal_sup (K N : Fld) : Gal (K ⊔ N) = Gal K ⊓ Gal N := IntermediateField.fixingSubgroup_sup

theorem cm_normal {F L : Fld} (h : PolarisedDeformation.CM F L) {g h' : G} (hg : g ∈ Gal F) (hh : h' ∈ Gal L) :
    g * h' * g⁻¹ ∈ Gal L := by
  by_cases hgL : g ∈ Gal L
  · exact mul_mem (mul_mem hgL hh) (inv_mem hgL)
  · have hgh : g * h' ∉ Gal L := fun e => hgL (by simpa using mul_mem e (inv_mem hh))
    have hhF : h' ∈ Gal F := CharactersWithLocalConditions.Gal_anti h.le hh
    exact h.two _ (mul_mem hg hhF) _ (inv_mem hg) hgh (fun e => hgL (by simpa using inv_mem e))

theorem realSubfield_mono {K K' : Fld} (h : K ≤ K') : PolarisedDeformation.kp K ≤ PolarisedDeformation.kp K' := inf_le_inf_right _ h

theorem absNorm_pt {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) :
    Ideal.absNorm (PolarisedDeformation.pt K P hP).v.asIdeal = GaloisComparison.qq K P := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section

def CongruenceBetweenLevelCharacters : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (T : Finset (Ideal Zb))
  (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp K (Fin a)) (𝒢 : DefiniteUnitaryGroupDatum l a K T) (wt : (K →+* ℂ) → Fin a → ℤ)
  (𝒟 : UnitaryFormsDatum 𝒢 ι wt π') (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a)) (η η' : ∀ w : Pl K, Gv w a → Ql l),
  Odd a → PolarisedDeformation.Fd K → (∀ P ∈ T, P.IsMaximal) → IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η → IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η' →
  Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) → (∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1 ∧ ‖η' w g‖ ≤ 1 ∧ ‖η w g - η' w g‖ < 1) →
  ∀ x, 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥ →
    ∃ x', 𝒟.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η' ≠ ⊥ ∧ PolarisedDeformation.HasCongruentHeckePolynomials ι (𝒟.π x) (𝒟.π x')

def CongruenceBetweenCoefficientSystems : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (T : Finset (Ideal Zb))
  (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp K (Fin a)) (𝒢 : DefiniteUnitaryGroupDatum l a K T) (wt wt' : (K →+* ℂ) → Fin a → ℤ)
  (𝒟 : UnitaryFormsDatum 𝒢 ι wt π') (𝒟' : UnitaryFormsDatum 𝒢 ι wt' π') (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a))
  (η η' : ∀ w : Pl K, Gv w a → Ql l),
  Odd a → PolarisedDeformation.Fd K → (∀ P ∈ T, P.IsMaximal) → IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η → IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η' →
  Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) →
  (∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1 ∧ ‖η' w g‖ ≤ 1 ∧ ‖η w g - 1‖ < 1 ∧ ‖η' w g - 1‖ < 1) →
  (∀ u ∈ 𝒢.D.levelAtPlaces Q J, (∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1) ∧ ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ < 1) →
  ∀ x, 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥ →
    ∃ x', 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J η' ≠ ⊥ ∧ PolarisedDeformation.HasCongruentHeckePolynomials ι (𝒟.π x) (𝒟'.π x')

def PrincipalSeriesOfIwahoriVector : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (w : Pl K)
  (P : Ideal Zb) (χ : Fin n → Fv w → ℂ), 0 < n → π.Unitary → Ov w P → (∀ i, IsTameChar w (χ i)) →
  (∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y) →
  Iso (π.loc w).π (IwahoriSubgroup₃ w n) (chB w (fun i => i.val) χ) ≠ ⊥ → ∃ X, PolarisedDeformation.IsUnlinkedPrincipalSeries π P X

def PrincipalSeriesOfType : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (w : Pl K)
  (P : Ideal Zb) (p : Fv w) (ψ : AddChar (Fv w) ℂ) (β : Fin n → Fv w), 0 < n → π.Unitary → Ov w P →
  TensorProductLifting.W.Setup p ψ β → (∃ y ≠ 0, ∀ g, TensorProductLifting.W.Near ‖p‖ g → (π.loc w).π g y = TensorProductLifting.W.chi ψ β g • y) →
  ∃ X, PolarisedDeformation.IsUnlinkedPrincipalSeries π P X

def CongruenceSubgroupTorsionFree : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a : ℕ), ∃ m : ℕ,
  ∀ g ∈ PrincipalCongruenceSubgroup₅ v a m, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1

def SphOut : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (T : Finset (Ideal Zb))
  (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp K (Fin a)) (𝒢 : DefiniteUnitaryGroupDatum l a K T) (wt : (K →+* ℂ) → Fin a → ℤ)
  (𝒟 : UnitaryFormsDatum 𝒢 ι wt π') (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a)) (η : ∀ w : Pl K, Gv w a → Ql l)
  (x : 𝒟.X) (w : Pl K) (P : Ideal Zb), IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η →
  𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥ → Gd (PolarisedDeformation.kp K) T w → (∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') →
  Ov w P → PolarisedDeformation.Sph (𝒟.π x) P

def LocalIsotypicVectorOfOccurrence : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (T : Finset (Ideal Zb))
  (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp K (Fin a)) (𝒢 : DefiniteUnitaryGroupDatum l a K T) (wt : (K →+* ℂ) → Fin a → ℤ)
  (𝒟 : UnitaryFormsDatum 𝒢 ι wt π') (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a)) (η : ∀ w : Pl K, Gv w a → Ql l)
  (x : 𝒟.X) (w : Pl K), IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η →
  𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥ → w ∈ Q → IsCompact (J w : Set (Gv w a)) →
  ∃ z ≠ 0, ∀ h ∈ J w, ((𝒟.π x).loc w).π h z = ι (η w h) • z
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section

section
variable {F : Type} [Field F] {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation F Γ₀)
  {n : Type} [Fintype n] [DecidableEq n]

def Bd (r : Γ₀) (A : Matrix n n F) : Prop := ∀ i j, w (A i j) ≤ r

variable {w}
theorem Bd.add {r : Γ₀} {A B : Matrix n n F} (hA : Bd w r A) (hB : Bd w r B) : Bd w r (A + B) := fun i j =>
  (w.map_add _ _).trans (max_le (hA i j) (hB i j))

theorem Bd.mul {r s : Γ₀} {A B : Matrix n n F} (hA : Bd w r A) (hB : Bd w s B) : Bd w (r * s) (A * B) :=
  fun i j => by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le w fun k _ => ?_
    rw [map_mul]
    exact mul_le_mul' (hA i k) (hB k j)

theorem Bd.one : Bd w 1 (1 : Matrix n n F) := fun i j => by
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem Bd.neg {r : Γ₀} {A : Matrix n n F} (hA : Bd w r A) : Bd w r (-A) := fun i j => by
  simpa [Valuation.map_neg] using hA i j

theorem Bd.zero {r : Γ₀} : Bd w r (0 : Matrix n n F) := fun i j => by simp

theorem nat_le (k : ℕ) : w (k : F) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem int_le (k : ℤ) : w (k : F) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using nat_le m
  · simpa [Valuation.map_neg] using nat_le m

theorem Bd.natSmul {A : Matrix n n F} (k : ℕ) (hA : Bd w 1 A) : Bd w 1 ((k : F) • A) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_one' (nat_le k) (hA i j)

theorem binom {x : Matrix n n F} (hx : Bd w 1 x) (k : ℕ) :
    ∃ y, Bd w 1 y ∧ (1 + x) ^ k = 1 + (k : F) • x + x * x * y := by
  induction k with
  | zero => exact ⟨0, Bd.zero, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy, e⟩ := ih
    refine ⟨(k : F) • 1 + y + y * x, ((Bd.natSmul k Bd.one).add hy).add (by simpa using hy.mul hx), ?_⟩
    rw [pow_succ, e]
    push_cast
    simp only [add_mul, mul_add, mul_one, one_mul, add_smul, one_smul, Matrix.smul_mul, Matrix.mul_smul,
      mul_assoc]
    abel

theorem eq_zero_of_pow {x : Matrix n n F} {k : ℕ} {r : Γ₀} (hr : r ≤ 1) (hx : Bd w r x)
    (hk : r < w (k : F)) (h : (1 + x) ^ k = 1) : x = 0 := by
  by_contra hne
  have hx1 : Bd w 1 x := fun i j => (hx i j).trans hr
  obtain ⟨i₀, j₀, -⟩ : ∃ i j, x i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by ext a b; simp [h])
  obtain ⟨⟨i, j⟩, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (n × n))
    (fun t => w (x t.1 t.2)) ⟨⟨i₀, j₀⟩, Finset.mem_univ _⟩
  have hρ : Bd w (w (x i j)) x := fun a b => hm (a, b) (Finset.mem_univ _)
  have h0 : w (x i j) ≠ 0 := by
    intro h0
    apply hne
    ext a b
    have := hρ a b
    rw [h0] at this
    simpa using this
  obtain ⟨y, hy, e⟩ := binom hx1 k
  rw [h] at e
  have e' : (k : F) • x = -(x * x * y) := by
    have : (k : F) • x + x * x * y = 0 := by
      have := e.symm
      rw [add_assoc] at this
      simpa using this
    exact eq_neg_of_add_eq_zero_left this
  have e2 := congrFun (congrFun e' i) j
  have e3 : w (k : F) * w (x i j) ≤ w (x i j) * w (x i j) := by
    have := congrArg w e2
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.neg_apply, Valuation.map_neg] at this
    rw [this]
    simpa using ((hρ.mul hρ).mul hy) i j
  have e4 : w (k : F) ≤ w (x i j) := le_of_mul_le_mul_right e3 (zero_lt_iff.2 h0)
  exact absurd (hk.trans_le e4) (not_lt.2 (hx i j))

end

theorem ex_m {g : WithZero (Multiplicative ℤ)} (hg : g ≠ 0) : ∃ m : ℕ, WithZero.exp (-(m : ℤ)) < g := by
  refine ⟨(1 - WithZero.log g).toNat, ?_⟩
  rw [← WithZero.exp_log hg, WithZero.exp_lt_exp]
  have := Int.self_le_toNat (1 - WithZero.log g)
  simp only [WithZero.log_exp]
  omega

theorem prime_bound {F : Type} [Field F] [CharZero F] (w : Valuation F (WithZero (Multiplicative ℤ))) :
    ∃ m : ℕ, ∀ l : ℕ, l.Prime → WithZero.exp (-(m : ℤ)) < w (l : F) := by
  have key : ∀ l : ℕ, ¬ w (l : F) < 1 → w (l : F) = 1 := fun l h => le_antisymm (nat_le l) (not_lt.1 h)
  by_cases hs : ∃ l₀ : ℕ, l₀.Prime ∧ w (l₀ : F) < 1
  · obtain ⟨l₀, p₀, h₀⟩ := hs
    have n0 : w (l₀ : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact_mod_cast p₀.ne_zero
    obtain ⟨m, hm⟩ := ex_m n0
    refine ⟨m, fun l pl => ?_⟩
    by_cases e : l = l₀
    · rw [e]; exact hm
    · have h1 : ¬ w (l : F) < 1 := fun h1 => by
        obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes pl p₀).2 e)
        have e1 : (a : F) * l + b * l₀ = 1 := by exact_mod_cast congrArg (Int.cast (R := F)) hab
        have h2 : (1 : WithZero (Multiplicative ℤ)) ≤ max (w ((a : F) * l)) (w ((b : F) * l₀)) := by
          have := w.map_add ((a : F) * l) (b * l₀)
          rwa [e1, map_one] at this
        refine absurd h2 (not_le.2 (max_lt ?_ ?_))
        · rw [map_mul]; exact (mul_le_mul' (int_le a) le_rfl).trans_lt (by simpa using h1)
        · rw [map_mul]; exact (mul_le_mul' (int_le b) le_rfl).trans_lt (by simpa using h₀)
      rw [key l h1]
      exact hm.trans h₀
  · push Not at hs
    refine ⟨1, fun l pl => ?_⟩
    rw [key l (not_lt.2 (hs l pl))]
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num

section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem par_int {b : Fin a → ℕ} {g : Gv v a} (hg : g ∈ Par v b) :
    Bd Valued.v 1 g.val ∧ Bd Valued.v 1 (g⁻¹).val := by
  induction hg using Subgroup.closure_induction with
  | mem g h => exact ⟨fun i j => (h.1 i j).1, fun i j => (h.1 i j).2⟩
  | one => simpa using Bd.one
  | mul g h _ _ ig ih =>
    refine ⟨by simpa using ig.1.mul ih.1, ?_⟩
    rw [mul_inv_rev]
    simpa using ih.2.mul ig.2
  | inv g _ ig => exact ⟨ig.2, by simpa using ig.1⟩

theorem bounded_of_mem_principalCongruence {m : ℕ} {g : Gv v a} (hg : g ∈ PrincipalCongruenceSubgroup₅ v a m) :
    Bd Valued.v 1 g.val ∧ Bd Valued.v 1 (g⁻¹).val ∧ Bd Valued.v (WithZero.exp (-(m : ℤ))) (g.val - 1) := by
  induction hg using Subgroup.closure_induction with
  | mem g h => exact ⟨(par_int h.1).1, (par_int h.1).2, h.2⟩
  | one => simpa using ⟨Bd.one, Bd.zero⟩
  | mul g h _ _ ig ih =>
    refine ⟨by simpa using ig.1.mul ih.1, ?_, ?_⟩
    · rw [mul_inv_rev]
      simpa using ih.2.1.mul ig.2.1
    · have e : (g * h).val - 1 = g.val * (h.val - 1) + (g.val - 1) := by
        simp [mul_sub]
      rw [e]
      exact (by simpa using ig.1.mul ih.2.2 : Bd Valued.v _ _).add ig.2.2
  | inv g _ ig =>
    refine ⟨ig.2.1, by simpa using ig.1, ?_⟩
    have e : (g⁻¹).val - 1 = (g⁻¹).val * (-(g.val - 1)) := by
      simp [mul_sub]
    rw [e]
    simpa using ig.2.1.mul ig.2.2.neg

theorem congruenceSubgroupTorsionFree_holds : CongruenceSubgroupTorsionFree := by
  intro K _ _ v a
  have : CharZero (Fv v) := charZero_of_injective_algebraMap (algebraMap K (Fv v)).injective
  obtain ⟨m, hm⟩ := prime_bound (Valued.v : Valuation (Fv v) _)
  refine ⟨m, fun g hg k hk h1 => ?_⟩
  by_contra hne
  have hn0 : orderOf g ≠ 0 :=
    (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, h1⟩)).ne'
  have hn1 : orderOf g ≠ 1 := fun e => hne (orderOf_eq_one_iff.1 e)
  have pl := Nat.minFac_prime hn1
  have ho := orderOf_pow_orderOf_div hn0 (Nat.minFac_dvd (orderOf g))
  set h := g ^ (orderOf g / (orderOf g).minFac) with hh
  have hmem : h ∈ PrincipalCongruenceSubgroup₅ v a m := Subgroup.pow_mem _ hg _
  have hp : h ^ (orderOf g).minFac = 1 := ho ▸ pow_orderOf_eq_one h
  have hb := (bounded_of_mem_principalCongruence hmem).2.2
  have hr := hm _ pl
  have e : (1 + (h.val - 1)) ^ (orderOf g).minFac = 1 := by
    rw [add_sub_cancel]
    exact congrArg Units.val hp
  have x0 := eq_zero_of_pow (hr.le.trans (nat_le _)) hb hr e
  have : h = 1 := Units.ext (sub_eq_zero.1 x0)
  rw [this, orderOf_one] at ho
  exact pl.one_lt.ne ho
end
end
end TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
variable {a : ℕ}

theorem out_same {F : Fld} {T : Finset (Ideal Zb)} {P P' : Ideal Zb} (h : PolarisedDeformation.GreenbergWilesCohomology.Out F T P)
    (s : Same F P P') : PolarisedDeformation.GreenbergWilesCohomology.Out F T P' :=
  fun Q hQ e => h Q hQ (e.trans s.symm)

theorem not_out {F : Fld} {T : Finset (Ideal Zb)} {P : Ideal Zb} (h : P ∈ T) : ¬ PolarisedDeformation.GreenbergWilesCohomology.Out F T P :=
  fun o => o P h (Same.refl _ _)

theorem exists_liesOver₂ {L : Fld} [NumberField L] (w : Pl L) : ∃ P, Ov w P := by
  obtain ⟨P, h1, h2⟩ := WeilDeligneTheory.exists_over L w
  exact ⟨P, h1, h2⟩

section good
variable {F L : Fld} [NumberField L] {T₀ T : Finset (Ideal Zb)} {Q : Finset (Pl L)}

def ExcludedPrimesHypothesis (l : ℕ) (F : Fld) (T₀ T : Finset (Ideal Zb)) (Q : Finset (Pl L)) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → PolarisedDeformation.GreenbergWilesCohomology.Out F T₀ P ∧ (l : Zb) ∉ P ∧ ∀ w ∈ Q, ¬ Ov w P

variable {l : ℕ}

theorem goodPlace_base_of_goodPlace (hT : ExcludedPrimesHypothesis l F T₀ T Q) {w : Pl L} (h : Gd F T w) : Gd F T₀ w := fun P hP =>
  ⟨(hT P hP.1 (h P hP).1).1, (h P hP).2⟩

theorem natCast_not_mem_of_goodPlace (hT : ExcludedPrimesHypothesis l F T₀ T Q) {w : Pl L} (h : Gd F T w) {P : Ideal Zb} (hP : Ov w P) :
    (l : Zb) ∉ P := (hT P hP.1 (h P hP).1).2.1

theorem apart_Q (hT : ExcludedPrimesHypothesis l F T₀ T Q) {w w' : Pl L} (h : Gd F T w) (h' : w' ∈ Q) : Apart F w w' :=
  fun P P' hP hP' s => (hT P' hP'.1 (out_same (h P hP).1 s)).2.2 w' h' hP'

theorem apart_Q' (hT : ExcludedPrimesHypothesis l F T₀ T Q) {w w' : Pl L} (h : Gd F T w) (h' : w' ∈ Q) : Apart F w' w :=
  fun P' P hP' hP s => apart_Q hT h h' P P' hP hP' s.symm

theorem ne_Q (hT : ExcludedPrimesHypothesis l F T₀ T Q) {w w' : Pl L} (h : Gd F T w) (h' : w' ∈ Q) : w ≠ w' := by
  rintro rfl
  obtain ⟨P, hP⟩ := exists_liesOver₂ w
  exact apart_Q hT h h' P P hP hP (Same.refl _ _)

theorem not_mem_Q (hT : ExcludedPrimesHypothesis l F T₀ T Q) {w : Pl L} (h : Gd F T w) : w ∉ Q := fun h' => ne_Q hT h h' rfl
end good

def restrictedFactorDatum {F L : Fld} [NumberField L] {T₀ T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U U' : Subgroup Γ}
    (D : Fac F L T₀ a Γ U) (hU : U' ≤ U) (hG : ∀ w : Pl L, Gd F T w → Gd F T₀ w)
    (hi : ∀ w : Pl L, Gd F T w → ∀ h ∈ Kx w a, D.i w h ∈ U') : Fac F L T a Γ U' where
  i := D.i
  p := D.p
  pi w hw := D.pi w (hG w hw)
  po w w' hw hw' ap := D.po w w' (hG w hw) (hG w' hw') ap
  cm w hw := D.cm w (hG w hw)
  pU w hw u hu := D.pU w (hG w hw) u (hU hu)
  iU := hi

theorem levelAtPlaces_le {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
    (D : Fac F L T a Γ U) (Q : Finset (Pl L)) (J : ∀ w : Pl L, Subgroup (Gv w a)) : D.levelAtPlaces Q J ≤ U :=
  inf_le_left

theorem mem_levelAtPlaces_iff {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
    (D : Fac F L T a Γ U) (Q : Finset (Pl L)) (J : ∀ w : Pl L, Subgroup (Gv w a)) {g : Γ} :
    g ∈ D.levelAtPlaces Q J ↔ g ∈ U ∧ ∀ w ∈ Q, D.p w g ∈ J w := by
  simp [Fac.levelAtPlaces, Subgroup.mem_inf, Subgroup.mem_iInf]

theorem localInclusion_mem_levelAtPlaces {F L : Fld} [NumberField L] {T₀ T : Finset (Ideal Zb)} {Q : Finset (Pl L)} {l : ℕ}
    {Γ : Type} [Group Γ] {U : Subgroup Γ} (D : Fac F L T₀ a Γ U) (J : ∀ w : Pl L, Subgroup (Gv w a))
    (hT : ExcludedPrimesHypothesis l F T₀ T Q) (hQ : ∀ w ∈ Q, Gd F T₀ w) (w : Pl L) (hw : Gd F T w) (h : Gv w a)
    (hh : h ∈ Kx w a) : D.i w h ∈ D.levelAtPlaces Q J := by
  refine (mem_levelAtPlaces_iff D Q J).2 ⟨D.iU w (goodPlace_base_of_goodPlace hT hw) h hh, fun w' hw' => ?_⟩
  rw [D.po w w' (goodPlace_base_of_goodPlace hT hw) (hQ w' hw') (apart_Q hT hw hw') h]
  exact one_mem _

theorem far_of {P P₁ P₂ : Ideal Zb} (hP : P.IsMaximal) (h : PolarisedDeformation.Far P₁ P₂) : PolarisedDeformation.Far P P₁ ∨ PolarisedDeformation.Far P P₂ := by
  by_contra hc
  simp only [PolarisedDeformation.Far, not_or, not_forall, not_not] at hc
  obtain ⟨⟨p, hp, hpP, hp1⟩, ⟨q, hq, hqP, hq2⟩⟩ := hc
  by_cases e : p = q
  · subst e; exact h p hp hp1 hq2
  · have hc : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 e)
    obtain ⟨u, v, huv⟩ := hc.map (Int.castRingHom Zb)
    have : (1 : Zb) ∈ P := by
      rw [← huv]; simp only [eq_intCast, Int.cast_natCast]
      exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hqP)
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)

end S1
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1

section det
variable {F : Type} [Field F] {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation F Γ₀)
  {n : Type} [Fintype n] [DecidableEq n]
def lft (x : Matrix n n F) (hx : ∀ i j, w (x i j) ≤ 1) : Matrix n n w.valuationSubring :=
  Matrix.of fun i j => ⟨x i j, hx i j⟩
theorem coe_det_integralLift (x : Matrix n n F) (hx : ∀ i j, w (x i j) ≤ 1) :
    ((lft w x hx).det : F) = x.det := by
  conv_rhs => rw [show x = w.valuationSubring.subtype.mapMatrix (lft w x hx) from rfl, ← RingHom.map_det]
  rfl
variable {w}
theorem res_eq {x y : w.valuationSubring} :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ w ((x : F) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]; rfl
theorem det_congr {x y : Matrix n n F} (hx : ∀ i j, w (x i j) ≤ 1) (hy : ∀ i j, w (y i j) ≤ 1)
    (h : ∀ i j, w (x i j - y i j) < 1) : w (x.det - y.det) < 1 := by
  rw [← coe_det_integralLift w x hx, ← coe_det_integralLift w y hy, ← res_eq, RingHom.map_det, RingHom.map_det]
  congr 1; ext i j; exact res_eq.2 (h i j)
end det

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem par_iff (hF : T.FinIdx) (b : Fin a → ℕ) (x : Gv v a) : x ∈ Par v b ↔
    (∀ i j, Valued.v (x.val i j) ≤ 1 ∧ Valued.v (x⁻¹.val i j) ≤ 1) ∧
    ∀ i j, b j < b i → Valued.v (x.val i j) < 1 := (hF K v a b b 1).2.1 x

theorem parahoric_le_maximalCompact_of_finiteIndex (hF : T.FinIdx) (b : Fin a → ℕ) : Par v b ≤ Kx v a := fun x hx =>
  (par_iff hF _ x).2 ⟨((par_iff hF b x).1 hx).1, fun _ _ h => absurd h (lt_irrefl 0)⟩

theorem exp_lt : WithZero.exp (-(1 : ℕ) : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

theorem gen_par (hF : T.FinIdx) (b : Fin a → ℕ) {g : Gv v a} (hg : g ∈ Kx v a)
    (h1 : ∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(1 : ℕ) : ℤ)) : g ∈ Par v b := by
  refine (par_iff hF b g).2 ⟨((par_iff hF _ g).1 hg).1, fun i j hij => ?_⟩
  have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
  have := (h1 i j).trans_lt exp_lt
  simpa [Matrix.sub_apply, Matrix.one_apply_ne hne] using this

theorem gen_det (hF : T.FinIdx) (b : Fin a → ℕ) {g : Gv v a} (hg : g ∈ Kx v a)
    (h1 : ∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(1 : ℕ) : ℤ)) (j : ℕ) :
    Valued.v (blockDet v b j g - 1) < 1 := by
  have hi := ((par_iff hF _ g).1 hg).1
  have := det_congr (w := (Valued.v : Valuation (Fv v) (WithZero (Multiplicative ℤ))))
    (x := g.val.submatrix (fun i : {i // b i = j} => i.1) fun i : {i // b i = j} => i.1) (y := 1)
    (fun i i' => (hi _ _).1) (fun i i' => by
      by_cases e : i = i' <;> simp [Matrix.one_apply, e] <;> first | exact le_rfl | exact zero_le')
    (fun i i' => by
      have h := (h1 i.1 i'.1).trans_lt exp_lt
      by_cases e : i = i'
      · subst e; simpa [Matrix.sub_apply] using h
      · have e' : i.1 ≠ i'.1 := fun h => e (Subtype.ext h)
        simpa [Matrix.sub_apply, Matrix.one_apply_ne e, Matrix.one_apply_ne e'] using h)
  simpa [blockDet] using this

theorem principalCongruence_le_parahoric_and_char_eq_one (hF : T.FinIdx) (b : Fin a → ℕ) {A : Type} [CommRing A] {s : ℕ} (χ : Fin s → Fv v → A)
    (hχ : ∀ j, IsTameChar v (χ j)) : PrincipalCongruenceSubgroup₅ v a 1 ≤ Par v b ∧ ∀ x ∈ PrincipalCongruenceSubgroup₅ v a 1, chB v b χ x = 1 := by
  have hle : PrincipalCongruenceSubgroup₅ v a 1 ≤ Par v b := (Subgroup.closure_le _).2 fun g hg => gen_par hF b hg.1 hg.2
  obtain ⟨c1, cm, -⟩ := (hF K v a b b 1).2.2 A s χ hχ
  refine ⟨hle, fun x hx => ?_⟩
  have key : ∀ x (hx : x ∈ PrincipalCongruenceSubgroup₅ v a 1), chB v b χ x = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem g hg =>
      simp only [chB]
      exact Finset.prod_eq_one fun j _ => (hχ j).2.2 _ (gen_det hF b hg.1 hg.2 j)
    | one => exact c1
    | mul x y hx hy ex ey =>
      rw [cm x (hle hx) y (hle hy), ex, ey, one_mul]
    | inv x hx ex =>
      have := cm x (hle hx) x⁻¹ (inv_mem (hle hx))
      rwa [mul_inv_cancel, c1, ex, one_mul, eq_comm] at this
  exact key x hx

end S1
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem le_exp_of_lt {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : x = 0
  · simp [h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp]; omega

theorem maximalCompact_le_integralGL : Kx v a ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin a) := (Subgroup.closure_le _).2 fun g hg =>
  SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => Valued.toNormedField.norm_le_one_iff.2 (hg.1 i j).1,
    fun i j => Valued.toNormedField.norm_le_one_iff.2 (hg.1 i j).2⟩

theorem integralGL_le_Kx : SymplecticTransfer.IntegralGLSubgroup v (Fin a) ≤ Kx v a := fun g hg => by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hg
  exact Subgroup.subset_closure ⟨fun i j => ⟨Valued.toNormedField.norm_le_one_iff.1 (h1 i j),
    Valued.toNormedField.norm_le_one_iff.1 (h2 i j)⟩, fun i j h => absurd h (lt_irrefl 0)⟩

theorem fin_open {H S : Subgroup (Gv v a)} (hH : H ≤ Kx v a) (hS : IsOpen (S : Set (Gv v a))) :
    Finite (H ⧸ S.subgroupOf H) := by
  have := Subgroup.quotient_finite_of_isOpen (S.subgroupOf (SymplecticTransfer.IntegralGLSubgroup v (Fin a)))
    (hS.preimage continuous_subtype_val)
  have h0 : S.relIndex (SymplecticTransfer.IntegralGLSubgroup v (Fin a)) ≠ 0 :=
    (Subgroup.finiteIndex_of_finite_quotient (H := S.subgroupOf (SymplecticTransfer.IntegralGLSubgroup v (Fin a)))).1
  have h1 : S.relIndex H ≠ 0 := fun e =>
    h0 (Subgroup.relIndex_eq_zero_of_le_right (hH.trans maximalCompact_le_integralGL) e)
  haveI : (S.subgroupOf H).FiniteIndex := ⟨h1⟩
  infer_instance

theorem principalCongruenceGL_one_le : SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) 1 ≤ PrincipalCongruenceSubgroup₅ v a 1 := fun g hg => by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hg
  refine Subgroup.subset_closure ⟨integralGL_le_Kx h1, fun i j => ?_⟩
  have := h2 i j
  rw [pow_one, ← SymplecticTransfer.norm_lt_one_iff] at this
  exact le_exp_of_lt (Valued.toNormedField.norm_lt_one_iff.1 this)

theorem isOpen_principalCongruenceGL_one : IsOpen (SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) 1 : Set (Gv v a)) := SymplecticTransfer.principalCongruenceSubgroupGL_open 1

end S1
end TameTaylorWilesSystems
end
section

open scoped NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems.UnitaryDatumConstruction₂
variable {K : Type} [Field K] [NumberField K]
theorem valued_le_exp_neg_of_norm_le {v : HeightOneSpectrum (𝓞 K)} {x : Fv v} {m : ℕ} (h : ‖x‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m) :
    Valued.v x ≤ WithZero.exp (-(m : ℤ)) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v x = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩
  rw [SymplecticTransfer.norm_of_val v hk, inv_pow, ← zpow_natCast, ← zpow_neg] at h
  rw [hk, WithZero.exp_le_exp]
  exact (zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)).1 h
theorem isOpen_principalCongruenceSubgroup₂ (v : HeightOneSpectrum (𝓞 K)) (a m : ℕ) : IsOpen (PrincipalCongruenceSubgroup₅ v a m : Set (Gv v a)) :=
  Subgroup.isOpen_mono (H₁ := SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) m) (fun g hg => by
    obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hg
    exact Subgroup.subset_closure ⟨S1.integralGL_le_Kx h1, fun i j => valued_le_exp_neg_of_norm_le (h2 i j)⟩) (SymplecticTransfer.principalCongruenceSubgroupGL_open m)
end TameTaylorWilesSystems.UnitaryDatumConstruction₂
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {k : Type} [Field k] [CharZero k] {Y M : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup M] [Module k M]

theorem mem_Iso {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] {ρ : Representation A (Gv v a) N}
    {U : Subgroup (Gv v a)} {ψ : Gv v a → A} {m : N} : m ∈ Iso ρ U ψ ↔ ∀ u ∈ U, ρ u m = ψ u • m := by
  simp [Iso, Submodule.mem_iInf, sub_eq_zero]

theorem fin_apply {ι : Type} [Finite ι] {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (F : ι → Module.End A N) (m : N) : (∑ᶠ c, F c) m = ∑ᶠ c, F c m := by
  haveI := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

theorem map_doubleCoset_hecke (ι : k ≃+* ℂ) (ρ : Representation ℂ (Gv v a) Y) (τ : Representation k (Gv v a) M)
    (φ : Y →ₛₗ[ι.symm.toRingHom] M) (hφ : ∀ g y, φ (ρ g y) = τ g (φ y)) (U V : Subgroup (Gv v a))
    (ψ' : Gv v a → ℂ) (ψ : Gv v a → k) (hψ : ∀ g, ι.symm (ψ' g) = ψ g) (g : Gv v a)
    [Finite (U ⧸ cap U V g)] (y : Y) : φ (hkR ρ U V ψ' g y) = hkR τ U V ψ g (φ y) := by
  simp only [hkR, fin_apply, map_finsum _ (Set.toFinite _)]
  refine finsum_congr fun c => ?_
  simp only [map_mul, LinearMap.smul_apply, Module.End.mul_apply]
  rw [map_smulₛₗ, hφ, hφ]
  congr 1
  exact hψ _

theorem loc_vec (ι : k ≃+* ℂ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin a) v)) (hρ : ρ.Good)
    (τ : Representation k (Gv v a) M) (H : Subgroup (Gv v a)) (hH : H ≤ Kx v a) (hKH : PrincipalCongruenceSubgroup₅ v a 1 ≤ H)
    (ψ : Gv v a → k) (h1 : ψ 1 = 1) (hm : ∀ x ∈ H, ∀ y ∈ H, ψ (x * y) = ψ x * ψ y)
    (hψN : ∀ s ∈ PrincipalCongruenceSubgroup₅ v a 1, ψ s = 1)
    (W : Submodule k M) (hW : W ≤ Submodule.span k {f | ∃ φ : ρ.Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
      (∀ h y, φ (ρ.π h y) = τ h (φ y)) ∧ ∃ y, f = φ y})
    {f : M} (hf : f ∈ W) (hfI : f ∈ Iso τ H ψ) :
    ∃ (n : ℕ) (φ : Fin n → (ρ.Y →ₛₗ[ι.symm.toRingHom] M)) (y : Fin n → ρ.Y),
      (∀ i, (∀ y, φ i y ∈ W) ∧ ∀ h y, φ i (ρ.π h y) = τ h (φ i y)) ∧
      (∀ i, y i ∈ Iso ρ.π H (fun g => ι (ψ g))) ∧ f = ∑ i, φ i (y i) := by
  obtain ⟨n, φ, y, h1', h2', h3'⟩ := proj ι ρ.π τ hρ.1 (SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) 1) isOpen_principalCongruenceGL_one
    (principalCongruenceGL_one_le.trans hKH) (fun S hS _ => fin_open hH hS) ψ h1 hm (fun s hs => hψN s (principalCongruenceGL_one_le hs))
    W hW hf (mem_Iso.1 hfI)
  exact ⟨n, φ, y, h1', fun i => mem_Iso.2 (h2' i), h3'⟩

end
end S1
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {F L : Fld} [NumberField L] {T₀ T : Finset (Ideal Zb)}
  {Q : Finset (Pl L)} {Γ : Type} [Group Γ] {U : Subgroup Γ}

def CombinedLevel (Q : Finset (Pl L)) (J : ∀ w : Pl L, Subgroup (Gv w a)) (b : Pl L → Fin a → ℕ) (w : Pl L) :
    Subgroup (Gv w a) := if w ∈ Q then J w else Par w (b w)
def ec (Q : Finset (Pl L)) (η : ∀ w : Pl L, Gv w a → Ql l) (b : Pl L → Fin a → ℕ)
    (χ : ∀ w : Pl L, Fin a → Fv w → Ql l) (w : Pl L) (g : Gv w a) : Ql l :=
  if w ∈ Q then η w g else chB w (b w) (χ w) g

theorem disj (hT : S1.ExcludedPrimesHypothesis l F T₀ T Q) {Q' : Finset (Pl L)} (hQ' : ∀ w ∈ Q', Gd F T w) : Disjoint Q Q' :=
  Finset.disjoint_left.2 fun w hw hw' => not_mem_Q hT (hQ' w hw') hw

theorem isAdmissibleOpenLevel_combinedLevel (hF : TameTaylorWilesSystems.T.FinIdx) (hT : S1.ExcludedPrimesHypothesis l F T₀ T Q) {J : ∀ w : Pl L, Subgroup (Gv w a)}
    {η : ∀ w : Pl L, Gv w a → Ql l} (hA : IsAdmissibleOpenLevel F T₀ Q J η) {Q' : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hB : Adm F T Q' b χ) :
    IsAdmissibleOpenLevel F T₀ (Q ∪ Q') (CombinedLevel Q J b) (ec Q η b χ) := by
  have nq : ∀ w ∈ Q', w ∉ Q := fun w hw => not_mem_Q hT (hB.1 w hw).1
  refine ⟨fun w hw => ?_, fun w hw w' hw' ne => ?_⟩
  · rcases Finset.mem_union.1 hw with h | h
    · simp only [CombinedLevel, ec, if_pos h]; exact hA.1 w h
    · simp only [CombinedLevel, ec, if_neg (nq w h)]
      obtain ⟨hg, -, -, hχ⟩ := hB.1 w h
      obtain ⟨c1, cm, -⟩ := (hF _ w a (b w) (b w) 1).2.2 (Ql l) a (χ w) hχ
      obtain ⟨k1, k2⟩ := principalCongruence_le_parahoric_and_char_eq_one hF (b w) (χ w) hχ
      exact ⟨goodPlace_base_of_goodPlace hT hg, parahoric_le_maximalCompact_of_finiteIndex hF _, c1, cm, 1, k1, k2⟩
  · rcases Finset.mem_union.1 hw with h | h <;> rcases Finset.mem_union.1 hw' with h' | h'
    · exact hA.2 w h w' h' ne
    · exact apart_Q' hT (hB.1 w' h').1 h
    · exact apart_Q hT (hB.1 w h).1 h'
    · exact hB.2 w h w' h' ne

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem S_eq (hT : S1.ExcludedPrimesHypothesis l F T₀ T Q) (D : Fac F L T₀ a Γ U) {U' : Subgroup Γ} (D' : Fac F L T a Γ U')
    (hp : D'.p = D.p) (J : ∀ w : Pl L, Subgroup (Gv w a)) (hU' : U' = D.levelAtPlaces Q J)
    (η : ∀ w : Pl L, Gv w a → Ql l) (Δ : Subgroup Γ) (σ τ' : Γ → Matrix ι ι (Ql l))
    (hτ : ∀ g, τ' g = (∏ w ∈ Q, η w (D.p w g⁻¹)) • σ g) {Q' : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hB : Adm F T Q' b χ) :
    D'.S Δ τ' Q' b χ = D.CharacterIsotypicForms Δ σ (Q ∪ Q') (CombinedLevel Q J b) (ec Q η b χ) := by
  have nq : ∀ w ∈ Q', w ∉ Q := fun w hw => not_mem_Q hT (hB.1 w hw).1
  have hd := disj hT fun w hw => (hB.1 w hw).1
  have hl : D'.lev Q' b = D.levelAtPlaces (Q ∪ Q') (CombinedLevel Q J b) := by
    ext g
    simp only [Fac.lev, Fac.levelAtPlaces, hU', hp, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap,
      Finset.mem_union]
    constructor
    · rintro ⟨⟨hu, hq⟩, hq'⟩
      refine ⟨hu, fun w hw => ?_⟩
      rcases hw with h | h
      · simp only [CombinedLevel, if_pos h]; exact hq w h
      · simp only [CombinedLevel, if_neg (nq w h)]; exact hq' w h
    · rintro ⟨hu, h⟩
      refine ⟨⟨hu, fun w hw => ?_⟩, fun w hw => ?_⟩
      · have := h w (Or.inl hw); simpa [CombinedLevel, hw] using this
      · have := h w (Or.inr hw); simpa [CombinedLevel, nq w hw] using this
  have hf : (fun g => (∏ w ∈ Q', chB w (b w) (χ w) (D'.p w g⁻¹)) • τ' g) =
      fun g => (∏ w ∈ Q ∪ Q', ec Q η b χ w (D.p w g⁻¹)) • σ g := by
    funext g
    rw [hτ, smul_smul, Finset.prod_union hd, hp, mul_comm]
    congr 2
    · exact Finset.prod_congr rfl fun w hw => by simp [ec, hw]
    · exact Finset.prod_congr rfl fun w hw => by simp [ec, nq w hw]
  simp only [Fac.S, Fac.CharacterIsotypicForms, hl, hf]

end
end S1
end TameTaylorWilesSystems
end
