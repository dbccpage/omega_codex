import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.SelmerClasses
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.LimitFieldTheorems
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
structure SelmerAssemblyInputs : Prop where
  s1 : SIn
  s2 : SelmerClassInputs
  R_Setting_instNontrivialΓ : type_of% @ArtinSoluble.R.Setting.instNontrivialΓ
  Unramified_of_orthogonal : type_of% @ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.unram_of_orth
  Bundle_finiteDimensional_selmerCocycles : type_of% @ArtinSoluble.Bundle.finiteDimensional_selmerCocycles
  Bundle_exists_lines : type_of% @ArtinSoluble.Bundle.exists_lines
  MatRep_seesPairs_coset : type_of% @ArtinSoluble.MatRep.seesPairs_coset
  Bundle_point_mat : type_of% @ArtinSoluble.Bundle.point_mat
  Bundle_finrank_selmer : type_of% @ArtinSoluble.Bundle.finrank_selmer_add_finrank_coboundaries
  Bundle_exists_class : type_of% @ArtinSoluble.Bundle.exists_class
  Bundle_seesPairs_coset : type_of% @ArtinSoluble.Bundle.seesPairs_coset
  Bundle_finrank_L : type_of% @ArtinSoluble.Bundle.finrank_L
  Extend_mod_statement : type_of% @ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.extend_mod
  Bundle_finrank_local : type_of% @ArtinSoluble.Bundle.finrank_local
  Bundle_point_onto : type_of% @ArtinSoluble.Bundle.point_onto
  Exists_kills_open₂ : type_of% @ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.exists_kills_open
  Bundle_exists_galVec_ne_zero : type_of% @ArtinSoluble.Bundle.exists_galVec_ne_zero
  MatRep_SeesPairs_exists_galVec_ne_zero : type_of% @ArtinSoluble.MatRep.SeesPairs.exists_galVec_ne_zero
  Bundle_exists_not_proportional : type_of% @ArtinSoluble.Bundle.exists_not_proportional
  ToGQ_inertia₂ : type_of% @ArtinSoluble.R.Setting.Aux.toAbsGaloisRat_eq_one_or_mem_inertia
  Bundle_point_L : type_of% @ArtinSoluble.Bundle.point_L
  Bundle_point_Y : type_of% @ArtinSoluble.Bundle.point_Y
  Bundle_finrank_strict : type_of% @ArtinSoluble.Bundle.finrank_strict
  Pair_reduction_statement : type_of% @ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.pair_red
  Exists_tau_char_statement : type_of% @ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.exists_tau_char
  Bundle_finrank_lineSpace : type_of% @ArtinSoluble.Bundle.finrank_lineSpace
  Bundle_finrank_relaxed : type_of% @ArtinSoluble.Bundle.finrank_relaxed
  MatRep_Lined_green_skew : type_of% @ArtinSoluble.MatRep.Lined.green_skew
  Aux_exists_uniform : type_of% @ArtinSoluble.Aux.exists_uniform
  Aux_grunwald_wang : type_of% @ArtinSoluble.Aux.grunwald_wang
  Bundle_galVec_tate_ne_zero : type_of% @ArtinSoluble.Bundle.galVec_tate_ne_zero
  Aux_exists_onto_rat : type_of% @ArtinSoluble.Aux.exists_onto_rat
  Extend_padic_statement : type_of% @ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.extend_padic
  MatRep_Lined_form_eq_zero : type_of% @ArtinSoluble.MatRep.Lined.form_eq_zero
  Bundle_recip_chart : type_of% @ArtinSoluble.Bundle.recip_chart
  Bundle_point_sup : type_of% @ArtinSoluble.Bundle.point_sup
  Aux_Onto_frob_basis : type_of% @ArtinSoluble.Aux.Onto.frob_basis
  Bundle_finrank_Y : type_of% @ArtinSoluble.Bundle.finrank_Y
  Bundle_exists_prime : type_of% @ArtinSoluble.Bundle.exists_prime
  Exists_goodElement : type_of% @ArtinSoluble.R.Setting.exists_goodElt
  Aux_Onto_free : type_of% @ArtinSoluble.Aux.Onto.free
  Aux_exists_onto : type_of% @ArtinSoluble.Aux.exists_onto
  Bundle_exists_kill : type_of% @ArtinSoluble.Bundle.exists_kill
  Exists_kills₂ : type_of% @ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.exists_kills
  Exists_auxiliary_primes : type_of% @ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.exists_primes
  Bundle_recip : type_of% @ArtinSoluble.Bundle.recip
  Zp_extension_unramified : type_of% @ArtinSoluble.ClassicalResults.padicInt_character_trivial_of_unramified
  Bundle_finiteDim : type_of% @ArtinSoluble.Bundle.finiteDim
  Bundle_minor_identity : type_of% @ArtinSoluble.Bundle.minor_identity
  MatRep_Lined_reciprocity : type_of% @ArtinSoluble.MatRep.Lined.reciprocity
  R_Setting_local_rank : type_of% @ArtinSoluble.R.Setting.local_rank
  Extend_cocycle_statement : type_of% @ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.extend_cocycle
  Anticyclotomic_rank_statement : type_of% @ArtinSoluble.ClassicalResults.anticyclotomic_rank
  Bundle_exists_kill_unramified : type_of% @ArtinSoluble.Bundle.exists_kill_unramified
  Bundle_cons_ne_zero : type_of% @ArtinSoluble.Bundle.cons_ne_zero
  MatRep_exists_not_proportional : type_of% @ArtinSoluble.MatRep.exists_not_proportional
  MatRep_SeesPairs_exists_kill_unramified : type_of% @ArtinSoluble.MatRep.SeesPairs.exists_kill_unramified
variable {p : ℕ} [Fact p.Prime]
abbrev ClassModTorsion (K : LimitField p) (S : Set (Place p)) : Type := Cl K.toSubgroup S ⧸ CommGroup.torsion (Cl K.toSubgroup S)
def galoisToClassQuotient (K : LimitField p) (S : Set (Place p)) : K.toSubgroup →* ClassModTorsion K S :=
  (QuotientGroup.mk' _).comp (toCl K.toSubgroup S).toMonoidHom
structure Modulus (D₀ D : Setting p) {ι₀ ι₁ : Type} (Q : ι₀ → Marked p) (ψ : ι₁ → 𝔾 p) where
  S : Set (Place p)
  good : D.IsGoodModulus S
  n : ℕ
  e : ClassModTorsion D.K S ≃ₜ* Multiplicative (ι₀ ⊕ ι₁ ⊕ Fin n → ℤ_[p])
  e₀ : ∀ i, e (galoisToClassQuotient D.K S (Lines.inK D.K (Q i).φ)) = .ofAdd (Pi.single (.inl i) 1)
  e₁ : ∀ i, e (galoisToClassQuotient D.K S (Lines.inK D.K (ψ i))) = .ofAdd (Pi.single (.inr (.inl i)) 1)
namespace Modulus
variable {D₀ D : Setting p} {ι₀ ι₁ : Type} [Fintype ι₀] {Q : ι₀ → Marked p} {ψ : ι₁ → 𝔾 p} (M : Modulus D₀ D Q ψ)
abbrev WeightTorusProduct : Type := D₀.W × Multiplicative (ι₁ ⊕ Fin M.n → ℤ_[p])
abbrev A₀ : Type := Iwasawa (ZMod p) M.WeightTorusProduct
def chi₀ (j : ι₀ → ZMod p) (g : D.GK) : M.WeightTorusProduct :=
  (.ofAdd (-∑ i, (M.e (galoisToClassQuotient D.K M.S g)).toAdd (.inl i) • (D₀.ξ (j i) (Q i).φ).toAdd),
    .ofAdd fun k => (M.e (galoisToClassQuotient D.K M.S g)).toAdd (.inr k))
def IsTwistedPermutationRep (j : ι₀ → ZMod p) (κ : Type) [CommRing κ] [Algebra M.A₀ κ] (W : MatRep D.GK (ZMod p) κ) : Prop :=
  ∀ (g : D.GK) a b, W g a b = if a = D₀.act g b then
    algebraMap M.A₀ κ (Iwasawa.of (ZMod p) ((D₀.ξ b g, 1) * M.chi₀ j g)) else 0
end Modulus
def NoKill {K : LimitField p} {ν κ ι : Type} [Fintype ν] [DecidableEq ν] [Field κ] (A : Type) [CommRing A] [Algebra A κ]
    (W : MatRep K.toSubgroup ν κ) (E : ImagQuad p) (S : Set (Place p)) (Q : ι → Marked p) (ℓ : ι → ν → κ) : Prop :=
  ∀ I : ι → ι ⊕ ι, Function.Injective I → ∀ z ∈ W.selmerCocyclesTrivialOn A (S ∪ Lines.primes K Q) (S \ E.P),
    (∀ i, Lines.sf K Q ℓ z (I i) = 0) → z ∈ LinearMap.range (cobd W.lin)
structure AuxiliaryPlaceHypotheses (D₀ D : Setting p) {ι₀ ι₁ : Type} [Fintype ι₀] (Q : ι₀ → Marked p) (v : ι₁ → Place p) (ψ : ι₁ → 𝔾 p) : Prop where
  card : Fintype.card ι₀ = 1 ∨ Fintype.card ι₀ = 2
  spl : ∀ i, Spl D₀ (Q i).w
  new : New D.K ∅ Q
  tame : ∀ i, Tame (v i)
  frob : ∀ i, (v i).IsFrob D.K (ψ i)
  inj : ∀ i k, ∀ g ∈ D.K, g • Sum.elim (fun i => (Q i).w) v i = Sum.elim (fun i => (Q i).w) v k → i = k
def Modulus.SelmerLineProperties {D₀ D : Setting p} {ι₀ ι₁ : Type} [Fintype ι₀] {Q : ι₀ → Marked p} {ψ : ι₁ → 𝔾 p} (M : Modulus D₀ D Q ψ)
    (j : ι₀ → ZMod p) : Prop := ∀ (κ : Type) [Field κ] [Algebra M.A₀ κ] [FaithfulSMul M.A₀ κ],
  ∃ W, M.IsTwistedPermutationRep j κ W ∧ W.IsRep M.A₀ M.S ∧ HasLines W Q (fun i => Pi.single (j i) 1) 0 0 ∧ Reg M.A₀ W D.E M.S ∧
    NoKill M.A₀ W D.E M.S Q (fun i => Pi.single (j i) 1) ∧ W.SelmerDeterminant M.A₀ D.E M.S ≠ 0
def SelmerTwistProposition : Prop := SelmerAssemblyInputs → SelmerClassCharacterization → MultilinearFormRegularSequence → VFacts → ∀ (p : ℕ) [Fact p.Prime] (D₀ D : Setting p), Ext D₀ D → SplDist D₀ →
  ∀ (ι₀ ι₁ : Type) [Fintype ι₀] [Fintype ι₁] (Q : ι₀ → Marked p) (v : ι₁ → Place p) (ψ : ι₁ → 𝔾 p), AuxiliaryPlaceHypotheses D₀ D Q v ψ →
  ∀ j : ι₀ → ZMod p, ∃ M : Modulus D₀ D Q ψ, M.SelmerLineProperties j
section
variable (D₀ D : Setting p) {ι₀ ι₁ : Type} [Fintype ι₀] (Q : ι₀ → Marked p) (v : ι₁ → Place p) (ψ : ι₁ → 𝔾 p) (j : ι₀ → ZMod p)
structure Twist1 where
  q₁ : Marked p
  j₁ : ZMod p
  deep : q₁.IsDeep D.K
  good : D.Good q₁.w
  K1 : q₁.φ ∈ D.K1
  dist : Function.Injective fun a => D₀.ξ a q₁.φ
  M : Modulus D₀ D (Sum.elim Q fun _ : Unit => q₁) ψ
  off : q₁.w ∉ M.S
  𝒜 : Set (𝔾 p)
  rich : Aux.Rich D.K 𝒜
  conj : ∀ a ∈ 𝒜, ∀ g ∈ D.K, ∀ x ∈ ramKer D.K (pPlaces p), g * a * g⁻¹ * x ∈ 𝒜
  goodA : ∀ a ∈ 𝒜, a ∈ D.K → D.IsNontrivialInGamma a
  trans : ∀ a : D.GK, (a : 𝔾 p) ∈ 𝒜 → (M.chi₀ (Sum.elim j fun _ => j₁) a).2 ≠ 1
  transS : ∀ w ∈ M.S, ∃ a : D.GK, (a : 𝔾 p) ∈ w.D ∧ (M.chi₀ (Sum.elim j fun _ => j₁) a).2 ≠ 1
  w : Place p
  hw : w ∈ M.S ∧ w ∉ D.pR
  τ : D.GK
  hτ : (τ : 𝔾 p) ∈ w.I ∧ (M.chi₀ (Sum.elim j fun _ => j₁) τ).2 ≠ 1
variable {D₀ D Q ψ j}
def Twist1.IsFirstTwistRep (t : Twist1 D₀ D Q ψ j) (κ : Type) [CommRing κ] [Algebra t.M.A₀ κ] (W : MatRep D.GK (ZMod p) κ) : Prop :=
  t.M.IsTwistedPermutationRep (Sum.elim j fun _ => t.j₁) κ W
structure Tests (t : Twist1 D₀ D Q ψ j) (κ : Type) [Field κ] [Algebra t.M.A₀ κ] (W : MatRep D.GK (ZMod p) κ) where
  n : ℕ
  Q' : Fin n → Marked p
  new : Lines.IsNew D.K t.M.S Q'
  good : ∀ i, D.Good (Q' i).w
  frob : ∀ i, (Q' i).φ ∈ D.K1 ∧ (∀ a, D₀.ξ a (Q' i).φ = D₀.ξ a t.q₁.φ) ∧
    galoisToClassQuotient D.K t.M.S (Lines.inK D.K (Q' i).φ) = galoisToClassQuotient D.K t.M.S (Lines.inK D.K t.q₁.φ)
  kill : ∀ I : ι₀ → ι₀ ⊕ ι₀, Function.Injective I → ∃ J : Finset (Fin n),
    ∀ z ∈ W.selmerCocyclesTrivialOn t.M.A₀ (t.M.S ∪ Lines.primes D.K Q ∪ ⋃ i ∈ J, (Q' i).w.prime D.K) (t.M.S \ D.E.P),
      (∀ i, Lines.sf D.K Q (fun i => Pi.single (j i) 1) z (I i) = 0) →
      (∀ i ∈ J, z (Lines.inK D.K (Q' i).φ) t.j₁ = 0) → z ∈ LinearMap.range (cobd W.lin)
end
def ForallAuxiliaryPlaceData (P : ∀ (p : ℕ) [Fact p.Prime] (D₀ D : Setting p) (ι₀ ι₁ : Type) [Fintype ι₀] [Fintype ι₁] (_ : ι₀ → Marked p)
    (_ : ι₁ → 𝔾 p) (_ : ι₀ → ZMod p), Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D₀ D : Setting p), Ext D₀ D → SplDist D₀ → ∀ (ι₀ ι₁ : Type) [Fintype ι₀] [Fintype ι₁]
    (Q : ι₀ → Marked p) (v : ι₁ → Place p) (ψ : ι₁ → 𝔾 p), AuxiliaryPlaceHypotheses D₀ D Q v ψ → ∀ j, P p D₀ D ι₀ ι₁ Q ψ j
def TwistedRepresentationProperties : Prop := SelmerAssemblyInputs → VFacts → ∀ (p : ℕ) [Fact p.Prime] (D₀ D : Setting p), Ext D₀ D →
  ∀ (ι₀ ι₁ : Type) [Fintype ι₀] [Fintype ι₁] (Q : ι₀ → Marked p) (ψ : ι₁ → 𝔾 p) (M : Modulus D₀ D Q ψ) (j : ι₀ → ZMod p)
    (R : Type) [CommRing R] [Algebra M.A₀ R], CA.IsCNL M.A₀ ∧ IsDomain M.A₀ ∧ ∃ W, M.IsTwistedPermutationRep j R W ∧ W.IsRep M.A₀ M.S ∧
    (∀ g : D.GK, (M.chi₀ j g).2 ≠ 1 → ∃ a b : M.A₀, a ≠ 0 ∧ b ≠ 0 ∧ (1 - W g).det = algebraMap _ R a ∧
      (1 - W.tate M.A₀ g).det = algebraMap _ R b)
def SelmerTwistExists : Prop := SelmerAssemblyInputs → ForallAuxiliaryPlaceData fun _ _ D₀ D _ _ _ _ Q ψ j => Nonempty (Twist1 D₀ D Q ψ j)
def SelmerTwistSecondStep : Prop := SelmerAssemblyInputs → SelmerClassCharacterization → VFacts → TwistedRepresentationProperties → ForallAuxiliaryPlaceData fun _ _ D₀ D _ _ _ _ Q ψ j => ∀ (t : Twist1 D₀ D Q ψ j) (κ : Type) [Field κ]
  [Algebra t.M.A₀ κ] [FaithfulSMul t.M.A₀ κ] W, t.IsFirstTwistRep κ W → Nonempty (Tests t κ W)
def SelmerTwistThirdStep : Prop := SelmerAssemblyInputs → SelmerClassCharacterization → MultilinearFormRegularSequence → TwistedRepresentationProperties → ForallAuxiliaryPlaceData fun _ _ D₀ D _ _ _ _ Q ψ j => ∀ (t : Twist1 D₀ D Q ψ j) (κ : Type)
  [Field κ] [Algebra t.M.A₀ κ] [IsFractionRing t.M.A₀ κ] W, t.IsFirstTwistRep κ W → Tests t κ W → ∃ M : Modulus D₀ D Q ψ, M.SelmerLineProperties j
def SelmerTwistAssembly : Prop := TwistedRepresentationProperties → SelmerTwistExists → SelmerTwistSecondStep → SelmerTwistThirdStep → SelmerTwistProposition
end ArtinGalois.ReciprocityTheoremAssembly
