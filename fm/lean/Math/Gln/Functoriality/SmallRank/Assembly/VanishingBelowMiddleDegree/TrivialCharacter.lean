import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.AnnihilatorsIdempotents
import Gln.Functoriality.SmallRank.Statements.VanishingBelowMiddleDegree.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.SplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.DegreeOnePlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.Heights.UnitaryU22.ProductFormula
import Gln.Functoriality.SmallRank.LinearAlgebra.CommutingMatrices.CommonEigenvectors
section
open CharactersWithLocalConditions LocalLiftingRing NumberField
open AutomorphyLiftingStatement hiding Pl
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
def DiesOverFiniteField : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (k I : Type) [Field k] [Finite k]
  [CharP k l] (J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv w))) (a : (Level.triv k (unitaryProductLevel₃ J)).Act (MvPolynomial I k))
  (V : Finset (Pl F)) j ϖ y (r : MvPolynomial I k →+* kl l), ModularityOverCMFields.IsAdmissibleCMField F → UnitaryLift.Unr F → IsLev J → SphVar a V j ϖ y →
  GenAt V y r → ∀ n < 4 * Fintype.card (AutomorphicRepresentationsGL.CP F), LocalisationVanishes (RingHom.ker r) (coh a k (unitaryRationalToAdelic F) n)
def DiesOverFiniteFieldOfVanishing : Prop := Van → GenNe → DiesOverFiniteField
end MiddleDegreeVanishing
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ShrunkenLevelCoefficientChange

theorem res_facts {l : ℕ} [Fact l.Prime] (E : Cf l) (A : Type) [CommRing A] [Algebra (OE E) A] [IsLocalRing A]
    (fd : FiniteDimensional ℚ_[l] E) (hfin : Module.Finite (OE E) A) (f : A →+* kl l)
    (hf : ∀ o : OE E, f (algebraMap _ A o) = rs E o) :
    ∃ κ : ResidueField A →+* kl l, (∀ a, κ (residue A a) = f a) ∧ Finite (ResidueField A) ∧
      CharP (ResidueField A) l := by
  have fr : Finite (rs E).range := (LocalLiftingRing.oEx l E fd).1
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := OE E) (M := A)
  have hr : Set.range f ⊆ Set.range (fun c : Fin n → (rs E).range => ∑ i, (c i : kl l) * f (s i)) := by
    rintro _ ⟨a, rfl⟩
    have ha : a ∈ Submodule.span (OE E) (Set.range s) := hs ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ha
    refine ⟨fun i => ⟨rs E (c i), c i, rfl⟩, ?_⟩
    simp only [map_sum, Algebra.smul_def, map_mul, hf]
  have fR : Finite (Set.range f) := (Set.finite_range _ |>.subset hr).to_subtype
  have fQ : Finite (A ⧸ RingHom.ker f) := by
    have : Finite f.range := fR
    exact Finite.of_equiv _ (RingHom.quotientKerEquivRange f).symm.toEquiv
  have hpr : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hm : (RingHom.ker f).IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
  have he : RingHom.ker f = maximalIdeal A := IsLocalRing.eq_maximalIdeal hm
  let κ : ResidueField A →+* kl l := Ideal.Quotient.lift (maximalIdeal A) f fun a ha => by
    rw [← he] at ha
    exact ha
  have hκ : ∀ a, κ (residue A a) = f a := fun a => rfl
  have inj : Function.Injective κ := κ.injective
  refine ⟨κ, hκ, ?_, κ.charP inj l⟩
  refine Finite.of_injective (β := Set.range f) (fun x => ⟨κ x, ?_⟩) fun x y e => inj (congrArg Subtype.val e)
  obtain ⟨a, rfl⟩ := residue_surjective x
  exact ⟨a, rfl⟩
end ShrunkenLevelCoefficientChange
end ArithmeticGroupCohomology
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ShrunkenLevelCoefficientChange
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem mem_unitaryProductLevel₂ {J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv F w))} {g : UUa F} :
    g ∈ unitaryProductLevel₃ J ↔ ∀ u, unitaryComponent u g ∈ J u := by
  simp [unitaryProductLevel₃, Subgroup.mem_iInf]

theorem shrink (V : Finset (Pl F)) (J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv F w))) (hJ : IsLev J)
    (hV : ∀ w, w ∉ V → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) :
    ∃ J₀ : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv F w)), IsLev J₀ ∧ (∀ w, J₀ w ≤ J w) ∧
      (∀ w, w ∉ V → J₀ w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ∧
      (∀ k ∈ unitaryProductLevel₃ (fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)), ∀ x ∈ unitaryProductLevel₃ J₀, k * x * k⁻¹ ∈ unitaryProductLevel₃ J₀) ∧
      (unitaryProductLevel₃ J₀).relIndex (unitaryProductLevel₃ fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ≠ 0 := by
  classical
  have hm : ∀ w : Pl F, ∃ m, ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) m, k ∈ (J w : Set _) := fun w =>
    SymplecticTransfer.exists_principalCongruenceSubgroupGL ((hJ.1 w).1.mem_nhds (one_mem (J w)))
  choose m hm using hm
  set J₀ : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv F w)) := fun w =>
    if w ∈ V then SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) (m w) else SymplecticTransfer.IntegralGLSubgroup w (Fin 4) with hJ₀
  have e1 : ∀ w, w ∈ V → J₀ w = SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) (m w) := fun w h => if_pos h
  have e2 : ∀ w, w ∉ V → J₀ w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := fun w h => if_neg h
  set P := unitaryProductLevel₃ (fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) with hP
  have fin1 : ∀ w, ((J₀ w).comap (unitaryComponent w)).relIndex P ≠ 0 := fun w => by
    have hle : P ≤ (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)).comap (unitaryComponent w) := fun x hx => mem_unitaryProductLevel₂.1 hx w
    have h0 : (J₀ w).relIndex (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ≠ 0 := by
      by_cases h : w ∈ V
      · rw [e1 w h]
        exact (SymplecticTransfer.PrincipalCongruenceSubgroupGL_finIdx (v := w) (ι := Fin 4) (m w)).index_ne_zero
      · rw [e2 w h, Subgroup.relIndex_self]
        exact one_ne_zero
    have := Subgroup.relIndex_comap_ne_zero (unitaryComponent w) h0
    exact fun z => this (Subgroup.relIndex_eq_zero_of_le_right hle z)
  have fin2 : ∀ s : Finset (Pl F), (⨅ w ∈ s, (J₀ w).comap (unitaryComponent w)).relIndex P ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.iInf_insert]
      exact Subgroup.relIndex_inf_ne_zero (fin1 a) ih
  refine ⟨J₀, ⟨fun w => ⟨?_, ?_⟩, V.finite_toSet.subset fun w hw => ?_⟩, fun w => ?_, e2, ?_, ?_⟩
  · by_cases h : w ∈ V
    · rw [e1 w h]; exact SymplecticTransfer.principalCongruenceSubgroupGL_open _
    · rw [e2 w h]; exact SymplecticTransfer.integralGLSubgroup_open
  · by_cases h : w ∈ V
    · rw [e1 w h]; exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _
    · rw [e2 w h]
  · by_contra h
    exact hw (e2 w h)
  · by_cases h : w ∈ V
    · rw [e1 w h]; exact fun k hk => hm w k hk
    · rw [e2 w h, hV w h]
  · intro k hk x hx
    refine mem_unitaryProductLevel₂.2 fun u => ?_
    rw [map_mul, map_mul, map_inv]
    have a1 := mem_unitaryProductLevel₂.1 hk u
    have a2 := mem_unitaryProductLevel₂.1 hx u
    by_cases h : u ∈ V
    · rw [e1 u h] at a2 ⊢
      exact SymplecticTransfer.principalCongruenceSubgroupGL_conj a1 a2
    · rw [e2 u h] at a2 ⊢
      exact mul_mem (mul_mem a1 a2) (inv_mem a1)
  · have hle : (⨅ w ∈ V, (J₀ w).comap (unitaryComponent w)) ⊓ P ≤ unitaryProductLevel₃ J₀ := fun x hx => by
      refine mem_unitaryProductLevel₂.2 fun u => ?_
      by_cases h : u ∈ V
      · exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hx.1 u) h
      · rw [e2 u h]
        exact mem_unitaryProductLevel₂.1 hx.2 u
    intro z
    have z1 := Subgroup.relIndex_eq_zero_of_le_left hle z
    rw [Subgroup.inf_relIndex_right] at z1
    exact fin2 V z1
end ShrunkenLevelCoefficientChange
end ArithmeticGroupCohomology
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
section
open ArithmeticGroupCohomology MonoidAlgebra
namespace TrivialCharacterHeckeCosets
variable {S 𝒢 H : Type} [CommRing S] [Group 𝒢] [Group H]

theorem chi_triv (K : Subgroup 𝒢) (g : 𝒢) : (Level.triv S K).chi g = 1 := by
  unfold Level.chi
  split_ifs <;> rfl

theorem single_sub_mem (K : Subgroup 𝒢) (g : 𝒢) {k : 𝒢} (hk : k ∈ K) :
    single g (1 : S) - single (g * k) 1 ∈ (Level.triv S K).ideal := by
  have h : single k (1 : S) - single 1 1 ∈ (Level.triv S K).ideal :=
    Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
  have e : single g (1 : S) - single (g * k) 1 = -(single g 1 * (single k 1 - single 1 1)) := by
    rw [mul_sub, single_mul_single, single_mul_single, mul_one, mul_one]
    abel
  rw [e]
  exact neg_mem (Ideal.mul_mem_left _ _ h)

theorem stab_eq (J : Subgroup H) (δ : H) :
    TameTaylorWilesSystems.cap J J δ = MulAction.stabilizer J ((δ : H) : H ⧸ J) := by
  ext k
  rw [MulAction.mem_stabilizer_iff, TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, e⟩
    have e' : (k : H) * δ = δ * x := by
      rw [← e]
      simp [MulAut.conj_apply]
    show ((((k : H) * δ : H)) : H ⧸ J) = _
    rw [e', QuotientGroup.eq]
    simpa [mul_assoc] using inv_mem hx
  · intro h
    have h' : ((((k : H) * δ : H)) : H ⧸ J) = ((δ : H) : H ⧸ J) := h
    rw [eq_comm, QuotientGroup.eq] at h'
    refine ⟨_, h', ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

def cosetEquiv (J : Subgroup H) (δ : H) :
    (J ⧸ TameTaylorWilesSystems.cap J J δ) ≃ MulAction.orbit J ((δ : H) : H ⧸ J) :=
  (Subgroup.quotientEquivOfEq (stab_eq J δ)).trans (MulAction.orbitEquivQuotientStabilizer J _).symm

theorem cosetEquiv_val (J : Subgroup H) (δ : H) (x : J ⧸ TameTaylorWilesSystems.cap J J δ) :
    ((cosetEquiv J δ x : MulAction.orbit J ((δ : H) : H ⧸ J)) : H ⧸ J) = (((x.out : J) * δ : H) : H ⧸ J) := by
  conv_lhs => rw [← QuotientGroup.out_eq' x]
  exact MulAction.orbitEquivQuotientStabilizer_symm_apply J ((δ : H) : H ⧸ J) (x.out : J)

theorem hk_sub_dbl_mem_ideal [Nontrivial S] (K : Subgroup 𝒢) (j : H →* 𝒢) (J : Subgroup H) (δ : H) (hj : ∀ k ∈ J, j k ∈ K) :
    (Level.triv S K).hk j J δ - dbl S j J δ ∈ (Level.triv S K).ideal := by
  have e1 : dbl S j J δ = ∑ᶠ x : J ⧸ TameTaylorWilesSystems.cap J J δ, single (j (cosetEquiv J δ x).1.out) (1 : S) := by
    rw [dbl, ← finsum_subtype_eq_finsum_cond (fun h => h ∈ MulAction.orbit J ((δ : H) : H ⧸ J))]
    exact (finsum_comp_equiv (cosetEquiv J δ) (f := fun h => single (j h.1.out) (1 : S))).symm
  have e2 : (Level.triv S K).hk j J δ = ∑ᶠ x : J ⧸ TameTaylorWilesSystems.cap J J δ, single (j ((x.out : J) * δ)) (1 : S) := by
    unfold Level.hk
    simp only [chi_triv]
  rw [e1, e2]
  by_cases hf : Finite (J ⧸ TameTaylorWilesSystems.cap J J δ)
  · have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J δ)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
    refine sum_mem fun x _ => ?_
    have hx := cosetEquiv_val J δ x
    rw [← QuotientGroup.out_eq' (cosetEquiv J δ x).1, eq_comm, QuotientGroup.eq] at hx
    have e3 : j (cosetEquiv J δ x).1.out = j ((x.out : J) * δ) * j (((x.out : J) * δ : H)⁻¹ * (cosetEquiv J δ x).1.out) := by
      rw [← map_mul, mul_inv_cancel_left]
    rw [e3]
    exact single_sub_mem K _ (hj _ hx)
  · have hi : Infinite (J ⧸ TameTaylorWilesSystems.cap J J δ) := not_finite_iff_infinite.1 hf
    have ne : ∀ g : 𝒢, single g (1 : S) ≠ 0 := fun g => by simp
    rw [finsum_of_infinite_support, finsum_of_infinite_support, sub_zero]
    · exact zero_mem _
    · exact Set.infinite_univ.mono fun x _ => ne _
    · exact Set.infinite_univ.mono fun x _ => ne _
end TrivialCharacterHeckeCosets
end
section
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement
namespace PlacesUpToConjugation
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ}

theorem place_facts (hp : p.Prime)
    (hD : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal F) (w : HeightOneSpectrum (𝓞 F))
    (hw : (p : 𝓞 F) ∈ w.asIdeal) :
    Nat.card (𝓞 F ⧸ w.asIdeal) = p ∧ Valued.v (p : w.adicCompletion F) = WithZero.exp (-1 : ℤ) ∧ UnitaryLift.cP w ≠ w := by
  obtain ⟨P, hP, rfl⟩ := CharactersWithLocalConditions.exists_over w
  have hpP : (p : Zb) ∈ P := (CharactersWithLocalConditions.nat_mem_under F P p).1 hw
  obtain ⟨a, b⟩ := UnitaryShimuraModels.GenericFibreUniqueness.deg_one F P (hD P hP hpP) hp hpP
  exact ⟨a, b, UnitaryTraceFormula.GaloisLimitDegreeOne.not_inert hP (hD P hP hpP) _ rfl⟩

theorem absNorm_eq (hp : p.Prime)
    (hD : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal F) (w : HeightOneSpectrum (𝓞 F))
    (hw : (p : 𝓞 F) ∈ w.asIdeal) : Ideal.absNorm w.asIdeal = p := by
  rw [← (place_facts hp hD w hw).1, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem splitC (hp : p.Prime) (hD : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal F) : SplitsCompletelyIn F p :=
  fun w hw => ⟨(place_facts hp hD w hw).1, (place_facts hp hD w hw).2.1⟩

def pairSetoid (p : ℕ) (F : Fld) [NumberField F] [IsCMField F] :
    Setoid {w : HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ w.asIdeal} where
  r u v := u.1 = v.1 ∨ u.1 = UnitaryLift.cP v.1
  iseqv := ⟨fun _ => .inl rfl, fun {u v} h => h.elim (fun e => .inl e.symm) (fun e => .inr (by rw [e]; exact (AutomorphyLiftingStatement.cPl_cPl _).symm)),
    fun {u v x} h g => by
      rcases h with h | h <;> rcases g with g | g
      · exact .inl (h.trans g)
      · exact .inr (h.trans g)
      · exact .inr (by rw [h, g])
      · exact .inl (by rw [h, g]; exact AutomorphyLiftingStatement.cPl_cPl _)⟩

theorem exists_reps (hp : p.Prime) (hne : ∀ w : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ w.asIdeal → UnitaryLift.cP w ≠ w) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → HeightOneSpectrum (𝓞 F)), Reps p w := by
  have := Fact.mk hp
  have hf : Finite {w : HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ w.asIdeal} := (UnitarySimilitudeShimura.E.finite_over (k := F) p hp).to_subtype
  let s := pairSetoid p F
  have := Fintype.ofFinite (Quotient s)
  refine ⟨Quotient s, inferInstance, fun v => (Quotient.out v).1, fun v => ⟨(Quotient.out v).2, hne _ (Quotient.out v).2⟩,
    fun u hu => ?_⟩
  have key : ∀ v : Quotient s, (u = (Quotient.out v).1 ∨ u = UnitaryLift.cP (Quotient.out v).1) ↔ Quotient.mk s ⟨u, hu⟩ = v := fun v => by
    constructor
    · intro h
      rw [← Quotient.out_eq v]
      exact Quotient.sound h
    · rintro rfl
      exact s.symm (Quotient.mk_out (s := s) (⟨u, hu⟩ : {w : HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ w.asIdeal}))
  exact ⟨Quotient.mk s ⟨u, hu⟩, (key _).2 rfl, fun v h => ((key v).1 h).symm⟩

theorem hasImagQuadraticSplitAtTwo_of_field {K : Fld} (h : PolarisedDeformation.Fd K) : HasImagQuadraticSplitAtTwo K := by
  obtain ⟨-, ⟨E₀, -, hE, d, δ, hd, hδ, e⟩, -⟩ := h
  refine ⟨d, ⟨δ, hE hδ⟩, hd, Subtype.ext ?_⟩
  simpa using e

theorem two_mul_card_complexPlaces_eq_finrank : 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) = Module.finrank ℚ F := by
  have h4 : InfinitePlace.nrComplexPlaces F = Fintype.card (AutomorphicRepresentationsGL.CP F) := by convert rfl
  have h := InfinitePlace.card_add_two_mul_card_eq_rank F
  have h0 : InfinitePlace.nrRealPlaces F = 0 := nrRealPlaces_eq_zero_iff.2 inferInstance
  omega
end PlacesUpToConjugation
end
section
open CharactersWithLocalConditions LocalLiftingRing NumberField
open AutomorphyLiftingStatement hiding Pl
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology MvPolynomial
namespace SphericalDoubleCosets
variable {F : Fld} [NumberField F] [IsCMField F]

theorem loc_mem {J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv w))} {w : Pl F} {j : TameTaylorWilesSystems.Gv w 4 →* UUa F} (hj : IsUnitaryLocalEmbedding w j)
    (h1 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (h2 : J (UnitaryLift.cP w) = SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin 4)) {k : TameTaylorWilesSystems.Gv w 4}
    (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) : j k ∈ unitaryProductLevel₃ J := by
  refine Subgroup.mem_iInf.2 fun u => Subgroup.mem_comap.2 ?_
  by_cases e1 : u = w
  · subst e1
    rw [h1, hj.self]
    exact hk
  by_cases e2 : u = UnitaryLift.cP w
  · subst e2
    rw [h2]
    exact ModularityOverCMFields.LocalComponentsOrbitFinite.comp_int (by rw [hj.self]; exact hk)
  · rw [hj.other k u e1 e2]
    exact one_mem _

omit [IsCMField F] in
theorem isDj_diS_of_uniformizer {w : Pl F} {ϖ : (Fv w)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) (i : ℕ) : IsMinusculeDiagonal₂ w i (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i)) := by
  refine ⟨ϖ, h, ?_⟩
  show Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext r
  by_cases e : r.val < i <;> simp [TameTaylorWilesSystems.firstS, e]

theorem sph_dbl {k I : Type} [Field k] {J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv w))}
    {a : (Level.triv k (unitaryProductLevel₃ J)).Act (MvPolynomial I k)} {V : Finset (Pl F)} {j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F}
    {ϖ : ∀ w : Pl F, (Fv w)ˣ} {y : Pl F → ℕ → I} (hS : SphVar a V j ϖ y) {w : Pl F} (hw : w ∉ V)
    (hc : UnitaryLift.cP w ≠ w) (h1 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (h2 : J (UnitaryLift.cP w) = SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin 4)) {i : ℕ}
    (i1 : 1 ≤ i) (i4 : i ≤ 4) : ∃ δ, IsMinusculeDiagonal₂ w i δ ∧
      a.op (X (y w i)) - dbl k (j w) (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) δ ∈ (Level.triv k (unitaryProductLevel₃ J)).ideal := by
  obtain ⟨hl, hu, hop⟩ := hS w hw hc
  have hK : TameTaylorWilesSystems.Kx w 4 = SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃
  refine ⟨_, isDj_diS_of_uniformizer hu i, ?_⟩
  have e := TrivialCharacterHeckeCosets.hk_sub_dbl_mem_ideal (S := k) (unitaryProductLevel₃ J) (j w) (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 4 i))
    (fun x hx => loc_mem hl h1 h2 (hK ▸ hx))
  rw [← hK]
  have := add_mem (hop i i1 i4) e
  rwa [sub_add_sub_cancel] at this
end SphericalDoubleCosets

theorem diesOverFiniteFieldOfVanishing_holds : DiesOverFiniteFieldOfVanishing := by
  intro hV hG l _ F _ _ k I _ _ _ J a V j ϖ y r hB hU hL hS hGen n hn
  obtain ⟨bad, hbad⟩ := hV F (PlacesUpToConjugation.hasImagQuadraticSplitAtTwo_of_field hB.1) hU l k J hL
  classical
  obtain ⟨p, hp, hpB, hD, hw⟩ := hGen (bad ∪ {l} ∪ hL.2.toFinset.image fun w => Ideal.absNorm w.asIdeal)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hpB
  obtain ⟨⟨hpb, hpl⟩, hpi⟩ := hpB
  have hJ : ∀ w : Pl F, (p : 𝓞 F) ∈ w.asIdeal → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := fun w h => by
    by_contra c
    exact hpi (Finset.mem_image.2 ⟨w, hL.2.mem_toFinset.2 c, PlacesUpToConjugation.absNorm_eq hp hD w h⟩)
  have hne := fun w h => (PlacesUpToConjugation.place_facts (F := F) hp hD w h).2.2
  obtain ⟨ι, _, w, hR⟩ := PlacesUpToConjugation.exists_reps hp hne
  have hc : ∀ v, (p : 𝓞 F) ∈ (UnitaryLift.cP (w v)).asIdeal := fun v => (UnitarySimilitudeShimura.E.nat_mem_cPl (w v) p).2 (hR.1 v).1
  let t : ι → ℕ → MvPolynomial I k := fun v i => if 1 ≤ i ∧ i ≤ 4 then X (y (w v) i) else 1
  obtain ⟨N, hN⟩ := hbad p hp hpb (PlacesUpToConjugation.splitC hp hD) ι w (fun v => j (w v)) hR
    (fun v => (hS (w v) (hw (w v) (hR.1 v).1).1 (hR.1 v).2).1) (MvPolynomial I k) a t (fun v => by simp [t])
    (fun v i i1 i4 => by
      simp only [t, i1, i4, and_self, if_true]
      exact SphericalDoubleCosets.sph_dbl hS (hw (w v) (hR.1 v).1).1 (hR.1 v).2 (hJ _ (hR.1 v).1) (hJ _ (hc v)) i1 i4)
  have hp0 : (p : kl l) ≠ 0 := fun e => hpl ((Nat.prime_dvd_prime_iff_eq Fact.out hp).1 ((CharP.cast_eq_zero_iff (kl l) l p).1 e)).symm
  refine ⟨(∏ v, genericHeckeElement₃ p (t v)) ^ N, ?_, fun x => hN n ?_ x⟩
  · rw [RingHom.mem_ker, map_pow, map_prod]
    refine pow_ne_zero N (Finset.prod_ne_zero_iff.2 fun v _ => ?_)
    rw [IdealConjugateAction.genericHeckeElement₃_map]
    have e : r ∘ t v = systemSequenceOfVariables (y (w v)) r := funext fun i => by
      simp only [Function.comp, t, systemSequenceOfVariables]
      split_ifs <;> simp
    rw [e]
    obtain ⟨-, α, hg, hq⟩ := hw (w v) (hR.1 v).1
    have q : LocalGlobalTorsion.qw (w v) = p := PlacesUpToConjugation.absNorm_eq hp hD _ (hR.1 v).1
    rw [q] at hq
    exact hG (kl l) p _ α hp0 hq (fun i h => hg.2.2.1 i i (by simp [h])) hg.2.2.1 hg.2.2.2
  · have := PlacesUpToConjugation.two_mul_card_complexPlaces_eq_finrank (F := F)
    omega
end
end MiddleDegreeVanishing
end
end
section
open CategoryTheory MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ShrunkenLevelCoefficientChange

section cvt
variable {S₁ S₂ T₁ T₂ Γ 𝒢 : Type} [CommRing S₁] [CommRing S₂] [CommRing T₁] [CommRing T₂] [Algebra S₁ T₁]
  [Algebra S₂ T₂] [Group Γ] [Group 𝒢] {K : Subgroup 𝒢}
  (a : (Level.triv S₁ K).Act T₁) (b : (Level.triv S₂ K).Act T₂) (N : Type) [AddCommGroup N] [Module S₁ N] [Module S₂ N]

def changeCoefficientRing : Fn a N →+ Fn b N where
  toFun f := ⟨f.val, MiddleDegreeVanishing.CoefficientCoordinatePolynomial.mem_triv.2 fun _ hk g => MiddleDegreeVanishing.CoefficientCoordinatePolynomial.val_mul f hk g⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable {a b N}
theorem kill_triv (ι : Γ →* 𝒢) (q : T₁) (q' : T₂) (hq : ∀ f : Fn b N, changeCoefficientRing b a N (q' • f) = q • changeCoefficientRing b a N f) (n : ℕ)
    (h : ∀ x : coh a N ι n, q • x = 0) (x : coh b N ι n) : q' • x = 0 :=
  MiddleDegreeVanishing.CoefficientCoordinatePolynomial.kill_transfer (J := Unit) (coef a N ι) (coef b N ι) (fun _ => changeCoefficientRing b a N) (fun _ => changeCoefficientRing a b N)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun y => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rfl) q q' (fun _ y => hq y) n h x
end cvt

section res
variable {A k 𝒢 I : Type} [CommRing A] [Field k] [Algebra A k] [Group 𝒢] {K : Subgroup 𝒢}

theorem transl_res (m : MonoidAlgebra A 𝒢) (f : 𝒢 → k) (g : 𝒢) :
    transl k (MonoidAlgebra.mapRingHom 𝒢 (algebraMap A k) m) f g = transl (S := A) k m f g := by
  induction m using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  | single h c =>
    rw [MonoidAlgebra.mapRingHom_single, transl_single, transl_single, smul_eq_mul, Algebra.smul_def]

theorem changeCoefficientRing_smul (aA : (Level.triv A K).Act (MvPolynomial I A)) (ak : (Level.triv k K).Act (MvPolynomial I k))
    (h : ∀ i, ak.op (X i) - MonoidAlgebra.mapRingHom 𝒢 (algebraMap A k) (aA.op (X i)) ∈ (Level.triv k K).ideal)
    (s : MvPolynomial I A) : ∀ f : Fn aA k,
      changeCoefficientRing aA ak k (s • f) = MvPolynomial.map (algebraMap A k) s • changeCoefficientRing aA ak k f := by
  induction s using MvPolynomial.induction_on with
  | C c =>
    intro f
    have e1 : (C c : MvPolynomial I A) • f = c • f := algebraMap_smul (MvPolynomial I A) c f
    have e2 : (C (algebraMap A k c) : MvPolynomial I k) • changeCoefficientRing aA ak k f = algebraMap A k c • changeCoefficientRing aA ak k f :=
      algebraMap_smul (MvPolynomial I k) _ _
    rw [MvPolynomial.map_C, e1, e2]
    refine Fn.ext fun g => ?_
    show c • f.val g = algebraMap A k c • f.val g
    rw [Algebra.smul_def, smul_eq_mul]
  | add p q hp hq =>
    intro f
    simp only [map_add, add_smul, hp, hq]
  | mul_X p i hp =>
    intro f
    have hX : changeCoefficientRing aA ak k ((X i : MvPolynomial I A) • f) = (X i : MvPolynomial I k) • changeCoefficientRing aA ak k f := Fn.ext fun g => by
      show transl (S := A) k (aA.op (X i)) f.val g = transl k (ak.op (X i)) f.val g
      rw [Level.Act.congr k (h i) (show f.val ∈ (Level.triv k K).sub k from (changeCoefficientRing aA ak k f).2), transl_res]
    rw [map_mul, MvPolynomial.map_X, mul_smul, mul_smul, hp, hX]
end res

section comp
variable {S T T₀ Γ 𝒢 : Type} [CommRing S] [CommRing T] [CommRing T₀] [Algebra S T] [Algebra S T₀] [Group Γ] [Group 𝒢]
  {L : Level S 𝒢}

def actComp (a : L.Act T) (ψ : T₀ →ₐ[S] T) : L.Act T₀ where
  op t := a.op (ψ t)
  mem t := a.mem _
  add s t := by rw [map_add]; exact a.add _ _
  mul s t := by rw [map_mul]; exact a.mul _ _
  alg s := by rw [AlgHom.commutes]; exact a.alg s

theorem kill_comp (a : L.Act T) (ψ : T₀ →ₐ[S] T) (N : Type) [AddCommGroup N] [Module S N] (ι : Γ →* 𝒢) (n : ℕ) (t : T₀)
    (h : ∀ x : coh (actComp a ψ) N ι n, t • x = 0) (x : coh a N ι n) : ψ t • x = 0 :=
  MiddleDegreeVanishing.CoefficientCoordinatePolynomial.kill_transfer (J := Unit) (coef (actComp a ψ) N ι) (coef a N ι)
    (fun _ => (AddMonoidHom.id (L.sub N) : Fn a N →+ Fn (actComp a ψ) N))
    (fun _ => (AddMonoidHom.id (L.sub N) : Fn (actComp a ψ) N →+ Fn a N))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun y => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rfl) t (ψ t) (fun _ _ => rfl) n h x
end comp

section levels
variable {S 𝒢 I H : Type} [CommRing S] [Group 𝒢] [Group H]

theorem act_at (hA : ActMk) (K₀ Kb : Subgroup 𝒢) (o : I → MonoidAlgebra S 𝒢) (h1 : ∀ i, o i ∈ heckeCentraliser (S := S) K₀ Kb)
    (h2 : ∀ i i', o i * o i' - o i' * o i ∈ (Level.triv S K₀).ideal) (L : Level S 𝒢) (hK0 : K₀ ≤ L.K) (hKb : L.K ≤ Kb)
    (hχ : ∀ k (hk : k ∈ K₀), L.χ ⟨k, hK0 hk⟩ = 1) :
    ∃ a : L.Act (MvPolynomial I S), a.op = polyOp o ∧ ∀ i, a.op (X i) = o i :=
  (hA S 𝒢 I L).1 o (fun i => hecke_of_comm L fun k => triv_ideal_le L hK0 hχ ((h1 i).2 k.1 (hKb k.2)))
    fun i i' => triv_ideal_le L hK0 hχ (h2 i i')

theorem comm_op (K₀ Kb : Subgroup 𝒢) (o : I → MonoidAlgebra S 𝒢) (h1 : ∀ i, o i ∈ heckeCentraliser (S := S) K₀ Kb)
    (t : MvPolynomial I S) {k : 𝒢} (hk : k ∈ Kb) :
    polyOp o t * MonoidAlgebra.single k 1 - MonoidAlgebra.single k 1 * polyOp o t ∈ (Level.triv S K₀).ideal := by
  have := (polyOp_mem (heckeCentraliser (S := S) K₀ Kb) o h1 t).2 k hk
  have e := neg_mem this
  rwa [neg_sub] at e

theorem hk_eq_of_chi_eq (L L' : Level S 𝒢) (j : H →* 𝒢) (J : Subgroup H) (δ : H)
    (h : ∀ x : J, L.chi (j (x⁻¹ : J).val) = L'.chi (j (x⁻¹ : J).val)) : L.hk j J δ = L'.hk j J δ := by
  unfold Level.hk
  exact finsum_congr fun x => by rw [h]

theorem hecke_eq_mapRingHom {S' : Type} [CommRing S'] (φ : S →+* S') (K : Subgroup 𝒢) (j : H →* 𝒢) (J : Subgroup H) (δ : H)
    [Finite (J ⧸ TameTaylorWilesSystems.cap J J δ)] : (Level.triv S' K).hk j J δ =
      MonoidAlgebra.mapRingHom 𝒢 φ ((Level.triv S K).hk j J δ) := by
  have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J δ)
  unfold Level.hk
  simp only [MiddleDegreeVanishing.TrivialCharacterHeckeCosets.chi_triv]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  simp
end levels
end ShrunkenLevelCoefficientChange
end ArithmeticGroupCohomology
end
end
section
open NumberField MvPolynomial Matrix
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ShrunkenLevelCoefficientChange

section iso
variable {S H H' : Type} [CommRing S] [Group H] [Group H']

theorem mapDomainRingHom_apply_eq (f : H →* H') (x : MonoidAlgebra S H) :
    MonoidAlgebra.mapDomainRingHom S f x = MonoidAlgebra.mapDomain f x := rfl

theorem dbl_iso (τ : H →* H') (hs : Function.Surjective τ) (J : Subgroup H) (J' : Subgroup H')
    (hJ : ∀ h, τ h ∈ J' ↔ h ∈ J) (δ : H) (hO : (MulAction.orbit J (δ : H ⧸ J)).Finite) :
    MonoidAlgebra.mapDomain τ (dbl S (MonoidHom.id H) J δ) - dbl S (MonoidHom.id H') J' (τ δ) ∈
      (Level.triv S J').ideal := by
  classical
  let φ : H ⧸ J → H' ⧸ J' := Quotient.map' τ (fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]
    exact (hJ _).2 h)
  have hφ : ∀ h : H, φ (h : H ⧸ J) = (τ h : H' ⧸ J') := fun _ => rfl
  have inj : Function.Injective φ := by
    intro a b
    induction a using QuotientGroup.induction_on with | _ a => ?_
    induction b using QuotientGroup.induction_on with | _ b => ?_
    intro e
    rw [hφ, hφ, QuotientGroup.eq, ← map_inv, ← map_mul] at e
    exact QuotientGroup.eq.2 ((hJ _).1 e)
  have img : MulAction.orbit J' ((τ δ : H') : H' ⧸ J') = φ '' MulAction.orbit J (δ : H ⧸ J) := by
    ext c
    constructor
    · rintro ⟨k', rfl⟩
      obtain ⟨k, hk⟩ := hs k'.1
      refine ⟨(⟨k, (hJ k).1 (hk ▸ k'.2)⟩ : J) • (δ : H ⧸ J), ⟨_, rfl⟩, ?_⟩
      show ((τ (k * δ) : H') : H' ⧸ J') = ((k'.1 * τ δ : H') : H' ⧸ J')
      rw [map_mul, hk]
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨⟨τ k.1, (hJ _).2 k.2⟩, ?_⟩
      show ((τ k.1 * τ δ : H') : H' ⧸ J') = ((τ (k.1 * δ) : H') : H' ⧸ J')
      rw [map_mul]
  have e1 : MonoidAlgebra.mapDomain τ (dbl S (MonoidHom.id H) J δ) =
      ∑ c ∈ hO.toFinset, MonoidAlgebra.single (τ c.out) (1 : S) := by
    have := MiddleDegreeVanishing.IdealConjugateAction.dbl_map (S := S) τ (MonoidHom.id H) J δ hO
    rw [mapDomainRingHom_apply_eq] at this
    rw [this, dbl, finsum_mem_eq_finite_toFinset_sum _ hO]
    rfl
  have e2 : dbl S (MonoidHom.id H') J' (τ δ) = ∑ c ∈ hO.toFinset, MonoidAlgebra.single (φ c).out (1 : S) := by
    rw [dbl, img, finsum_mem_image inj.injOn, finsum_mem_eq_finite_toFinset_sum _ hO]
    rfl
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine sum_mem fun c _ => ?_
  have hc : ((τ c.out : H') : H' ⧸ J') = φ c := by
    rw [← hφ, QuotientGroup.out_eq']
  have hm : (τ c.out)⁻¹ * (φ c).out ∈ J' := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact hc
  have := MiddleDegreeVanishing.TrivialCharacterHeckeCosets.single_sub_mem (S := S) J' (τ c.out) hm
  rwa [mul_inv_cancel_left] at this
end iso

section place
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] (S : Type) [CommRing S]

def LocalSphericalOperator (w : Pl F) (δ : TameTaylorWilesSystems.Gv w 4) : MonoidAlgebra S (TameTaylorWilesSystems.Gv w 4) :=
  (Level.triv S (TameTaylorWilesSystems.Kx w 4)).hk (MonoidHom.id _) (TameTaylorWilesSystems.Kx w 4) δ

theorem res_triv {𝒢 H : Type} [Group 𝒢] [Group H] (K : Subgroup 𝒢) (j : H →* 𝒢) :
    (Level.triv S K).res j = Level.triv S (K.comap j) := by
  unfold Level.res Level.triv
  simp

theorem integralSubgroup_eq_maximalCompact (w : Pl F) : UnitarySimilitudeShimura.KOs w 4 = TameTaylorWilesSystems.Kx w 4 := UnitarySimilitudeShimura.LocalHeckeLift.kos_eq.trans TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃.symm

variable {S}
variable {J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv w))} {w : Pl F} {j : TameTaylorWilesSystems.Gv w 4 →* UUa F}

theorem prodAt_unitaryProductLevel (h1 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (h2 : J (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin 4)) (hj : IsUnitaryLocalEmbedding w j) :
    MiddleDegreeVanishing.ProdAt j (TameTaylorWilesSystems.Kx w 4) (unitaryProductLevel₃ J) := by
  have := ModularityOverCMFields.LocalComponentsOrbitFinite.prod_at J w j h1 h2 hj
  rwa [integralSubgroup_eq_maximalCompact] at this

theorem comap_unitaryProductLevel (hP : MiddleDegreeVanishing.ProdAt j (TameTaylorWilesSystems.Kx w 4) (unitaryProductLevel₃ J)) : (unitaryProductLevel₃ J).comap j = TameTaylorWilesSystems.Kx w 4 :=
  Subgroup.ext fun h => hP.1 h

theorem glob (hG : LocGlob) (hP : MiddleDegreeVanishing.ProdAt j (TameTaylorWilesSystems.Kx w 4) (unitaryProductLevel₃ J)) :
    (∀ δ, (Level.triv S (unitaryProductLevel₃ J)).hk j (TameTaylorWilesSystems.Kx w 4) δ = MonoidAlgebra.mapDomain j (LocalSphericalOperator S w δ)) ∧
    ∀ t ∈ (Level.triv S (TameTaylorWilesSystems.Kx w 4)).ideal, MonoidAlgebra.mapDomain j t ∈ (Level.triv S (unitaryProductLevel₃ J)).ideal := by
  have h := hG S _ _ (Level.triv S (unitaryProductLevel₃ J)) j fun x hx => by
    obtain ⟨k, hk, hc⟩ := hP.2 x hx
    exact ⟨k, (hP.1 k).2 hk, hc⟩
  rw [res_triv, comap_unitaryProductLevel hP] at h
  exact ⟨h.2.2, h.1⟩

theorem diagonalPowerOnSet_apply_of_ne {w : Pl F} (ϖ : (Fv w)ˣ) (s : Finset (Fin 4)) (i j : Fin 4) (h : i ≠ j) :
    (TameTaylorWilesSystems.diagonalPowerOnSet ϖ s).val i j = 0 := Matrix.diagonal_apply_ne _ h

theorem loc (hC : LocComm) (w : Pl F) {δ δ' : TameTaylorWilesSystems.Gv w 4} (h : ∀ i j, i ≠ j → δ.val i j = 0)
    (h' : ∀ i j, i ≠ j → δ'.val i j = 0) :
    LocalSphericalOperator S w δ ∈ (Level.triv S (TameTaylorWilesSystems.Kx w 4)).hecke ∧
    LocalSphericalOperator S w δ * LocalSphericalOperator S w δ' - LocalSphericalOperator S w δ' * LocalSphericalOperator S w δ ∈ (Level.triv S (TameTaylorWilesSystems.Kx w 4)).ideal := by
  obtain ⟨-, a, b, -⟩ := hC F w 4 S (Level.triv S (TameTaylorWilesSystems.Kx w 4)) (fun _ _ => 0) (Or.inl ⟨rfl, rfl⟩) δ δ'
    ⟨h, Or.inl rfl⟩ ⟨h', Or.inl rfl⟩
  exact ⟨a, b⟩
end place
end ShrunkenLevelCoefficientChange
end ArithmeticGroupCohomology
end
end
section
open NumberField MvPolynomial Matrix
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ShrunkenLevelCoefficientChange
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {S : Type} [CommRing S]

section conj
variable {J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv w))} {w : Pl F} {j : TameTaylorWilesSystems.Gv w 4 →* UUa F}
  {j' : TameTaylorWilesSystems.Gv (cP w) 4 →* UUa F}

def conjugatePlaceComponent₂ (j : TameTaylorWilesSystems.Gv w 4 →* UUa F) : TameTaylorWilesSystems.Gv w 4 →* TameTaylorWilesSystems.Gv (cP w) 4 := (unitaryComponent (cP w)).comp j

theorem cmp_cc {y : UUa F} (h : unitaryComponent (cP w) y = 1) : unitaryComponent w y = 1 := by
  have : ∀ u, cP (cP w) = u → unitaryComponent u y = 1 := by
    rintro _ rfl
    exact ModularityOverCMFields.LocalComponentsOrbitFinite.comp_one h
  exact this w (UnitaryLift.conjPlace_conjPlace₆ w)

theorem tau_glob (hj : IsUnitaryLocalEmbedding w j) (hj' : IsUnitaryLocalEmbedding (cP w) j') (g : TameTaylorWilesSystems.Gv w 4) : j' (conjugatePlaceComponent₂ j g) = j g := by
  refine ModularityOverCMFields.LocalComponentsOrbitFinite.cmp_ext fun u => ?_
  by_cases e : u = cP w
  · subst e
    rw [hj'.self]
    rfl
  by_cases e' : u = w
  · subst e'
    have h1 : unitaryComponent (cP u) (j' (conjugatePlaceComponent₂ j g) * (j g)⁻¹) = 1 := by
      rw [map_mul, map_inv, hj'.self]
      exact mul_inv_cancel _
    have := cmp_cc h1
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  · rw [hj'.other _ u e (by rwa [UnitaryLift.conjPlace_conjPlace₆]), hj.other _ u e' e]

theorem tau_surj (hj : IsUnitaryLocalEmbedding w j) (hj' : IsUnitaryLocalEmbedding (cP w) j') : Function.Surjective (conjugatePlaceComponent₂ j) := by
  intro h
  refine ⟨unitaryComponent w (j' h), ?_⟩
  have h1 : unitaryComponent w (j (unitaryComponent w (j' h)) * (j' h)⁻¹) = 1 := by
    rw [map_mul, map_inv, hj.self]
    exact mul_inv_cancel _
  have h2 := ModularityOverCMFields.LocalComponentsOrbitFinite.comp_one h1
  rw [map_mul, map_inv, hj'.self, mul_inv_eq_one] at h2
  exact h2

theorem conjugatePlaceComponent_mem_iff (hj : IsUnitaryLocalEmbedding w j) (hj' : IsUnitaryLocalEmbedding (cP w) j') (hP : MiddleDegreeVanishing.ProdAt j (TameTaylorWilesSystems.Kx w 4) (unitaryProductLevel₃ J))
    (hP' : MiddleDegreeVanishing.ProdAt j' (TameTaylorWilesSystems.Kx (cP w) 4) (unitaryProductLevel₃ J)) (h : TameTaylorWilesSystems.Gv w 4) : conjugatePlaceComponent₂ j h ∈ TameTaylorWilesSystems.Kx (cP w) 4 ↔ h ∈ TameTaylorWilesSystems.Kx w 4 := by
  rw [← hP'.1, tau_glob hj hj', hP.1]

theorem tau_diag (hj : IsUnitaryLocalEmbedding w j) (ϖ : (Fv w)ˣ) (s : Finset (Fin 4)) (a b : Fin 4) (h : a ≠ b) :
    (conjugatePlaceComponent₂ j (TameTaylorWilesSystems.diagonalPowerOnSet ϖ s)).val a b = 0 := by
  have e := ModularityOverCMFields.LocalComponentsOrbitFinite.cmp_conj (w := w) rfl (j (TameTaylorWilesSystems.diagonalPowerOnSet ϖ s)) a b
  have e2 : (unitaryComponent w (j (TameTaylorWilesSystems.diagonalPowerOnSet ϖ s))⁻¹).val (ModularityOverCMFields.LocalComponentsOrbitFinite.tau b) (ModularityOverCMFields.LocalComponentsOrbitFinite.tau a) = 0 := by
    rw [map_inv, hj.self]
    exact Matrix.diagonal_apply_ne _ fun x => h (ModularityOverCMFields.LocalComponentsOrbitFinite.tau_inj x).symm
  refine e.trans ?_
  rw [e2]
  exact map_zero _

variable [Nontrivial S]

theorem Y_tau (hj : IsUnitaryLocalEmbedding w j) (hj' : IsUnitaryLocalEmbedding (cP w) j') (hP : MiddleDegreeVanishing.ProdAt j (TameTaylorWilesSystems.Kx w 4) (unitaryProductLevel₃ J))
    (hP' : MiddleDegreeVanishing.ProdAt j' (TameTaylorWilesSystems.Kx (cP w) 4) (unitaryProductLevel₃ J)) (δ : TameTaylorWilesSystems.Gv w 4) :
    MonoidAlgebra.mapDomain (conjugatePlaceComponent₂ j) (LocalSphericalOperator S w δ) - LocalSphericalOperator S (cP w) (conjugatePlaceComponent₂ j δ) ∈ (Level.triv S (TameTaylorWilesSystems.Kx (cP w) 4)).ideal := by
  have hO : (MulAction.orbit (TameTaylorWilesSystems.Kx w 4) (δ : TameTaylorWilesSystems.Gv w 4 ⧸ TameTaylorWilesSystems.Kx w 4)).Finite := by
    have := ModularityOverCMFields.LocalComponentsOrbitFinite.orb_fin w δ
    rwa [integralSubgroup_eq_maximalCompact] at this
  have a1 := MiddleDegreeVanishing.TrivialCharacterHeckeCosets.hk_sub_dbl_mem_ideal (S := S) (TameTaylorWilesSystems.Kx w 4) (MonoidHom.id _) (TameTaylorWilesSystems.Kx w 4) δ (fun _ h => h)
  have a2 := MiddleDegreeVanishing.IdealConjugateAction.ideal_map (S := S) (conjugatePlaceComponent₂ j) (KB := TameTaylorWilesSystems.Kx (cP w) 4)
    (fun k hk => (conjugatePlaceComponent_mem_iff hj hj' hP hP' k).2 hk) a1
  rw [map_sub, mapDomainRingHom_apply_eq, mapDomainRingHom_apply_eq] at a2
  have a3 := dbl_iso (S := S) (conjugatePlaceComponent₂ j) (tau_surj hj hj') (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.Kx (cP w) 4) (conjugatePlaceComponent_mem_iff hj hj' hP hP') δ hO
  have a4 := MiddleDegreeVanishing.TrivialCharacterHeckeCosets.hk_sub_dbl_mem_ideal (S := S) (TameTaylorWilesSystems.Kx (cP w) 4) (MonoidHom.id _) (TameTaylorWilesSystems.Kx (cP w) 4) (conjugatePlaceComponent₂ j δ) (fun _ h => h)
  have := sub_mem (add_mem a2 a3) a4
  have e : MonoidAlgebra.mapDomain (conjugatePlaceComponent₂ j) (LocalSphericalOperator S w δ) - LocalSphericalOperator S (cP w) (conjugatePlaceComponent₂ j δ) =
      MonoidAlgebra.mapDomain (conjugatePlaceComponent₂ j) ((Level.triv S (TameTaylorWilesSystems.Kx w 4)).hk (MonoidHom.id _) (TameTaylorWilesSystems.Kx w 4) δ) -
        MonoidAlgebra.mapDomain (conjugatePlaceComponent₂ j) (dbl S (MonoidHom.id _) (TameTaylorWilesSystems.Kx w 4) δ) +
        (MonoidAlgebra.mapDomain (conjugatePlaceComponent₂ j) (dbl S (MonoidHom.id _) (TameTaylorWilesSystems.Kx w 4) δ) -
          dbl S (MonoidHom.id _) (TameTaylorWilesSystems.Kx (cP w) 4) (conjugatePlaceComponent₂ j δ)) -
        ((Level.triv S (TameTaylorWilesSystems.Kx (cP w) 4)).hk (MonoidHom.id _) (TameTaylorWilesSystems.Kx (cP w) 4) (conjugatePlaceComponent₂ j δ) -
          dbl S (MonoidHom.id _) (TameTaylorWilesSystems.Kx (cP w) 4) (conjugatePlaceComponent₂ j δ)) := by
    simp only [LocalSphericalOperator]
    abel
  rw [e]
  exact this

theorem comm_conj (hG : LocGlob) (hC : LocComm) (hj : IsUnitaryLocalEmbedding w j) (hj' : IsUnitaryLocalEmbedding (cP w) j')
    (hP : MiddleDegreeVanishing.ProdAt j (TameTaylorWilesSystems.Kx w 4) (unitaryProductLevel₃ J)) (hP' : MiddleDegreeVanishing.ProdAt j' (TameTaylorWilesSystems.Kx (cP w) 4) (unitaryProductLevel₃ J))
    (ϖ : (Fv w)ˣ) (s : Finset (Fin 4)) (δ' : TameTaylorWilesSystems.Gv (cP w) 4) (h' : ∀ a b, a ≠ b → δ'.val a b = 0) :
    (Level.triv S (unitaryProductLevel₃ J)).hk j (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ s) * (Level.triv S (unitaryProductLevel₃ J)).hk j' (TameTaylorWilesSystems.Kx (cP w) 4) δ' -
      (Level.triv S (unitaryProductLevel₃ J)).hk j' (TameTaylorWilesSystems.Kx (cP w) 4) δ' * (Level.triv S (unitaryProductLevel₃ J)).hk j (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ s) ∈
      (Level.triv S (unitaryProductLevel₃ J)).ideal := by
  set δ := TameTaylorWilesSystems.diagonalPowerOnSet ϖ s with hδ
  rw [(glob hG hP).1, (glob hG hP').1]
  have ej : MonoidAlgebra.mapDomain j (LocalSphericalOperator S w δ) = MonoidAlgebra.mapDomain j' (MonoidAlgebra.mapDomain (conjugatePlaceComponent₂ j) (LocalSphericalOperator S w δ)) := by
    have := MiddleDegreeVanishing.IdealConjugateAction.mapDomain_comp (S := S) (conjugatePlaceComponent₂ j) j' (LocalSphericalOperator S w δ)
    rw [← this]
    congr 2
    exact MonoidHom.ext fun g => (tau_glob hj hj' g).symm
  rw [ej]
  set Z := MonoidAlgebra.mapDomain (conjugatePlaceComponent₂ j) (LocalSphericalOperator S w δ) with hZ
  have hi := Y_tau (S := S) hj hj' hP hP' δ
  obtain ⟨c1, c2⟩ := loc (S := S) hC (cP w) (δ := conjugatePlaceComponent₂ j δ) (δ' := δ') (tau_diag hj ϖ s) h'
  obtain ⟨c3, -⟩ := loc (S := S) hC (cP w) (δ := δ') (δ' := δ') h' h'
  set Y := LocalSphericalOperator S (cP w) δ' with hY
  set Y₂ := LocalSphericalOperator S (cP w) (conjugatePlaceComponent₂ j δ) with hY₂
  have key : Z * Y - Y * Z ∈ (Level.triv S (TameTaylorWilesSystems.Kx (cP w) 4)).ideal := by
    have e : Z * Y - Y * Z = (Z - Y₂) * Y + (Y₂ * Y - Y * Y₂) - Y * (Z - Y₂) := by noncomm_ring
    rw [e]
    exact sub_mem (add_mem (c3 _ hi) c2) (Ideal.mul_mem_left _ _ hi)
  have := (glob hG hP').2 _ key
  rw [← mapDomainRingHom_apply_eq, map_sub, map_mul, map_mul, mapDomainRingHom_apply_eq, mapDomainRingHom_apply_eq] at this
  exact this
end conj

section family
def Good (V : Finset (Pl F)) (x : Pl F × ℕ) : Prop := x.1 ∉ V ∧ cP x.1 ≠ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 4

open Classical in
def ops (S : Type) [CommRing S] (V : Finset (Pl F)) (J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv w)))
    (j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F) (ϖ : ∀ w : Pl F, (Fv w)ˣ) (x : Pl F × ℕ) : MonoidAlgebra S (UUa F) :=
  if Good V x then (Level.triv S (unitaryProductLevel₃ J)).hk (j x.1) (TameTaylorWilesSystems.Kx x.1 4) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ x.1) (TameTaylorWilesSystems.firstS 4 x.2)) else 0

structure Dat (V : Finset (Pl F)) (J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv w)))
    (j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F) : Prop where
  cl : ∀ w, w ∉ V → cP w ∉ V
  lv : ∀ w, w ∉ V → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)
  le : ∀ w, J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 4)
  lc : ∀ w, w ∉ V → cP w ≠ w → IsUnitaryLocalEmbedding w (j w)

variable {V : Finset (Pl F)} {J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv w))} {j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F}
  {ϖ : ∀ w : Pl F, (Fv w)ˣ}

theorem Dat.pa (D : Dat V J j) {w : Pl F} (h : w ∉ V) (c : cP w ≠ w) : MiddleDegreeVanishing.ProdAt (j w) (TameTaylorWilesSystems.Kx w 4) (unitaryProductLevel₃ J) :=
  prodAt_unitaryProductLevel (D.lv w h) (D.lv _ (D.cl w h)) (D.lc w h c)

theorem Dat.pa1 (D : Dat V J j) {w : Pl F} (h : w ∉ V) (c : cP w ≠ w) :
    MiddleDegreeVanishing.ProdAt (j w) (TameTaylorWilesSystems.Kx w 4) (unitaryProductLevel₃ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) :=
  prodAt_unitaryProductLevel rfl rfl (D.lc w h c)

theorem Dat.le1 (D : Dat V J j) : unitaryProductLevel₃ J ≤ unitaryProductLevel₃ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4) :=
  iInf_mono fun w => Subgroup.comap_mono (D.le w)

theorem ops_mem_cent (D : Dat V J j) (hG : LocGlob) (hC : LocComm) (x : Pl F × ℕ) :
    ops S V J j ϖ x ∈ heckeCentraliser (S := S) (unitaryProductLevel₃ J) (unitaryProductLevel₃ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) := by
  unfold ops
  split_ifs with hx
  · obtain ⟨h1, h2, -, -⟩ := hx
    have hP := D.pa h1 h2
    have hP1 := D.pa1 h1 h2
    rw [(glob hG hP).1]
    have hy := (loc (S := S) hC x.1 (diagonalPowerOnSet_apply_of_ne (ϖ x.1) (TameTaylorWilesSystems.firstS 4 x.2)) (diagonalPowerOnSet_apply_of_ne (ϖ x.1) (TameTaylorWilesSystems.firstS 4 x.2))).1
    have hc := fun k (hk : k ∈ unitaryProductLevel₃ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) =>
      MiddleDegreeVanishing.IdealConjugateAction.comm_mod (S := S) (j x.1) (TameTaylorWilesSystems.Kx x.1 4) (unitaryProductLevel₃ J) (unitaryProductLevel₃ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4))
        (fun k hk => (hP.1 k).2 hk) hP1.2 hy hk
    exact ⟨hecke_of_comm _ fun k => hc k.1 (D.le1 k.2), hc⟩
  · exact zero_mem _

theorem mapDomain_mul_comm₃ {H H' B : Type} [Group H] [Group H'] [Group B] {f : H →* B} {g : H' →* B}
    (h : ∀ a b, Commute (f a) (g b)) (x : MonoidAlgebra S H) (y : MonoidAlgebra S H') :
    MonoidAlgebra.mapDomain f x * MonoidAlgebra.mapDomain g y = MonoidAlgebra.mapDomain g y * MonoidAlgebra.mapDomain f x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
  | single a c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add a' b' ha hb => rw [MonoidAlgebra.mapDomain_add, mul_add, add_mul, ha, hb]
    | single b d =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, (h a b).eq, mul_comm]

theorem ops_comm [Nontrivial S] (D : Dat V J j) (hG : LocGlob) (hC : LocComm) (x x' : Pl F × ℕ) :
    ops S V J j ϖ x * ops S V J j ϖ x' - ops S V J j ϖ x' * ops S V J j ϖ x ∈ (Level.triv S (unitaryProductLevel₃ J)).ideal := by
  obtain ⟨w, i⟩ := x
  obtain ⟨w', i'⟩ := x'
  unfold ops
  split_ifs with hx hx'
  · obtain ⟨h1, h2, -, -⟩ := hx
    obtain ⟨h1', h2', -, -⟩ := hx'
    simp only at h1 h2 h1' h2' ⊢
    by_cases e : w' = w
    · subst e
      have hP := D.pa h1 h2
      rw [(glob hG hP).1, (glob hG hP).1]
      have := (glob hG hP).2 _ (loc (S := S) hC w' (diagonalPowerOnSet_apply_of_ne (ϖ w') (TameTaylorWilesSystems.firstS 4 i)) (diagonalPowerOnSet_apply_of_ne (ϖ w') (TameTaylorWilesSystems.firstS 4 i'))).2
      rw [← mapDomainRingHom_apply_eq, map_sub, map_mul, map_mul, mapDomainRingHom_apply_eq, mapDomainRingHom_apply_eq] at this
      exact this
    by_cases e' : w' = cP w
    · subst e'
      exact comm_conj hG hC (D.lc w h1 h2) (D.lc _ h1' h2') (D.pa h1 h2) (D.pa h1' h2') _ _ _ (diagonalPowerOnSet_apply_of_ne _ _)
    · rw [(glob hG (D.pa h1 h2)).1, (glob hG (D.pa h1' h2')).1,
        mapDomain_mul_comm₃ (ModularityOverCMFields.LocalComponentsOrbitFinite.comm_loc w w' (j w) (j w') (D.lc w h1 h2) (D.lc w' h1' h2') e e'), sub_self]
      exact zero_mem _
  all_goals simp
end family
end ShrunkenLevelCoefficientChange
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ShrunkenLevelCoefficientChange
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {A I k : Type} [CommRing A] [Field k]

open Classical in
def psi (A : Type) [CommRing A] (V : Finset (Pl F)) (y : Pl F → ℕ → I) : MvPolynomial (Pl F × ℕ) A →ₐ[A] MvPolynomial I A :=
  aeval fun x => if Good V x then X (y x.1 x.2) else 0

open Classical in
def rk (κ : k →+* kl l) (V : Finset (Pl F)) (y : Pl F → ℕ → I) (r : MvPolynomial I A →+* kl l) :
    MvPolynomial (Pl F × ℕ) k →+* kl l :=
  eval₂Hom κ fun x => if Good V x then r (X (y x.1 x.2)) else 0

theorem rk_map [Algebra A k] {κ : k →+* kl l} {V : Finset (Pl F)} {y : Pl F → ℕ → I} {r : MvPolynomial I A →+* kl l}
    (hκ : ∀ a, κ (algebraMap A k a) = r (C a)) (s : MvPolynomial (Pl F × ℕ) A) :
    rk κ V y r (MvPolynomial.map (algebraMap A k) s) = r (psi A V y s) := by
  have : (rk κ V y r).comp (MvPolynomial.map (algebraMap A k)) = r.comp (psi A V y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun x => ?_
    · simp [rk, psi, hκ]
    · simp only [rk, psi, RingHom.comp_apply, MvPolynomial.map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      split_ifs <;> simp
  exact congrArg (fun f => f s) this

theorem genAt' {κ : k →+* kl l} {V V' : Finset (Pl F)} {y : Pl F → ℕ → I} {r : MvPolynomial I A →+* kl l}
    (hg : GenAt V y r) : GenAt V' (fun w i => (w, i)) (rk κ V' y r) := by
  classical
  intro B
  obtain ⟨p, hp, hpB, hD, hw⟩ := hg (B ∪ V'.image fun w => Ideal.absNorm w.asIdeal)
  simp only [Finset.mem_union, not_or] at hpB
  refine ⟨p, hp, hpB.1, hD, fun w hwp => ?_⟩
  have hn : w ∉ V' := fun h => hpB.2 (Finset.mem_image.2 ⟨w, h, MiddleDegreeVanishing.PlacesUpToConjugation.absNorm_eq hp hD w hwp⟩)
  have hc : cP w ≠ w := (MiddleDegreeVanishing.PlacesUpToConjugation.place_facts hp hD w hwp).2.2
  obtain ⟨-, α, hα, hq⟩ := hw w hwp
  refine ⟨hn, α, hα, ?_⟩
  have e : systemSequenceOfVariables (fun i => (w, i)) (rk κ V' y r) = systemSequenceOfVariables (y w) r := funext fun i => by
    unfold systemSequenceOfVariables
    split_ifs with h
    · have hG : Good V' (w, i) := ⟨hn, hc, h.1, h.2⟩
      simp [rk, hG]
    · rfl
  rw [e]
  exact hq

variable {V : Finset (Pl F)} {J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv w))} {j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F}
  {ϖ : ∀ w : Pl F, (Fv w)ˣ}

theorem ops_res (hC : LocComm) (φ : A →+* k) (x : Pl F × ℕ) :
    ops k V J j ϖ x = MonoidAlgebra.mapRingHom _ φ (ops A V J j ϖ x) := by
  unfold ops
  split_ifs with h
  · have := (hC F x.1 4 A (Level.triv A (TameTaylorWilesSystems.Kx x.1 4)) (fun _ _ => 0) (Or.inl ⟨rfl, rfl⟩) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ x.1) (TameTaylorWilesSystems.firstS 4 x.2))
      (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ x.1) (TameTaylorWilesSystems.firstS 4 x.2)) ⟨diagonalPowerOnSet_apply_of_ne _ _, Or.inl rfl⟩ ⟨diagonalPowerOnSet_apply_of_ne _ _, Or.inl rfl⟩).1
    exact @hecke_eq_mapRingHom _ _ _ _ _ _ _ _ φ _ _ _ _ this
  · simp

theorem var_agree {L : Level A (UUa F)} (a : L.Act (MvPolynomial I A)) (V₀ : Finset (Pl F)) (y : Pl F → ℕ → I)
    (D : Dat V J j) (hV : V₀ ⊆ V) (hS : SphVar a V₀ j ϖ y) (h0 : unitaryProductLevel₃ J ≤ L.K)
    (hχ : ∀ k (hk : k ∈ unitaryProductLevel₃ J), L.χ ⟨k, h0 hk⟩ = 1) (x : Pl F × ℕ) :
    ops A V J j ϖ x - a.op (psi A V y (X x)) ∈ L.ideal := by
  classical
  have z : a.op 0 ∈ L.ideal := by
    have := a.add 0 0
    rw [add_zero, sub_add_cancel_left] at this
    simpa using this
  simp only [psi, aeval_X, ops]
  split_ifs with h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨-, -, hop⟩ := hS x.1 (fun e => h1 (hV e)) h2
    have e : L.hk (j x.1) (TameTaylorWilesSystems.Kx x.1 4) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ x.1) (TameTaylorWilesSystems.firstS 4 x.2)) =
        (Level.triv A (unitaryProductLevel₃ J)).hk (j x.1) (TameTaylorWilesSystems.Kx x.1 4) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ x.1) (TameTaylorWilesSystems.firstS 4 x.2)) := by
      refine hk_eq_of_chi_eq _ _ _ _ _ fun u => ?_
      rw [MiddleDegreeVanishing.TrivialCharacterHeckeCosets.chi_triv]
      have hu : j x.1 (u⁻¹ : TameTaylorWilesSystems.Kx x.1 4).val ∈ unitaryProductLevel₃ J := ((D.pa h1 h2).1 _).2 (u⁻¹ : TameTaylorWilesSystems.Kx x.1 4).2
      unfold Level.chi
      rw [dif_pos (h0 hu), hχ _ hu]
      rfl
    have := neg_mem (hop x.2 h3 h4)
    rwa [neg_sub, e] at this
  · simpa using neg_mem z
end ShrunkenLevelCoefficientChange
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
open ShrunkenLevelCoefficientChange

theorem diesLow_of_dies_finiteField (hD : CharacterDevissage) (hL : LevDesc) (hA : ActMk) (hG2 : LocGlob) (hC : LocComm) (hK : MiddleDegreeVanishing.DiesOverFiniteField) : DiesFiniteLengthLevel := by
  classical
  refine ⟨0, ?_⟩
  intro l _ F _ _ E A I _ _ L a V j ϖ y r Nm _ _ hB hU5 hU hLr fd hFin hOp hSph hGen hr hArt hNoe n hn
  obtain ⟨hloc, hfin, -⟩ := hFin
  have hkap := res_facts E A fd hfin (r.comp C) hr
  obtain ⟨κ, hκ, hkf, hkc⟩ := hkap
  obtain ⟨hLK, J'', hJ'', hoff, hχ⟩ := hOp
  obtain ⟨J₀, hLev, hle, hoff0, hnorm, hidx⟩ := shrink V J'' hJ'' hoff
  set V' : Finset (Pl F) := V ∪ V.image cP with hV'
  have hVV : V ⊆ V' := Finset.subset_union_left
  have hcl : ∀ w, w ∉ V' → cP w ∉ V' := fun w h e => h (by
    rcases Finset.mem_union.1 e with e | e
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, e, UnitaryLift.conjPlace_conjPlace₆ w⟩)
    · obtain ⟨u, hu, hc⟩ := Finset.mem_image.1 e
      have : u = w := by
        have := congrArg cP hc
        rwa [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this
      exact hVV (this ▸ hu))
  set K₀ := unitaryProductLevel₃ J₀ with hK₀
  set P := unitaryProductLevel₃ (fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) with hP
  have hK0'' : K₀ ≤ unitaryProductLevel₃ J'' := iInf_mono fun w => Subgroup.comap_mono (hle w)
  have hK0L : K₀ ≤ L.K := fun x hx => (hχ x (hK0'' hx)).1
  have hχ0 : ∀ k (hk : k ∈ K₀), L.χ ⟨k, hK0L hk⟩ = 1 := fun k hk => (hχ k (hK0'' hk)).2
  have Dt : Dat V' J₀ j := ⟨hcl, fun w h => hoff0 w fun e => h (hVV e), fun w => (hLev.1 w).2,
    fun w h c => (hSph w (fun e => h (hVV e)) c).1⟩
  set o := ops A V' J₀ j ϖ with ho
  have cA : ∀ x, o x ∈ heckeCentraliser (S := A) K₀ P := ops_mem_cent Dt hG2 hC
  have mA : ∀ x x', o x * o x' - o x' * o x ∈ (Level.triv A K₀).ideal := ops_comm Dt hG2 hC
  have h0θ : K₀ ≤ (Lth L).K := le_Lth L hK0L hχ0
  have hθP : (Lth L).K ≤ P := (Lth_le L).trans hLK
  have hχθ : ∀ k (hk : k ∈ K₀), (Lth L).χ ⟨k, h0θ hk⟩ = 1 := fun k hk => Units.ext (by
    rw [Lth_chi]
    exact congrArg Units.val (hχ0 k hk))
  obtain ⟨aL, eL, -⟩ := act_at hA K₀ P o cA mA L hK0L hLK hχ0
  obtain ⟨aθ, eθ, -⟩ := act_at hA K₀ P o cA mA (Lth L) h0θ hθP hχθ
  obtain ⟨aθ0, eθ0, -⟩ := act_at hA K₀ P o cA mA (Level.triv A (Lth L).K) h0θ hθP fun _ _ => rfl
  obtain ⟨a0, e0, x0⟩ := act_at hA K₀ P o cA mA (Level.triv A K₀) le_rfl Dt.le1 fun _ _ => rfl
  have iL : K₀.relIndex L.K ≠ 0 := fun z => hidx (Subgroup.relIndex_eq_zero_of_le_right hLK z)
  have iθ : (Lth L).K.relIndex L.K ≠ 0 := fun z => iL (Subgroup.relIndex_eq_zero_of_le_left h0θ z)
  have i0 : K₀.relIndex (Lth L).K ≠ 0 := fun z => iL (Subgroup.relIndex_eq_zero_of_le_right (Lth_le L) z)
  have fiθ : ((Lth L).K.subgroupOf L.K).FiniteIndex := ⟨iθ⟩
  have fi0 : (K₀.subgroupOf (Lth L).K).FiniteIndex := ⟨i0⟩
  have n0 : (K₀.subgroupOf (Lth L).K).Normal := ⟨fun x hx g => hnorm g.1 (hθP g.2) x.1 hx⟩
  let k := ResidueField A
  have hκ' : ∀ c, κ (algebraMap A k c) = r (C c) := hκ
  obtain ⟨ak, ek, xk⟩ := act_at (S := k) hA K₀ P (ops k V' J₀ j ϖ) (ops_mem_cent Dt hG2 hC) (ops_comm Dt hG2 hC)
    (Level.triv k K₀) le_rfl Dt.le1 fun _ _ => rfl
  have hS' : SphVar ak V' j ϖ (fun w i => (w, i)) := fun w hw c => by
    obtain ⟨h1, h2, -⟩ := hSph w (fun e => hw (hVV e)) c
    refine ⟨h1, h2, fun i i1 i4 => ?_⟩
    have hg : Good V' (w, i) := ⟨hw, c, i1, i4⟩
    have e : ShrunkenLevelCoefficientChange.ops k V' J₀ j ϖ (w, i) = _ := if_pos hg
    show ak.op (X (w, i)) - _ ∈ _
    rw [xk, e, sub_self]
    exact Submodule.zero_mem _
  have hdie := hK l F k (Pl F × ℕ) J₀ ak V' j ϖ (fun w i => (w, i)) (rk κ V' y r) hB hU hLev hS' (genAt' hGen)
  set ψ := psi A V' y with hψ
  set 𝔪 : Ideal (MvPolynomial (Pl F × ℕ) A) := RingHom.ker (r.comp ψ.toRingHom) with h𝔪
  have hpr : 𝔪.IsPrime := RingHom.ker_isPrime _
  have hd : ∀ i ≤ n, LocalisationVanishes 𝔪 (coh a0 k (unitaryRationalToAdelic F) i) := fun i hi => by
    obtain ⟨t, ht, hkill⟩ := hdie i (hi.trans_lt hn)
    obtain ⟨t₀, rfl⟩ := MvPolynomial.map_surjective (algebraMap A k) (IsLocalRing.residue_surjective) t
    refine ⟨t₀, fun hm => ht ?_, fun x => kill_triv (unitaryRationalToAdelic F) _ t₀ (changeCoefficientRing_smul a0 ak (fun v => ?_) t₀) i hkill x⟩
    · rw [RingHom.mem_ker, rk_map hκ']
      exact hm
    · rw [xk, x0, ops_res hC (algebraMap A k), sub_self]
      exact zero_mem _
  have dL : LocalisationVanishes 𝔪 (coh aL Nm (unitaryRationalToAdelic F) n) := descent hL hD (unitaryRationalToAdelic F) L (Lth L) K₀ (Lth_le L) (Lth_normal L) fiθ
    (Lth_unit L fiθ) (Lth_chi L) h0θ n0 fi0 aL aθ aθ0 a0 (fun t => by rw [eL, eθ]) (fun t => by rw [eθ, eθ0])
    (fun t => by rw [eθ0, e0]) (fun t c => by rw [e0]; exact comm_op K₀ P o cA t (hθP c.2))
    (fun t c => by rw [eθ]; exact triv_ideal_le (Lth L) h0θ hχθ (comm_op K₀ P o cA t (hLK c.2))) (Lth_res L) Nm hArt hNoe 𝔪
    hpr n hd
  have hab : ∀ t, aL.op t - (actComp a ψ).op t ∈ L.ideal := (hA A _ (Pl F × ℕ) L).2.1 aL (actComp a ψ) fun x => by
    rw [eL]
    have e : polyOp o (X x : MvPolynomial (Pl F × ℕ) A) = o x := by
      obtain ⟨b, eb, xb⟩ := act_at hA K₀ P o cA mA L hK0L hLK hχ0
      rw [← eb, xb]
    rw [e]
    exact var_agree a V y Dt hVV hSph hK0L hχ0 x
  obtain ⟨e⟩ := (hA A _ (Pl F × ℕ) L).2.2.2.2 _ _ aL (actComp a ψ) (unitaryRationalToAdelic F) Nm n hab
  obtain ⟨t, ht, hkill⟩ := dies_of_injective e.symm.toLinearMap e.symm.injective dL
  exact ⟨ψ t, ht, fun x => kill_comp a ψ Nm (unitaryRationalToAdelic F) n t hkill x⟩

theorem diesLow (hV : MiddleDegreeVanishing.Van) (hG : MiddleDegreeVanishing.GenNe) (hD : ArithmeticGroupCohomology.CharacterDevissage) (hL : ArithmeticGroupCohomology.LevDesc) (hA : ArithmeticGroupCohomology.ActMk) (hG2 : ArithmeticGroupCohomology.LocGlob)
    (hC : ArithmeticGroupCohomology.LocComm) (hCo : MiddleDegreeVanishing.HeckeCoefficientChange) : ArithmeticGroupCohomology.DiesFiniteLengthLevel :=
  diesLow_of_dies_finiteField hD hL hA hG2 hC (MiddleDegreeVanishing.diesOverFiniteFieldOfVanishing_holds hV hG)
end ArithmeticGroupCohomology
end
end
section
open ArithmeticGroupCohomology MonoidAlgebra
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.HeckeOperatorTermSum
section
variable {S 𝒢 H T : Type} [CommRing S] [Group 𝒢] [Group H] [CommRing T] [Algebra S T]

theorem op_term {L : Level S 𝒢} (a : L.Act T) (c : S) (b : T) (o : MonoidAlgebra S 𝒢) (h : a.op b - o ∈ L.ideal) :
    a.op (algebraMap S T c * b) - single 1 c * o ∈ L.ideal := by
  have m := a.mul (algebraMap S T c) b
  have n : (a.op (algebraMap S T c) - algebraMap S _ c) * a.op b ∈ L.ideal := a.mem b _ (a.alg c)
  have p := L.ideal.mul_mem_left (algebraMap S (MonoidAlgebra S 𝒢) c) h
  have e : algebraMap S (MonoidAlgebra S 𝒢) c = single 1 c := rfl
  have := add_mem m (add_mem n p)
  rw [e] at this
  convert this using 1
  noncomm_ring

theorem op_sum {L : Level S 𝒢} (a : L.Act T) (s : Finset ℕ) (c : ℕ → S) (b : ℕ → T) (o : ℕ → MonoidAlgebra S 𝒢)
    (h : ∀ i ∈ s, a.op (b i) - o i ∈ L.ideal) :
    a.op (∑ i ∈ s, algebraMap S T (c i) * b i) - ∑ i ∈ s, single 1 (c i) * o i ∈ L.ideal := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using a.alg 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h1 := a.add (algebraMap S T (c i) * b i) (∑ i ∈ s, algebraMap S T (c i) * b i)
    have h2 := op_term a (c i) (b i) (o i) (h i (Finset.mem_insert_self i s))
    have h3 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have := add_mem h1 (add_mem h2 h3)
    convert this using 1
    abel

theorem dbl_coset (j : H →* 𝒢) (J : Subgroup H) {δ δ' : H} (h : δ⁻¹ * δ' ∈ J) : dbl S j J δ = dbl S j J δ' := by
  have e : ((δ : H) : H ⧸ J) = δ' := QuotientGroup.eq.2 h
  unfold dbl
  rw [e]

theorem dbl_one (K : Subgroup 𝒢) (j : H →* 𝒢) (J : Subgroup H) (hj : ∀ k ∈ J, j k ∈ K) :
    (1 : MonoidAlgebra S 𝒢) - dbl S j J 1 ∈ (Level.triv S K).ideal := by
  have e : MulAction.orbit J (((1 : H) : H ⧸ J)) = {((1 : H) : H ⧸ J)} := by
    ext x
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show (((k : H) * 1 : H) : H ⧸ J) = _
      rw [mul_one]
      exact QuotientGroup.eq.2 (by simp)
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  have ho : (((1 : H) : H ⧸ J)).out ∈ J := by
    simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : H) : H ⧸ J))
  unfold dbl
  rw [e, finsum_mem_singleton]
  have := MiddleDegreeVanishing.TrivialCharacterHeckeCosets.single_sub_mem (S := S) K 1 (hj _ ho)
  rwa [one_mul, ← MonoidAlgebra.one_def] at this

theorem op_t [Nontrivial S] (K : Subgroup 𝒢) (a : (Level.triv S K).Act T) (j : H →* 𝒢) (J : Subgroup H)
    (hj : ∀ k ∈ J, j k ∈ K) (c : ℕ → S) (b : ℕ → T) (δ δ' : ℕ → H) (h0 : b 0 = 1) (d0 : δ' 0 = 1)
    (hb : ∀ i, 1 ≤ i → i ≤ 4 → a.op (b i) - (Level.triv S K).hk j J (δ i) ∈ (Level.triv S K).ideal)
    (hd : ∀ i, 1 ≤ i → i ≤ 4 → (δ i)⁻¹ * δ' i ∈ J) :
    a.op (∑ i ∈ Finset.range 5, algebraMap S T (c i) * b i) -
      ∑ i ∈ Finset.range 5, single 1 (c i) * dbl S j J (δ' i) ∈ (Level.triv S K).ideal := by
  refine op_sum a _ c b _ fun i hi => ?_
  by_cases i0 : i = 0
  · subst i0
    rw [h0, d0]
    have h1 : a.op 1 - 1 ∈ (Level.triv S K).ideal := by simpa [MonoidAlgebra.one_def] using a.alg 1
    have := add_mem h1 (dbl_one (S := S) K j J hj)
    rwa [sub_add_sub_cancel] at this
  · have i1 : 1 ≤ i := Nat.pos_of_ne_zero i0
    have i4 : i ≤ 4 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [← dbl_coset j J (hd i i1 i4)]
    have := add_mem (hb i i1 i4) (MiddleDegreeVanishing.TrivialCharacterHeckeCosets.hk_sub_dbl_mem_ideal (S := S) K j J (δ i) hj)
    rwa [sub_add_sub_cancel] at this
end

section
open Matrix
variable {F : Type} [Field F] [NumberField F]

theorem diagonal_mem_integralGL_of_norm_eq_one {w : AdelicSymplecticBasics.Pl F} (x : (AdelicSymplecticBasics.Fv F w)ˣ) (h : ‖x.val‖ = 1) (i : ℕ) : diagPrefix x i ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := by
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩
  · show ‖Matrix.diagonal _ a b‖ ≤ 1
    by_cases e : a = b
    · subst e
      by_cases q : (a : ℕ) < i <;> simp [q, h]
    · simp [Matrix.diagonal_apply_ne _ e]
  · show ‖Matrix.diagonal _ a b‖ ≤ 1
    by_cases e : a = b
    · subst e
      by_cases q : (a : ℕ) < i <;> simp [q, h]
    · simp [Matrix.diagonal_apply_ne _ e]

theorem diagonalPowerOnSet_inv_mul_mem_integralGL {w : AdelicSymplecticBasics.Pl F} {ϖ ϖ' : (AdelicSymplecticBasics.Fv F w)ˣ} (h : ‖ϖ.val‖ = ‖ϖ'.val‖) (i : ℕ) :
    (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i))⁻¹ * diagPrefix ϖ' i ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := by
  have e : diagPrefix ϖ' i = TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i) * diagPrefix (ϖ⁻¹ * ϖ') i := by
    refine Units.ext ?_
    show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext r
    by_cases q : (r : ℕ) < i <;> simp [TameTaylorWilesSystems.firstS, q]
  rw [e, inv_mul_cancel_left]
  refine diagonal_mem_integralGL_of_norm_eq_one _ ?_ i
  have p0 : ‖ϖ.val‖ ≠ 0 := norm_ne_zero_iff.2 ϖ.ne_zero
  simp [← h, p0]
end
end ModularityOverCMFields.HeckeOperatorTermSum
end
end
section
open NumberField IsDedekindDomain AdelicSymplecticBasics SymplecticTransfer
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.HeckeOperatorTermSum
variable {F : Type} [Field F] [NumberField F]

theorem mul_aux {u : Pl F} {x y : Fv F u} {r : ℝ} (hx : ‖x - 1‖ ≤ r) (hy : ‖y - 1‖ ≤ r) (hr : r ≤ 1) :
    ‖x * y - 1‖ ≤ r := by
  have r0 : 0 ≤ r := (norm_nonneg _).trans hx
  have e : x * y - 1 = (x - 1) * (y - 1) + ((x - 1) + (y - 1)) := by ring
  rw [e]
  refine norm_add_le_of_le_local ?_ (norm_add_le_of_le_local hx hy)
  rw [norm_mul]
  calc ‖x - 1‖ * ‖y - 1‖ ≤ r * 1 := mul_le_mul hx (hy.trans hr) (norm_nonneg _) r0
    _ = r := mul_one r

def CongruentOneUnits (c : F) (hc : ∀ u : Pl F, ‖toV u c‖ ≤ 1) : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ where
  carrier := {x | ∀ u, ‖AutomorphicRepresentationsGL.ev u x.val - 1‖ ≤ ‖toV u c‖ ∧ ‖AutomorphicRepresentationsGL.ev u (x⁻¹).val - 1‖ ≤ ‖toV u c‖}
  one_mem' u := by simp
  mul_mem' {x y} ha hb u := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, map_mul]; exact mul_aux (ha u).1 (hb u).1 (hc u)
    · rw [_root_.mul_inv_rev, Units.val_mul, map_mul]; exact mul_aux (hb u).2 (ha u).2 (hc u)
  inv_mem' {x} h u := ⟨(h u).2, by simpa using (h u).1⟩

theorem isOpen_unitSubgroup_of_ne_zero (c : F) (hc : ∀ u : Pl F, ‖toV u c‖ ≤ 1) (h0 : c ≠ 0) : IsOpen (CongruentOneUnits c hc : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) := by
  have A : IsOpen {z : AutomorphicRepresentationsGL.FiniteAdeles₄ F | ∀ u, ‖AutomorphicRepresentationsGL.ev u z - 1‖ ≤ ‖toV u c‖} := by
    have e : {z : AutomorphicRepresentationsGL.FiniteAdeles₄ F | ∀ u, ‖AutomorphicRepresentationsGL.ev u z - 1‖ ≤ ‖toV u c‖} =
        (fun z => algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) c⁻¹ * (z - 1)) ⁻¹' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, AutomorphicRepresentationsGL.mem_integralFiniteAdeles, map_mul, map_sub, map_one,
        AutomorphicRepresentationsGL.ev_alg, norm_mul, map_inv₀, norm_inv]
      refine forall_congr' fun u => ?_
      have p : 0 < ‖toV u c‖ := norm_pos_iff.2 ((map_ne_zero _).2 h0)
      rw [inv_mul_le_iff₀ p, mul_one]
    rw [e]
    exact AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  have e : (CongruentOneUnits c hc : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) = (Units.val ⁻¹' {z : AutomorphicRepresentationsGL.FiniteAdeles₄ F | ∀ u, ‖AutomorphicRepresentationsGL.ev u z - 1‖ ≤ ‖toV u c‖}) ∩
      ((fun x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ => (x⁻¹).val) ⁻¹' {z : AutomorphicRepresentationsGL.FiniteAdeles₄ F | ∀ u, ‖AutomorphicRepresentationsGL.ev u z - 1‖ ≤ ‖toV u c‖}) := by
    ext x
    exact ⟨fun h => ⟨fun u => (h u).1, fun u => (h u).2⟩, fun h u => ⟨h.1 u, h.2 u⟩⟩
  rw [e]
  exact (A.preimage Units.continuous_val).inter (A.preimage Units.continuous_coe_inv)

theorem intOf {q : F} (h : ∀ v : Pl F, ‖toV v q‖ ≤ 1) : ∃ a : 𝓞 F, (a : F) = q :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one F q fun v => by
    have := h v
    rw [← mem_int_iff, HeightOneSpectrum.mem_adicCompletionIntegers] at this
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact this

theorem natNorm (u : Pl F) (n : ℕ) : ‖toV u (n : F)‖ ≤ 1 := by
  have := norm_toCompletion_integer_le_one (v := u) (n : 𝓞 F)
  simpa using this

theorem bad_fin (x : 𝓞 F) (hx : x ≠ 0) : {u : Pl F | x ∈ u.asIdeal}.Finite := by
  refine (Ideal.finite_factors (I := Ideal.span {x}) (by simpa using hx)).subset fun u hu => ?_
  exact Ideal.dvd_span_singleton.2 hu

theorem lev (V : Finset (Pl F)) (J : ∀ u : Pl F, Subgroup (GL (Fin 4) (Fv F u)))
    (hJ : ∀ u, IsOpen (J u : Set (GL (Fin 4) (Fv F u)))) :
    ∃ N : ℕ, 0 < N ∧ ∀ u ∈ V, ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 4),
      (∀ i j, ‖g.val i j - (1 : Matrix (Fin 4) (Fin 4) (Fv F u)) i j‖ ≤ ‖toV u (N : F)‖) → g ∈ J u := by
  classical
  choose m hm using fun u => SymplecticTransfer.exists_principalCongruenceSubgroupGL (v := u) (ι := Fin 4) ((hJ u).mem_nhds (one_mem (J u)))
  have hp : ∀ u : Pl F, 0 < Ideal.absNorm u.asIdeal := fun u =>
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 u.ne_bot)
  refine ⟨∏ u ∈ V, (Ideal.absNorm u.asIdeal) ^ (m u), Finset.prod_pos fun u _ => pow_pos (hp u) _,
    fun u hu g hg h => hm u g (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.2 ⟨hg, fun i j => (h i j).trans ?_⟩)⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun u : Pl F => (Ideal.absNorm u.asIdeal) ^ (m u)) hu
  rw [hc]
  push_cast
  rw [map_mul, map_pow, norm_mul, norm_pow]
  have h1 : ‖toV u ((Ideal.absNorm u.asIdeal : ℕ) : F)‖ ≤ (qv u)⁻¹ := by
    have := (norm_toCompletion_lt_one_iff₂ (v := u) ((Ideal.absNorm u.asIdeal : ℕ) : 𝓞 F)).2 (Ideal.absNorm_mem _)
    have := (norm_lt_one_iff (v := u) _).1 this
    simpa using this
  calc _ ≤ ((qv u)⁻¹) ^ m u * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _) (natNorm u c) (norm_nonneg _)
        (pow_nonneg (inv_nonneg.2 (residueCard_pos₃ u).le) _)
    _ = _ := mul_one _

end ModularityOverCMFields.HeckeOperatorTermSum
end
end
section
open NumberField IsDedekindDomain AdelicSymplecticBasics SymplecticTransfer
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.HeckeOperatorTermSum
variable {F : Type} [Field F] [NumberField F]

theorem ev_localIdele_self₂ (w : Pl F) (x : (Fv F w)ˣ) : AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x).2.val = x.val := AutomorphicRepresentationsGL.ev_update_self _ _ _
theorem ev_localIdele_of_ne₂ {u w : Pl F} (h : u ≠ w) (x : (Fv F w)ˣ) : AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x).2.val = 1 :=
  (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (map_one _)
theorem jIi_self (w : Pl F) (x : (Fv F w)ˣ) : AutomorphicRepresentationsGL.ev w ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x).2⁻¹).val = (x⁻¹).val := AutomorphicRepresentationsGL.ev_update_self _ _ _
theorem jIi_ne {u w : Pl F} (h : u ≠ w) (x : (Fv F w)ˣ) : AutomorphicRepresentationsGL.ev u ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x).2⁻¹).val = 1 :=
  (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (map_one _)

theorem norm_le_one_of_norm_sub_one_le₄ {u : Pl F} {x : Fv F u} (h : ‖x - 1‖ ≤ 1) : ‖x‖ ≤ 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e]
  exact norm_add_le_of_le_local h norm_one.le

theorem span_of {w : Pl F} {π : 𝓞 F} (hw : ‖toV w (π : F)‖ = (qv w)⁻¹)
    (ho : ∀ u : Pl F, u ≠ w → ‖toV u (π : F)‖ = 1) : Ideal.span {π} = w.asIdeal := by
  have q1 : (qv w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ w)
  have q0 : 0 < (qv w)⁻¹ := inv_pos.2 (residueCard_pos₃ w)
  have π0 : π ≠ 0 := by
    rintro rfl
    simp at hw
    exact (residueCard_pos₃ w).ne hw
  have nlt : π ∈ w.asIdeal := (norm_toCompletion_lt_one_iff₂ (v := w) π).1 (by rw [hw]; exact q1)
  obtain ⟨Jd, hJd⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 nlt)
  by_cases t : Jd = ⊤
  · rw [hJd, t, Ideal.mul_top]
  exfalso
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal Jd t
  have πm : π ∈ w.asIdeal * Jd := hJd ▸ Ideal.mem_span_singleton_self π
  have πJ : π ∈ Jd := (Ideal.mul_le_right : w.asIdeal * Jd ≤ Jd) πm
  have πM : π ∈ m := hJm πJ
  have m0 : m ≠ ⊥ := fun h0 => π0 (by rw [h0] at πM; exact (Ideal.mem_bot).1 πM)
  let u : Pl F := ⟨m, hm.isPrime, m0⟩
  by_cases e : u = w
  · have hJw : Jd ≤ w.asIdeal := by rw [← e]; exact hJm
    have π2 : π ∈ w.asIdeal * w.asIdeal := Ideal.mul_mono_right hJw πm
    have key : ∀ x ∈ w.asIdeal * w.asIdeal, ‖toV w ((x : 𝓞 F) : F)‖ ≤ (qv w)⁻¹ * (qv w)⁻¹ := fun x hx => by
      refine Submodule.mul_induction_on hx (fun p hp q hq => ?_) (fun p q hp hq => ?_)
      · have a1 := (norm_lt_one_iff (v := w) _).1 ((norm_toCompletion_lt_one_iff₂ (v := w) p).2 hp)
        have a2 := (norm_lt_one_iff (v := w) _).1 ((norm_toCompletion_lt_one_iff₂ (v := w) q).2 hq)
        simp only [smul_eq_mul, map_mul, norm_mul]
        exact mul_le_mul a1 a2 (norm_nonneg _) q0.le
      · simp only [map_add]
        exact norm_add_le_of_le_local hp hq
    have := key π π2
    rw [hw] at this
    nlinarith
  · have := (norm_toCompletion_lt_one_iff₂ (v := u) π).2 πM
    rw [ho u e] at this
    exact lt_irrefl _ this

theorem pi_of {c : F} (hc : ∀ u : Pl F, ‖toV u c‖ ≤ 1) (c0 : c ≠ 0) {w : Pl F} (hcw : ‖toV w c‖ = 1)
    {ϖ : (Fv F w)ˣ} (hϖ : ‖ϖ.val‖ = (qv w)⁻¹) (a : Fˣ) (h : ((AutomorphicRepresentationsGL.principalIdele₂ F a).2)⁻¹ * (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w ϖ).2 ∈ CongruentOneUnits c hc) :
    ∃ π : 𝓞 F, ‖toV w (π : F)‖ = (qv w)⁻¹ ∧ Ideal.span {π} = w.asIdeal ∧ ∃ y : 𝓞 F, (π : F) = 1 + c * y := by
  have a0 : ∀ u : Pl F, toV u (a : F) ≠ 0 := fun u => (map_ne_zero _).2 a.ne_zero
  have rv : ∀ u : Pl F, AutomorphicRepresentationsGL.ev u ((AutomorphicRepresentationsGL.principalIdele₂ F a).2).val = toV u (a : F) := fun u => rfl
  have ri : ∀ u : Pl F, AutomorphicRepresentationsGL.ev u (((AutomorphicRepresentationsGL.principalIdele₂ F a).2)⁻¹).val = (toV u (a : F))⁻¹ := fun u => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← rv, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hA : ∀ u, ‖(toV u (a : F))⁻¹ * AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w ϖ).2.val - 1‖ ≤ ‖toV u c‖ := fun u => by
    have := (h u).1
    rwa [Units.val_mul, map_mul, ri] at this
  have hB : ∀ u, ‖AutomorphicRepresentationsGL.ev u ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w ϖ).2⁻¹).val * toV u (a : F) - 1‖ ≤ ‖toV u c‖ := fun u => by
    have := (h u).2
    rwa [_root_.mul_inv_rev, inv_inv, Units.val_mul, map_mul, rv] at this
  have hne : ∀ u : Pl F, u ≠ w → ‖toV u (a : F) - 1‖ ≤ ‖toV u c‖ := fun u e => by
    have := hB u
    rwa [jIi_ne e, one_mul] at this
  have n1 : ∀ u : Pl F, u ≠ w → ‖toV u (a : F)‖ = 1 := fun u e => by
    refine le_antisymm (norm_le_one_of_norm_sub_one_le₄ ((hne u e).trans (hc u))) ?_
    have := hA u
    rw [ev_localIdele_of_ne₂ e, mul_one] at this
    have := norm_le_one_of_norm_sub_one_le₄ (this.trans (hc u))
    rw [norm_inv] at this
    exact (inv_le_one₀ (norm_pos_iff.2 (a0 u))).1 this
  have p0 : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  have nw : ‖toV w (a : F)‖ = ‖ϖ.val‖ := by
    have b1 := norm_le_one_of_norm_sub_one_le₄ ((hB w).trans (hc w))
    have b2 := norm_le_one_of_norm_sub_one_le₄ ((hA w).trans (hc w))
    rw [jIi_self, norm_mul, Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ p0, mul_one] at b1
    rw [ev_localIdele_self₂, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (a0 w)), mul_one] at b2
    exact le_antisymm b1 b2
  have nq : ‖toV w (a : F)‖ = (qv w)⁻¹ := nw.trans hϖ
  have q1 : (qv w)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ w)).le
  obtain ⟨π, hπ⟩ := intOf (q := (a : F)) fun u => by
    by_cases e : u = w
    · subst e; rw [nq]; exact q1
    · exact (n1 u e).le
  refine ⟨π, by rw [hπ, nq], span_of (by rw [hπ, nq]) (fun u e => by rw [hπ, n1 u e]), ?_⟩
  obtain ⟨y, hy⟩ := intOf (q := ((a : F) - 1) / c) fun u => by
    rw [map_div₀, map_sub, map_one, norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    by_cases e : u = w
    · subst e
      rw [hcw]
      exact norm_sub_le_of_le_local (by rw [nq]; exact q1) norm_one.le
    · exact hne u e
  refine ⟨y, ?_⟩
  rw [hy, hπ]
  field_simp
  ring

end ModularityOverCMFields.HeckeOperatorTermSum
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open TameTaylorWilesSystems (Fv)
open scoped Classical
open AdelicSymplecticBasics (toV)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.HeckeOperatorTermSum

theorem r_t {l : ℕ} [Fact l.Prime] {I k : Type} [Field k] (y : ℕ → I) (r : MvPolynomial I k →+* kl l) (q : ℕ) :
    r (∑ i ∈ Finset.range 5, algebraMap k (MvPolynomial I k) ((-1) ^ i * (q : k) ^ (i * (i - 1) / 2)) *
      (if 1 ≤ i ∧ i ≤ 4 then X (y i) else 1)) = (UnitarySimilitudeShimura.hpoly 4 q (ArithmeticGroupCohomology.systemSequenceOfVariables y r)).eval 1 := by
  simp only [UnitarySimilitudeShimura.hpoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial, one_pow, mul_one, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : r (algebraMap k (MvPolynomial I k) ((-1) ^ i)) * r (algebraMap k (MvPolynomial I k) ((q : k) ^ (i * (i - 1) / 2))) =
      (-1) ^ i * (q : kl l) ^ (i * (i - 1) / 2) := by
    simp [MvPolynomial.algebraMap_eq]
  rw [e]
  unfold ArithmeticGroupCohomology.systemSequenceOfVariables
  split_ifs <;> simp

section
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem diagI0 {w : AdelicSymplecticBasics.Pl F} (x : (Fv w)ˣ) : ArithmeticGroupCohomology.diagPrefix x 0 = 1 := Units.ext (by
  show Matrix.diagonal _ = 1
  simp)

theorem data (l : ℕ) (l0 : l ≠ 0) (K : Subgroup (ArithmeticGroupCohomology.UUa F)) (V : Finset (AdelicSymplecticBasics.Pl F)) (J : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (GL (Fin 4) (Fv w)))
    (hJ : ArithmeticGroupCohomology.IsLev J) (hJV : ∀ w ∉ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (hJK : ArithmeticGroupCohomology.unitaryProductLevel₃ J ≤ K) (ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (Fv w)ˣ)
    (P : AdelicSymplecticBasics.Pl F → Prop) (hN : ∀ (U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (Z : Finset (AdelicSymplecticBasics.Pl F)), IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) → ∃ w ∉ V ∪ Z,
      cP (E := F) w ≠ w ∧ (∃ a : Fˣ, ((AutomorphicRepresentationsGL.principalIdele₂ F a).2)⁻¹ * (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (ϖ w)).2 ∈ U) ∧ P w)
    (hU : ∀ w ∉ V, cP (E := F) w ≠ w → TameTaylorWilesSystems.Unif (ϖ w)) :
    ∃ (w : AdelicSymplecticBasics.Pl F) (N : ℕ) (π y' : 𝓞 F), w ∉ V ∧ cP (E := F) w ∉ V ∧ cP (E := F) w ≠ w ∧ P w ∧
      ‖(ϖ w).val‖ = (SymplecticTransfer.qv w)⁻¹ ∧ ‖toV w (π : F)‖ = (SymplecticTransfer.qv w)⁻¹ ∧ Ideal.span {π} = w.asIdeal ∧
      π = 1 + (l : 𝓞 F) * (N : 𝓞 F) * y' ∧
      ∀ g ∈ ArithmeticGroupCohomology.unitaryProductLevel₃ (fun u => SymplecticTransfer.IntegralGLSubgroup u (Fin 4)), (∀ u i j, ‖(ArithmeticGroupCohomology.unitaryComponent u g).val i j - (1 : Matrix (Fin 4) (Fin 4) (Fv u)) i j‖ ≤
        ‖toV u (N : F)‖) → g ∈ K := by
  classical
  obtain ⟨N, N0, hN1⟩ := lev V J (fun u => (hJ.1 u).1)
  have hc : ∀ u : AdelicSymplecticBasics.Pl F, ‖toV u (((l * N : ℕ)) : F)‖ ≤ 1 := fun u => natNorm u _
  have c0 : (((l * N : ℕ)) : F) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero l0 N0.ne')
  have hint : (((l * N : ℕ)) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero l0 N0.ne')
  obtain ⟨w, hwZ, hcw, ⟨a0, ha⟩, hP⟩ := hN (CongruentOneUnits _ hc)
    ((bad_fin _ hint).toFinset ∪ V.image (fun u => cP (E := F) u)) (isOpen_unitSubgroup_of_ne_zero _ hc c0)
  have hwV : w ∉ V := fun h => hwZ (Finset.mem_union_left _ h)
  have hwb : (((l * N : ℕ)) : 𝓞 F) ∉ w.asIdeal := fun h =>
    hwZ (Finset.mem_union_right _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 h)))
  have hwc : cP (E := F) w ∉ V := fun h =>
    hwZ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, UnitaryLift.conjPlace_conjPlace₆ w⟩)))
  have nu : ‖(ϖ w).val‖ = (SymplecticTransfer.qv w)⁻¹ := by
    rw [SymplecticTransfer.norm_of_val w (hU w hwV hcw), zpow_neg_one]
  have ncw : ‖toV w (((l * N : ℕ)) : F)‖ = 1 := le_antisymm (hc w) (not_lt.1 fun h =>
    hwb ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) _).1 (by simpa using h)))
  obtain ⟨π, nπ, hsp, y', hy⟩ := pi_of hc c0 ncw nu a0 ha
  refine ⟨w, N, π, y', hwV, hwc, hcw, hP, nu, nπ, hsp, RingOfIntegers.ext ?_, fun g hg h => hJK ?_⟩
  · rw [hy]
    push_cast
    rfl
  · refine Subgroup.mem_iInf.2 fun u => Subgroup.mem_comap.2 ?_
    have gu : ArithmeticGroupCohomology.unitaryComponent u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 4) := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hg u)
    by_cases hu : u ∈ V
    · exact hN1 u hu _ gu (h u)
    · rw [hJV u hu]
      exact gu

theorem fin (hL4 : ArithmeticGroupCohomology.L4) (k I : Type) [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [CharP k l] (K : Subgroup (ArithmeticGroupCohomology.UUa F))
    (a : (ArithmeticGroupCohomology.Level.triv k K).Act (MvPolynomial I k)) (w : AdelicSymplecticBasics.Pl F) (jw : TameTaylorWilesSystems.Gv w 4 →* ArithmeticGroupCohomology.UUa F) (π y' : 𝓞 F) (N : ℕ)
    (ϖ : (Fv w)ˣ) (y : ℕ → I) (hcw : cP (E := F) w ≠ w) (hloc : ArithmeticGroupCohomology.IsUnitaryLocalEmbedding w jw)
    (hKle : K ≤ ArithmeticGroupCohomology.unitaryProductLevel₃ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)))
    (hlev : ∀ g ∈ ArithmeticGroupCohomology.unitaryProductLevel₃ (fun u => SymplecticTransfer.IntegralGLSubgroup u (Fin 4)), (∀ u i j, ‖(ArithmeticGroupCohomology.unitaryComponent u g).val i j - (1 : Matrix (Fin 4) (Fin 4) (Fv u)) i j‖ ≤
        ‖toV u (N : F)‖) → g ∈ K)
    (jJ : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4), jw x ∈ K) (hsp : Ideal.span {π} = w.asIdeal)
    (nu : ‖ϖ.val‖ = (SymplecticTransfer.qv w)⁻¹) (nπ : ‖toV w (π : F)‖ = (SymplecticTransfer.qv w)⁻¹) (hy : π = 1 + (l : 𝓞 F) * (N : 𝓞 F) * y')
    (hq : ((Ideal.absNorm w.asIdeal : ℕ) : k) = 1) (hK : TameTaylorWilesSystems.Kx w 4 = SymplecticTransfer.IntegralGLSubgroup w (Fin 4))
    (hop : ∀ i, 1 ≤ i → i ≤ 4 → a.op (X (y i)) - (ArithmeticGroupCohomology.Level.triv k K).hk jw (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i)) ∈ (ArithmeticGroupCohomology.Level.triv k K).ideal) :
    ∀ R ∈ ({ArithmeticGroupCohomology.klingen F, ArithmeticGroupCohomology.borelU F} : Set (Subgroup (ArithmeticGroupCohomology.UUq F))), ∀ n, ∃ e : ℕ,
      ∀ x : groupCohomology (Rep.res R.subtype (ArithmeticGroupCohomology.coef a k (ArithmeticGroupCohomology.unitaryRationalToAdelic F))) n,
      ((∑ i ∈ Finset.range 5, algebraMap k (MvPolynomial I k) ((-1) ^ i * ((Ideal.absNorm w.asIdeal : ℕ) : k) ^ (i * (i - 1) / 2)) *
      (if 1 ≤ i ∧ i ≤ 4 then X (y i) else 1)) ^ e) • x = 0 := by
  obtain ⟨ϖ', hϖ'⟩ : ∃ ϖ' : (Fv w)ˣ, ϖ'.val = toV w (π : F) := ⟨Units.mk0 (toV w (π : F)) (fun h => by
    rw [h, norm_zero] at nπ
    exact (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)).ne nπ), rfl⟩
  have nϖ : ‖ϖ.val‖ = ‖ϖ'.val‖ := by rw [nu, hϖ', nπ]
  have hj : ∀ x ∈ TameTaylorWilesSystems.Kx w 4, jw x ∈ K := by rw [hK]; exact jJ
  have h0 : (if 1 ≤ 0 ∧ 0 ≤ 4 then X (y 0) else 1 : MvPolynomial I k) = 1 := by simp
  have hb : ∀ i, 1 ≤ i → i ≤ 4 → a.op (if 1 ≤ i ∧ i ≤ 4 then X (y i) else 1) -
      (ArithmeticGroupCohomology.Level.triv k K).hk jw (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i)) ∈ (ArithmeticGroupCohomology.Level.triv k K).ideal := fun i i1 i4 => by
    rw [if_pos ⟨i1, i4⟩]
    exact hop i i1 i4
  have hd : ∀ i, 1 ≤ i → i ≤ 4 → (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i))⁻¹ * ArithmeticGroupCohomology.diagPrefix ϖ' i ∈ TameTaylorWilesSystems.Kx w 4 := fun i _ _ => by
    rw [hK]
    exact diagonalPowerOnSet_inv_mul_mem_integralGL nϖ i
  have hop' := op_t K a jw (TameTaylorWilesSystems.Kx w 4) hj
    (fun i => (-1 : k) ^ i * ((Ideal.absNorm w.asIdeal : ℕ) : k) ^ (i * (i - 1) / 2))
    (fun i => if 1 ≤ i ∧ i ≤ 4 then X (y i) else 1)
    (fun i => TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i)) (fun i => ArithmeticGroupCohomology.diagPrefix ϖ' i) h0 (diagI0 ϖ') hb hd
  rw [hK] at hop'
  intro R hR n
  exact hL4 F k (MvPolynomial I k) l K a _ w jw π (N : 𝓞 F) ϖ' hcw hloc hKle
    (fun g hg h => hlev g hg fun u i j => by
      have e : ((N : 𝓞 F) : F) = (N : F) := by simp
      have := Valued.toNormedField.norm_le_iff.2 (h u i j)
      rw [e] at this
      exact this)
    jJ (fun g hg => K.mul_mem hg (K.inv_mem (jJ _ (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 (hKle hg) w)))))
    (by simp) hsp hϖ' ⟨y', hy⟩ hq hop' R hR n
end
end ModularityOverCMFields.HeckeOperatorTermSum

open ModularityOverCMFields.HeckeOperatorTermSum in
theorem ArithmeticGroupCohomology.strDies (hL4 : ArithmeticGroupCohomology.L4) : ArithmeticGroupCohomology.KlingenBorelStrataDie := by
  intro l _ F _ _ k _ _ _ K V I a j ϖ y r hO hS hN R hR n
  obtain ⟨hKle, J, hJ, hJV, hJK⟩ := hO
  have hJK' : ArithmeticGroupCohomology.unitaryProductLevel₃ J ≤ K := fun g hg => (hJK g hg).1
  obtain ⟨w, N, π, y', hwV, hwc, hcw, ⟨hq, hne⟩, nu, nπ, hsp, hy, hlev⟩ := data l (Fact.out : l.Prime).ne_zero K V J hJ hJV hJK' ϖ
    (fun w => LocalGlobalTorsion.qw w ≡ 1 [MOD l] ∧ (UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) (ArithmeticGroupCohomology.systemSequenceOfVariables (y w) r)).eval 1 ≠ 0)
    (fun U Z hU => by
      obtain ⟨w, h1, h2, h3, h4, h5⟩ := hN U Z hU
      exact ⟨w, h1, h2, h3, h4, h5⟩)
    (fun w h1 h2 => (hS w h1 h2).2.1)
  obtain ⟨hloc, -, hop⟩ := hS w hwV hcw
  have rt := r_t (y w) r (Ideal.absNorm w.asIdeal)
  obtain ⟨e, he⟩ := fin hL4 k I l K a w (j w) π y' N (ϖ w) (y w) hcw hloc hKle hlev
    (fun x hx => hJK' (MiddleDegreeVanishing.SphericalDoubleCosets.loc_mem hloc (hJV w hwV) (hJV _ hwc) hx)) hsp nu nπ hy
    (by simpa using (CharP.natCast_eq_natCast k l).2 hq) TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃ hop R hR n
  exact ⟨_, by rw [RingHom.mem_ker, map_pow, rt]; exact pow_ne_zero _ hne, he⟩

end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham
open ArithmeticGroupCohomology ArithmeticGroupCohomology.ShrunkenLevelCoefficientChange

theorem lowDegreeVanishingCMField_of (hD : ArithmeticGroupCohomology.CharacterDevissage) (hL : ArithmeticGroupCohomology.LevDesc) (hA : ArithmeticGroupCohomology.ActMk) (hG2 : ArithmeticGroupCohomology.LocGlob) (hC : ArithmeticGroupCohomology.LocComm) (hK : MiddleDegreeVanishing.DiesOverFiniteField) : LowDegreeVanishingCMField := by
  classical
  refine ⟨0, ?_⟩
  intro l _ F _ _ E A I _ _ L a V j ϖ y r Nm _ _ hB hU5 hU hLr fd hFin hOp hSph hGen hr hArt hNoe n hn
  obtain ⟨hloc, hfin, -⟩ := hFin
  have hkap := res_facts E A fd hfin (r.comp C) hr
  obtain ⟨κ, hκ, hkf, hkc⟩ := hkap
  obtain ⟨hLK, J'', hJ'', hoff, hχ⟩ := hOp
  obtain ⟨J₀, hLev, hle, hoff0, hnorm, hidx⟩ := shrink V J'' hJ'' hoff
  set V' : Finset (Pl F) := V ∪ V.image cP with hV'
  have hVV : V ⊆ V' := Finset.subset_union_left
  have hcl : ∀ w, w ∉ V' → cP w ∉ V' := fun w h e => h (by
    rcases Finset.mem_union.1 e with e | e
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, e, UnitaryLift.conjPlace_conjPlace₆ w⟩)
    · obtain ⟨u, hu, hc⟩ := Finset.mem_image.1 e
      have : u = w := by
        have := congrArg cP hc
        rwa [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this
      exact hVV (this ▸ hu))
  set K₀ := unitaryProductLevel₃ J₀ with hK₀
  set P := unitaryProductLevel₃ (fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) with hP
  have hK0'' : K₀ ≤ unitaryProductLevel₃ J'' := iInf_mono fun w => Subgroup.comap_mono (hle w)
  have hK0L : K₀ ≤ L.K := fun x hx => (hχ x (hK0'' hx)).1
  have hχ0 : ∀ k (hk : k ∈ K₀), L.χ ⟨k, hK0L hk⟩ = 1 := fun k hk => (hχ k (hK0'' hk)).2
  have Dt : Dat V' J₀ j := ⟨hcl, fun w h => hoff0 w fun e => h (hVV e), fun w => (hLev.1 w).2,
    fun w h c => (hSph w (fun e => h (hVV e)) c).1⟩
  set o := ops A V' J₀ j ϖ with ho
  have cA : ∀ x, o x ∈ heckeCentraliser (S := A) K₀ P := ops_mem_cent Dt hG2 hC
  have mA : ∀ x x', o x * o x' - o x' * o x ∈ (Level.triv A K₀).ideal := ops_comm Dt hG2 hC
  have h0θ : K₀ ≤ (Lth L).K := le_Lth L hK0L hχ0
  have hθP : (Lth L).K ≤ P := (Lth_le L).trans hLK
  have hχθ : ∀ k (hk : k ∈ K₀), (Lth L).χ ⟨k, h0θ hk⟩ = 1 := fun k hk => Units.ext (by
    rw [Lth_chi]
    exact congrArg Units.val (hχ0 k hk))
  obtain ⟨aL, eL, -⟩ := act_at hA K₀ P o cA mA L hK0L hLK hχ0
  obtain ⟨aθ, eθ, -⟩ := act_at hA K₀ P o cA mA (Lth L) h0θ hθP hχθ
  obtain ⟨aθ0, eθ0, -⟩ := act_at hA K₀ P o cA mA (Level.triv A (Lth L).K) h0θ hθP fun _ _ => rfl
  obtain ⟨a0, e0, x0⟩ := act_at hA K₀ P o cA mA (Level.triv A K₀) le_rfl Dt.le1 fun _ _ => rfl
  have iL : K₀.relIndex L.K ≠ 0 := fun z => hidx (Subgroup.relIndex_eq_zero_of_le_right hLK z)
  have iθ : (Lth L).K.relIndex L.K ≠ 0 := fun z => iL (Subgroup.relIndex_eq_zero_of_le_left h0θ z)
  have i0 : K₀.relIndex (Lth L).K ≠ 0 := fun z => iL (Subgroup.relIndex_eq_zero_of_le_right (Lth_le L) z)
  have fiθ : ((Lth L).K.subgroupOf L.K).FiniteIndex := ⟨iθ⟩
  have fi0 : (K₀.subgroupOf (Lth L).K).FiniteIndex := ⟨i0⟩
  have n0 : (K₀.subgroupOf (Lth L).K).Normal := ⟨fun x hx g => hnorm g.1 (hθP g.2) x.1 hx⟩
  let k := ResidueField A
  have hκ' : ∀ c, κ (algebraMap A k c) = r (C c) := hκ
  obtain ⟨ak, ek, xk⟩ := act_at (S := k) hA K₀ P (ops k V' J₀ j ϖ) (ops_mem_cent Dt hG2 hC) (ops_comm Dt hG2 hC)
    (Level.triv k K₀) le_rfl Dt.le1 fun _ _ => rfl
  have hS' : SphVar ak V' j ϖ (fun w i => (w, i)) := fun w hw c => by
    obtain ⟨h1, h2, -⟩ := hSph w (fun e => hw (hVV e)) c
    refine ⟨h1, h2, fun i i1 i4 => ?_⟩
    have hg : Good V' (w, i) := ⟨hw, c, i1, i4⟩
    have e : ShrunkenLevelCoefficientChange.ops k V' J₀ j ϖ (w, i) = _ := if_pos hg
    show ak.op (X (w, i)) - _ ∈ _
    rw [xk, e, sub_self]
    exact Submodule.zero_mem _
  have hdie := hK l F k (Pl F × ℕ) J₀ ak V' j ϖ (fun w i => (w, i)) (rk κ V' y r) hB hU hLev hS' (genAt' hGen)
  set ψ := psi A V' y with hψ
  set 𝔪 : Ideal (MvPolynomial (Pl F × ℕ) A) := RingHom.ker (r.comp ψ.toRingHom) with h𝔪
  have hpr : 𝔪.IsPrime := RingHom.ker_isPrime _
  have hd : ∀ i ≤ n, LocalisationVanishes 𝔪 (coh a0 k (unitaryRationalToAdelic F) i) := fun i hi => by
    obtain ⟨t, ht, hkill⟩ := hdie i (hi.trans_lt hn)
    obtain ⟨t₀, rfl⟩ := MvPolynomial.map_surjective (algebraMap A k) (IsLocalRing.residue_surjective) t
    refine ⟨t₀, fun hm => ht ?_, fun x => kill_triv (unitaryRationalToAdelic F) _ t₀ (changeCoefficientRing_smul a0 ak (fun v => ?_) t₀) i hkill x⟩
    · rw [RingHom.mem_ker, rk_map hκ']
      exact hm
    · rw [xk, x0, ops_res hC (algebraMap A k), sub_self]
      exact zero_mem _
  have dL : LocalisationVanishes 𝔪 (coh aL Nm (unitaryRationalToAdelic F) n) := descent hL hD (unitaryRationalToAdelic F) L (Lth L) K₀ (Lth_le L) (Lth_normal L) fiθ
    (Lth_unit L fiθ) (Lth_chi L) h0θ n0 fi0 aL aθ aθ0 a0 (fun t => by rw [eL, eθ]) (fun t => by rw [eθ, eθ0])
    (fun t => by rw [eθ0, e0]) (fun t c => by rw [e0]; exact comm_op K₀ P o cA t (hθP c.2))
    (fun t c => by rw [eθ]; exact triv_ideal_le (Lth L) h0θ hχθ (comm_op K₀ P o cA t (hLK c.2))) (Lth_res L) Nm hArt hNoe 𝔪
    hpr n hd
  have hab : ∀ t, aL.op t - (actComp a ψ).op t ∈ L.ideal := (hA A _ (Pl F × ℕ) L).2.1 aL (actComp a ψ) fun x => by
    rw [eL]
    have e : polyOp o (X x : MvPolynomial (Pl F × ℕ) A) = o x := by
      obtain ⟨b, eb, xb⟩ := act_at hA K₀ P o cA mA L hK0L hLK hχ0
      rw [← eb, xb]
    rw [e]
    exact var_agree a V y Dt hVV hSph hK0L hχ0 x
  obtain ⟨e⟩ := (hA A _ (Pl F × ℕ) L).2.2.2.2 _ _ aL (actComp a ψ) (unitaryRationalToAdelic F) Nm n hab
  obtain ⟨t, ht, hkill⟩ := dies_of_injective e.symm.toLinearMap e.symm.injective dL
  exact ⟨ψ t, ht, fun x => kill_comp a ψ Nm (unitaryRationalToAdelic F) n t hkill x⟩

end LocallySymmetricDeRham
end
end
