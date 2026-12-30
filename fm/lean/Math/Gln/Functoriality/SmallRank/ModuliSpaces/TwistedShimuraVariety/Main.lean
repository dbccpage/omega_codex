import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.Model
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.AdelicIdempotents
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.GoodPlaces
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.ConstantTerm
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.GaloisInvariantQuotient
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.Correspondences
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.FrobeniusSymmetricTensors
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.SplitPlaces
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.ForgetfulMapEtale
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IgusaSpecialFibre
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.HeckeMapsAndModels
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HasseInvariant
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.KernelOrderDegree
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.Smoothness
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IsogenyKernelCount
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IsogenyReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.FiniteAlgebras
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.DrinfeldHomomorphism
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.ActionOnTriples
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.LocalData
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.PeriodMap
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.Tower
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.Uniformisation
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.FiniteCoverings
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ThetaFunctionAlgebra
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.HolomorphicIntegrals
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Purity
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.LiftUniqueness
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.LiftExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IgusaTangentSpace
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.Main
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.GenericSmoothness
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.CanonicalLifts
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.PELOrderCentre
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELOrderCentre
export _root_.UnitaryShimuraModels.PELOrderCentre (mem_pow_of_mul not_mem_pow_all)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}

theorem central (b : Br (B := B) D C E₀ φ₀) (o : D.O) (x : k) (h : (b.eO o).unop = algebraMap k B x) :
    o ∈ Subring.center D.O := by
  rw [Subring.mem_center_iff]
  intro g
  apply b.twistedIntegersEquivInjective
  apply MulOpposite.unop_injective
  simp only [map_mul, MulOpposite.unop_mul, h]
  exact Algebra.commutes _ _

theorem exists_mul (b : Br (B := B) D C E₀ φ₀) (x : 𝓞 k) :
    ∃ (n : ℕ) (z : D.Z), 0 < n ∧ D.τ z = (n : 𝓞 k) * x := by
  obtain ⟨n, o, hn, h⟩ := b.orderEmbedding_span (algebraMap k B (x : k))
  have e : (b.eO o).unop = algebraMap k B ((n : k) * (x : k)) := by
    rw [← h, map_mul, map_natCast, nsmul_eq_mul]
  have hc := central b o _ e
  refine ⟨n, ⟨o, hc⟩, hn, ?_⟩
  have h2 := b.orderEmbedding_center ⟨o, hc⟩
  rw [show (((⟨o, hc⟩ : D.Z)) : D.O) = o from rfl, e] at h2
  apply RingOfIntegers.ext
  have := (algebraMap k B).injective h2
  rw [← this]
  simp

theorem exists_c (b : Br (B := B) D C E₀ φ₀) :
    ∃ c : ℕ, 0 < c ∧ ∀ x : 𝓞 k, ∃ z : D.Z, D.τ z = (c : 𝓞 k) * x := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ (𝓞 k)).FG)
  choose n z hn hz using exists_mul (D := D) b
  refine ⟨∏ f ∈ s, n f, Finset.prod_pos fun f _ => hn f, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℤ (s : Set (𝓞 k)) := hs ▸ trivial
  induction hx using Submodule.span_induction with
  | mem f hf =>
    have e : ∏ g ∈ s, n g = (∏ g ∈ s.erase f, n g) * n f := (Finset.prod_erase_mul _ _ hf).symm
    refine ⟨((∏ g ∈ s.erase f, n g : ℕ) : D.Z) * z f, ?_⟩
    rw [map_mul, hz, e, map_natCast]
    push_cast
    ring
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨a', ha'⟩ := hy
    exact ⟨a + a', by rw [map_add, ha, ha', mul_add]⟩
  | smul t x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨t • a, by rw [map_zsmul, ha, mul_smul_comm]⟩



end TwistedShimuraGeometry.PELOrderCentre
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELOrderCentre
open _root_.UnitaryShimuraModels.PELOrderCentre hiding central exists_c exists_mul

theorem otherPlacesAvoidTwist_holds : OtherPlacesAvoidTwist := by
  intro k E₀ _ _ B _ _ _ _ _ C φ₀ D b w l u hpu huw hb
  obtain ⟨c, hc0, hc⟩ := exists_c b
  obtain ⟨x, hxw, hxu⟩ : ∃ x ∈ w.asIdeal, x ∉ u.asIdeal := by
    by_contra h
    push Not at h
    exact huw (HeightOneSpectrum.ext (w.isMaximal.eq_of_le u.isPrime.ne_top h)).symm
  refine not_mem_pow_all (u := u) (c := (c : 𝓞 k)) (by exact_mod_cast hc0.ne') fun n => ?_
  obtain ⟨z, hz⟩ := hc (x ^ n)
  have h1 : D.τ z ∈ w.asIdeal ^ n := hz ▸ Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hxw n)
  obtain ⟨z₁, z₂, h2⟩ := (l.τ_pow n z).1 h1
  refine mem_pow_of_mul hxu ?_
  rw [← hz, h2, map_add, map_mul, map_mul, map_pow, map_pow, map_natCast]
  exact add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hb n))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpu n))

end TwistedShimuraGeometry.Bd

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.PELOrderCentre
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELOrderCentre
export _root_.UnitaryShimuraModels.PELOrderCentre (tau_pi tau_pi')
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}


theorem cc_tau (b : Br (B := B) D C E₀ φ₀) {z z' : D.Z} (h : star (z : D.O) = z') :
    D.τ z' = UnitarySimilitudeShimura.AdelicSimilitudeGroup.cc (D.τ z) := by
  have e := b.orderEquiv_star (z : D.O)
  rw [h, b.orderEmbedding_center, b.orderEmbedding_center, ← algebraMap_star_comm] at e
  apply RingOfIntegers.ext
  exact (algebraMap k B).injective e

end TwistedShimuraGeometry.PELOrderCentre
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELOrderCentre
open _root_.UnitaryShimuraModels.PELOrderCentre hiding cc_tau central exists_c exists_mul

theorem oppositePlacesDescription_holds : OppositePlacesDescription := by
  intro k E₀ _ _ B _ _ _ _ _ C φ₀ D b w l hB hs
  obtain ⟨-, -, -, -, -, -, -, -, n, m, hn, hm, -, hpn, hpm, hst⟩ := locAlg_holds k D w l
  have e1 : D.τ l.π * D.τ l.π' = (n : 𝓞 k) := by rw [← map_mul, hn, map_intCast]
  have e2 : D.τ l.π + D.τ l.π' = (m : 𝓞 k) := by rw [← map_add, hm, map_intCast]
  have h1 : D.τ l.π ∈ w.asIdeal := by rw [tau_pi]; exact l.r_mem
  have h2 : D.τ l.π' ∉ w.asIdeal := fun h => l.dis_notMem (by
    have : D.dis = D.τ l.π - D.τ l.π' := by rw [tau_pi, tau_pi', Dat.dis]; ring
    rw [this]; exact sub_mem h1 h)
  have h3 : ∀ u : Pl k, (l.p : 𝓞 k) ∈ u.asIdeal → (D.τ l.π ∈ u.asIdeal ↔ D.τ l.π' ∉ u.asIdeal) := by
    intro u hpu
    have nmem : (n : 𝓞 k) ∈ u.asIdeal := (UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff l.prime hpu n).2 hpn
    have mnot : (m : 𝓞 k) ∉ u.asIdeal := fun h => hpm ((UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff l.prime hpu m).1 h)
    refine ⟨fun a c => mnot (e2 ▸ add_mem a c), fun h => ?_⟩
    exact (u.isPrime.mem_or_mem (e1 ▸ nmem)).resolve_right h
  have hE : (((D.τ l.π : 𝓞 k) : k) : Qb) ∈ E₀ := by
    have : (((D.τ l.π : 𝓞 k) : k) : Qb) = ((D.τ D.a : k) : Qb) - (l.r : Qb) := by
      rw [tau_pi]; simp
    rw [this]
    exact sub_mem b.a_mem (intCast_mem E₀ l.r)
  have back : ∀ u : Pl k, (l.p : 𝓞 k) ∈ u.asIdeal → D.τ l.π' ∈ u.asIdeal → TwistedShimuraCohomology.Opp E₀ w u :=
    fun u hpu h => ⟨⟨l.p, l.prime, l.p_mem, hpu⟩, D.τ l.π, h1, hE, fun a => (h3 u hpu).1 a h⟩
  refine ⟨h1, h2, h3, fun u => ⟨fun hO => ?_, fun h => back u h.1 h.2⟩⟩
  obtain ⟨⟨q, hq, hqw, hqu⟩, -⟩ := id hO
  have hqp : l.p = q := by
    have : ((q : ℤ) : 𝓞 k) ∈ w.asIdeal := by simpa using hqw
    have := (UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff l.prime l.p_mem (q : ℤ)).1 this
    exact (Nat.prime_dvd_prime_iff_eq l.prime hq).1 (Int.natCast_dvd_natCast.1 this)
  have hpu : (l.p : 𝓞 k) ∈ u.asIdeal := hqp ▸ hqu
  refine ⟨hpu, ?_⟩
  by_contra hn'
  have hπ := (h3 u hpu).2 hn'
  have hc : D.τ l.π' ∈ (conjPlace k u).asIdeal := by
    rw [UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_cPl, cc_tau b hst, UnitarySimilitudeShimura.AdelicSimilitudeGroup.cc_cc]
    exact hπ
  have hpc : (l.p : 𝓞 k) ∈ (conjPlace k u).asIdeal := by
    rw [UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_cPl, UnitarySimilitudeShimura.AdelicSimilitudeGroup.cc_nat]; exact hpu
  exact (UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_one hB hs l.prime l.p_mem hpu).2 ⟨hO, back _ hpc hc⟩

end TwistedShimuraGeometry.Bd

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
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (IR NonOppositePlacesIdempotent Ind Ind_add Ind_congr Ind_mul Ind_true intM_matrix_mul PlaceIdempotent b0_mem c_Ind one_sub_Ind pr_Ind_smul tau_p)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w)
def OppositePlacesIndicator (E₀ : Fld) (w : Pl k) : Ad k := Ind fun u => _root_.UnitarySimilitudeShimura.Opp E₀ w u

theorem act_not (z : D.Z) : Act b (Ind fun u => D.τ z ∈ u.asIdeal) := by
  have := act_sub b (act_one b) (act_E b z)
  rw [one_sub_Ind] at this
  simpa using this

include l in
theorem act_iwahoriGL2 : Act b (PlaceIdempotent w) := by
  have h := act_mul b (act_not b (((l.p : ℕ) : D.Z))) (act_not b l.b₀)
  rw [Ind_mul] at h
  rw [PlaceIdempotent, Ind_congr (Q := fun u => D.τ ((l.p : ℕ) : D.Z) ∈ u.asIdeal ∧ D.τ (l.b₀ : D.Z) ∈ u.asIdeal) fun u => ?_]
  · exact h
  rw [tau_p]
  constructor
  · rintro rfl; exact ⟨l.p_mem, b0_mem l⟩
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact otherPlacesAvoidTwist_holds k E₀ B C φ₀ D b w l u h1 h3 h2

section
variable (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b l hB hs

theorem opp_iff (u : Pl k) : TwistedShimuraCohomology.Opp E₀ w u ↔ (l.p : 𝓞 k) ∈ u.asIdeal ∧ D.τ l.π' ∈ u.asIdeal :=
  (oppositePlacesDescription_holds k E₀ B C φ₀ D b w l hB hs).2.2.2 u

theorem not_opp_w : ¬ TwistedShimuraCohomology.Opp E₀ w w := fun h =>
  (oppositePlacesDescription_holds k E₀ B C φ₀ D b w l hB hs).2.1 ((opp_iff b l hB hs w).1 h).2

theorem opp_ne {u : Pl k} (h : TwistedShimuraCohomology.Opp E₀ w u) : u ≠ w := by
  rintro rfl; exact not_opp_w b l hB hs h

theorem opp_c (u : Pl k) : TwistedShimuraCohomology.Opp E₀ w (conjPlace k u) ↔ (l.p : 𝓞 k) ∈ u.asIdeal ∧ ¬ TwistedShimuraCohomology.Opp E₀ w u := by
  by_cases hu : (l.p : 𝓞 k) ∈ u.asIdeal
  · have := UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_one hB hs l.prime l.p_mem hu
    tauto
  · have := UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_not (E₀ := E₀) l.prime l.p_mem hu
    tauto

theorem opposite_conjPlace : TwistedShimuraCohomology.Opp E₀ w (conjPlace k w) := (opp_c b l hB hs w).2 ⟨l.p_mem, not_opp_w b l hB hs⟩

theorem act_oppositePlacesIndicator : Act b (OppositePlacesIndicator E₀ w) := by
  have h := act_mul b (act_not b (((l.p : ℕ) : D.Z))) (act_not b l.π')
  rw [Ind_mul] at h
  rw [OppositePlacesIndicator, Ind_congr (Q := fun u => D.τ ((l.p : ℕ) : D.Z) ∈ u.asIdeal ∧ D.τ l.π' ∈ u.asIdeal) fun u => ?_]
  · exact h
  rw [tau_p]; exact opp_iff b l hB hs u

theorem act_IS : Act b (NonOppositePlacesIdempotent E₀ w l) := by
  have h := act_mul b (act_not b (((l.p : ℕ) : D.Z))) (act_E b l.π')
  rw [Ind_mul] at h
  rw [NonOppositePlacesIdempotent, Ind_congr (Q := fun u => D.τ ((l.p : ℕ) : D.Z) ∈ u.asIdeal ∧ D.τ l.π' ∉ u.asIdeal) fun u => ?_]
  · exact h
  have h' : _root_.UnitarySimilitudeShimura.Opp E₀ w u ↔ _ := opp_iff b l hB hs u
  rw [tau_p, h']; tauto

theorem sum_pieces : PlaceIdempotent w + OppositePlacesIndicator E₀ w + IR E₀ w = 1 := by
  rw [PlaceIdempotent, OppositePlacesIndicator, IR, Ind_add (P := fun u => u = w) (Q := fun u => _root_.UnitarySimilitudeShimura.Opp E₀ w u)
    (fun u h => opp_ne b l hB hs h.2 h.1), Ind_add (fun u h => by tauto), ← Ind_true]
  exact Ind_congr fun u => by tauto

theorem act_auxiliaryAdele : Act b (IR E₀ w) := by
  have : IR E₀ w = 1 - PlaceIdempotent w - OppositePlacesIndicator E₀ w := by rw [← sum_pieces b l hB hs]; ring
  rw [this]
  exact act_sub b (act_sub b (act_one b) (act_iwahoriGL2 b l)) (act_oppositePlacesIndicator b l hB hs)

theorem conj_oppositePlacesIndicator : C.c (OppositePlacesIndicator E₀ w) = NonOppositePlacesIdempotent E₀ w l := by
  rw [OppositePlacesIndicator, c_Ind, NonOppositePlacesIdempotent]; exact Ind_congr fun u => opp_c b l hB hs u

end


variable {ψ : Spl B D.N w} {g₀ : GL (Fin D.N) (Ew k w)}
  (hι : ∀ Y, ψ (pr B w (b.eV (l.ι Y))) = Y * g₀.val ∧ ∀ u : Pl k, u ≠ w → pr B u (b.eV (l.ι Y)) = 0)
section
include hι

theorem sup_w {x : Ad k ⊗[k] B} (hx : ∀ u : Pl k, u ≠ w → pr B u x = 0) : ∃ Y, x = b.eV (l.ι Y) := by
  refine ⟨ψ (pr B w x) * (g₀⁻¹).val, ext_localComponent₂ fun u => ?_⟩
  by_cases hu : u = w
  · subst hu
    apply ψ.injective
    rw [(hι _).1, mul_assoc, Units.inv_mul, mul_one]
  · rw [hx u hu, (hι _).2 u hu]

theorem mul_smul_mem_lattice_of_integral {h : Ad k ⊗[k] B} (hA : UnitaryShimuraModels.IsIntegralMatrix₅ (ψ (pr B w h))) {x : Ad k ⊗[k] B} (hx : x ∈ AdelicLattice b) :
    h * (PlaceIdempotent w • x) ∈ AdelicLattice b := by
  have hy := act_iwahoriGL2 b l x hx
  obtain ⟨Y, hY⟩ := sup_w b l hι (x := PlaceIdempotent w • x) fun u hu => by
    rw [PlaceIdempotent, pr_Ind_smul, if_neg hu]
  have hYi : UnitaryShimuraModels.IsIntegralMatrix₅ Y := (l.ι_mem Y).1 ((mem_adelicLattice_iff b _).1 (hY ▸ hy))
  have hz := (l.ι_mem _).2 (intM_matrix_mul hA hYi)
  have : h * (PlaceIdempotent w • x) = b.eV (l.ι (ψ (pr B w h) * Y)) := ext_localComponent₂ fun u => by
    by_cases hu : u = w
    · subst hu
      apply ψ.injective
      rw [map_mul, map_mul, hY, (hι _).1, (hι _).1, mul_assoc]
    · rw [map_mul, hY, (hι _).2 u hu, (hι _).2 u hu, mul_zero]
  rw [this]; exact (mem_adelicLattice_iff b _).2 hz

end
variable (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include hB hs

theorem mul_oppositeIndicator_smul_mem_lattice {h : Ad k ⊗[k] B} (H : ∀ x ∈ AdelicLattice b, dg C h * (NonOppositePlacesIdempotent E₀ w l • x) ∈ AdelicLattice b) {y : Ad k ⊗[k] B}
    (hy : y ∈ AdelicLattice b) : h * (OppositePlacesIndicator E₀ w • y) ∈ AdelicLattice b := (perf b).2 fun x hx => by
  rw [Ps_adj b, Ps_smul b, conj_oppositePlacesIndicator b l hB hs, ← mul_smul_comm]
  exact (perf b).1 hy _ (H x hx)

include hι in
theorem stab_h {h : Ad k ⊗[k] B} (hA : UnitaryShimuraModels.IsIntegralMatrix₅ (ψ (pr B w h)))
    (H : ∀ x ∈ AdelicLattice b, dg C h * (NonOppositePlacesIdempotent E₀ w l • x) ∈ AdelicLattice b)
    (HR : ∀ x ∈ AdelicLattice b, h * (IR E₀ w • x) ∈ AdelicLattice b) {x : Ad k ⊗[k] B} (hx : x ∈ AdelicLattice b) : h * x ∈ AdelicLattice b := by
  have e : x = PlaceIdempotent w • x + OppositePlacesIndicator E₀ w • x + IR E₀ w • x := by
    rw [← add_smul, ← add_smul, sum_pieces b l hB hs, one_smul]
  rw [e, mul_add, mul_add]
  exact add_mem (add_mem (mul_smul_mem_lattice_of_integral b l hι hA hx) (mul_oppositeIndicator_smul_mem_lattice b l hB hs H hx)) (HR x hx)

end TwistedShimuraGeometry.Bd

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (E_tend Eid Eid_eq IR Ind_add Ind_congr Ind_mul b0_mem jn natCast_centre_pow_smul integerToAdele one_sub_Ind pr_Ind_smul tau_p)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w)


theorem eV_pow (z : D.Z) (n : ℕ) (y : D.V) : b.eV ((z : D.O) ^ n • y) = integerToAdele (D.τ z) ^ n • b.eV y := by
  have := eV_Z b (z ^ n) y
  rwa [map_pow, map_pow, Subring.coe_pow] at this


theorem G_eV (δ : D.G) (y : D.V) : (gv (b.eG δ) - 1) * b.eV y = b.eV (δ • y - y) := by
  rw [map_sub, smul_eq_adelicValue_mul b, sub_mul, one_mul]

theorem triv_aux {δ : D.G} (t : D.Z) (hT : ∀ y : D.V, ∃ n : ℕ, (t : D.O) ^ n • (δ • y - y) ∈ D.Λ)
    {u : Pl k} (ht : D.τ t ∉ u.asIdeal) : pr B u (gv (b.eG δ)) = 1 := by
  let F : (Ad k ⊗[k] B) →+ (Ad k ⊗[k] B) := (DistribMulAction.toAddMonoidHom _ (Eid (D.τ t))).comp
    (AddMonoidHom.mulLeft (gv (b.eG δ) - 1))
  have hv : ∀ x, F x ∈ AdelicLattice b := fun x => by
    obtain ⟨y, rfl⟩ := b.eV.surjective x
    obtain ⟨n, hn⟩ := hT y
    refine E_pow b t n ?_
    change _ • ((gv (b.eG δ) - 1) * b.eV y) ∈ AdelicLattice b
    rw [G_eV b, ← eV_pow b, mem_adelicLattice_iff b]; exact hn
  have h0 := add_zero' b F hv 1
  have h1 : Eid (D.τ t) • (gv (b.eG δ) - 1) = 0 := by simpa [F] using h0
  have h2 := congrArg (pr B u) h1
  rw [Eid_eq, pr_Ind_smul, if_pos ht, map_sub, map_one, map_zero, sub_eq_zero] at h2
  exact h2

variable (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b hB hs

theorem triv_iff (δ : D.G) : l.Triv δ ↔ ∀ u : Pl k, u ≠ w → ¬ TwistedShimuraCohomology.Opp E₀ w u → pr B u (gv (b.eG δ)) = 1 := by
  constructor
  · intro h u hu ho
    by_cases hp : (l.p : 𝓞 k) ∈ u.asIdeal
    · have h1 : D.τ l.b ∉ u.asIdeal := by
        rw [UnitaryShimuraModels.Loc.b, map_mul]
        intro h2
        rcases u.isPrime.mem_or_mem h2 with h3 | h3
        · exact otherPlacesAvoidTwist_holds k E₀ B C φ₀ D b w l u hp hu h3
        · exact ho ((opp_iff b l hB hs u).2 ⟨hp, h3⟩)
      exact triv_aux b l.b (fun y => (h y).imp fun n hn => hn.1) h1
    · refine triv_aux b ((l.p : ℕ) : D.Z) (fun y => (h y).imp fun n hn => ?_) (by rwa [tau_p])
      rw [natCast_centre_pow_smul]; exact hn.2
  · intro h y
    have hz : ∀ u : Pl k, u ≠ w → ¬ TwistedShimuraCohomology.Opp E₀ w u → pr B u (b.eV (δ • y - y)) = 0 := fun u h1 h2 => by
      rw [← G_eV b, map_mul, map_sub, h u h1 h2, map_one, sub_self, zero_mul]
    have h1 := power_mem_aux b (D.τ l.b) (z := b.eV (δ • y - y)) fun u hu => hz u (by
      rintro rfl
      exact hu (by rw [UnitaryShimuraModels.Loc.b, map_mul]; exact Ideal.mul_mem_right _ _ (b0_mem l))) fun ho => hu (by
        rw [UnitaryShimuraModels.Loc.b, map_mul]; exact Ideal.mul_mem_left _ _ ((opp_iff b l hB hs u).1 ho).2)
    have h2 := power_mem_aux b (l.p : 𝓞 k) (z := b.eV (δ • y - y)) fun u hu => hz u (by
      rintro rfl; exact hu l.p_mem) fun ho => hu ((opp_iff b l hB hs u).1 ho).1
    obtain ⟨n, a1, a2⟩ := (h1.and h2).exists
    refine ⟨n !, ?_, ?_⟩
    · rw [← mem_adelicLattice_iff b, eV_pow b]; exact a1
    · have : integerToAdele (D.τ ((l.p : ℕ) : D.Z)) ^ (n !) • b.eV (δ • y - y) ∈ AdelicLattice b := by rw [tau_p]; exact a2
      rw [← eV_pow b, mem_adelicLattice_iff b, natCast_centre_pow_smul] at this
      exact this


theorem tendsto_integerToAdele_sequence : Tendsto (fun n => integerToAdele (D.τ (jn l n))) atTop (𝓝 (IR E₀ w)) := by
  have e : IR E₀ w = Eid (l.p : 𝓞 k) + (1 - Eid (l.p : 𝓞 k)) * Eid (D.τ l.π') * Eid (D.τ l.b₀) := by
    rw [Eid_eq, Eid_eq, Eid_eq, one_sub_Ind, Ind_mul, Ind_mul, Ind_add (fun u h => by tauto), IR]
    refine Ind_congr fun u => ?_
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hp : (l.p : 𝓞 k) ∈ u.asIdeal
      · exact Or.inr ⟨⟨not_not.2 hp, fun h => h2 ((opp_iff b l hB hs u).2 ⟨hp, h⟩)⟩,
          otherPlacesAvoidTwist_holds k E₀ B C φ₀ D b w l u hp h1⟩
      · exact Or.inl hp
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by rintro rfl; exact h l.p_mem, fun ho => h ((opp_iff b l hB hs u).1 ho).1⟩
      · exact ⟨by rintro rfl; exact h3 (b0_mem l), fun ho => h2 ((opp_iff b l hB hs u).1 ho).2⟩
  rw [e]
  have T := (E_tend (l.p : 𝓞 k)).add ((((tendsto_const_nhds (x := (1 : Ad k))).sub (E_tend (l.p : 𝓞 k))).mul
    (E_tend (D.τ l.π'))).mul (E_tend (D.τ l.b₀)))
  refine T.congr fun n => ?_
  simp only [jn, map_add, map_mul, map_sub, map_pow, map_one, tau_p]

theorem EtR (y : Ad k ⊗[k] B) : ∃ x : D.V, b.eV x = IR E₀ w • y ∧ l.Et x := by
  have hT : Tendsto (fun n => (integerToAdele (D.τ (jn l n)) - IR E₀ w) • y) atTop (𝓝 0) := by
    have := ((tendsto_integerToAdele_sequence b l hB hs).sub_const (IR E₀ w)).smul_const y
    simpa using this
  obtain ⟨n, hn⟩ := (hT.eventually ((isOpen_adelicLattice b).mem_nhds (zero_mem _))).exists
  have hn' : (integerToAdele (D.τ (jn l n)) - IR E₀ w) • y ∈ AdelicLattice b := hn
  have hf : 0 < n ! := Nat.factorial_pos n
  obtain ⟨m, hm⟩ : ∃ m, n ! = m + 1 := ⟨(n !) - 1, by omega⟩
  have hjw : D.τ (jn l n) ∈ w.asIdeal := by
    simp only [jn, map_add, map_mul, map_pow, tau_p]
    rw [hm]
    exact Ideal.add_mem _ (Ideal.pow_mem_of_mem _ l.p_mem _ (by omega))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (b0_mem l) _ (by omega)))
  refine ⟨b.eV.symm (IR E₀ w • y), by simp, 1 - jn l n, ⟨fun h => ?_, 1, ?_⟩, ?_⟩
  · have h1 := w.asIdeal.add_mem h hjw
    rw [map_sub, sub_add_cancel, map_one] at h1
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · refine ⟨-((1 - ((l.p : ℕ) : D.Z) ^ (n !)) * l.π' ^ m * l.b₀ ^ (n !)), -(((l.p : ℕ) : D.Z) ^ m), ?_⟩
    simp only [jn]; rw [hm]; ring
  · have h1 := act_auxiliaryAdele b l hB hs _ (neg_mem hn')
    rw [← mem_adelicLattice_iff b, eV_Z b, AddEquiv.apply_symm_apply]
    have e : integerToAdele (D.τ (1 - jn l n)) • IR E₀ w • y = IR E₀ w • -((integerToAdele (D.τ (jn l n)) - IR E₀ w) • y) := by
      have hI : IR E₀ w * IR E₀ w = IR E₀ w := by rw [IR, Ind_mul]; simp
      have e2 : integerToAdele (D.τ (1 - jn l n)) = 1 - integerToAdele (D.τ (jn l n)) := by simp [map_sub]
      rw [← neg_smul, smul_smul, smul_smul, e2]
      congr 1
      linear_combination (-1 : Ad k) * hI
    rw [e]; exact h1

end TwistedShimuraGeometry.Bd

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
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (IR AdelicScalarRetraction Lr_cont Lr_t PQv intM_cw_of_stabilises pr_Ind_smul smul_one_t t_inj)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w)

include b in
theorem c_int {c : ℚ} (hc : 0 < c) (h : ∀ y, c • y ∈ D.Λ ↔ y ∈ D.Λ) : ∃ m : ℤ, c = m := by
  have hc0 : (c : ℚ) ≠ 0 := hc.ne'
  obtain ⟨M, hM, hMl⟩ := exM b
  have hpow : ∀ (n : ℕ) (y : D.V), y ∈ D.Λ → (c ^ n) • y ∈ D.Λ := fun n => by
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [pow_succ, mul_smul]; exact ih _ ((h y).2 hy)
  obtain ⟨M', hM', hd⟩ := den_cpt (finiteIntegralAdeles k).toAddSubgroup isOpen_finiteIntegralAdeles den_ad
    ((isCompact_adelicLattice b).image (Lr_cont (k := k) (B := B)))
  have hb : ∀ n : ℕ, (M' : Ad k) * ((M : Ad k) * algebraMap k (Ad k) ((c ^ n : ℚ) : k)) ∈ finiteIntegralAdeles k := fun n => by
    have h1 := (mem_adelicLattice_iff b _).2 (hpow n _ hMl)
    rw [eV_rat b, AddEquiv.apply_symm_apply] at h1
    have h2 := hd _ ⟨_, h1, rfl⟩
    have h3 : AdelicScalarRetraction k B (algebraMap k (Ad k) ((c ^ n : ℚ) : k) • M • (1 : Ad k ⊗[k] B)) =
        (M : Ad k) * algebraMap k (Ad k) ((c ^ n : ℚ) : k) := by
      rw [← Nat.cast_smul_eq_nsmul (Ad k), smul_smul, smul_one_t, Lr_t, mul_comm]
    rw [h3, nsmul_eq_mul] at h2
    exact h2
  have hv : ∀ u : Pl k, Valued.v (algebraMap k (Ad k) (c : k) u) ≤ 1 := fun u => by
    have hz : CharZero (Ew k u) := charZero_of_injective_algebraMap (algebraMap k (Ew k u)).injective
    by_contra hlt
    rw [not_le, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply] at hlt
    have hx0 : Valued.v (c : Ew k u) ≠ 0 := (Valuation.ne_zero_iff _).2 (Rat.cast_ne_zero.2 hc0)
    have he0 : Valued.v (((M' * M : ℕ)) : Ew k u) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 (by positivity))
    obtain ⟨s, hs⟩ : ∃ s : ℤ, Valued.v (c : Ew k u) = WithZero.exp s := ⟨_, (WithZero.exp_log hx0).symm⟩
    obtain ⟨f, hf⟩ : ∃ f : ℤ, Valued.v (((M' * M : ℕ)) : Ew k u) = WithZero.exp f := ⟨_, (WithZero.exp_log he0).symm⟩
    have h1 := hb ((-f).toNat + 1) u
    rw [ad_mul, ad_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply, UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply, ← mul_assoc, map_mul,
      ← Nat.cast_mul, hf, Rat.cast_pow, map_pow, hs, ← WithZero.exp_nsmul, ← WithZero.exp_add,
      ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
    rw [hs, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
    have h2 : (((-f).toNat + 1 : ℕ) : ℤ) ≤ ((-f).toNat + 1 : ℕ) * s := by
      nlinarith [Int.natCast_nonneg ((-f).toNat + 1)]
    rw [nsmul_eq_mul] at h1
    omega
  have hi : IsIntegral ℤ (algebraMap ℚ k c) := (algebraMap_mem_finiteIntegralAdeles_iff _).1 hv
  have hi' : IsIntegral ℤ c := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ k).injective).1 hi
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  exact ⟨m, by simp⟩

include b in
theorem stab_sim {δ : D.G} (h : ∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) : D.Sim δ 1 := by
  obtain ⟨c, u, hc, hu⟩ := D.G_sim δ
  have hcl : ∀ y, c • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by
    constructor
    · intro hy
      rw [← h y, D.perf]
      intro z hz
      have h1 := hu y (δ⁻¹ • z)
      rw [smul_inv_smul] at h1
      have hz' : δ⁻¹ • z ∈ D.Λ := by rw [← h, smul_inv_smul]; exact hz
      rw [h1, (D.perf _).1 hy _ hz', map_zero]
    · intro hy
      rw [D.perf]
      intro y' hy'
      have h1 := hu y y'
      rw [(D.perf _).1 ((h y).2 hy) _ ((h y').2 hy')] at h1
      exact (map_eq_zero_iff u u.injective).1 h1.symm
  have hcl' : ∀ y, c⁻¹ • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by
    rw [← hcl (c⁻¹ • y), smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  obtain ⟨m, hm⟩ := c_int b hc hcl
  obtain ⟨m', hm'⟩ := c_int b (inv_pos.2 hc) hcl'
  have h1 : m * m' = 1 := by
    have : (m : ℚ) * m' = 1 := by rw [← hm, ← hm', mul_inv_cancel₀ hc.ne']
    exact_mod_cast this
  have h2 : m = 1 := by
    have hm0 : 0 < m := by rw [hm] at hc; exact_mod_cast hc
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> omega
  have hc1 : c = 1 := by rw [hm, h2]; simp
  subst hc1
  exact ⟨u, hu⟩




variable (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include l hB hs

theorem sim_one (hq : PQv) {δ : D.G} (ht : ∀ u : Pl k, u ≠ w → ¬ TwistedShimuraCohomology.Opp E₀ w u → pr B u (gv (b.eG δ)) = 1)
    (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) (hν : TwistedShimuraCohomology.Sim C (C.b0 : B) (b.eG δ).1 ν) (hw : Valued.v (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) w) = 1) : D.Sim δ 1 := by
  refine sim_of b one_pos ν hν fun u => ?_
  rw [Rat.cast_one, map_one]
  by_cases hp : (l.p : 𝓞 k) ∈ u.asIdeal
  · refine hq k _ l.p w u (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2 l.prime l.p_mem hp ?_ hw
    intro h0
    have h1 : ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) * (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) = 1 :=
      congrArg Subtype.val (Units.mul_inv ν)
    have h2 := congrArg (fun x : Ad k => x u) h1
    simp only [ad_mul, h0, zero_mul] at h2
    exact zero_ne_one h2
  · have hu1 : u ≠ w := by rintro rfl; exact hp l.p_mem
    have hu2 : ¬ TwistedShimuraCohomology.Opp E₀ w u := fun ho => hp ((opp_iff b l hB hs u).1 ho).1
    have hp' : (l.p : 𝓞 k) ∉ (conjPlace k u).asIdeal := by
      rw [UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_cPl, UnitarySimilitudeShimura.AdelicSimilitudeGroup.cc_nat]; exact hp
    have hc1 : conjPlace k u ≠ w := by intro e; exact hp' (e ▸ l.p_mem)
    have hc2 : ¬ TwistedShimuraCohomology.Opp E₀ w (conjPlace k u) := fun ho => hp' ((opp_iff b l hB hs _).1 ho).1
    have e := congrArg (pr B u) (TwistedShimuraCohomology.TwistedSimilitudeGroup.sim_iff.1 hν)
    rw [map_mul, pr_dag_twisted C (cPl_cPl u)] at e
    have e1 := ht u hu1 hu2
    have e2 := ht _ hc1 hc2
    change _ * pr B u (gv (b.eG δ)) = _ at e
    change twistedLocalAdjoint C (cPl_cPl u) (pr B (conjPlace k u) (gv (b.eG δ))) * _ = _ at e
    rw [e1, e2, localDagger_one_t, one_mul, localComponent_tmul, Algebra.TensorProduct.one_def] at e
    have := t_inj k B e
    rw [← this]; exact map_one _

theorem InN_iff (hq : PQv) [NeZero D.N] {ψ : Spl B D.N w} (hL : b.IsLoc l ψ) (δ : D.G) :
    l.InMirabolicUnitSubgroup δ ↔ TwistedShimuraCohomology.TwistedActsTriviallyOnIgusa ψ E₀ (b.eG δ) := by
  have hcw := hL.1 δ
  simp only [UnitaryShimuraModels.Loc.InMirabolicUnitSubgroup, UnitaryShimuraModels.Loc.InP, TwistedShimuraCohomology.TwistedActsTriviallyOnIgusa, TwistedShimuraCohomology.InP, hcw]
  rw [triv_iff b l hB hs]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨ν, a1, a2⟩ := sim_to b one_pos h5
    exact ⟨h1, h2, h3, h4, ν, a1, by rw [a2 w, Rat.cast_one, map_one]⟩
  · rintro ⟨h1, h2, h3, h4, ν, a1, a2⟩
    exact ⟨h1, h2, h3, h4, sim_one b l hB hs hq h4 ν a1 a2⟩

theorem InN_of [NeZero D.N] {ψ : Spl B D.N w} (hL : b.IsLoc l ψ) (a : D.G) (hst : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ)
    (h1 : l.InP a) (h2 : ∀ y, l.Et y → a • y - y ∈ D.Λ)
    (h3 : ∀ i j, i ≠ 0 → j ≠ 0 → l.cw a i j = if i = j then 1 else 0) : l.InMirabolicUnitSubgroup a := by
  have hT : l.Triv a := by
    rw [triv_iff b l hB hs]
    intro u hu ho
    let F : (Ad k ⊗[k] B) →+ (Ad k ⊗[k] B) := (DistribMulAction.toAddMonoidHom _ (IR E₀ w)).comp
      (AddMonoidHom.mulLeft (gv (b.eG a) - 1))
    have hv : ∀ x, F x ∈ AdelicLattice b := fun x => by
      obtain ⟨y, hy, hEt⟩ := EtR b l hB hs x
      have e : F x = (gv (b.eG a) - 1) * b.eV y := by
        rw [hy, mul_smul_comm]; rfl
      rw [e, G_eV b, mem_adelicLattice_iff b]; exact h2 y hEt
    have h0 := add_zero' b F hv 1
    have h1 : IR E₀ w • (gv (b.eG a) - 1) = 0 := by simpa [F] using h0
    have h2 := congrArg (pr B u) h1
    rw [IR, pr_Ind_smul, if_pos ⟨hu, ho⟩, map_sub, map_one, map_zero, sub_eq_zero] at h2
    exact h2
  have hi1 := intM_cw_of_stabilises l hst
  have hst' : ∀ y, a⁻¹ • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by rw [← hst, smul_inv_smul]
  have hi2 := intM_cw_of_stabilises l hst'
  have hm : l.cw a⁻¹ * l.cw a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h00 : l.cw a⁻¹ 0 0 * l.cw a 0 0 = 1 := by
    have := congrFun (congrFun hm 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single 0 (fun j _ hj => by rw [h1 j hj, mul_zero])
      (by simp)] at this
    exact this
  have hv : Valued.v (l.cw a 0 0) = 1 := by
    refine le_antisymm (hi1 0 0) ?_
    have := congrArg Valued.v h00
    rw [map_mul, map_one] at this
    calc (1 : _) = _ := this.symm
      _ ≤ 1 * Valued.v (l.cw a 0 0) := mul_le_mul_left (hi2 0 0) _
      _ = _ := one_mul _
  exact ⟨h1, hv, h3, hT, stab_sim b hst⟩

end TwistedShimuraGeometry.Bd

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
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (IR NonOppositePlacesIdempotent intM_matrix_one PlaceIdempotent integerToAdele pr_Ind_smul localProj_smul rat_unit supp_fix t1_smul)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w)



variable {ψ : Spl B D.N w} {g₀ : GL (Fin D.N) (Ew k w)}
  (hι : ∀ Y, ψ (pr B w (b.eV (l.ι Y))) = Y * g₀.val ∧ ∀ u : Pl k, u ≠ w → pr B u (b.eV (l.ι Y)) = 0)
  (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include hι hB hs

theorem IS_part {h : Ad k ⊗[k] B} (hA : UnitaryShimuraModels.IsIntegralMatrix₅ (ψ (pr B w h)))
    (HR : ∀ x ∈ AdelicLattice b, h * (IR E₀ w • x) ∈ AdelicLattice b) {x : Ad k ⊗[k] B} (hx : x ∈ AdelicLattice b) :
    h * (NonOppositePlacesIdempotent E₀ w l • x) ∈ AdelicLattice b := by
  have e : NonOppositePlacesIdempotent E₀ w l • x = PlaceIdempotent w • x + IR E₀ w • (NonOppositePlacesIdempotent E₀ w l • x) := ext_localComponent₂ fun u => by
    rw [map_add]
    simp only [PlaceIdempotent, IR, NonOppositePlacesIdempotent, pr_Ind_smul]
    by_cases h1 : u = w
    · subst h1
      have h0 : ¬ _root_.UnitarySimilitudeShimura.Opp E₀ u u := not_opp_w b l hB hs
      simp [l.p_mem, h0]
    · by_cases h2 : _root_.UnitarySimilitudeShimura.Opp E₀ w u <;> by_cases h3 : (l.p : 𝓞 k) ∈ u.asIdeal <;> simp [h1, h2, h3]
  rw [e, mul_add]
  exact add_mem (mul_smul_mem_lattice_of_integral b l hι hA hx) (HR _ (act_IS b l hB hs x hx))

theorem mul_mem_adelicLattice_of_integral_local {g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} (hg : TwistedShimuraCohomology.IsTwistedLocalAtPlace w g) (h1 : UnitaryShimuraModels.IsIntegralMatrix₅ (TwistedShimuraCohomology.cw ψ g)) (h2 : UnitaryShimuraModels.IsIntegralMatrix₅ (TwistedShimuraCohomology.cw ψ g⁻¹))
    {x : Ad k ⊗[k] B} (hx : x ∈ AdelicLattice b) : gv g * x ∈ AdelicLattice b := by
  obtain ⟨t, ht, e⟩ := hg
  have ev : gv g = t.1.1 := by change (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = _; rw [e]
  have ev' : gv g⁻¹ = (t⁻¹).1.1 := by
    change ((g.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val = ((t.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val; rw [e]
  have hsup : ∀ u : Pl k, u ≠ w → ¬ TwistedShimuraCohomology.Opp E₀ w u → pr B u (gv g) = 1 := fun u hu ho => by
    rw [ev]
    exact ((mem_localGroup_twisted C).1 ht) u hu (by rintro rfl; exact ho (opposite_conjPlace b l hB hs))
  have hsup' : ∀ u : Pl k, u ≠ w → ¬ TwistedShimuraCohomology.Opp E₀ w u → pr B u (gv g⁻¹) = 1 := fun u hu ho => by
    have := congrArg (pr B u) (adelicValue_inv_mul g)
    rwa [map_mul, hsup u hu ho, mul_one, map_one] at this
  have hd : dg C (gv g) = gv g⁻¹ := by
    have h3 : dg C (gv g) * gv g = 1 := by rw [ev]; exact t.2
    calc dg C (gv g) = dg C (gv g) * (gv g * gv g⁻¹) := by rw [adelicValue_mul_inv, mul_one]
      _ = _ := by rw [← mul_assoc, h3, one_mul]
  refine stab_h b l hι hB hs h1 (fun y hy => ?_) (fun y hy => ?_) hx
  · rw [hd]
    exact IS_part b l hι hB hs h2 (fun z hz => by
      rw [supp_fix hsup']; exact act_auxiliaryAdele b l hB hs z hz) hy
  · rw [supp_fix hsup]; exact act_auxiliaryAdele b l hB hs y hy

theorem stabilizes_of_integral_local {g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} (hg : TwistedShimuraCohomology.IsTwistedLocalAtPlace w g) (h1 : UnitaryShimuraModels.IsIntegralMatrix₅ (TwistedShimuraCohomology.cw ψ g)) (h2 : UnitaryShimuraModels.IsIntegralMatrix₅ (TwistedShimuraCohomology.cw ψ g⁻¹)) : TwistedStabilisesAdelicLattice b g := by
  refine ⟨fun x hx => mul_mem_adelicLattice_of_integral_local b l hι hB hs hg h1 h2 hx, fun x hx => ?_⟩
  obtain ⟨t, ht, e⟩ := hg
  exact mul_mem_adelicLattice_of_integral_local b l hι hB hs ⟨t⁻¹, inv_mem ht, by change (t.1)⁻¹ = (g.1)⁻¹; rw [e]⟩ h2 (by simpa using h1) hx

theorem mul_mem_adelicLattice_of_oppositeCentral {g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} {a : ℚ} (ha : Valued.v (a : Ew k w) = 1) (hc : TwistedShimuraCohomology.IsTwistedOppositeCentral E₀ w a g) {x : Ad k ⊗[k] B}
    (hx : x ∈ AdelicLattice b) : gv g * x ∈ AdelicLattice b := by
  obtain ⟨z, e, hz⟩ := hc
  have ev : gv g = z ⊗ₜ[k] (1 : B) := e
  have hsup : ∀ u : Pl k, u ≠ w → ¬ TwistedShimuraCohomology.Opp E₀ w u → pr B u (z ⊗ₜ[k] (1 : B)) = 1 := fun u hu ho => by
    rw [localComponent_tmul, show z u = 1 by rw [hz, if_neg ho]]; rfl
  have hzw : pr B w (z ⊗ₜ[k] (1 : B)) = 1 := by
    rw [localComponent_tmul, show z w = 1 by rw [hz, if_neg (not_opp_w b l hB hs)]]; rfl
  obtain ⟨hu1, hu2⟩ := rat_unit l.prime l.p_mem ha
  rw [ev]
  refine stab_h b l hι hB hs (by rw [hzw, map_one]; exact intM_matrix_one) (fun y hy => ?_) (fun y hy => ?_) hx
  · rw [twistedAdjoint_tmul_one, t1_smul]
    have e1 : C.c z • (NonOppositePlacesIdempotent E₀ w l • y) = algebraMap k (Ad k) (a : k) • (NonOppositePlacesIdempotent E₀ w l • y) := ext_localComponent₂ fun u => by
      rw [localProj_smul (C.c z), localProj_smul (algebraMap k (Ad k) (a : k))]
      simp only [NonOppositePlacesIdempotent, pr_Ind_smul]
      split_ifs with h1
      · rw [c_apply C (cPl_cPl u), hz, if_pos ((opp_c b l hB hs u).2 h1), map_ratCast, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply]
      · simp
    rw [e1]
    have hy' := act_IS b l hB hs y hy
    refine mem_adelicLattice_of_smul_mem b ((a.den : ℕ) : D.Z) ?_ fun u hu => ?_
    · rw [show D.τ ((a.den : ℕ) : D.Z) = (a.den : 𝓞 k) from map_natCast _ _, smul_smul]
      have e2 : integerToAdele (a.den : 𝓞 k) * algebraMap k (Ad k) (a : k) = (a.num : Ad k) := by
        have : ((a.den : k)) * (a : k) = (a.num : k) := by
          exact_mod_cast congrArg (fun x : ℚ => (x : k)) (Rat.den_mul_eq_num a)
        simp only [integerToAdele, RingHom.comp_apply, map_natCast]
        have h3 := congrArg (algebraMap k (Ad k)) this
        simpa using h3
      rw [e2, Int.cast_smul_eq_zsmul]
      exact zsmul_mem hy' _
    · rw [localProj_smul]
      have hden : (a.den : 𝓞 k) ∈ u.asIdeal := by
        rwa [show D.τ ((a.den : ℕ) : D.Z) = (a.den : 𝓞 k) from map_natCast _ _] at hu
      have hp : (l.p : 𝓞 k) ∉ u.asIdeal := fun hp => by
        have := (UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff l.prime hp (a.den : ℤ)).1 (by exact_mod_cast hden)
        exact hu1 (Int.natCast_dvd_natCast.1 this)
      simp only [NonOppositePlacesIdempotent, pr_Ind_smul]
      simp [hp]
  · rw [supp_fix hsup]; exact act_auxiliaryAdele b l hB hs y hy

theorem oppositeCentral_inv {g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} {a : ℚ} (ha : a ≠ 0) (hc : TwistedShimuraCohomology.IsTwistedOppositeCentral E₀ w a g) : TwistedShimuraCohomology.IsTwistedOppositeCentral E₀ w a⁻¹ g⁻¹ := by
  obtain ⟨z, e, hz⟩ := hc
  have hzz : z = UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO E₀ w l.prime l.p_mem a := FiniteAdeleRing.ext _ fun u => by
    rw [hz, UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO_apply_eq_ite]; rfl
  have h1 := UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO_mul_zO_inv (E₀ := E₀) w l.prime l.p_mem ha
  refine ⟨UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO E₀ w l.prime l.p_mem a⁻¹, ?_, fun u => UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO_apply_eq_ite _ _ _ _ _⟩
  change gv g⁻¹ = _
  have e2 : gv g * (UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO E₀ w l.prime l.p_mem a⁻¹ ⊗ₜ[k] (1 : B)) = 1 := by
    change (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * _ = _
    rw [e, hzz, Algebra.TensorProduct.tmul_mul_tmul, h1, one_mul]; rfl
  calc gv g⁻¹ = gv g⁻¹ * (gv g * (UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO E₀ w l.prime l.p_mem a⁻¹ ⊗ₜ[k] (1 : B))) := by rw [e2, mul_one]
    _ = _ := by rw [← mul_assoc, adelicValue_inv_mul, one_mul]

theorem stabilizes_of_oppositeCentral {g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} {a : ℚ} (ha : Valued.v (a : Ew k w) = 1) (hc : TwistedShimuraCohomology.IsTwistedOppositeCentral E₀ w a g) : TwistedStabilisesAdelicLattice b g := by
  have h0 : a ≠ 0 := fun h => by
    rw [h] at ha; simp at ha
  refine ⟨fun x hx => mul_mem_adelicLattice_of_oppositeCentral b l hι hB hs ha hc hx, fun x hx => ?_⟩
  exact mul_mem_adelicLattice_of_oppositeCentral b l hι hB hs (by rw [Rat.cast_inv, map_inv₀, ha, inv_one]) (oppositeCentral_inv b l hι hB hs h0 hc) hx

end TwistedShimuraGeometry.Bd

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
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (intM_cw_of_stabilises integerToAdele tau_p)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w)

variable {ψ : Spl B D.N w} (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b l hB hs

theorem mem_level_of_stabilizes_of_support (i : UnitaryShimuraModels.Lev D) (hg : l.Good i) {g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} (hst : TwistedStabilisesAdelicLattice b g)
    (hsup : ∀ u : Pl k, u ≠ w → ¬ TwistedShimuraCohomology.Opp E₀ w u → pr B u (gv g) = 1) : g ∈ b.K i := by
  rw [mem_K b]
  refine ⟨hst, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hG : ∀ x ∈ AdelicLattice b, (gv g - 1) * x ∈ AdelicLattice b := fun x hx => by
    rw [sub_mul, one_mul]; exact sub_mem (hst.1 x hx) hx
  have hz : ∀ u : Pl k, (u ≠ w ∧ ¬ TwistedShimuraCohomology.Opp E₀ w u) → pr B u (gv g * b.eV y - b.eV y) = 0 := fun u hu => by
    rw [map_sub, map_mul, hsup u hu.1 hu.2, one_mul, sub_self]
  have key : ∀ z : D.Z, integerToAdele (D.τ z) • b.eV y ∈ AdelicLattice b → (∀ u : Pl k, D.τ z ∈ u.asIdeal → u ≠ w ∧ ¬ TwistedShimuraCohomology.Opp E₀ w u) →
      gv g * b.eV y - b.eV y ∈ AdelicLattice b := fun z h1 h2 => by
    refine mem_adelicLattice_of_smul_mem b z ?_ fun u hu => hz u (h2 u hu)
    have e : integerToAdele (D.τ z) • (gv g * b.eV y - b.eV y) = (gv g - 1) * (integerToAdele (D.τ z) • b.eV y) := by
      rw [sub_mul, one_mul, smul_sub, mul_smul_comm]
    rw [e]; exact hG _ h1
  have hn0 : 0 < i.n := lt_of_lt_of_le (by norm_num) i.hn
  rcases hy with ⟨j, rfl⟩ | ⟨s, rfl⟩
  · refine key ((i.n : ℕ) : D.Z) ?_ fun u hu => ?_
    · rw [show D.τ ((i.n : ℕ) : D.Z) = (i.n : 𝓞 k) from map_natCast _ _,
        show integerToAdele (i.n : 𝓞 k) = (i.n : Ad k) from map_natCast _ _, Nat.cast_smul_eq_nsmul, ← map_nsmul, mem_adelicLattice_iff b,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn0.ne'), one_smul]
      exact D.e_mem j
    · rw [show D.τ ((i.n : ℕ) : D.Z) = (i.n : 𝓞 k) from map_natCast _ _] at hu
      have hnp : ∀ v : Pl k, (l.p : 𝓞 k) ∈ v.asIdeal → v = u → False := fun v hv e => by
        subst e
        have := (UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff l.prime hv (i.n : ℤ)).1 (by exact_mod_cast hu)
        exact hg.1 (Int.natCast_dvd_natCast.1 this)
      exact ⟨fun e => hnp w l.p_mem e.symm, fun ho => hnp u ((opp_iff b l hB hs u).1 ho).1 rfl⟩
  · obtain ⟨c, ⟨hc1, c', b₁, b₂, hc⟩, hcy⟩ := hg.2.2 s
    refine key c ?_ fun u hu => ⟨?_, fun ho => ?_⟩
    · rw [← eV_Z b, mem_adelicLattice_iff b]; exact hcy
    · rintro rfl; exact hc1 hu
    · obtain ⟨h1, h2⟩ := (opp_iff b l hB hs u).1 ho
      have h3 := congrArg D.τ hc
      simp only [map_add, map_mul, map_one, tau_p] at h3
      have h4 : (1 : 𝓞 k) ∈ u.asIdeal := by
        have h5 : D.τ c * D.τ c' ∈ u.asIdeal := Ideal.mul_mem_right _ _ hu
        rw [h3] at h5
        have h6 := u.asIdeal.sub_mem (u.asIdeal.sub_mem h5 (Ideal.mul_mem_right (D.τ b₁) _ h2))
          (Ideal.mul_mem_right (D.τ b₂) _ h1)
        convert h6 using 1; ring
      exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h4)

theorem pr_eq_one_of_localAtPlace {g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} (hg : TwistedShimuraCohomology.IsTwistedLocalAtPlace w g) (u : Pl k) (hu : u ≠ w) (ho : ¬ TwistedShimuraCohomology.Opp E₀ w u) : pr B u (gv g) = 1 := by
  obtain ⟨t, ht, e⟩ := hg
  have ev : gv g = t.1.1 := by change (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = _; rw [e]
  rw [ev]
  exact ((mem_localGroup_twisted C).1 ht) u hu (by rintro rfl; exact ho (opposite_conjPlace b l hB hs))

theorem goodAt (hL : b.IsLoc l ψ) (i : UnitaryShimuraModels.Lev D) (hg : l.Good i) : TwistedShimuraCohomology.GoodAt E₀ (b.K i) ψ := by
  obtain ⟨g₀, hι⟩ := hL.2
  refine ⟨fun δ hδ => ?_, fun δ h1 h2 h3 => ?_, fun a δ ha hc => ?_⟩
  · obtain ⟨δ₀, hδ₀, rfl⟩ := hδ
    have := intM_cw_of_stabilises l hδ₀.1
    rw [hL.1 δ₀] at this
    exact this
  · exact mem_level_of_stabilizes_of_support b l hB hs i hg (stabilizes_of_integral_local b l hι hB hs h1 h2 h3) (pr_eq_one_of_localAtPlace b l hB hs h1)
  · refine mem_level_of_stabilizes_of_support b l hB hs i hg (stabilizes_of_oppositeCentral b l hι hB hs ha hc) fun u hu ho => ?_
    obtain ⟨z, e, hz⟩ := hc
    change pr B u ((δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val) = 1
    rw [e, localComponent_tmul, hz, if_neg ho]; rfl

end TwistedShimuraGeometry.Bd

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (NonOppositePlacesIdempotent Ind_apply adjoint_smul int_scale localProj_smul qw_mem_asIdeal residue_card_at_place_pos exists_qw_eq_prime_pow supp_fix t1_inj t1_smul v_eq_one v_mem_pow)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w) {ψ : Spl B D.N w}
  (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b l hB hs

omit b l hB hs in
theorem adjoint_mul_self_of_localAtPlace {g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} (hg : TwistedShimuraCohomology.IsTwistedLocalAtPlace w g) : dg C (gv g) * gv g = 1 := by
  have h := TwistedShimuraCohomology.auxiliary_characterisation.1 (TwistedShimuraCohomology.isTwistedLocalAtPlace_iff₂.1 hg).1
  exact h.trans (by simp [Algebra.TensorProduct.one_def])

omit b l hB hs in
theorem dg_gv_inv_of_atW {g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} (hg : TwistedShimuraCohomology.IsTwistedLocalAtPlace w g) : dg C (gv g⁻¹) = gv g := by
  have h : dg C (gv g) = gv g⁻¹ := by
    rw [← mul_one (dg C (gv g)), ← adelicValue_mul_inv g, ← mul_assoc, adjoint_mul_self_of_localAtPlace hg, one_mul]
  rw [← h, twistedAdjoint_twistedAdjoint]

theorem Fr_part (hL : b.IsLoc l ψ) {δ c : D.G} (a : ℕ) (hAt : TwistedShimuraCohomology.IsTwistedLocalAtPlace w (b.eG δ)) (hi : UnitaryShimuraModels.IsIntegralMatrix₅ (l.cw δ⁻¹))
    (hdet : Valued.v (l.cw δ).det = WithZero.exp (a : ℤ))
    (hc : TwistedShimuraCohomology.IsTwistedOppositeCentral E₀ w (((UnitarySimilitudeShimura.qw w : ℚ) ^ a)⁻¹) (b.eG c)) : l.FrT (δ * c) a ∧ l.cw (δ * c) = l.cw δ := by
  obtain ⟨g₀, hι⟩ := hL.2
  have hq0 : (0 : ℚ) < (UnitarySimilitudeShimura.qw w : ℚ) ^ a := pow_pos (Nat.cast_pos.2 residue_card_at_place_pos) a
  have hqi : ((UnitarySimilitudeShimura.qw w : ℚ) ^ a)⁻¹ ≠ 0 := (inv_pos.2 hq0).ne'
  set qi : ℚ := ((UnitarySimilitudeShimura.qw w : ℚ) ^ a)⁻¹ with hqid
  obtain ⟨n, hn⟩ := exists_qw_eq_prime_pow (w := w) l.prime l.p_mem
  set g := b.eG δ with hg
  set cc := b.eG c with hcc
  have hsupg := pr_eq_one_of_localAtPlace b l hB hs hAt
  obtain ⟨z, ez, hz⟩ := id hc
  have evc : gv cc = z ⊗ₜ[k] (1 : B) := ez
  have hzw : z w = 1 := by rw [hz, if_neg (not_opp_w b l hB hs)]
  have hcw1 : pr B w (gv cc) = 1 := by rw [evc, localComponent_tmul, hzw]; rfl
  have hsupc : ∀ u : Pl k, u ≠ w → ¬ TwistedShimuraCohomology.Opp E₀ w u → pr B u (gv cc) = 1 := fun u _ ho => by
    rw [evc, localComponent_tmul, hz, if_neg ho]; rfl
  have hcw : l.cw c = 1 := by
    rw [hL.1 c]; change ψ (pr B w (gv cc)) = 1; rw [hcw1, map_one]
  have e2 : l.cw (δ * c) = l.cw δ := by rw [map_mul, hcw, mul_one]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, e2⟩
  ·
    intro y hy
    obtain ⟨t₂, et, ht₂⟩ := oppositeCentral_inv b l hι hB hs hqi hc
    have evi : gv cc⁻¹ = t₂ ⊗ₜ[k] (1 : B) := et
    have hd : dg C (gv g⁻¹) = gv g := dg_gv_inv_of_atW hAt
    have hx : gv (b.eG (δ * c))⁻¹ = t₂ • gv g⁻¹ := by
      rw [map_mul, mul_inv_rev, adelicValue_mul, evi, t1_smul]
    have hsupi : ∀ u : Pl k, u ≠ w → ¬ TwistedShimuraCohomology.Opp E₀ w u → pr B u (gv g⁻¹) = 1 := fun u hu ho => by
      have := congrArg (pr B u) (adelicValue_inv_mul g)
      rwa [map_mul, hsupg u hu ho, mul_one, map_one] at this
    have ht₂w : t₂ w = 1 := by rw [ht₂, if_neg (not_opp_w b l hB hs)]
    have hh : pr B w (t₂ • gv g⁻¹) = pr B w (gv g⁻¹) := by rw [localProj_smul, ht₂w, one_smul]
    have hcwi : ψ (pr B w (gv g⁻¹)) = l.cw δ⁻¹ := by
      rw [hL.1 δ⁻¹, map_inv]; rfl
    have hcwδ : ψ (pr B w (gv g)) = l.cw δ := by rw [hL.1 δ]; rfl
    rw [← mem_adelicLattice_iff b, act_gv' b, hx]
    refine stab_h b l hι hB hs (by rw [hh, hcwi]; exact hi) (fun x hx' => ?_) (fun x hx' => ?_) ((mem_adelicLattice_iff b _).2 hy)
    · rw [twistedAdjoint_smul, hd, smul_mul_assoc, ← mul_smul_comm]
      set qn : ℕ := UnitarySimilitudeShimura.qw w ^ a with hqn
      have e3 : C.c t₂ • (NonOppositePlacesIdempotent E₀ w l • x) = (qn : Ad k) • (NonOppositePlacesIdempotent E₀ w l • x) := ext_localComponent₂ fun u => by
        rw [localProj_smul, localProj_smul, localProj_smul, localProj_smul]
        simp only [NonOppositePlacesIdempotent, Ind_apply]
        split_ifs with h1
        · rw [c_apply C (cPl_cPl u), ht₂, if_pos ((opp_c b l hB hs u).2 h1), map_ratCast, UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply]
          congr 1
          simp [hqid, hqn]
        · simp
      rw [e3, mul_smul_comm, ← smul_mul_assoc]
      refine IS_part b l hι hB hs ?_ (fun y' hy' => ?_) hx'
      · have hm : l.cw δ * l.cw δ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        rw [localProj_smul, map_smul, hcwδ, UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply]
        refine int_scale hm hi ?_
        rw [map_mul, hdet]
        have hv : Valued.v ((qn : ℕ) : Ew k w) ≤ WithZero.exp (-(a : ℤ)) := by
          have h1 := v_mem_pow (u := w) (x := ((UnitarySimilitudeShimura.qw w : ℕ) : 𝓞 k) ^ a) (m := a) (Ideal.pow_mem_pow qw_mem_asIdeal a)
          simpa [hqn] using h1
        calc _ ≤ WithZero.exp (-(a : ℤ)) * WithZero.exp (a : ℤ) := mul_le_mul_left hv _
          _ = 1 := by rw [← WithZero.exp_add]; simp
      · rw [smul_mul_assoc, supp_fix hsupg, Nat.cast_smul_eq_nsmul]
        exact nsmul_mem (act_auxiliaryAdele b l hB hs y' hy') _
    · rw [supp_fix fun u hu (ho : ¬ TwistedShimuraCohomology.Opp E₀ w u) => by rw [localProj_smul, ht₂, if_neg ho, hsupi u hu ho, one_smul]]
      exact act_auxiliaryAdele b l hB hs x hx'
  · rw [triv_iff b l hB hs]
    intro u hu ho
    rw [map_mul, adelicValue_mul, map_mul, hsupg u hu ho, hsupc u hu ho, one_mul]
  · obtain ⟨ν, hν⟩ := TwistedShimuraCohomology.TwistedSimilitudeGroup.mem_twistedSimilitudeGroup.1 (b.eG (δ * c)).2
    have hun : dg C (gv g) * gv g = 1 := adjoint_mul_self_of_localAtPlace hAt
    have e3 : dg C (gv (b.eG (δ * c))) * gv (b.eG (δ * c)) = (C.c z * z) ⊗ₜ[k] (1 : B) := by
      rw [map_mul, adelicValue_mul, twistedAdjoint_mul, mul_assoc, ← mul_assoc (dg C (gv g)), hun, one_mul, ← hcc, evc, twistedAdjoint_tmul_one,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hzz : z = UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO E₀ w l.prime l.p_mem qi := FiniteAdeleRing.ext _ fun u => by
      rw [hz, UnitarySimilitudeShimura.AdelicSimilitudeGroup.zO_apply_eq_ite]; rfl
    have hnu := UnitarySimilitudeShimura.AdelicSimilitudeGroup.nu_eq (C := C) hB hs l.prime l.p_mem qi
    have e4 : ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) = 1 + algebraMap k (Ad k) ((qi - 1 : ℚ) : k) * UnitarySimilitudeShimura.AdelicSimilitudeGroup.eP l.p := by
      rw [← hnu, ← hzz]; exact t1_inj (hν.symm.trans e3)
    refine sim_of b (inv_pos.2 hq0) ν (TwistedShimuraCohomology.TwistedSimilitudeGroup.sim_iff.2 hν) fun u => ?_
    rw [e4, ad_add, ad_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply, UnitarySimilitudeShimura.AdelicSimilitudeGroup.primeIdempotent_apply, show ((1 : Ad k) u) = 1 from rfl]
    by_cases hp : (l.p : 𝓞 k) ∈ u.asIdeal
    · rw [if_pos hp, mul_one]; simp [hqid]; rfl
    · rw [if_neg hp, mul_zero, add_zero, map_one]
      have hv1 : Valued.v ((l.p : ℕ) : Ew k u) = 1 := by
        have := v_eq_one hp
        simpa using this
      change 1 = Valued.v ((qi : ℚ) : Ew k u)
      rw [hqid]
      simp [hn, hv1]
  · rw [e2]; exact hdet

end TwistedShimuraGeometry.Bd

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (IR IsIntegerLimit nat_tend)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w)

theorem act_of_profiniteInt {a : Ad k} (ha : IsIntegerLimit a) : Act b a := fun x hx => by
  choose m r hr e using fun n : ℕ => ha (n !) (Nat.factorial_pos n)
  have hT : Tendsto (fun n => (m n : Ad k)) atTop (𝓝 a) := by
    have h0 : Tendsto (fun n => ((n ! : ℕ) : Ad k) * r n) atTop (𝓝 0) := fun S hS => by
      have : ∀ᶠ c in 𝓝 (0 : Ad k), ∀ y ∈ (finiteIntegralAdeles k : Set (Ad k)), c * y ∈ S :=
        (hat_cpt (E := k)).eventually_forall_of_forall_eventually fun y _ => by
          have hc := (continuous_mul (M := Ad k)).tendsto (0, y)
          exact hc.eventually (by simpa using hS)
      have h2 : ∀ᶠ n : ℕ in atTop, ((n ! : ℕ) : Ad k) * r n ∈ S :=
        ((nat_tend (k := k)).eventually this).mono fun n h => h _ (hr n)
      exact h2
    have := h0.const_sub a
    rw [sub_zero] at this
    exact this.congr fun n => by rw [← e n]; ring
  refine act_lim b hT (Eventually.of_forall fun n => ?_)
  rw [Int.cast_smul_eq_zsmul]
  exact zsmul_mem hx _


variable (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b l hB hs

theorem exists_lev {N : ℕ} (hN : 0 < N) : ∃ i : UnitaryShimuraModels.Lev D, l.Good i ∧
    ∀ δ ∈ i.K, ∀ x ∈ AdelicLattice b, ∃ y ∈ AdelicLattice b, (gv (b.eG δ) - 1) * (IR E₀ w • x) = N • y := by
  choose x hx hEt using fun j : Fin (2 * D.g) => EtR b l hB hs (b.eV ((N : ℚ)⁻¹ • D.e j))
  obtain ⟨n₅, h4, hp5⟩ : ∃ n₅ : ℕ, 4 ≤ n₅ ∧ ¬ l.p ∣ n₅ := by
    by_cases h5 : l.p = 5
    · exact ⟨7, by norm_num, by rw [h5]; norm_num⟩
    · exact ⟨5, by norm_num, fun h => h5 ((Nat.prime_dvd_prime_iff_eq l.prime (by norm_num)).1 h)⟩
  have hq : ∀ j, N • ((N : ℚ)⁻¹ • D.e j) = D.e j := fun j => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_smul]
  let i : UnitaryShimuraModels.Lev D := ⟨n₅, n₅, 2 * D.g, N, x, by omega, h4, hN, fun j => by
    rw [← mem_adelicLattice_iff b, map_nsmul, hx, ← Nat.cast_smul_eq_nsmul (Ad k), smul_comm, Nat.cast_smul_eq_nsmul, ← map_nsmul, hq]
    exact act_auxiliaryAdele b l hB hs _ ((mem_adelicLattice_iff b _).2 (D.e_mem j))⟩
  refine ⟨i, ⟨hp5, hp5, hEt⟩, fun δ hδ x₀ hx₀ => ?_⟩
  obtain ⟨hst, -, h3⟩ := hδ
  have hSt := (stab_iff b δ).1 hst
  have hG : ∀ z ∈ AdelicLattice b, (gv (b.eG δ) - 1) * z ∈ AdelicLattice b := fun z hz => by
    rw [sub_mul, one_mul]; exact sub_mem (hSt.1 z hz) hz
  obtain ⟨y, rfl⟩ := b.eV.surjective x₀
  have hy : y ∈ D.Λ := (mem_adelicLattice_iff b _).1 hx₀
  obtain ⟨c, z, hz, e⟩ := D.e_span N y hN hy
  let y₁ : Ad k ⊗[k] B := ∑ j, c j • b.eV (x j) + IR E₀ w • b.eV z
  have e1 : N • y₁ = IR E₀ w • b.eV y := by
    have h1 : ∀ j, N • b.eV (x j) = IR E₀ w • b.eV (D.e j) := fun j => by
      rw [hx, ← Nat.cast_smul_eq_nsmul (Ad k), smul_comm, Nat.cast_smul_eq_nsmul, ← map_nsmul, hq]
    rw [e, map_add, map_sum, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm, h1, map_zsmul, smul_comm]
    · rw [map_nsmul, smul_comm]
  refine ⟨(gv (b.eG δ) - 1) * y₁, ?_, ?_⟩
  · simp only [y₁, mul_add, Finset.mul_sum]
    refine add_mem (sum_mem fun j _ => ?_) (hG _ (act_auxiliaryAdele b l hB hs _ ((mem_adelicLattice_iff b _).2 hz)))
    rw [mul_smul_comm]
    refine zsmul_mem ?_ _
    have := h3 j
    rw [← mem_adelicLattice_iff b, map_sub, smul_eq_adelicValue_mul b] at this
    rw [sub_mul, one_mul]; exact this
  · rw [← mul_smul_comm, e1]

end TwistedShimuraGeometry.Bd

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
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (IR NonOppositePlacesIdempotent Ind_congr Ind_mul PlaceIdempotent IsIntegerLimit conj_eq_self_of_mem_QA adjoint_smul nat_inv_mul integerToAdele pr_Ind_smul localProj_smul rat_unit t1_smul v_mem_pow isIntegerLimit_of_valued_le_one)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w) {ψ : Spl B D.N w} {g₀ : GL (Fin D.N) (Ew k w)}
  (hι : ∀ Y, ψ (pr B w (b.eV (l.ι Y))) = Y * g₀.val ∧ ∀ u : Pl k, u ≠ w → pr B u (b.eV (l.ι Y)) = 0)
  (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b l hB hs

theorem c_IS : C.c (NonOppositePlacesIdempotent E₀ w l) = OppositePlacesIndicator E₀ w := by
  rw [← conj_oppositePlacesIndicator b l hB hs]; exact C.invol _

theorem act_inv {m : ℤ} (hm : Valued.v ((m : ℚ) : Ew k w) = 1) {x : Ad k ⊗[k] B} (hx : x ∈ AdelicLattice b) :
    algebraMap k (Ad k) (((m : ℚ)⁻¹ : ℚ) : k) • (OppositePlacesIndicator E₀ w • x) ∈ AdelicLattice b := by
  have hm' : ¬ (l.p : ℤ) ∣ m := by
    have := (rat_unit (k := k) l.prime l.p_mem hm).2
    simpa using this
  have hm0 : (m : ℚ) ≠ 0 := fun h => by
    have h0 : m = 0 := by exact_mod_cast h
    exact hm' (h0 ▸ dvd_zero _)
  have hx' := act_oppositePlacesIndicator b l hB hs x hx
  refine mem_adelicLattice_of_smul_mem b (m : D.Z) ?_ fun u hu => ?_
  · have e : integerToAdele (D.τ (m : D.Z)) * algebraMap k (Ad k) (((m : ℚ)⁻¹ : ℚ) : k) = 1 := by
      have h1 : integerToAdele (D.τ (m : D.Z)) = algebraMap k (Ad k) (((m : ℚ)) : k) := by simp [integerToAdele]
      rw [h1, ← map_mul, ← Rat.cast_mul, mul_inv_cancel₀ hm0]; simp
    rw [smul_smul, e, one_smul]; exact hx'
  · rw [localProj_smul, OppositePlacesIndicator, pr_Ind_smul, if_neg, smul_zero]
    intro ho
    have h1 := ((opp_iff b l hB hs u).1 ho).1
    have h2 : (m : 𝓞 k) ∈ u.asIdeal := by simpa using hu
    exact hm' ((UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff l.prime h1 m).1 h2)

include hι in
set_option maxHeartbeats 2000000 in
theorem est {n₁ Md : ℕ} (hn₁ : 0 < n₁) (hMd : ∀ x ∈ AdelicLattice b, Md • dg C x ∈ AdelicLattice b) {g₂ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C}
    (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) (hν : dg C (gv g₂) * gv g₂ = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B))
    (hv : ∀ u : Pl k, Valued.v (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) u) = 1) (hw : pr B w (gv g₂) = 1)
    {y y' : Ad k ⊗[k] B} (hy : y ∈ AdelicLattice b) (hy' : y' ∈ AdelicLattice b)
    (h1 : IR E₀ w • (gv g₂ - 1) = (Md * n₁) • y) (h2 : IR E₀ w • (gv g₂⁻¹ - 1) = (Md * n₁) • y') :
    ∃ m : ℤ, Valued.v ((m : ℚ) : Ew k w) = 1 ∧ ∀ c : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C, TwistedShimuraCohomology.IsTwistedOppositeCentral E₀ w (m : ℚ) c →
      ∃ Y ∈ AdelicLattice b, gv (c⁻¹ * g₂) - 1 = n₁ • Y := by
  obtain ⟨M, hM, hMl⟩ := exM b
  set G := gv g₂ with hG
  set Gi := gv g₂⁻¹ with hGi
  set nu : Ad k := ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) with hnu
  have hZ : IsIntegerLimit nu := isIntegerLimit_of_valued_le_one (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2 fun u => (hv u).le
  have hN₃ : 0 < M * n₁ * l.p := by have := l.prime.pos; positivity
  obtain ⟨m, r, hr, e⟩ := hZ _ hN₃
  have hvm : Valued.v ((m : ℚ) : Ew k w) = 1 := by
    have e1 := congrArg (fun x : Ad k => x w) e
    simp only [ad_sub, ad_mul] at e1
    have hc1 : ((m : Ad k)) w = (m : Ew k w) := by rw [← ev_apply, map_intCast]
    have hc2 : (((M * n₁ * l.p : ℕ) : Ad k)) w = ((M * n₁ * l.p : ℕ) : Ew k w) := UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply _ _
    rw [hc1, hc2] at e1
    have hlt : Valued.v (((M * n₁ * l.p : ℕ) : Ew k w) * r w) < Valued.v (nu w) := by
      rw [hv w, map_mul]
      have h3 : Valued.v ((M * n₁ * l.p : ℕ) : Ew k w) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
        have := v_mem_pow (u := w) (x := ((M * n₁ * l.p : ℕ) : 𝓞 k)) (m := 1) (by
          rw [pow_one]; push_cast; exact Ideal.mul_mem_left _ _ l.p_mem)
        simpa using this
      calc _ ≤ WithZero.exp (-((1 : ℕ) : ℤ)) * 1 := mul_le_mul' h3 (hr w)
        _ < 1 := by rw [mul_one, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
    have e2 : (m : Ew k w) = nu w - ((M * n₁ * l.p : ℕ) : Ew k w) * r w := by rw [← e1]; ring
    have e3 : ((m : ℚ) : Ew k w) = (m : Ew k w) := by simp
    rw [e3, e2, Valuation.map_sub_eq_of_lt_left _ hlt, hv w]
  have hm0 : (m : ℚ) ≠ 0 := fun h => by
    rw [h] at hvm; simp at hvm
  have hrQ : r ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k := by
    have e1 : r = algebraMap k (Ad k) ((((M * n₁ * l.p : ℕ) : ℚ)⁻¹ : ℚ) : k) * (nu - (m : Ad k)) := by
      have h3 := nat_inv_mul (k := k) hN₃
      have h4 : (((((M * n₁ * l.p : ℕ) : ℚ)⁻¹ : ℚ)) : k) = (((M * n₁ * l.p : ℕ) : k))⁻¹ := by simp
      rw [h4, e, ← mul_assoc, h3, one_mul]
    rw [e1]
    exact mul_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _) (sub_mem (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2 (intCast_mem _ _))
  have hrA : Act b r := act_of_profiniteInt b (isIntegerLimit_of_valued_le_one hrQ hr)
  have hnA : Act b nu := act_of_profiniteInt b hZ
  refine ⟨m, hvm, fun c hc => ?_⟩
  obtain ⟨t, et, ht⟩ := oppositeCentral_inv b l hι hB hs hm0 hc
  have evi : gv c⁻¹ = t ⊗ₜ[k] (1 : B) := et
  have htw : t w = 1 := by rw [ht, if_neg (not_opp_w b l hB hs)]
  replace ht : ∀ u : Pl k, t u = if _root_.UnitarySimilitudeShimura.Opp E₀ w u then (((m : ℚ)⁻¹ : ℚ) : Ew k u) else 1 := ht
  set a : Ad k := algebraMap k (Ad k) (((m : ℚ)⁻¹ : ℚ) : k) with ha
  have ham : a * (m : Ad k) = 1 := by
    have h1 : (m : Ad k) = algebraMap k (Ad k) (((m : ℚ)) : k) := by simp
    rw [h1, ha, ← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hm0]; simp
  have hGG : G * Gi = 1 := adelicValue_mul_inv g₂
  have d1 : dg C G = nu • Gi := by
    calc dg C G = dg C G * (G * Gi) := by rw [hGG, mul_one]
      _ = nu • Gi := by rw [← mul_assoc, hν, t1_smul]
  have d2 : G = nu • dg C Gi := by
    have := congrArg (dg C) d1
    rwa [twistedAdjoint_twistedAdjoint, twistedAdjoint_smul, conj_eq_self_of_mem_QA (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2] at this
  have hwi : pr B w Gi = 1 := by
    have := congrArg (pr B w) hGG
    rwa [map_mul, hw, one_mul, map_one] at this
  have Isd : NonOppositePlacesIdempotent E₀ w l • (Gi - 1) = (Md * n₁) • (NonOppositePlacesIdempotent E₀ w l • y') := by
    have e1 : NonOppositePlacesIdempotent E₀ w l • (Gi - 1) = NonOppositePlacesIdempotent E₀ w l • (IR E₀ w • (Gi - 1)) := ext_localComponent₂ fun u => by
      simp only [NonOppositePlacesIdempotent, IR, pr_Ind_smul]
      by_cases hu : u = w
      · subst hu
        simp [map_sub, hwi]
      · by_cases h3 : _root_.UnitarySimilitudeShimura.Opp E₀ w u <;> simp [hu, h3]
    rw [e1, h2, smul_comm]
  set y₃ : Ad k ⊗[k] B := Md • dg C (NonOppositePlacesIdempotent E₀ w l • y') with hy₃d
  have hy₃ : y₃ ∈ AdelicLattice b := hMd _ (act_IS b l hB hs _ hy')
  have hIad : ∀ x : Ad k ⊗[k] B, OppositePlacesIndicator E₀ w • dg C x = dg C (NonOppositePlacesIdempotent E₀ w l • x) := fun x => by
    rw [twistedAdjoint_smul, c_IS b l hB hs]
  have hdg : OppositePlacesIndicator E₀ w • dg C (Gi - 1) = n₁ • y₃ := by
    rw [hIad, Isd, map_nsmul, hy₃d, smul_smul, mul_comm]
  have hIy : OppositePlacesIndicator E₀ w • y₃ = y₃ := by
    have hI : NonOppositePlacesIdempotent E₀ w l * NonOppositePlacesIdempotent E₀ w l = NonOppositePlacesIdempotent E₀ w l := by rw [NonOppositePlacesIdempotent, Ind_mul]; exact Ind_congr fun u => by tauto
    rw [hy₃d, smul_comm, hIad, smul_smul, hI]
  have hIaG : OppositePlacesIndicator E₀ w • G = nu • (OppositePlacesIndicator E₀ w • (1 : Ad k ⊗[k] B)) + n₁ • (nu • y₃) := by
    have e1 : dg C Gi = 1 + dg C (Gi - 1) := by rw [map_sub, twistedAdjoint_one]; abel
    calc OppositePlacesIndicator E₀ w • G = OppositePlacesIndicator E₀ w • (nu • (1 + dg C (Gi - 1))) := by rw [← e1, ← d2]
      _ = nu • (OppositePlacesIndicator E₀ w • (1 : Ad k ⊗[k] B)) + nu • (OppositePlacesIndicator E₀ w • dg C (Gi - 1)) := by
        simp only [smul_add]
        rw [smul_comm (OppositePlacesIndicator E₀ w) nu, smul_comm (OppositePlacesIndicator E₀ w) nu]
      _ = _ := by rw [hdg, smul_comm nu n₁]
  have hgv : gv (c⁻¹ * g₂) = t • G := by rw [adelicValue_mul, evi, t1_smul]
  set Z := t • G - 1 with hZd
  have pw : PlaceIdempotent w • Z = 0 := ext_localComponent₂ fun u => by
    rw [PlaceIdempotent, pr_Ind_smul, map_zero]; split_ifs with hu
    · subst hu; rw [hZd, map_sub, localProj_smul, htw, one_smul, hw, map_one, sub_self]
    · rfl
  have pr₁ : IR E₀ w • Z = IR E₀ w • (G - 1) := ext_localComponent₂ fun u => by
    simp only [IR, pr_Ind_smul]; split_ifs with hu
    · rw [hZd, map_sub, map_sub, localProj_smul, ht, if_neg hu.2, one_smul]
    · rfl
  have po : OppositePlacesIndicator E₀ w • Z = a • (OppositePlacesIndicator E₀ w • G) - OppositePlacesIndicator E₀ w • (1 : Ad k ⊗[k] B) := ext_localComponent₂ fun u => by
    rw [map_sub, localProj_smul a]
    simp only [OppositePlacesIndicator, pr_Ind_smul]
    split_ifs with hu
    · rw [hZd, map_sub, localProj_smul, ht, if_pos hu, ha, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply]
    · simp
  have eZ : Z = OppositePlacesIndicator E₀ w • Z + IR E₀ w • Z := by
    calc Z = (PlaceIdempotent w + OppositePlacesIndicator E₀ w + IR E₀ w) • Z := by rw [sum_pieces b l hB hs, one_smul]
      _ = _ := by rw [add_smul, add_smul, pw, zero_add]
  set Y₂ : Ad k ⊗[k] B := (a * r * (M : Ad k)) • (OppositePlacesIndicator E₀ w • (1 : Ad k ⊗[k] B)) with hY₂d
  have hY₂ : Y₂ ∈ AdelicLattice b := by
    have e1 : Y₂ = a • (OppositePlacesIndicator E₀ w • (r • (M • (1 : Ad k ⊗[k] B)))) := by
      rw [hY₂d, ← Nat.cast_smul_eq_nsmul (Ad k) M]
      simp only [smul_smul]
      congr 1; ring
    rw [e1]; exact act_inv b l hB hs hvm (hrA _ hMl)
  set Y₃ : Ad k ⊗[k] B := a • (OppositePlacesIndicator E₀ w • (nu • y₃)) with hY₃d
  have hY₃ : Y₃ ∈ AdelicLattice b := act_inv b l hB hs hvm (hnA _ hy₃)
  have e₂ : Y₃ = a • (nu • y₃) := by rw [hY₃d, smul_comm (OppositePlacesIndicator E₀ w) nu, hIy]
  have key1 : (a * nu - 1) • (OppositePlacesIndicator E₀ w • (1 : Ad k ⊗[k] B)) = (n₁ * l.p) • Y₂ := by
    have k0 : a * nu - 1 = ((n₁ * l.p : ℕ) : Ad k) * (a * r * (M : Ad k)) := by
      push_cast at e ⊢
      linear_combination a * e + ham
    rw [k0, mul_smul, ← hY₂d, Nat.cast_smul_eq_nsmul]
  have e₃ : OppositePlacesIndicator E₀ w • Z = (n₁ * l.p) • Y₂ + n₁ • Y₃ := by
    rw [po, hIaG, ← key1, e₂, smul_add, smul_smul, sub_smul, one_smul, smul_comm a n₁]
    abel
  have hfin : Z = n₁ • (l.p • Y₂ + Y₃ + Md • y) := by
    rw [eZ, e₃, pr₁, h1, smul_add, smul_add, smul_smul n₁ l.p, smul_smul n₁ Md, mul_comm n₁ Md]
  exact ⟨l.p • Y₂ + Y₃ + Md • y, add_mem (add_mem (nsmul_mem hY₂ _) hY₃) (nsmul_mem hy _), by rw [hgv]; exact hfin⟩

end TwistedShimuraGeometry.Bd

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
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (IR intM_cw_of_stabilises nat_tend nsmul_cancel pr_Ind_smul)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w) {ψ : Spl B D.N w}
  (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b l hB hs

set_option maxHeartbeats 1000000 in
theorem good_sub (hL : b.IsLoc l ψ) {K₁ : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)} (hK : IsOpen (K₁ : Set (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)))
    (hG : TwistedShimuraCohomology.GoodAt E₀ K₁ ψ) : ∃ i : UnitaryShimuraModels.Lev D, l.Good i ∧ b.K i ≤ K₁ := by
  obtain ⟨g₀, hι⟩ := hL.2
  have hI : Topology.IsInducing (fun x : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C => (gv x, gv x⁻¹)) := TwistedShimuraCohomology.TwistedSimilitudeGroup.isInd
  obtain ⟨M, hM, hMl⟩ := exM b
  have hU1 : (K₁ : Set (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) ∈ 𝓝 (1 : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) := hK.mem_nhds (one_mem K₁)
  rw [hI.nhds_eq_comap, Filter.mem_comap] at hU1
  obtain ⟨T, hT, hTU⟩ := hU1
  have hT' : T ∈ 𝓝 ((1 : Ad k ⊗[k] B), (1 : Ad k ⊗[k] B)) := by simpa [adelicValue_one] using hT
  obtain ⟨T₁, h₁, T₂, h₂, hTT⟩ := mem_nhds_prod_iff.1 hT'
  have hS : {y : Ad k ⊗[k] B | 1 + y ∈ T₁ ∩ T₂} ∈ 𝓝 0 := by
    have hc : Continuous fun y : Ad k ⊗[k] B => 1 + y := by fun_prop
    have h3 : (T₁ ∩ T₂) ∈ 𝓝 ((fun y : Ad k ⊗[k] B => 1 + y) 0) := by
      simp only [add_zero]; exact inter_mem h₁ h₂
    exact hc.continuousAt.preimage_mem_nhds h3
  obtain ⟨n₀, hn₀⟩ := (eventually_smul_mem_of_tendsto_zero b nat_tend hS).exists
  have hn₁ : 0 < n₀ ! := Nat.factorial_pos _
  set n₁ := n₀ ! with hn₁d
  have hn₀' : ∀ y ∈ AdelicLattice b, 1 + n₁ • y ∈ T₁ ∩ T₂ := fun y hy => by
    have := hn₀ y hy
    rwa [Nat.cast_smul_eq_nsmul] at this
  obtain ⟨Md, hMd0, hMd⟩ := den_cpt (AdelicLattice b) (isOpen_adelicLattice b) (fun x => by
    obtain ⟨n, hn, h⟩ := D.tors (b.eV.symm x)
    exact ⟨n, hn, by rw [mem_Lh', map_nsmul]; exact h⟩) ((isCompact_adelicLattice b).image (cont_groupAlgebraAdjoint_t (B := B) C))
  have hMd' : ∀ x ∈ AdelicLattice b, Md • dg C x ∈ AdelicLattice b := fun x hx => hMd _ ⟨x, hx, rfl⟩
  obtain ⟨i, hgood, hi⟩ := exists_lev b l hB hs (N := M * (Md * n₁)) (by positivity)
  have hIR : ∀ δ ∈ i.K, ∃ y ∈ AdelicLattice b, IR E₀ w • (gv (b.eG δ) - 1) = (Md * n₁) • y := fun δ hδ => by
    obtain ⟨y, hy, e⟩ := hi δ hδ _ hMl
    refine ⟨y, hy, nsmul_cancel hM ?_⟩
    have e' : M • (IR E₀ w • (gv (b.eG δ) - 1)) = (M * (Md * n₁)) • y := by
      rw [← e, mul_smul_comm, mul_smul_comm, mul_one, smul_comm]
    rw [e', mul_smul]
  refine ⟨i, hgood, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  change b.eG δ ∈ K₁
  set g := b.eG δ with hg
  have hst := hδ.1
  have hStg := (stab_iff b δ).1 hst
  obtain ⟨ν, hνs, hνv⟩ := sim_to b one_pos (stab_sim b hst)
  have hv : ∀ u : Pl k, Valued.v (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) u) = 1 := fun u => by
    rw [hνv u, Rat.cast_one, map_one]
  obtain ⟨a, hInc, -, -, -⟩ := TwistedShimuraCohomology.TwistedSimilitudeGroup.splitW (C := C) w ψ (UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hs)
  set g₁ := a (TwistedShimuraCohomology.cwG ψ g) with hg₁d
  have hAt := (hInc (TwistedShimuraCohomology.cwG ψ g)).1
  have hcw := (hInc (TwistedShimuraCohomology.cwG ψ g)).2
  have i1 : UnitaryShimuraModels.IsIntegralMatrix₅ (TwistedShimuraCohomology.cw ψ g) := by
    have := intM_cw_of_stabilises l hst; rw [hL.1 δ] at this; exact this
  have i2 : UnitaryShimuraModels.IsIntegralMatrix₅ (TwistedShimuraCohomology.cw ψ g⁻¹) := by
    have := intM_cw_of_stabilises l (δ := δ⁻¹) fun y => by rw [← hst, smul_inv_smul]
    rw [hL.1 δ⁻¹, map_inv] at this; exact this
  have j1 : UnitaryShimuraModels.IsIntegralMatrix₅ (TwistedShimuraCohomology.cw ψ g₁) := by
    have : TwistedShimuraCohomology.cw ψ g₁ = TwistedShimuraCohomology.cw ψ g := congrArg Units.val hcw
    rw [this]; exact i1
  have j2 : UnitaryShimuraModels.IsIntegralMatrix₅ (TwistedShimuraCohomology.cw ψ g₁⁻¹) := by
    have : TwistedShimuraCohomology.cw ψ g₁⁻¹ = TwistedShimuraCohomology.cw ψ g⁻¹ := by
      have h3 : TwistedShimuraCohomology.cwG ψ g₁⁻¹ = TwistedShimuraCohomology.cwG ψ g⁻¹ := by rw [map_inv, map_inv, hcw]
      exact congrArg Units.val h3
    rw [this]; exact i2
  have hg₁K : g₁ ∈ K₁ := hG.2.1 g₁ hAt j1 j2
  have hg₁St := stabilizes_of_integral_local b l hι hB hs hAt j1 j2
  have hsup₁ := pr_eq_one_of_localAtPlace b l hB hs hAt
  have hsup₁' : ∀ u : Pl k, u ≠ w → ¬ TwistedShimuraCohomology.Opp E₀ w u → pr B u (gv g₁⁻¹) = 1 := fun u hu ho => by
    have := congrArg (pr B u) (adelicValue_inv_mul g₁)
    rwa [map_mul, hsup₁ u hu ho, mul_one, map_one] at this
  set g₂ := g₁⁻¹ * g with hg₂
  have hw₂ : pr B w (gv g₂) = 1 := TwistedShimuraCohomology.TwistedSimilitudeGroup.pr_eq_one_of_localComponent_eq_one ψ (by rw [hg₂, map_mul, map_inv, hcw, inv_mul_cancel])
  obtain ⟨y, hy, e1⟩ := hIR δ hδ
  obtain ⟨y', hy', e2⟩ := hIR δ⁻¹ (inv_mem hδ)
  rw [map_inv] at e2
  have e1' : IR E₀ w • (gv g₂ - 1) = (Md * n₁) • y := by
    rw [← e1]
    refine ext_localComponent₂ fun u => ?_
    simp only [IR, pr_Ind_smul]
    split_ifs with hu
    · rw [map_sub, map_sub, hg₂, adelicValue_mul, map_mul, hsup₁' u hu.1 hu.2, one_mul]
    · rfl
  have e2' : IR E₀ w • (gv g₂⁻¹ - 1) = (Md * n₁) • y' := by
    rw [← e2]
    refine ext_localComponent₂ fun u => ?_
    simp only [IR, pr_Ind_smul]
    split_ifs with hu
    · rw [map_sub, map_sub, hg₂, mul_inv_rev, inv_inv, adelicValue_mul, map_mul, hsup₁ u hu.1 hu.2, mul_one]
    · rfl
  have hun : dg C (gv g₁⁻¹) * gv g₁⁻¹ = 1 := by
    obtain ⟨t, ht, e⟩ := hAt
    have ev' : gv g₁⁻¹ = (t⁻¹).1.1 := by change ((g₁.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val = _; rw [← e]; rfl
    rw [ev']; exact (mem_U_t C).1 (t⁻¹).2
  have hνG : dg C (gv g₂) * gv g₂ = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) := by
    rw [hg₂, adelicValue_mul, twistedAdjoint_mul, mul_assoc, ← mul_assoc (dg C (gv g₁⁻¹)), hun, one_mul]
    exact TwistedShimuraCohomology.TwistedSimilitudeGroup.sim_iff.1 hνs
  obtain ⟨m, hvm, H⟩ := est b l hι hB hs hn₁ hMd' ν hνG hv hw₂ hy hy' e1' e2'
  have hm0 : (m : ℚ) ≠ 0 := fun h => by
    rw [h] at hvm; simp at hvm
  obtain ⟨c, hc, -, -⟩ := (TwistedShimuraCohomology.TwistedSimilitudeGroup.exists_unique_isTwistedOppositeCentral (B := B) (C := C) hB w (m : ℚ) hs hm0).2
  have hcK : c ∈ K₁ := hG.2.2 _ c hvm hc
  obtain ⟨Y, hY, eY⟩ := H c hc
  set g₃ := c⁻¹ * g₂ with hg₃
  have hSt₃ : TwistedStabilisesAdelicLattice b g₃ := TwistedStabilisesAdelicLattice.mul b (TwistedStabilisesAdelicLattice.inv b (stabilizes_of_oppositeCentral b l hι hB hs hvm hc)) (TwistedStabilisesAdelicLattice.mul b (TwistedStabilisesAdelicLattice.inv b hg₁St) hStg)
  have e3 : gv g₃ = 1 + n₁ • Y := by rw [← eY]; abel
  have e4 : gv g₃⁻¹ = 1 + n₁ • (-(gv g₃⁻¹ * Y)) := by
    have h5 := adelicValue_inv_mul g₃
    rw [e3, mul_add, mul_one, mul_smul_comm] at h5
    rw [smul_neg, ← h5]; abel
  have hK₃ : g₃ ∈ K₁ := by
    refine hTU (hTT ⟨?_, ?_⟩)
    · change gv g₃ ∈ T₁; rw [e3]; exact (hn₀' Y hY).1
    · change gv g₃⁻¹ ∈ T₂; rw [e4]; exact (hn₀' _ (neg_mem (hSt₃.2 Y hY))).2
  have hfin : g = g₁ * (c * g₃) := by
    rw [hg₃, hg₂]; group
  rw [hfin]
  exact mul_mem hg₁K (mul_mem hcK hK₃)

end TwistedShimuraGeometry.Bd

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels

theorem pelDatumDictionary_holds : PELDatumDictionary := by
  intro k E₀ _ _ B _ _ _ _ _ C φ₀ D _ b hB
  refine ⟨fun i => ⟨Bd.K_open b i, Bd.K_cpt b i⟩, fun i U hU => Bd.K_small b i hU,
    fun δ c hc => ⟨Bd.sim_to b hc, fun ⟨ν, h1, h2⟩ => Bd.sim_of b hc ν h1 h2⟩,
    fun i h => Bd.adelicDictionaryFourthClause_holds k E₀ B C φ₀ D b i h, fun w l ψ hL hs =>
    ⟨Bd.triv_iff b l hB hs, Bd.InN_iff b l hB hs Bd.pQv_holds hL,
      fun a hst h1 h2 h3 => Bd.InN_of b l hB hs hL a hst h1 h2 h3,
      fun δ c a h1 h2 h3 h4 => Bd.Fr_part b l hB hs hL a h1 h2 h3 h4,
      fun i hg => Bd.goodAt b l hB hs hL i hg, fun K₁ hK hG => Bd.good_sub b l hB hs hL hK hG,
      fun ψ' => Bd.changeOfSplitting_holds k B C D.N w ψ ψ' (UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hs)⟩⟩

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
namespace TwistedShimuraGeometry.Done
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Done
export _root_.UnitaryShimuraModels.Done (moduliObjectBaseChange_holds shEx shProj)
theorem genFib : GenFib := genericFibre_of manyW_holds shEx shProj shimuraFieldBaseChange_holds moduliObjectBaseChange_holds
end TwistedShimuraGeometry.Done

end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
namespace TwistedShimuraGeometry.Done
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Done
export _root_.UnitaryShimuraModels.Done (act corrEx entry hasse heckeMap igCalc igRed lieScalEx levelStructureCalculus_holds₂ moduliObjectBaseChange_holds hodgeBundleExists_holds₂ redCalc relCalc shEx shProj shSmooth towerPointCalculus_holds wSpec)
theorem unIff : UniformisationRelIffHom := uniformisationRelIffHom_of UnitarySimilitudeShimura.un0
theorem genPure_of (pe : PerEx) : GenPure :=
  generic_purity shEx shimuraFieldBaseChange_holds heckeMap genFib pe realApproximation_holds UnitarySimilitudeShimura.pure unIff levelStructureCalculus_holds₂ entry relCalc
theorem genSmooth_of (pe : PerEx) (bd : PELDatumDictionary) : GenSmooth :=
  genericSmooth_of manyW_holds shEx shProj moduliObjectBaseChange_holds existsLocalSetting_holds shSmooth bd (genPure_of pe)
theorem shVar_of' (br : AlgebraDatumExists) (bd : PELDatumDictionary) (ue : UniformisationExists) (um : CMPointsAlgebraic) (pe : PerEx)
    (lu : LiftUniq) (le : LiftEx) (lm : LieConditionConnectedLine) : TwistedShimuraCohomology.ShVar :=
  shVar_of UnitarySimilitudeShimura.un br bd
    (exists_tower₂ shEx heckeMap genFib (genSmooth_of pe bd) glue_holds₂ relCalc act entry levelStructureCalculus_holds₂ bd towerPointCalculus_holds ue unIff um)
    (exists_model₂ moduliObjectBaseChange_holds shEx levelStructureCalculus_holds₂ entry relCalc modelUniquenessDescent_holds specL_holds clos_holds redCalc wSpec igCalc igRed lu le
      locAlg_holds existsLocalSetting_holds shProj shSmooth (genPure_of pe) genFib heckeMap glue_holds₂ bd corrEx lm lieScalEx towerPointCalculus_holds
      unIff)
    model_conjugation_holds
    (affineness_holds shEx shProj hodgeBundleExists_holds₂ pe (UnitarySimilitudeShimura.amp UnitarySimilitudeShimura.poincareSeriesOnBall_holds) ampleSpread_holds hasse genFib (genSmooth_of pe bd) shimuraFieldBaseChange_holds
      moduliObjectBaseChange_holds)
    manyW_holds shEx
end TwistedShimuraGeometry.Done

end
section
namespace TwistedShimuraGeometry.Done
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Done
export _root_.UnitaryShimuraModels.Done (act entry lieMdl liftEx liftUniq levelStructureCalculus_holds₂ moduliObjectBaseChange_holds relCalc shEx towerPointCalculus_holds)
theorem uniformisationExists_holds : UniformisationExists := uniformisationExists_of UnitarySimilitudeShimura.un0 entry
theorem unSurj : UniformisationSurjective₂ := uniformisationSurjective_holds₂ UnitarySimilitudeShimura.un0
theorem cmPointsAlgebraic_holds : CMPointsAlgebraic := cmPointsAlgebraic_of uniformisationExists_holds unSurj unIff towerPointCalculus_holds shEx entry levelStructureCalculus_holds₂ relCalc act moduliObjectBaseChange_holds
theorem shVar_of'' (br : AlgebraDatumExists) (bd : PELDatumDictionary) (pe : PerEx) : TwistedShimuraCohomology.ShVar :=
  shVar_of' br bd uniformisationExists_holds cmPointsAlgebraic_holds pe liftUniq liftEx lieMdl
end TwistedShimuraGeometry.Done

end
section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
theorem Done.perEx : PerEx :=
  period_exists_of_uniformisation Done.per Done.uniformisationExists_holds Done.unSurj Done.unIff Done.entry Done.levelStructureCalculus_holds₂ Done.relCalc Done.moduliObjectBaseChange_holds
theorem shVar : TwistedShimuraCohomology.ShVar := Done.shVar_of'' algebraDatumExists_holds pelDatumDictionary_holds Done.perEx
end TwistedShimuraGeometry

end
end HilbertGaloisRepresentation
end
end
