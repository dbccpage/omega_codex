import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]
def isobaricPairGammaFactor (X A : Isob k) (v : Pl k) (s : ℂ) : ℂ :=
  (X.map fun π => (A.map fun ρ => gam (localComponentClass π.f v) (localComponentClass ρ.f v) (ψv v) s).prod).prod
theorem gamma_multiset_bind_left {x : Pt} {ι : Type*} (t : Multiset ι) (F : ι → Multiset (Cl x)) (T : Multiset (Cl x))
    (ψ : AddChar x.K Circle) : multisetGammaFactor (t.bind F) T ψ = fun s => (t.map fun i => multisetGammaFactor (F i) T ψ s).prod :=
  multisetGamma_sum_left t F
theorem gamma_multiset_bind_right {x : Pt} {ι : Type*} (t : Multiset ι) (F : ι → Multiset (Cl x)) (S : Multiset (Cl x))
    (ψ : AddChar x.K Circle) : multisetGammaFactor S (t.bind F) ψ = fun s => (t.map fun i => multisetGammaFactor S (F i) ψ s).prod :=
  multisetGamma_sum_right t F
theorem cuspidal_isobaric_support (I : In) (A : Isob k) (v : Pl k) : AllCuspidal (isobaricSupport A v) := fun _ m => cuspidal_of_mem_isobaric_support I m
theorem isobaricPairGammaFactor_eq_gamma_support (I : In) (X A : Isob k) (v : Pl k) : MeromorphicEq (isobaricPairGammaFactor X A v) (multisetGammaFactor (isobaricSupport X v) (isobaricSupport A v) (ψv v)) := by
  have G := standardAddChar_good v
  refine (MeromorphicEq.mprod X fun π _ => MeromorphicEq.mprod A fun ρ _ => gam_supp G (dim_localComponentClass_pos I π v) (dim_localComponentClass_pos I ρ v)
    (generic_localClass' I π v) (generic_localClass' I ρ v)).trans (MeromorphicEq.of_eq fun s => ?_)
  rw [isobaricSupport, gamma_multiset_bind_left]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun π _ => ?_)
  rw [isobaricSupport, gamma_multiset_bind_right]
theorem gamma_character_eq_gamma_twist {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {χ : Chr x} (kχ : Continuous χ)
    {T : Multiset (Cl x)} (hT : AllCuspidal T) : multisetGammaFactor {ch χ} T ψ = multisetGammaFactor (T.map (tw χ)) {ch 1} ψ := by
  have c1 : AllCuspidal ({ch 1} : Multiset (Cl x)) := by simpa [AllCuspidal] using cuspidal_charClass (x := x) continuous_const
  have e : ({ch χ} : Multiset (Cl x)) = ({ch 1} : Multiset (Cl x)).map (tw χ) := by
    have h1 : χ * (1 : Chr x) = χ := by ext u; simp
    rw [Multiset.map_singleton, twist_charClass, h1]
  rw [e, multisetGamma_map_twist_comm G kχ c1 hT, multisetGamma_comm G c1 (hT.tw kχ)]
theorem gam_dat (I : In) {τ : CF k} {v : Pl k} {D : Multiset (Cl (ptV k v))} (g : AllClassesGenericPosDim (ψv v) D) :
    MeromorphicEq (fun s => (D.map fun a => gam (localComponentClass τ.f v) a (ψv v) s).prod) (multisetGammaFactor (supp (localComponentClass τ.f v)) (D.bind supp) (ψv v)) := by
  have G := standardAddChar_good v
  refine (MeromorphicEq.mprod D fun a m => gam_supp G (dim_localComponentClass_pos I τ v) (g a m).1 (generic_localClass' I τ v) (g a m).2).trans (MeromorphicEq.of_eq fun s => ?_)
  rw [gamma_multiset_bind_right]
theorem generic_bind_support {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {D : Multiset (Cl x)} (g : AllClassesGenericPosDim ψ D) : AllClassesGenericPosDim ψ (D.bind supp) :=
  fun a m => by
    have c := cuspidal_bind_support (fun a m => (g a m).1) a m
    exact ⟨c.pos, c.gp G⟩
theorem gamma_datum_eq_gamma_support (I : In) {X Z : Isob k} {τ : CF k} {μ : Hecke k} {v : Pl k} (hsX : SphI X v) :
    MeromorphicEq (fun s => ((TwistedTensorDatum X Z μ v).map fun a => gam (localComponentClass τ.f v) a (ψv v) s).prod)
      fun s => ((isobaricSupport X v).map fun c => multisetGammaFactor ((isobaricSupport Z v).map (tw (xc μ v c))) (supp (localComponentClass τ.f v)) (ψv v) s).prod := by
  have G := standardAddChar_good v
  have gT := gn_tenL_isobaric I (twI μ X) Z v
  have e0 : MeromorphicEq (fun s => ((TwistedTensorDatum X Z μ v).map fun a => gam (localComponentClass τ.f v) a (ψv v) s).prod)
      (multisetGammaFactor (supp (localComponentClass τ.f v)) ((localTensorMultiset (twI μ X) Z v).bind supp) (ψv v)) := by
    unfold TwistedTensorDatum; split_ifs with h
    · have := gam_dat I (τ := τ) (generic_bind_support G gT)
      rwa [bind_support_of_cuspidal (cuspidal_bind_support fun a m => (gT a m).1)] at this
    · exact gam_dat I gT
  refine e0.trans (MeromorphicEq.of_eq fun s => ?_)
  have gZ := gn_locI_isobaric I Z v
  rw [tenL_twI_eq_bind_supI I hsX, Multiset.bind_assoc, gamma_multiset_bind_right]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun c m => ?_)
  have kχ := continuous_support_character (μ := μ) I m
  rw [show ((isobaricLocalClasses Z v).map (tw (xc μ v c))).bind supp = (isobaricSupport Z v).map (tw (xc μ v c)) by
      rw [bind_tw kχ fun a m => (gZ a m).1, ← isobaric_support_eq_bind],
    multisetGamma_comm G (allCuspidal_support (dim_localComponentClass_pos I τ v)) ((cuspidal_isobaric_support I Z v).tw kχ)]
theorem loc_gam' [Fact CharCusp] (I : In) {X Z A : Isob k} {τ : CF k} {μ : Hecke k} {v : Pl k} (hsX : SphI X v)
    {c : ℂ} (hG : ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A (oneI k) v χ) fun s => c * isobaricTwistedLocalGamma Z {τ} v χ s) :
    MeromorphicEq (isobaricPairGammaFactor (twI μ X) A v) fun s => c ^ rank X * ((TwistedTensorDatum X Z μ v).map fun a => gam (localComponentClass τ.f v) a (ψv v) s).prod := by
  have G := standardAddChar_good v
  have one : isobaricSupport (oneI k) v = {ch 1} := by
    simp only [isobaricSupport, oneI, Multiset.singleton_bind]
    rw [BaseChangeAndInduction.Ar.localClass_one₂]; exact (cuspidal_charClass continuous_const).supp
  have sτ : isobaricSupport {τ} v = supp (localComponentClass τ.f v) := by simp [isobaricSupport]
  refine (isobaricPairGammaFactor_eq_gamma_support I _ A v).trans ?_
  refine MeromorphicEq.trans ?_ ((MeromorphicEq.rfl (f := fun _ => c ^ rank X)).mul (gamma_datum_eq_gamma_support I hsX).symm)
  have e1 : multisetGammaFactor (isobaricSupport (twI μ X) v) (isobaricSupport A v) (ψv v) =
      fun s => ((isobaricSupport X v).map fun e => multisetGammaFactor {ch (xc μ v e)} (isobaricSupport A v) (ψv v) s).prod := by
    rw [isobaricSupport_twist I]; funext s
    simp only [multisetGammaFactor, Multiset.map_map, Function.comp_apply]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun e m => ?_)
    rw [(cc_tw_sph I hsX m).1]; simp
  rw [e1]
  refine (MeromorphicEq.mprod (isobaricSupport X v) (G := fun e s => c * multisetGammaFactor ((isobaricSupport Z v).map (tw (xc μ v e))) (supp (localComponentClass τ.f v)) (ψv v) s)
    fun e m => ?_).trans (MeromorphicEq.of_eq fun s => ?_)
  · have kχ := continuous_support_character (μ := μ) I m
    have := hG _ kχ
    simp only [isobaricTwistedLocalGamma, one, sτ] at this
    rwa [gamma_character_eq_gamma_twist G kχ (cuspidal_isobaric_support I A v)]
  · rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, card_isobaricSupport_of_spherical I hsX]
end AutomorphicTensorProduct.TensorLocalData
