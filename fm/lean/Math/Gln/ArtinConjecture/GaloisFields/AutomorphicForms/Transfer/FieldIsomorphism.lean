import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Transfer.IdentityRestriction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.DegreeOneInductionRestriction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)

theorem finrank_one {A B : Type} [Field A] [Field B] [Algebra A B] [Algebra B A]
    (h' : ∀ b : B, algebraMap A B (algebraMap B A b) = b) : Module.finrank A B = 1 :=
  finrank_eq_one (1 : B) one_ne_zero fun w => ⟨algebraMap B A w, by rw [Algebra.smul_def, mul_one, h']⟩

theorem isobaricDatum_single {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) : isobaricSumDatum (single f) = cuspFormDatum f := by
  funext v m
  show ∑ i : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  simp [single]

section
variable (hm : Main) (hd : WeakTransferIffDataEq) (hops : Ops)
include hm

theorem form_iso {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hops : Ops) {F : Type} [Field F]
    [NumberField F] {f : RamanujanSelberg.Form F} (hf : Sph f.φ) {φ ψ : Fam F} (h : OfForm r f φ) (h' : OfForm r f ψ) :
    IsLocallyIsomorphicFamily φ ψ := by
  have e := (hops.1 a ε r hL F F).2.2.2.2.2 f
  exact ((hm.comp a ε r hL F (single f) fun _ => hf).2 φ ((e φ).2 h)).2.2.2 ψ ((e ψ).2 h')

include hd hops

theorem form_dat {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F : Type} [Field F]
    [NumberField F] {f : RamanujanSelberg.Form F} (hf : Sph f.φ) {φ : Fam F} (h : OfForm r f φ) : HasDat φ (cuspFormDatum f) := by
  have e := (hops.1 a ε r hL F F).2.2.2.2.2 f
  have := ((hm.comp a ε r hL F (single f) fun _ => hf).2 φ ((e φ).2 h)).2.1
  rwa [isobaricDatum_single] at this

theorem dat_ae {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F : Type} [Field F]
    [NumberField F] {S : RamanujanSelberg.RealIsobaricSum F} (hS : IsSum S) {φ : Fam F} {b : Dat F} (h : OfSum r S φ) (hb : HasDat φ b) :
    EqAtAlmostAllPlaces (isobaricSumDatum S) b := by
  have h1 := ((hm.comp a ε r hL F S hS.2).2 φ h).2.1
  exact (((hops.2.1 a ε r hL F F).2.2.2.2.2 φ φ (isobaricSumDatum S) b h1 hb).1 (Filter.Eventually.of_forall fun _ => rfl)).2

theorem push {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B] [Algebra B A]
    (h' : ∀ b : B, algebraMap A B (algebraMap B A b) = b) (S : RamanujanSelberg.RealIsobaricSum A) (hS : IsSum S) :
    ∃ S' : RamanujanSelberg.RealIsobaricSum B, IsSum S' ∧ ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ θ, OfSum r S θ →
      ∃ θ' : Fam B, Res θ θ' ∧ OfSum r S' θ' := by
  choose g hg using fun i => hm.one A B (finrank_one h') (S.f i) (hS.2 i)
  refine ⟨⟨S.r, g, fun _ => 0⟩, ⟨fun _ => rfl, fun i => ((hd A B).2.2.2 _ _ (hg i).1).2 (0 : Fin 1)⟩, ?_⟩
  intro a ε r hL θ hθ
  obtain ⟨θ', hθ'⟩ := ((hops.1 a ε r hL A B).1 θ θ).2.2.2.2
  refine ⟨θ', hθ', ofSum_res hm.llc.2.1 hS.1 hθ hθ' g fun i η hη => ?_⟩
  obtain ⟨φ, ψ, h1, h2, h3⟩ := (hg i).2 a ε r hL
  exact ⟨ψ, res_congr (form_iso hm hL hops (hS.2 i) h1 hη) h2, ((hops.1 a ε r hL B B).2.2.2.2.2 _ _).1 h3⟩

variable {F K k k' : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field k] [NumberField k]
  [Field k'] [NumberField k'] [Algebra F K] [Algebra k k'] [Algebra F k] [Algebra k F] [Algebra K k'] [Algebra k' K]
  (hFk : ∀ x : F, algebraMap k F (algebraMap F k x) = x) (hkF : ∀ x : k, algebraMap F k (algebraMap k F x) = x)
  (hKk : ∀ x : K, algebraMap k' K (algebraMap K k' x) = x) (hkK : ∀ x : k', algebraMap K k' (algebraMap k' K x) = x)
  (hc : ∀ x : F, algebraMap K k' (algebraMap F K x) = algebraMap k k' (algebraMap F k x))
include hFk hkF hKk hkK hc

theorem exists_exactBaseChange_of_fieldIso (hB : ∀ f : RamanujanSelberg.Form k, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum k', ExB f S)
    (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : ∃ S : RamanujanSelberg.RealIsobaricSum K, ExB f S := by
  obtain ⟨g, hg⟩ := hm.one F k (finrank_one hkF) f hf
  have hgs : Sph g.φ := ((hd F k).2.2.2 _ _ hg.1).2 (0 : Fin 1)
  obtain ⟨S, hS⟩ := hB g hgs
  obtain ⟨S', hS', hpush⟩ := push hm hd hops hKk S ((hd k k').2.2.2 _ _ hS.1)
  letI : Algebra F k' := ((algebraMap k k').comp (algebraMap F k)).toAlgebra
  haveI : IsScalarTower F k k' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower F k' K := IsScalarTower.of_algebraMap_eq fun x => by
    show _ = algebraMap k' K (algebraMap k k' (algebraMap F k x))
    rw [← hc, hKk]
  have main : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∃ (φ : Fam F) (θ : Fam K), OfForm r f φ ∧ Res φ θ ∧ OfSum r S' θ := by
    intro a ε r hL
    obtain ⟨φ, θ₁, h1, h2, h3⟩ := hg.2 a ε r hL
    obtain ⟨θ₁', θ, h4, h5, h6⟩ := hS.2 a ε r hL
    obtain ⟨θ', h7, h8⟩ := hpush a ε r hL θ h6
    have hi := form_iso hm hL hops hgs (((hops.1 a ε r hL k k).2.2.2.2.2 _ _).1 h3) h4
    have h9 : Res φ θ₁' := ((hops.1 a ε r hL F k).2.2.2.2.1 φ θ₁ θ₁' h2).2 hi
    have h10 : Res φ θ := ((hops.2.2.1 F k).2.2.2.2 k' φ θ₁' θ).1 h9 h5
    exact ⟨φ, θ', h1, ((hops.2.2.1 F k').2.2.2.2 K φ θ θ').1 h10 h7, h8⟩
  obtain ⟨a, ε, r, hL⟩ := hm.llc.2.2.1
  obtain ⟨φ, θ, h1, h2, h3⟩ := main a ε r hL
  have hb := ((hops.2.1 a ε r hL F K).2.1 φ θ h2).2.2.2 _ (form_dat hm hd hops hL hf h1)
  exact ⟨S', ((hd F K).2.1 f S' hf hS').2 (dat_ae hm hd hops hL hS' h3 hb), main⟩

theorem exists_exactInduction_of_fieldIso (hI : ∀ f : RamanujanSelberg.Form k', Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum k, ExI f S)
    (f : RamanujanSelberg.Form K) (hf : Sph f.φ) : ∃ S : RamanujanSelberg.RealIsobaricSum F, ExI f S := by
  obtain ⟨g, hg⟩ := hm.one K k' (finrank_one hkK) f hf
  have hgs : Sph g.φ := ((hd K k').2.2.2 _ _ hg.1).2 (0 : Fin 1)
  obtain ⟨S, hS⟩ := hI g hgs
  obtain ⟨S', hS', hpush⟩ := push hm hd hops hFk S ((hd k k').2.2.1 _ _ hS.1)
  letI : Algebra F k' := ((algebraMap k k').comp (algebraMap F k)).toAlgebra
  haveI : IsScalarTower F k k' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower F k' K := IsScalarTower.of_algebraMap_eq fun x => by
    show _ = algebraMap k' K (algebraMap k k' (algebraMap F k x))
    rw [← hc, hKk]
  have hsan := hm.llc.2.1
  have main : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∃ (φ : Fam K) (θ : Fam F), OfForm r f φ ∧ Ind φ θ ∧ OfSum r S' θ := by
    intro a ε r hL
    obtain ⟨φ, θ₁, h1, h2, h3⟩ := hg.2 a ε r hL
    obtain ⟨θ₁', θ, h4, h5, h6⟩ := hS.2 a ε r hL
    obtain ⟨θ', h7, h8⟩ := hpush a ε r hL θ h6
    have hi := form_iso hm hL hops hgs (((hops.1 a ε r hL k' k').2.2.2.2.2 _ _).1 h3) h4
    have h9 : Ind φ θ₁ := res_ind hkK hKk hsan (res_symm hKk hkK hsan hops.1 hops.2.2.1 hL h2)
    have h10 : Ind φ θ₁' := ((hops.1 a ε r hL k' K).2.2.2.1 φ θ₁ θ₁' h9).2 hi
    have h11 : Ind θ θ' := res_ind hFk hkF hsan (res_symm hkF hFk hsan hops.1 hops.2.2.1 hL h7)
    have h12 : Ind θ₁' θ' := ((hops.2.2.1 F k).2.2.2.2 k' θ' θ θ₁').2 h5 h11
    exact ⟨φ, θ', h1, ((hops.2.2.1 F k').2.2.2.2 K θ' θ₁' φ).2 h10 h12, h8⟩
  obtain ⟨a, ε, r, hL⟩ := hm.llc.2.2.1
  obtain ⟨φ, θ, h1, h2, h3⟩ := main a ε r hL
  have hb := ((hops.2.1 a ε r hL F K).1 φ θ h2).2.2.2 _ (form_dat hm hd hops hL hf h1)
  exact ⟨S', ((hd F K).1 f S' hf hS').2 (dat_ae hm hd hops hL hS' h3 hb), main⟩

end

end ArtinGaloisProofs.DegreeOneInductionRestriction

theorem ArtinGalois.GaloisBaseChangeReductions.mainTheoremOfGaloisCase_holds : ArtinGalois.GaloisBaseChangeReductions.MainTheoremOfGaloisCase := by
  unfold ArtinGalois.GaloisBaseChangeReductions.MainTheoremOfGaloisCase
  intro hlent hm hops hemb hsa hib hg hart
  refine ⟨hm.llc, hart.1, hart.2, fun a ε r hL => ⟨(hlent.fn.1.2.2 a ε r hL).1, ?_, ?_⟩⟩
  · intro F _ _ _ N ρ hρ hN hirr _
    obtain ⟨k, k', _, _, hle, e, e', hcom, hgF, hgK⟩ := hemb F F
    have hq := hgF inferInstance
    exact hsa a ε r hL F k e N ((hg k k le_rfl hq hq).1 N) N ρ hρ hN hirr le_rfl
  · intro F K _ _ _ _ _ _ _
    obtain ⟨k, k', _, _, hle, e, e', hcom, hgF, hgK⟩ := hemb F K
    obtain ⟨-, hB, hI⟩ := hg k k' hle (hgF inferInstance) (hgK inferInstance)
    letI := ArtinGalois.Top.alg hle
    letI : Algebra F k := e.toRingHom.toAlgebra
    letI : Algebra k F := e.symm.toRingHom.toAlgebra
    letI : Algebra K k' := e'.toRingHom.toAlgebra
    letI : Algebra k' K := e'.symm.toRingHom.toAlgebra
    have hc : ∀ x : F, algebraMap K k' (algebraMap F K x) = algebraMap k k' (algebraMap F k x) :=
      fun x => Subtype.ext (hcom x)
    obtain ⟨hi, hb⟩ := hib a ε r hL F K fun _ => True
    refine ⟨fun n π x hπ hx => hi (fun f hf _ => ?_) n π x trivial hπ hx,
      fun n π x hπ hx => hb (fun f hf _ => ?_) n π x trivial hπ hx⟩
    · exact ArtinGaloisProofs.DegreeOneInductionRestriction.exists_exactInduction_of_fieldIso hm ArtinGalois.Pair.weakTransferIffDataEq_holds hops e.symm_apply_apply e.apply_symm_apply
        e'.symm_apply_apply e'.apply_symm_apply hc hI f hf
    · exact ArtinGaloisProofs.DegreeOneInductionRestriction.exists_exactBaseChange_of_fieldIso hm ArtinGalois.Pair.weakTransferIffDataEq_holds hops e.symm_apply_apply e.apply_symm_apply
        e'.symm_apply_apply e'.apply_symm_apply hc hB f hf
