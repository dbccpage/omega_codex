import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.LocalProduct
import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.GammaFromParameter
import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalPlaces.FamilyMember
import Gln.ArtinConjecture.GaloisFields.Families.LocalComponents.Tempered
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.InertSatakeParameters
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.SatakeNonzero
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.Main
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} {n N r : ℕ}
open ArtinGaloisProofs.g1true in
theorem EpsMemS.point (hM : MemShape) (hk : BaseField k) {Tw : Tower2 k} (hN : Tw.N = 2 * n + 1) {i : ArtinGalois.PW.Fam Tw} {t} (mem : t ∈ i.2.1)
    (ht : t ∈ Tw.Floor i.1) (v : (places k).V) (hs : (places k).split v) (hv : v.1 ∉ Tw.S) (m : ℕ) :
    (((ArtinGalois.PW.zeta Tw i v : ℂ) • (pointAt Tw n i t v).val.val) ^ m).trace = ((satAt Tw t v.1).map (· ^ m)).sum := by
  have hnorm := (hM k Tw n i.1 hk hN t ht v.1 hv).1
  have hcard : (satAt Tw t v.1).card = 2 * n + 1 := (satAt_card Tw ht _ hv).trans hN
  have hz0 : (zeta Tw i v : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hd : ∀ a : Fin (2 * n + 1), ‖(satAt Tw t v.1).toList.getD a.val 1‖ = 1 := by
    intro a
    have hl : a.val < (satAt Tw t v.1).toList.length := by rw [Multiset.length_toList, hcard]; exact a.isLt
    rw [List.getD_eq_getElem _ _ hl]
    exact hnorm _ (Multiset.mem_toList.1 (List.getElem_mem hl))
  have hU : Matrix.diagonal (fun a : Fin (2 * n + 1) =>
      ((zeta Tw i v : ℂ))⁻¹ * ((satAt Tw t v.1).toList.getD a.val 1)) ∈ ArtinGalois.AW.OddUnitaryGroup n := by
    refine diagonal_mem_UN _ fun a => ?_
    rw [norm_mul, hd a, norm_inv, Circle.norm_coe, inv_one, one_mul]
  have hG : (⟨_, hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ ArtinGalois.AW.grp n ((places k).split v) := by
    show if (places k).split v then _ else _
    rw [if_pos hs]
    show Matrix.det (Matrix.diagonal _) = 1
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib, prod_getD _ hcard, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, zeta_spec hM hk Tw n hN i v hv t mem, hN, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hz0)]
  have hval : (pointAt Tw n i t v).val.val = Matrix.diagonal (fun a : Fin (2 * n + 1) =>
      ((zeta Tw i v : ℂ))⁻¹ * ((satAt Tw t v.1).toList.getD a.val 1)) := by
    rw [pointAt, if_pos hs]
    exact mkG_val _ _ hU hG
  rw [hval, smul_diag_pow_trace]
  simp only [mul_inv_cancel_left₀ hz0]
  rw [sum_getD _ hcard]

open ArtinGaloisProofs.TowerMemberLocalComponents ArtinGaloisProofs.FamilyCount in
theorem member_split (hP : Tf.FunctionalEquationPremises) (hk : BaseField k) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {Tw : Tower2 k} (hN : Tw.N = 2 * n + 1)
    {i : ArtinGalois.PW.Fam Tw} {t} (ht : t ∈ i.2.1) {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ} {hφ}
    (hm : Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩) (v : (places k).V) (h : (places k).split v)
    (hv : v ∉ (W0 T Tw n gc).S) : ∃ τ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1), ArtinGalois.Aut.Loc (g.Qs v h).w φ τ ∧ (rr _ _ τ).IsTemperedParameter ∧
      ∃ g' : grp n ((places k).split v), IsUnramifiedWithPowerSums τ fun m => ((((W0 T Tw n gc).ζ i v : ℂ) • g'.val.val) ^ m).trace := by
  obtain ⟨tr, -, -, -, -, e1, -, -, -, ms, np, -, -, sl, -, -, sp, -⟩ := hP
  suffices ∀ w, w = v.1 → ∃ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1), ArtinGalois.Aut.Loc w φ τ ∧ (rr _ _ τ).IsTemperedParameter ∧
    ∃ g' : grp n ((places k).split v), IsUnramifiedWithPowerSums τ fun m => (((ArtinGalois.PW.zeta Tw i v : ℂ) • g'.val.val) ^ m).trace from this _ (g.hs v h).1
  rintro _ rfl
  have s := member_sph hm
  choose σ l _ using comp_gen tr _ s
  have off : v.1 ∉ Tw.S := fun m => hv (Finset.mem_subtype.2 m)
  refine ⟨σ _, l _, ?_, pointAt Tw n i t v, fun a ε r hL => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex tr.comp hL s
    obtain ⟨w, m⟩ := Tw.ne
    obtain ⟨temp, -⟩ := tr.caraianiRamanujanSupercuspidalCase a ε rr hL k ⟨_, _, φ, hφ⟩ Φ hm.1.2.2 ⟨n, rfl⟩ ⟨w, σ w, l w, sc_sd sp sl e1 hm m (l w)⟩ hΦ
    obtain ⟨hn, par⟩ := (tr.compF a ε rr hL k _ s).2.2 Φ hΦ
    exact weilDeligne_tempered_of_cast hn _ (weilDeligne_tempered_of_iso ((par v.1 _).1 ⟨σ _, l _, wd_iso_refl _⟩) (temp _))
  obtain ⟨⟨N, V, _, _, _, _, _⟩, hΦ⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex tr.comp hL s
  obtain ⟨rfl : 2 * n + 1 = N, par⟩ := (tr.compF a ε r hL k _ s).2.2 _ hΦ
  have iso : (r _ (2 * n + 1) (σ v.1)).Iso (V v.1) := (par v.1 _).1 ⟨σ _, l _, wd_iso_refl _⟩
  obtain ⟨un, ro⟩ := (np a ε r hL k _ _ hΦ).2.1 v.1 _ (hm.2.2.1 ⟨v.1, off⟩)
  dsimp only at un ro
  generalize r _ (2 * n + 1) (σ v.1) = U at iso ⊢
  obtain ⟨X, eN, eρ⟩ := iso
  replace eρ (w) := X.eq_inv_mul_iff_mul_eq.2 (eρ w).symm
  refine ⟨⟨by simpa [un.1] using eN.symm, ?_⟩, fun w m d _ => ?_⟩
  · have iff (U : LocalCorrespondence.WD (LocalCorrespondence.lf v.1) (2 * n + 1)) : U.inv = ⊤ ↔ ∀ y w, LocalCorrespondence.LF.deg w = 0 → (U.ρ w).mulVec y = y := by
      rw [Submodule.eq_top_iff']; simp [LocalCorrespondence.WD.inv, sub_eq_zero]
    refine (iff _).2 fun y w d => ?_
    rw [eρ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (iff _).1 un.2 _ w d, Matrix.mulVec_mulVec, X.inv_mul, Matrix.one_mulVec]
  obtain ⟨Φ, fr⟩ := (tr.llc.2.1.1 (LocalCorrespondence.lf v.1)).2.2
  beta_reduce
  rw [EpsMemS.point ms hk hN ht ⟨_, hm⟩ v h off, LocalCorrespondence.WD.tr, eρ, ← mul_assoc, Matrix.trace_units_conj', ArtinGaloisProofs.ShintaniFormula.rho_pow un Φ w fr m d, AutomorphicRepresentationsGL.tr_pow, ro Φ fr, 
    satAt, dif_pos off]
end ArtinSoluble.X.L7
