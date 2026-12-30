import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LimitForms.ClassicalPoints
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.EulerTwist
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fix.LimitFormRealisation
open Filter Main.LayerFamilies Topology
open DworkFamily.St (Gal)
variable {J : ArtinGalois.Fam.Base} {B : Base J.p} {K K' : LimitField J.p} {D D' : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {𝔊' : ArtinGalois.Fam.Loci D' c}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {𝓕' : ArtinGalois.Fam.FamilyThroughAnchor 𝔊' φ'}

variable (𝓕) in
theorem exists_appr (hF : Main.FamilyTheorems) {d} (n : d ≠ 0) : ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ x d ≠ 0 := by
  obtain ⟨H, C, rfl, h, -⟩ := hF.up.spec J D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, -, -, -, -, a, -⟩ := (auxiliaryFamilyStatements_realisation.fake J D c H C 𝓕.can h).2 φ 𝓕
  exact a d n

variable {X : Z.Family B.toZ K 𝓕.HeckeRingScalarExtension} {X' : Z.Family B.toZ K' 𝓕'.HeckeRingScalarExtension} (hX : X.IsClassicalPointFamily 𝓕)
include hX

theorem field_eq {y} (hy : y ∈ X.pts) : ∀ᶠ m in NatHyperfilter, (X.π y m).G = D.K.fixingSubgroup :=
  let ⟨_, _, _, _, _, is⟩ := hX.forms y hy
  is.mono fun _ h => (euler_sat auxiliaryFamilyStatements_realisation h).1

theorem eventually_generic_isBaseChange (hF : Main.FamilyTheorems) (hX' : X'.IsClassicalPointFamily 𝓕') (l : ArtinGalois.Fam.DatumLiesOver D D') {f j} (h : OnPts 𝓕' 𝓕 f) (hc : ArtinGalois.ReciprocityTheoremAssembly.WOv 𝓕' 𝓕 (ArtinGalois.ReciprocityTheoremAssembly.smW l c) j)
    (hj : ∀ t, j (𝓕'.toW t) = 𝓕.toW (f t)) : ∀ᶠ x in gen X, x.comp j ∈ X'.pts ∧ ∀ᶠ m in NatHyperfilter, (X.π x m).IsBC (X'.π (x.comp j) m) := by
  have hM := auxiliaryFamilyStatements_realisation
  obtain ⟨d, d0, hd⟩ := h
  obtain ⟨_, -, -, -, ex, -⟩ := hF.f8_0 J _ c _ _ 𝓕
  refine ⟨𝓕.toW d, mem_nonZeroDivisors_of_ne_zero fun e => ?_, fun y hy n => ?_⟩
  · obtain ⟨χ, x, _, a, n⟩ := exists_appr 𝓕 hF d0
    obtain ⟨y, hy, -⟩ := ex χ x a.1
    exact n ((ArtinGalois.Fam.cstQ J.p).injective (by rw [← hy.1, e, y.map_zero, RingHom.map_zero]))
  obtain ⟨χ, x, Fs, ext, ap, is⟩ := hX.forms y hy
  obtain ⟨χ', Fs', ap', bc⟩ := hd χ x Fs ap fun e => n (by rw [ext.1, e, RingHom.map_zero])
  have ext' : 𝓕'.Ext (x.comp f) (y.comp j) := ⟨fun t => (congrArg y (hj t)).trans (ext.1 _), fun w => (congrArg y ((hc _).trans (congrArg 𝓕.sW ((iwasawaAlgebraMap_id l.ν l.cont _).trans (AlgHom.commutes _ w))))).trans (ext.2 w)⟩
  have mem : y.comp j ∈ X'.pts := hX'.pts ▸ ⟨χ', _, ap'.1, ext'⟩
  obtain ⟨χ'', x', Fs'', ext'', ap'', is'⟩ := hX'.forms _ mem
  obtain rfl : x' = x.comp f := RingHom.ext fun t => (ArtinGalois.Fam.cstQ J.p).injective ((ext''.1 t).symm.trans (ext'.1 t))
  refine ⟨mem, ?_⟩
  filter_upwards [is, is', bc, appr_unique hF hM ap' ap'' (bc.mono fun _ h => h.2.2.2.1) (is'.mono fun _ h => (euler_sat hM h).2.1)] with n is is' bc u
  obtain ⟨g, sp, e⟩ := euler_sat hM is
  obtain ⟨g', -, e'⟩ := euler_sat hM is'
  constructor <;> rw [g, g']
  · exact IntermediateField.fixingSubgroup_antitone (K_le l)
  filter_upwards [u, tendsto_place_cofinite _ sp, tendsto_place_cofinite _ bc.2.2.2.2] with v u ⟨a, ha⟩ bc
  exact ⟨a, e v a ha, e' v _ (u _ (bc _ _ a (ovDeg (K_le l) v) ha))⟩

variable {S : R.Setting J.p} {κ : ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂ J.p} {m : ℕ} {s : ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra κ m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c} {Y : ArtinGalois.ReciprocityTheoremAssembly.Fam S κ m} (l : ArtinGalois.ReciprocityTheoremAssembly.IsFam 𝓕 s Y)

theorem eulerLim [Fam.IsIso B] [B.Over K.toSubgroup] (hB : B.toZ.Fits) (hK : ∀ g, g ∈ K ↔ toAbsoluteGalois J.p g ∈ Gal D.K) {y} (hy : y ∈ X.pts) {ν : Fam.Ch K} (fin : IsOfFinOrder ν) {U} (hU : U ∈ 𝓝 (1 : GQ))
    (one : ∀ g : K.toSubgroup, toAbsoluteGalois J.p g ∈ U → ν g = 1) {v : QPlace} {η} {H : Polynomial Y.T} (h : ArtinGalois.ReciprocityTheoremAssembly.Interp 𝓕 (pl _ v) η (H.map l.eT.toRingHom)) (fin' : IsOfFinOrder η)
    (e : ∀ x, ∃ g : K.toSubgroup, ν g = B.ι (η x) ∧ toAbsoluteGalois J.p g = x) (hv : v.char ≠ J.p) {g} (hg : g ∈ K) :
    Fam.EulerLim B (X.π y) ν (g • Place.ofQ J.p v) ((H.map (algebraMap _ _)).map (y.comp l.eW.toRingHom)) := by
  obtain ⟨χ, x, Fs, ext, ap, is⟩ := hX.forms y hy
  obtain ⟨P, tw, lim⟩ := h χ x Fs ap
  obtain ⟨ν', n⟩ := Fam.exists_isLift B fin
  have k : ∀ t, y.comp l.eW.toRingHom (algebraMap _ _ t) = _ := fun t => (congrArg y (l.algW t)).trans (ext.1 _)
  generalize y.comp l.eW.toRingHom = y' at k ⊢
  generalize X.π y = π at is ⊢
  refine ⟨ν', fun _ => v, n, ⟨g⁻¹, inv_mem hg, inv_smul_smul ..⟩, fun i => ?_⟩
  specialize lim i
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at lim ⊢
  rw [k]
  refine (Ultra.hasLim_const_iff.2 (((continuous_algebraMap _ ℂ_[J.p]).tendsto _).comp lim)).congr ?_
  filter_upwards [is, tw, n.alg _ (fieldSeq hK), lift_const (fieldSeq hK) (fun g => (hK g).1) fin hU one n] with m is tw wt eq
  have G := (euler_sat auxiliaryFamilyStatements_realisation is).1
  rw [H_twist_eulTw hB is (G.trans_le fun a ha => toAbsGaloisRat_ofAbsGaloisRat (p := J.p) a ▸ X.le_E (ofAbsGaloisRat J.p a) ((hK _).2 (by rwa [toAbsGaloisRat_ofAbsGaloisRat]))) fin' (G ▸ wt)
    (fun x => by obtain ⟨g, a, b⟩ := e x; rw [← a, ← b, eq]) hv tw, Polynomial.coeff_map]; rfl

end ArtinSoluble.L.Fix.LimitFormRealisation
