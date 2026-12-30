import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Existence

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (supp)

noncomputable section
namespace AutomorphyLifting.DescentStepTower
open PolarisedDeformation
set_option linter.unusedSectionVars false
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem hp_HP (hodd : Odd n) (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal) :
    UnitaryTraceFormula.NormalizedHeckePolynomial n (pt K P hP).v (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)) = hp π (hf n) P hP := by
  obtain ⟨m, rfl⟩ := hodd
  have q : ((SymplecticTransfer.qv (pt K P hP).v : ℝ) : ℂ) = (GaloisComparison.qq K P : ℂ) := by
    rw [SymplecticTransfer.qv, Complex.ofReal_natCast, ka.absNorm_pt]
  have e : (((2 * m + 1 : ℕ) : ℂ) - 1) / 2 = (m : ℂ) := by push_cast; ring
  have f : ((2 * m + 1 - 1) / 2 : ℕ) = m := by omega
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, hp, hf, q, e, f, Complex.cpow_natCast, zpow_natCast]

def ovr (P : Ideal Zb) (hP : P.IsMaximal) : UnitarySimilitudeShimura.Over K (pt K P hP).v := ⟨P, hP, rfl⟩

theorem fr_tr {r R : Rep n (Ol l)} {ι : Ql l ≃+* ℂ} {P : Ideal Zb} {H : ℂ[X]} (rR : IsRep (Gal K) R)
    {X : GL (Fin n) (Ql l)} (hX : ∀ g ∈ Gal K, gen R g = X * gen r g * X⁻¹) (h : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K P r H) :
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K P R H := by
  refine ⟨fun g hg => gen_inj ?_, fun φ hφ => ?_⟩
  · have e : gen r g = 1 := by simp only [gen, h.1 g hg, map_one]
    have e2 : gen R g = 1 := by rw [hX g hg.2, e, mul_one, mul_inv_cancel]
    simpa only [gen, map_one] using e2
  · rw [hX _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    exact h.2 φ hφ

end AutomorphyLifting.DescentStepTower

namespace AutomorphyLifting
open PolarisedDeformation
theorem galoisRepresentationExistsOddRank_of_principalSeriesSplit (hW : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) (hP : UnitaryTraceFormula.GaloisPrincipalSeriesSplit) (hAt : PolarisedDeformation.K.At) (hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.GaloisRepresentationExistsOddRank := by
  intro l n _ K _ ι π odd fd conjSelfDual₂ ra
  obtain ⟨_, u⟩ := fd_cm K fd
  obtain ⟨un, _, cs⟩ := conjSelfDual₂
  have hn : 0 < n := odd.pos
  have rc : π.IsRegularAlgebraicConjSelfDual := ⟨ra, cs⟩
  obtain ⟨r, rep, ss, cr, fr⟩ := hW K l ι n π hn rc
  have att : IsAttachedIntegerExponent π ι (hf n) r := by
    obtain ⟨B, hB⟩ := ka.sph_AE π
    refine ⟨rep, B ∪ {l}, fun P m o => ?_⟩
    have o1 : Off B P := fun p a => o p (by simp [a])
    have o3 : (l : Zb) ∉ P := o l (by simp) Fact.out
    have sp := hB P m o1
    obtain ⟨_, s⟩ := id sp
    have F := fr _ (DescentStepTower.ovr P m) (fun h => o3 ((kc.mem_pt l m).1 h)) s
    exact ⟨sp, F.1, fun φ hφ => (F.2 φ hφ).trans (DescentStepTower.hp_HP odd π P m)⟩
  refine ⟨⟨r, att, ss⟩, fun R aR sR => ?_⟩
  obtain ⟨r₁, -, f₁⟩ := ka.isAttachedIntegerExponent_iff.1 att
  obtain ⟨r₂, -, f₂⟩ := ka.isAttachedIntegerExponent_iff.1 aR
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev ka.cheb n l K ι (gen r) (gen R) _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r₁) (AutomorphicRepresentationsGL.isRep_genericFibre r₂) ss sR f₁ f₂
  have trc : ∀ g ∈ Gal K, (gen R g).val.trace = (gen r g).val.trace := fun g hg => by
    rw [hX g hg, Units.val_mul, Units.val_mul]
    exact Matrix.trace_units_conj _ _
  have frR : ∀ (w : AutomorphicTensorProduct.Pl K) (v : UnitarySimilitudeShimura.Over K w), w ∉ UnitaryTraceFormula.ovP K l → (π.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v.P R (UnitaryTraceFormula.NormalizedHeckePolynomial n w (AutomorphicTensorProduct.sat (π.loc w))) := fun w v a b => DescentStepTower.fr_tr aR.1 hX (fr w v a b)
  have cm := fd.1
  refine ⟨fun s hs sn g hg => ?_, fun P m nl => ⟨fun ⟨_, s⟩ => ?_, fun spl => ?_⟩⟩
  · have hc : s * g * s⁻¹ ∈ Gal K := cm.two _ (mul_mem hs (Gal_anti cm.le hg)) _ (inv_mem hs)
      (fun z => sn (by simpa using mul_mem z (inv_mem hg))) (fun z => sn (by simpa using inv_mem z))
    rw [trc _ hc, trc _ (inv_mem hg)]
    exact kc.pol_of cm rep cr s hs sn g hg
  · have F := frR _ (DescentStepTower.ovr P m) (fun h => nl ((kc.mem_pt l m).1 h)) s
    exact ⟨F.1, fun φ hφ => (F.2 φ hφ).trans (DescentStepTower.hp_HP odd π P m)⟩
  · have key := hP K l ι u n π R hn rc aR.1 sR frR P m nl ((ke.spl_iff K P m).1 spl)
    refine ⟨fun Y ps => ?_, key⟩
    obtain ⟨hP', ξ, b, rfl, cont, sp, lk, hχ⟩ := kc.exists_fin_chars_of_principalSeries hn ps
    obtain ⟨⟨e, he, hR⟩, tr⟩ := key ξ cont sp lk
    exact kc.inertialType_of_galoisChar_eq aR.1 he hR tr b hχ
end AutomorphyLifting
