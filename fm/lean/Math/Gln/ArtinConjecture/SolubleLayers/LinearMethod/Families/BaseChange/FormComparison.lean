import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.BaseChange.DiagonalParameters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.BaseChange
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000
namespace ArtinSoluble.L.Fam.LimitFormBaseChange.DiagonalParameters
open Filter NumberField Z.Form.FC
open Z (Form ofRoots resDeg)
open ArtinGaloisProofs.F8T_tower hiding iso_trans exists_frob
open Main.LayerFamilies (pl ovDeg)
open ArtinGalois.Fam (SatAt IsAlmostSphericalCuspForm HasEmbeddingParameter rs)
open ArtinGalois.Aut (HasFiniteLocalParameter)
open LocalCorrespondence (WD lf)
open LocalCorrespondence.LF (deg)
variable {π π₁ : Form} {K : IntermediateField ℚ Qb} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {v : QPlace}

theorem cu (π : Form) : IsAlmostSphericalCuspForm π.f.φ := ⟨π.f.4, π.sph⟩

def cq (π : Form) (w : RamanujanSelberg.Pl π.K) : ℂ := ((lf w).q : ℂ) ^ (-π.x : ℂ)
theorem cq_ne_zero (π w) : cq π w ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl (q_ne _))

theorem eval_ofRoots (a : Multiset ℂ) (t) : (ofRoots a).eval t = (a.map (1 - t * ·)).prod := by
  simp [ofRoots, Polynomial.eval_multiset_prod, mul_comm t]

theorem det_unr {x} {V : WD x n} (u : V.Unr) (Φ) (t : ℂ) : LinearMap.det (1 - t • frob V Φ) = (ofRoots (V.ρ Φ).charpoly.roots).eval t := by
  have k : (V.ρ Φ ^ 1).charpolyRev = ofRoots ((V.ρ Φ).charpoly.roots.map (· ^ 1)) := Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id ℂ) _ 1)
  simp only [pow_one, Multiset.map_id'] at k
  have d : (V.ρ Φ).charpolyRev.eval t = (1 - t • V.ρ Φ).det := (RingHom.map_det (Polynomial.evalRingHom t) _).trans (congrArg _ (by
    ext i j; by_cases h : i = j <;> simp [h, mul_comm t]))
  rw [← k, d, ← LinearMap.det_toLin', ← LinearMap.det_conj _ (.ofTop V.inertiaInvariantsKerMonodromy (by simp [WD.inertiaInvariantsKerMonodromy, u.1, u.2])), map_sub, map_smul, Matrix.toLin'_one]
  rfl

theorem euler_diag {w V Φ} (h : π.IsPar w V) (d : Diag V) (hΦ : deg Φ = -1) : π.euler w = ofRoots ((unramifiedIndices V).1.map fun i => cq π w * V.ρ Φ i i) :=
  Polynomial.funext fun t => by
    rw [h.eval_euler hΦ, d.det]
    simp only [eval_ofRoots, Multiset.map_map, Function.comp_def, mul_assoc, cq, Finset.prod]

theorem natDegree_diag {w V} (h : π.IsPar w V) (d : Diag V) : (π.euler w).natDegree = (unramifiedIndices V).card := by
  obtain ⟨Φ, hΦ⟩ := exists_frob (lf w)
  rw [euler_diag h d hΦ, ← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.card_map (·⁻¹), roots_ofRoots]
  exacts [Multiset.card_map _ _, fun m => (Multiset.mem_map.1 m).elim fun i k => mul_ne_zero (cq_ne_zero π w) ((Group.isUnit Φ).map (d.char i)).ne_zero k.2]

theorem unitary (π : Form) : ∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat w π.f.φ a ∧ ‖a.prod‖ = 1 := by
  obtain ⟨P, h⟩ := π.exists_isCusp
  filter_upwards [h.sat, show ∀ᶠ v in cofinite, (P.loc v).Sph from let ⟨S, _, h⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat P; S.eventually_cofinite_notMem.mono fun v n => (h v n).1] with w s u
  exact ⟨_, s, BaseChangeAndInduction.UnitarityOfLifts.norm_prod_sat (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha) (BaseChangeAndInduction.exponentBounds_of_nonvanishingRightOfHalf RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.js RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds (BaseChangeAndInduction.twistedFactorsNonvanishingRightOfHalf_of_shalika RankinSelbergTheory.Main.sha)) P π.f.pos h.unitary w u⟩

theorem q_pow (l : π.K ≤ π₁.K) (v) : (lf (π₁.pl v)).q = (lf (π.pl v)).q ^ (resDeg π₁.G v / resDeg π.G v) := by
  rw [Z.PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, Z.PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, ← pow_mul, Nat.mul_div_cancel' (Z.resDeg_dvd (G := π.G) (G₁ := π₁.G) (IntermediateField.fixingSubgroup_antitone l) v)]

theorem cq_pow_resDeg_div (l : π.K ≤ π₁.K) (v) : cq π (π.pl v) ^ (resDeg π₁.G v / resDeg π.G v) = ((lf (π₁.pl v)).q : ℂ) ^ (-π.x : ℂ) := by
  rw [q_pow l, cq, ← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul, Nat.cast_pow]

def HasInf (φ : RamanujanSelberg.G K n → ℂ) (σ : K →+* ℂ) (l : Multiset ℂ) : Prop :=
  ∃ ψ : RamanujanSelberg.G K n → ℂ, RamanujanSelberg.IsCuspForm ψ ∧ (∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v ψ a) ∧ RamanujanSelberg.HasInfinitesimalCharacter σ ψ l

structure Up (π : Form) where
  K : IntermediateField ℚ Qb
  [nf : NumberField K]
  tw : PrimeDegreeTower π.K K
  φ : RamanujanSelberg.G K π.f.n → ℂ
  bc : ArtinGalois.Fam.IsCuspidalBaseChange₃ π.f.φ φ
attribute [instance] Up.nf

namespace Up
end Up

end ArtinSoluble.L.Fam.LimitFormBaseChange.DiagonalParameters
