import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Pair
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.CliffordPrimeDegree
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ExactLifts
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison Pointwise
namespace ArtinSoluble.X.CyclicBaseChange₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction LocalLanglandsCorrespondence
open AutomorphicTensorProduct hiding Pl
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k k' : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField k] [NumberField k'] {d n : ℕ} {s σ η} (C : AutomorphicRepresentationsGL.CycExt k k' d s σ η) {v : Pl k} {w : Pl k'}
  {P : Ideal Zb} (hP : P.IsMaximal) {A B : Isob k} {A' B' : Isob k'} {θ φ : G → ℂ}
local notation "𝐱" => PolarisedDeformation.pt k P hP
local notation "𝐲" => PolarisedDeformation.pt k' P hP
local notation "𝐫" => restrictConjCharacter (Pt.W (PolarisedDeformation.pt k' P hP)) 1

theorem BaseChangeParameter₂.exists_pow {Γ : Type} [Group Γ] [NeZero d] {H K : Subgroup Γ} (ξ : H →* Multiplicative (ZMod d)) (ker : ∀ g, ξ g = 1 ↔ g.1 ∈ K) {a t : Γ} {h : a ∈ H}
    (e : ξ ⟨a, h⟩ = .ofAdd 1) (m : t ∈ H) : ∃ j : ℕ, ∃ b ∈ K, t = a ^ j * a * b := by
  obtain ⟨j, hj⟩ := ZMod.natCast_zmod_surjective ((ξ ⟨t, m⟩).toAdd - 1)
  refine ⟨j, (a ^ j * a)⁻¹ * t, (ker ((⟨a, h⟩ ^ j * ⟨a, h⟩ : H)⁻¹ * ⟨t, m⟩)).1 ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [map_mul, map_inv, map_mul, map_pow, e, inv_mul_eq_one]; exact Multiplicative.toAdd.injective (by simp [hj])

theorem res_le (hd : d.Prime) (o : ov C.le (𝐱).v = {(𝐲).v}) (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (h : WBC C.le A A') (ir : IrC 𝐱 n θ)
    (ne : m1 𝐲 (wI 𝐲 A' * dv (𝐫 θ)) ≠ 0) : ∃ m φ, IC 𝐲 m φ ∧ wI 𝐲 A' = 𝐫 θ + φ := by
  refine (BaseChangeParameter₂.step C hP hd o).clifford hd ir (recs.isWeilChar_paramChar _) (fun t ht => funext fun g => ?_) ne
  have := NeZero.mk hd.ne_zero
  have one := (SolubleTowers.M.ws k' A' A').2.2.2.2.2.2 (σ := σ)
  simp only [((BaseChangeAndInduction.Main.p1 k k' d s σ η C hd A A A' A' u u u' u').1 h).1] at one
  obtain ⟨D, m⟩ := (weil.le 𝐱).2 (inv_mem ht)
  obtain ⟨j, a, ha, e⟩ : ∃ j : ℕ, ∃ a ∈ Gal k', t⁻¹ = s ^ j * s * a := by
    obtain ⟨ξ, ker, e⟩ := C.hom
    exact BaseChangeParameter₂.exists_pow ξ ker e (t := t⁻¹) m
  have : SolubleTowers.N.wS A' P g = SolubleTowers.N.wS A' (t⁻¹ • P) (t⁻¹ * g * t⁻¹⁻¹) := by
    rw [e]; clear e
    induction j with
    | zero => rw [pow_zero, one_mul]; exact one (s * a) (fun b => (C.res b).trans (congrArg s (ha b).symm)) P g
    | succ j ih => rw [ih, one s C.res, pow_succ']; simp only [mul_assoc, _root_.mul_inv_rev, mul_smul]
  rw [show t⁻¹ • P = P from mem_Dec.1 D, inv_inv, SolubleTowers.N.wS, dif_pos hP] at this
  exact this.symm

end ArtinSoluble.X.CyclicBaseChange₂
