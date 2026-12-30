import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.IntegralTraces
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.LocalHeckeLift
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.FamilyStatements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalOperators.SupportAtOnePlace
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MiddleDegreeIrreducibility.IntegralHeckeFunctions
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.CuspForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.CongruenceFixedDimension
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.UnramifiedParameters
noncomputable section
namespace ArtinSoluble.SphericalTraceIntegrality
open ArtinGalois.Fam Module
variable {B : Base} {D : Datum B} {c : Coef B} {w : RamanujanSelberg.Pl D.K} {φ : RamanujanSelberg.G D.K D.N → ℂ} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}

theorem mem_fix {S y} : y ∈ FixedVectorsOfSet σ S ↔ ∀ g ∈ S, σ.π g y = y := by simp [FixedVectorsOfSet, sub_eq_zero]

theorem eig_sat (smo : StrongMultiplicityOneHypothesis) (cu : IsAlmostSphericalCuspForm φ) (l : ArtinGalois.Aut.Loc w φ σ) {a} (s : SatAt w φ a) : (∃ y ≠ 0, ∀ k ∈ RamanujanSelberg.KO w D.N, σ.π k y = y) ∧
    ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ i ≤ D.N, Eig (RamanujanSelberg.KO w D.N) (RamanujanSelberg.blockScalarDiagonal i ϖ) σ.π ((√(RamanujanSelberg.q w) : ℂ) ^ (i * (D.N - i)) * a.esymm i) := by
  have pos := (lastIndex₂ D).pos
  obtain ⟨ψ, -, cψ, h⟩ := (smo _ _ φ pos cu).2.2
  obtain ⟨π, -, L⟩ := RamanujanSelberg.down D.K ⟨D.N, pos, ψ, cψ.1⟩
  obtain ⟨E, hE⟩ : ∃ E : σ.V ≃ₗ[ℂ] (π.loc w).Y, ∀ g y, E (σ.π g y) = (π.loc w).π g (E y) := ArtinGaloisProofs.FlathLocalFixedLines.loc_link pos (σ := σ) ⟨cψ.2, l.2.imp fun T t =>
    ⟨t.1, t.2.1, fun y n => (t.2.2 y n).imp_right fun e => (e.and (ArtinGaloisProofs.GenEigenspaceTensorSums.sat_iff_ae cu cψ h)).mono fun _ e a s => e.1 a ((e.2 a).2 s)⟩⟩ L
  obtain ⟨sp, rfl⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ ψ π w L).1 a (h w a s)
  obtain ⟨-, -, ex, eq⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds _ _ π w
  obtain ⟨α, hα⟩ := ex.1 sp
  obtain ⟨y, n, f⟩ := sp
  have hk := RamanujanSelberg.hkL D.K D.N w
  refine ⟨⟨E.symm y, by simpa using n, fun k m => E.injective ?_⟩, fun ϖ u i le y f => E.injective ?_⟩
  · rw [hE, E.apply_symm_apply]; exact f k (hk.1 ▸ m)
  obtain ⟨fin, e⟩ := hk.2.2.2 ϖ u i le
  rw [map_smul, eq α hα, ← e _ α (E y) hα fun k m => by rw [← hE, f k m]]
  simp only [finsum_mem_eq_finite_toFinset_sum _ fin, map_sum, hE]

variable (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w)
include hw

theorem exists_U : ∃ U ≤ RamanujanSelberg.KO w D.N, ↑U = Ucg (D := D) w ∧ Finite (RamanujanSelberg.KO w D.N ⧸ U.subgroupOf (RamanujanSelberg.KO w D.N)) := by
  let U := (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).map (atW D w)
  have e : ↑U = Ucg (D := D) w := Set.ext fun g => ⟨fun ⟨u, m, e⟩ => e ▸ (m w).1 hw, fun m => ⟨_, ArtinGaloisProofs.LocalHeckeFunction.local_component_of_mem_Ucg hw m, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self ..⟩⟩
  have o := ArtinGaloisProofs.LocalFixedSpaceDimension.cl_open (D := D) w
  rw [← e, Subgroup.closure_eq] at o
  have : CompactSpace (RamanujanSelberg.KO w D.N) := isCompact_iff_compactSpace.1 (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact)
  exact ⟨U, e.trans_subset (ArtinGaloisProofs.F8B_lev.congruenceSet_subset_integralPoints w), e, Subgroup.quotient_finite_of_isOpen _ (o.preimage continuous_subtype_val)⟩

theorem exists_loc (c : Coef B) (W : BasicWeightData D) (t) : ∃ (h0 : _) (hh : RamifiedHeckeFunction D c W) (a : c.O), a ≠ 0 ∧ IsLocalHeckeFunction D c w h0 ∧ IsLift w h0 hh ∧
    ∀ σ T l, IsLocT w h0 σ T → Eig (RamanujanSelberg.KO w D.N) t σ.π l → FiniteDimensional ℂ (FixedVectorsOfSet σ (Ucg (D := D) w)) →
      LinearMap.trace ℂ _ T = B.iC a * l * finrank ℂ (FixedVectorsOfSet σ (RamanujanSelberg.KO w D.N)) := by
  classical
  obtain ⟨U, le, e, _⟩ := exists_U hw
  have sub := ArtinGaloisProofs.F8B_lev.congruenceSet_subset_integralPoints (D := D) w
  have : CompactSpace (RamanujanSelberg.KO w D.N) := isCompact_iff_compactSpace.1 (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact)
  have := QuotientGroup.discreteTopology (RamanujanSelberg.hkL D.K D.N w).2.1
  obtain ⟨R, r₁, r₂, r₃⟩ := exists_reps (t := t) le (isCompact_range (f := fun k : RamanujanSelberg.KO w D.N => (QuotientGroup.mk (k.1 * t) : _ ⧸ RamanujanSelberg.KO w D.N))
    (QuotientGroup.continuous_mk.comp (continuous_subtype_val.mul continuous_const))).finite_of_discrete
  simp only [show ∀ g, g ∈ U ↔ _ from Set.ext_iff.1 e] at r₂ r₃
  choose s s0 hs using fun g => ArtinGaloisProofs.TensorFactorIrreducibility.scale (c := c) (W0 := W) (pPart D (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g))
  obtain ⟨a, a0, dv⟩ : ∃ a ≠ 0, ∀ x ∈ R, s x ∣ a := ⟨_, Finset.prod_ne_zero_iff.2 fun x _ => s0 x, fun _ => Finset.dvd_prod_of_mem s⟩
  let h0 g := if g ∈ dc (RamanujanSelberg.KO w D.N) t then a else 0
  have ne {g} : h0 g ≠ 0 ↔ g ∈ dc (RamanujanSelberg.KO w D.N) t := by simp [h0, a0]
  have is : IsLocalHeckeFunction D c w h0 := ⟨fun g u v a b => if_congr ((mul_right_mem_doubleCoset_iff (sub b)).trans (mul_left_mem_doubleCoset_iff (sub a))) rfl rfl, R, fun g n =>
    (r₂ g (ne.1 n)).exists.imp fun x m => ⟨m.1, 1, e.subset U.one_mem, _, m.2, by rw [one_mul, mul_inv_cancel_left]⟩⟩
  obtain ⟨hh, lift⟩ := exists_lift (W0 := W) hw is fun g v m => by
    by_cases n : h0 g = 0
    · rw [n, zero_smul]; exact zero_mem _
    obtain ⟨x, ⟨r, u⟩, -⟩ := r₂ g (ne.1 n)
    obtain ⟨b, e⟩ := dv x r
    have := Submodule.smul_mem _ b (hs x _ (ArtinGaloisProofs.HeckeUnitHomotopy.VRep_pPart_mem_descendedBasicLattice levelSubgroupOpenCompactAllBases_holds (ArtinGaloisProofs.LocalHeckeFunction.local_component_of_mem_Ucg hw u) v m))
    rwa [← rep_pPart_mul, ← map_mul, mul_inv_cancel_left, smul_smul, mul_comm, ← e, ← show h0 g = a from if_pos (ne.1 n)] at this
  refine ⟨h0, hh, a * U.relIndex (RamanujanSelberg.KO w D.N), mul_ne_zero a0 (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite), is, lift, fun σ T l hT eig _ => ?_⟩
  have eT (v) : (T v).1 = B.iC a • ∑ x ∈ R, σ.π x v := by
    rw [hT R (fun x m => ne.2 (r₁ x m)) fun y n => r₂ y (ne.1 n), Finset.smul_sum]
    exact Finset.sum_congr rfl fun x m => by rw [show h0 x = a from if_pos (r₁ x m)]
  have le : FixedVectorsOfSet σ (RamanujanSelberg.KO w D.N) ≤ FixedVectorsOfSet σ (Ucg (D := D) w) := biInf_mono sub
  have m (v) : T v ∈ (FixedVectorsOfSet σ (RamanujanSelberg.KO w D.N)).comap (Submodule.subtype _) :=
    show (T v).1 ∈ FixedVectorsOfSet σ _ from eT v ▸ Submodule.smul_mem _ _ (mem_fix.2 (r₃ eig _ (mem_fix.1 v.2)).1)
  rw [← T.trace_restrict_eq_of_forall_mem _ m, ← (Submodule.comapSubtypeEquivOfLe le).finrank_eq, ← LinearMap.trace_id, ← smul_eq_mul, ← map_smul]
  refine congrArg _ (LinearMap.ext fun v => Subtype.ext (Subtype.ext ((eT v).trans ?_)))
  rw [(r₃ eig _ (mem_fix.1 v.1.2)).2 (mem_fix.1 v.2), smul_smul]
  exact congrArg (· • v.1.1) (by push_cast [map_mul, map_natCast]; ring)

end ArtinSoluble.SphericalTraceIntegrality
