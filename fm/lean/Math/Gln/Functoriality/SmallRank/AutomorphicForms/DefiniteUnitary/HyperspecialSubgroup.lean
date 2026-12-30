import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.NonSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Realisation
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.CharactersMatchingElements
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.LocalAlgebras
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.ExistenceClauses
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.UnitaryReduction
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
section

open scoped NumberField TensorProduct WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix WithZero DefiniteUnitaryGroup

set_option linter.unusedSectionVars false

namespace UnitaryBaseChange.DefiniteUnitaryForms₃
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {w : Pl E} (hw : conjPlace E w = w) {n : ℕ}

include hw in
theorem stab_std (ho : Odd n) (hu : ∃ b : 𝓞 E, w.valuation E (star (b : E) - b) = 1)
    (ψ : LocalisedAlgebra B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) (hψ : ∀ x ∈ ordOf B ψ, localDagger C hw x ∈ ordOf B ψ) :
    ∃ ψ' : LocalisedAlgebra B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w), DaggerIsConjTranspose C hw ψ' ∧ ordOf B ψ' = ordOf B ψ := by
  let _ := placeCompletionStarRing C hw
  let _ := localAlgebraStarRing (B := B) C hw
  have : StarModule (Ew E w) (LocalisedAlgebra B w) := ⟨localDagger_smul C hw⟩
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  obtain ⟨b₀, hb₀⟩ := hu
  set b := algebraMap E (Ew E w) (b₀ : E)
  have hb : Valued.v b ≤ 1 := by rw [v_alg]; exact w.valuation_le_one b₀
  have hb' : Valued.v (star b - b) = 1 := by
    change Valued.v (cw C hw _ - _) = 1
    rw [cw_algebraMap_eq_algebraMap_star, ← map_sub, v_alg, hb₀]
  obtain ⟨p, hps, hp⟩ := LandherrOddDegree.fixed_unif hv (w.valuedAdicCompletion_surjective E) hb hb'
  obtain ⟨β, hβ, hβ'⟩ := exists_beta hb hb'
  have hN := norm_onto hv hf (int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (continuous_localConj C hw) hb hb'
  have hδ : star b - b ≠ 0 := by rintro h; simp [h] at hb'
  have hδ' : star (star b - b) = -(star b - b) := by simp
  have : Nonempty (Fin n) := ⟨⟨0, ho.pos⟩⟩
  obtain ⟨ψ', h1, h2⟩ := std_of_stab hv hβ hβ' hN hδ hδ'
    (fun x hx => (fixed_val hps hp x hx).elim fun r h => ⟨_, h⟩) ψ hψ
  exact ⟨ψ', h1, Set.ext h2⟩

include hw in
theorem exists_unitary_conj_of_standard (ho : Odd n) (ψ ψ' : LocalisedAlgebra B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w))
    (h : DaggerIsConjTranspose C hw ψ) (h' : DaggerIsConjTranspose C hw ψ') :
    ∃ g, localDagger C hw g * g = 1 ∧ g * localDagger C hw g = 1 ∧ ∀ x, ψ' x = ψ (localDagger C hw g * x * g) := by
  let _ := placeCompletionStarRing C hw
  let _ := localAlgebraStarRing (B := B) C hw
  have : StarModule (Ew E w) (LocalisedAlgebra B w) := ⟨localDagger_smul C hw⟩
  have ho' : Odd (Fintype.card (Fin n)) := by simpa using ho
  exact std_conj ho' h h'

include hw in
theorem hyp_std (ho : Odd n) (hu : ∃ b : 𝓞 E, w.valuation E (star (b : E) - b) = 1) {H} (h : Hyp B n C w H) :
    ∃ ψ : LocalisedAlgebra B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w), DaggerIsConjTranspose C hw ψ ∧
      ∀ g, g ∈ H ↔ g ∈ LocalUnitarySubgroup₂ B C w ∧ pr B w g.1.1 ∈ ordOf B ψ := by
  obtain ⟨ψ, h1, h2⟩ := h
  obtain ⟨ψ', h3, h4⟩ := stab_std C hw ho hu ψ fun x hx => by
    simpa [pr_dagger_eq_localDagger C hw] using h1 (singleAdelicAlgebra w x) (by rwa [pr_singleAdelicAlgebra])
  exact ⟨ψ', h3, h4 ▸ h2⟩

include hw in
theorem hyp_conj (ho : Odd n) (hu : ∃ b : 𝓞 E, w.valuation E (star (b : E) - b) = 1) {H H'}
    (h : Hyp B n C w H) (h' : Hyp B n C w H') : ∃ g ∈ LocalUnitarySubgroup₂ B C w, ∀ x, x ∈ H' ↔ g⁻¹ * x * g ∈ H := by
  obtain ⟨ψ, h1, h2⟩ := hyp_std C hw ho hu h
  obtain ⟨ψ', h1', h2'⟩ := hyp_std C hw ho hu h'
  obtain ⟨a, a1, a2, a3⟩ := exists_unitary_conj_of_standard C hw ho ψ ψ' h1 h1'
  obtain ⟨g, hg, rfl⟩ := exists_localUnitarySubgroup_component_eq C hw a a1 a2
  refine ⟨g, hg, fun x => ?_⟩
  rw [h2, h2', Subgroup.mul_mem_cancel_right _ hg, Subgroup.mul_mem_cancel_left _ (inv_mem hg)]
  refine and_congr_right fun _ => ?_
  change IsIntegralMatrix₆ Valued.v (ψ' _) ↔ IsIntegralMatrix₆ Valued.v (ψ (pr B w ((g⁻¹).1.1 * x.1.1 * g.1.1)))
  rw [a3, map_mul (pr B w), map_mul (pr B w), pr_inv C hw]
end UnitaryBaseChange.DefiniteUnitaryForms₃
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex cP Split LocalOddUnitary chosenPlaceAbove₂ orb)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (act HasNonzeroFixedVector Hyp)
open UnitaryBaseChange.InertHeckeOperators UnitaryBaseChange.AdelicMatching UnitaryBaseChange.LocC
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
section abs
variable {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] {j1 : G1 →* H} {p : H →* G1}
theorem exists_occurs_fixes (hs : LocA.Spl j1 p) {M : Rp H} {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) (hM : IsSmoothAdmissibleUnitarisable M) {y : M.Y}
    (hy : y ∈ N) (y0 : y ≠ 0) (J : Subgroup G1) (hJ : ∀ k ∈ J, M.π (j1 k) y = y) :
    ∃ ρ : Rp G1, LocA.OccursAlong j1 M N ρ ∧ AutomorphicRepresentationsGL.Fixes ρ J := by
  obtain ⟨ip, i1, i2, i3⟩ := hM.2.2
  let τ := LocA.invariantSubrepresentation₂ M N hN.2.1
  let ipN : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ := (ip.comp N.subtype).compl₂ N.subtype
  have pd : LocalHarmonicAnalysis.PD ipN := ⟨fun x hx => i1 x.1 (by simpa using hx), fun x y => i2 x.1 y.1⟩
  have inv : ∀ g x y, ipN (τ g x) (τ g y) = ipN x y := fun g x y => i3 g x.1 y.1
  obtain ⟨⟨U, _, _, υ, u1, u2⟩, h2⟩ := LocalHarmonicAnalysis.smoothFlathProperty_holds _ _ _ _ hs.fl2 N τ ipN (LocA.sub_adm M N hN hM) (LocA.sub_irr M N hN) pd inv
  obtain ⟨ipU, ipH, pk⟩ := h2 U υ u1 u2
  obtain ⟨T, hT, T0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u2
  obtain ⟨m, ι, q, -, q1, -, -, q4⟩ := pk.split {⟨y, hy⟩}
  have q4' := q4 ⟨y, hy⟩ (by simp)
  obtain ⟨a, ha⟩ : ∃ a, q a ⟨y, hy⟩ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : (⟨y, hy⟩ : N) = 0 := q4'.symm.trans (by simp [h])
    exact y0 (congrArg Subtype.val h0)
  refine ⟨⟨U, υ⟩, ⟨pk.admU.1, u1, N.subtype ∘ₗ T, fun e => T0 ?_, fun y => (T y).2, fun a y => ?_⟩,
    q a ⟨y, hy⟩, ha, fun k hk => ?_⟩
  · exact LinearMap.ext fun y => Subtype.ext (by simpa using LinearMap.congr_fun e y)
  · show (T (υ a y)).1 = _; rw [hT a y]; rfl
  · show υ k _ = _
    rw [← q1]
    congr 1
    exact Subtype.ext (hJ k hk)
theorem intertwiner_injective_of_irreducible {M : Rp H} {ρ : Rp G1} (ir : SymplecticTransfer.Irred ρ.π) {j : ρ.Y →ₗ[ℂ] M.Y} (j0 : j ≠ 0)
    (jh : ∀ a y, j (ρ.π a y) = M.π (j1 a) (j y)) : Function.Injective j := by
  rw [← LinearMap.ker_eq_bot]
  rcases ir.2 (LinearMap.ker j) (fun g y hy => by
    rw [LinearMap.mem_ker] at hy ⊢
    rw [jh, hy, map_zero]) with e | e
  · exact e
  · exact (j0 (LinearMap.ker_eq_top.1 e)).elim
end abs
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ]
theorem mem_spherical_iff_mem_integralLevelSubgroup {v : V E} (hv : ¬ Split v) (s : LocalOddUnitary n v) : s ∈ UnitaryLift.OddUnitaryIntegralPoints n v ↔ inG s ∈ IntegralLevelSubgroup n v := by
  rw [mem_integralLevelSubgroup_of_inert hv (chosenPlaceAbove₂ v), ev'_mem]
  constructor
  · intro h
    exact Subgroup.mem_iInf.1 h (chosenPlaceAbove₂ v)
  · intro h
    refine Subgroup.mem_iInf.2 fun u => ?_
    have e : u = chosenPlaceAbove₂ v := Subtype.ext (inert_eq hv u.2 (chosenPlaceAbove₂ v).2)
    subst e; exact h
variable (Z : Fr E n B)
def FrameHyperspecialSubgroup {v : V E} (hv : ¬ Split v) : Subgroup (GG E B) :=
  (UnitaryLift.OddUnitaryIntegralPoints n v).map (finAdelicUnitaryEquiv.toMulEquiv.toMonoidHom.comp (iG Z hv))
end DefiniteUnitaryForms₃
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex cP Split LocalOddUnitary chosenPlaceAbove₂ orb)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (act HasNonzeroFixedVector Hyp)
open UnitaryBaseChange.InertHeckeOperators UnitaryBaseChange.AdelicMatching UnitaryBaseChange.LocC
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ] {S : Finset (Pl E)}
structure FZ (F : DefiniteUnitaryGroup.Frame (2 * n + 1) B (UnitaryLift.cA E) S) (Z : Fr E n B) : Prop where
  sb : Z.SB = S
  psi : ∀ w (hw : w ∉ Z.SB) (hw' : w ∉ S), Z.ψ w hw = F.ψ w hw'
  km : ∀ w x, x ∈ Z.K w ↔ (x : LocalisedAlgebra B w) ∈ F.O w ∧ ((x⁻¹ : (LocalisedAlgebra B w)ˣ) : LocalisedAlgebra B w) ∈ F.O w
variable {F : DefiniteUnitaryGroup.Frame (2 * n + 1) B (UnitaryLift.cA E) S} {Z : Fr E n B}
theorem not_mem {v : V E} (hv : ¬ Split v) {u : Pl E} (h : u ≠ (chosenPlaceAbove₂ v).1) : u ∉ v.1 :=
  fun e => h (inert_eq hv e (chosenPlaceAbove₂ v).2)
theorem hyperspecial_frameHyperspecialSubgroup (fz : FZ F Z) {v : V E} (hv : ¬ Split v) : Hyp B (2 * n + 1) (UnitaryLift.cA E) (chosenPlaceAbove₂ v).1 (FrameHyperspecialSubgroup Z hv) := by
  have hc : cP (chosenPlaceAbove₂ v).1 = (chosenPlaceAbove₂ v).1 := conjPlace_eq_of_inert hv (chosenPlaceAbove₂ v).2
  have hw : (chosenPlaceAbove₂ v).1 ∉ Z.SB := Z.nS hv _ (chosenPlaceAbove₂ v).2
  have hw' : (chosenPlaceAbove₂ v).1 ∉ S := fz.sb ▸ hw
  have hO := F.O_spl _ hw'
  have st : ∀ x, DefiniteUnitaryGroup.pr B (chosenPlaceAbove₂ v).1 x ∈ DefiniteUnitaryGroup.ordOf B (F.ψ _ hw') →
      DefiniteUnitaryGroup.pr B (chosenPlaceAbove₂ v).1 (DefiniteUnitaryGroup.dag B (DefiniteUnitaryGroup.adc (UnitaryLift.cA E)) x) ∈ DefiniteUnitaryGroup.ordOf B (F.ψ _ hw') := fun x hx => by
    have h1 : ∀ u, AutomorphyLiftingStatement.conjPlace E (chosenPlaceAbove₂ v).1 = u → DefiniteUnitaryGroup.pr B u (DefiniteUnitaryGroup.dag B (DefiniteUnitaryGroup.adc (UnitaryLift.cA E)) x) ∈ F.O u := fun u e =>
      e ▸ F.stab _ x (by rw [← SetLike.mem_coe, hO]; exact hx)
    rw [← hO]; exact h1 _ hc
  refine ⟨F.ψ _ hw', st, fun g => ?_⟩
  obtain ⟨g, rfl⟩ := finAdelicUnitaryEquiv.surjective g
  constructor
  · rintro ⟨s, hs, e⟩
    obtain rfl : iG Z hv s = g := finAdelicUnitaryEquiv.injective e
    have a1 : prW (chosenPlaceAbove₂ v).1 (iG Z hv s).1 ∈ Z.K (chosenPlaceAbove₂ v).1 :=
      (K_iff Z hv (chosenPlaceAbove₂ v).2 _).2 (by rw [coe_iG_eq_iH_inG, prI_iH_eq_self]; exact (mem_spherical_iff_mem_integralLevelSubgroup hv s).1 hs)
    refine ⟨(finAdelicUnitaryEquiv_mem_local_iff _ _).2 fun u h1 h2 => ?_, ?_⟩
    · rw [coe_iG_eq_iH_inG]; exact prW_iH_eq_one Z hv _ (not_mem hv h1)
    · have := ((fz.km _ _).1 a1).1
      rw [← SetLike.mem_coe, hO] at this
      exact this
  · rintro ⟨a1, a2⟩
    have hg : ∀ u ∉ v.1, prW u g.1 = 1 := fun u hu =>
      (finAdelicUnitaryEquiv_mem_local_iff _ _).1 a1 u (fun e => hu (e ▸ (chosenPlaceAbove₂ v).2)) (fun e => hu (by rw [e, hc]; exact (chosenPlaceAbove₂ v).2))
    have a3 : ((prW (chosenPlaceAbove₂ v).1 g.1 : (LocalisedAlgebra B (chosenPlaceAbove₂ v).1)ˣ) : LocalisedAlgebra B (chosenPlaceAbove₂ v).1) ∈ F.O (chosenPlaceAbove₂ v).1 := by
      rw [← SetLike.mem_coe, hO]; exact a2
    have a4 : (((prW (chosenPlaceAbove₂ v).1 g.1)⁻¹ : (LocalisedAlgebra B (chosenPlaceAbove₂ v).1)ˣ) : LocalisedAlgebra B (chosenPlaceAbove₂ v).1) ∈ F.O (chosenPlaceAbove₂ v).1 := by
      rw [← SetLike.mem_coe, hO]
      have e : (((prW (chosenPlaceAbove₂ v).1 g.1)⁻¹ : (LocalisedAlgebra B (chosenPlaceAbove₂ v).1)ˣ) : LocalisedAlgebra B (chosenPlaceAbove₂ v).1) =
          DefiniteUnitaryGroup.pr B (chosenPlaceAbove₂ v).1 ((finAdelicUnitaryEquiv g)⁻¹ : GG E B).1.1 := by
        rw [← proj_finAdelicUnitaryEquiv, ← map_inv]; rfl
      rw [e, ← DefiniteUnitaryGroup.dagger_eq_inv_of_unitary]
      exact st (finAdelicUnitaryEquiv g).1.1 a2
    refine ⟨pG Z hv g, (mem_spherical_iff_mem_integralLevelSubgroup hv _).2 ?_, ?_⟩
    · rw [inG_pG_eq_prI]
      exact (K_iff Z hv (chosenPlaceAbove₂ v).2 _).1 ((fz.km _ _).2 ⟨a3, a4⟩)
    · show finAdelicUnitaryEquiv (iG Z hv (pG Z hv g)) = finAdelicUnitaryEquiv g
      rw [iG_eq_of_prI_eq_inG Z hv g hg _ (inG_pG_eq_prI Z hv g).symm]
variable {M : Rp (FiniteAdelicUnitaryGroup₃ E B)} {Φ : M.Y →ₗ[ℂ] (GG E B → κ → ℂ)} {N : Submodule ℂ M.Y}
theorem fixed_KG_iff_fixed_Hz (h : IsFormRealisation M Φ) {v : V E} (hv : ¬ Split v) (y : M.Y) :
    (∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, M.π (iG Z hv k) y = y) ↔ ∀ u ∈ FrameHyperspecialSubgroup Z hv, act t1 u (Φ y) = Φ y := by
  refine ⟨?_, fun H k hk => h.inj ?_⟩
  · rintro H _ ⟨k, hk, rfl⟩
    have := h.eqv (iG Z hv k) y
    rw [H k hk] at this
    exact this.symm
  · rw [h.eqv]; exact H _ ⟨k, hk, rfl⟩
theorem Fx_of_conj_mem_iff {π : Submodule ℂ (GG E B → κ → ℂ)} (hinv : ∀ g, ∀ f ∈ π, act t1 g f ∈ π) {H H' : Set (GG E B)} (g : GG E B)
    (hrel : ∀ x, x ∈ H' ↔ g⁻¹ * x * g ∈ H) (h : HasNonzeroFixedVector t1 π H) : HasNonzeroFixedVector t1 π H' := by
  obtain ⟨f, hf, f0, hfix⟩ := h
  refine ⟨act t1 g f, hinv _ _ hf, fun e => f0 ?_, fun u hu => ?_⟩
  · have : act t1 g⁻¹ (act t1 g f) = f := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [← this, e, map_zero]
  · have e : u * g = g * (g⁻¹ * u * g) := by group
    rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hfix _ ((hrel u).1 hu)]
theorem inv_map (h : IsFormRealisation M Φ) (hN : IsIrreducibleSubrepresentation M N) : ∀ g, ∀ f ∈ N.map Φ, act t1 g f ∈ N.map Φ := (irreducible_map_of_isFormRealisation h hN).2.1
theorem exists_spherical_component_of_fixed (fz : FZ F Z) (h : IsFormRealisation M Φ) (hN : IsIrreducibleSubrepresentation M N) (hM : IsSmoothAdmissibleUnitarisable M) (unr : UnitaryLift.Unr E) {v : V E} (hv : ¬ Split v)
    {H} (hH : Hyp B (2 * n + 1) (UnitaryLift.cA E) (chosenPlaceAbove₂ v).1 H) (hf : HasNonzeroFixedVector t1 (N.map Φ) H) :
    ∃ σ, IsInertLocalComponent Z M N hv σ ∧ AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) := by
  have hc : cP (chosenPlaceAbove₂ v).1 = (chosenPlaceAbove₂ v).1 := conjPlace_eq_of_inert hv (chosenPlaceAbove₂ v).2
  obtain ⟨g, -, hrel⟩ := hyp_conj (UnitaryLift.cA E) hc ⟨n, rfl⟩ (unr _ hc) hH (hyperspecial_frameHyperspecialSubgroup fz hv)
  obtain ⟨_, ⟨y, hy, rfl⟩, f0, hfix⟩ := Fx_of_conj_mem_iff (inv_map h hN) g hrel hf
  have y0 : y ≠ 0 := fun e => f0 (by rw [e, map_zero])
  obtain ⟨ρ, ho, hF⟩ := exists_occurs_fixes (localSplitting_unitary_inert Z hv) hN hM hy y0 (UnitaryLift.OddUnitaryIntegralPoints n v) ((fixed_KG_iff_fixed_Hz h hv y).2 hfix)
  exact ⟨ρ, (localComponent_inert_iff_occurs Z hv M N ρ).2 ho, hF⟩
theorem chosenPlaceAbove_orbit {w : Pl E} (hc : cP w = w) : (chosenPlaceAbove₂ (orb w)).1 = w :=
  inert_eq (orb_inert hc) (chosenPlaceAbove₂ (orb w)).2 (mem_orb w)
theorem spherical_of_hyperspecial_fixed (fz : FZ F Z) (h : IsFormRealisation M Φ) (hN : IsIrreducibleSubrepresentation M N) (hM : IsSmoothAdmissibleUnitarisable M) (unr : UnitaryLift.Unr E)
    (hfx : ∀ w, cP w = w → ∃ H, Hyp B (2 * n + 1) (UnitaryLift.cA E) w H ∧ HasNonzeroFixedVector t1 (N.map Φ) H) : IsSphericalAtNonsplitPlaces Z M N := fun v hv => by
  obtain ⟨H, hH, hf⟩ := hfx _ (conjPlace_eq_of_inert hv (chosenPlaceAbove₂ v).2)
  exact exists_spherical_component_of_fixed fz h hN hM unr hv hH hf
theorem Fx_map_of_spherical (fz : FZ F Z) (h : IsFormRealisation M Φ) (hN : IsIrreducibleSubrepresentation M N) (unr : UnitaryLift.Unr E) (hS : IsSphericalAtNonsplitPlaces Z M N) {w : Pl E} (hc : cP w = w)
    {H} (hH : Hyp B (2 * n + 1) (UnitaryLift.cA E) w H) : HasNonzeroFixedVector t1 (N.map Φ) H := by
  have e := chosenPlaceAbove_orbit hc
  have hv := orb_inert hc
  obtain ⟨σ, hl, y, y0, hy⟩ := hS _ hv
  obtain ⟨-, ir, j, j0, jN, jh⟩ := (localComponent_inert_iff_occurs Z hv M N σ).1 hl
  have hH' : Hyp B (2 * n + 1) (UnitaryLift.cA E) (chosenPlaceAbove₂ (orb w)).1 H := e.symm ▸ hH
  have hc' : cP (chosenPlaceAbove₂ (orb w)).1 = (chosenPlaceAbove₂ (orb w)).1 := conjPlace_eq_of_inert hv (chosenPlaceAbove₂ _).2
  obtain ⟨g, -, hrel⟩ := hyp_conj (UnitaryLift.cA E) hc' ⟨n, rfl⟩ (unr _ hc') (hyperspecial_frameHyperspecialSubgroup fz hv) hH'
  refine Fx_of_conj_mem_iff (inv_map h hN) g hrel ⟨Φ (j y), ⟨_, jN y, rfl⟩, fun e0 => y0 ?_, (fixed_KG_iff_fixed_Hz h hv (j y)).1 fun k hk => ?_⟩
  · exact intertwiner_injective_of_irreducible ir j0 jh (h.inj (e0.trans (map_zero Φ).symm) |>.trans (map_zero j).symm)
  · rw [← jh, hy k hk]
end DefiniteUnitaryForms₃
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V cP Split)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup
open AutomorphyLiftingStatement (AdConj conjPlace cPl_cPl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {M : Rp (FiniteAdelicUnitaryGroup₃ E B)} {Φ : M.Y →ₗ[ℂ] (GG E B → κ → ℂ)} {N : Submodule ℂ M.Y} {w : Pl E}
theorem comp_of (h : IsFormRealisation M Φ) (Z : Fr E n B) (hw : w ∉ Z.SB) {σ : Rp (GLv (Fin (2 * n + 1)) w)} (g : σ.Good)
    (hl : IsSplitLocalComponent₂ M N w (Z.pull hw σ)) (hc : cP w ≠ w) (ψ : Spl B (2 * n + 1) w) :
    Comp (C := UnitaryLift.cA E) t1 (N.map Φ) ψ σ := by
  obtain ⟨-, -, j, j0, jN, jh⟩ := hl
  obtain ⟨x, hx⟩ := SimpleTraceFormula.DivisionAlgebraAdeles.skolemNoether_localSplitting (E := E) (B := B) w (n := 2 * n + 1) (by omega) (Z.ψ w hw) ψ
  refine ⟨g, Φ ∘ₗ j ∘ₗ σ.π x⁻¹, fun e => j0 (LinearMap.ext fun y => ?_), fun y => ⟨_, jN _, rfl⟩, fun a ha y => ?_⟩
  · have := LinearMap.congr_fun e (σ.π x y)
    apply h.inj
    simpa [← Module.End.mul_apply, ← map_mul] using this
  · obtain ⟨a, rfl⟩ := finAdelicUnitaryEquiv.surjective a
    have h1 := jh a ((DefiniteUnitaryForms₃.finAdelicUnitaryEquiv_mem_local_iff w a).1 ha) (σ.π x⁻¹ y)
    simp only [LinearMap.comp_apply]
    rw [← h.eqv, ← h1]
    congr 2
    have h2 : DefiniteUnitaryGroup.splitPlaceProjection (UnitaryLift.cA E) ψ (finAdelicUnitaryEquiv a) = x * Z.gl hw (prW w a.1) * x⁻¹ := hx _
    rw [h2]
    change (σ.π x⁻¹) ((σ.π (x * Z.gl hw (prW w a.1) * x⁻¹)) y) = σ.π (Z.gl hw (prW w a.1)) (σ.π x⁻¹ y)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    congr 2
    group
end DefiniteUnitaryForms₃
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex cP Split LocalOddUnitary chosenPlaceAbove₂ orb)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (act HasNonzeroFixedVector Hyp)
open UnitaryBaseChange.InertHeckeOperators UnitaryBaseChange.AdelicMatching UnitaryBaseChange.LocC
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
structure Hy : Prop where
  up : AbstractAscent
  dn : AbstractDescentMultiplicity
  inp : LocalGlobalInputs₂
  hp : UnitsCuspidalMultiplicityBound
  gd : DefiniteGroupTraceIdentity
  ida : TwistedTraceIdentity
  cnt : Count
  land : LandherrDivisionAlgebra
  exf : ExistsFormWithTypes
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ}
  {S : Finset (Pl E)}
theorem choose_one (A : Arc (E := E) B (2 * n + 1)) (hs : ∀ i p, A.sg i p = 1) (i : A.I) :
    ((2 * n + 1).choose (A.p i) : ℂ) = 1 := by
  have : A.p i = 2 * n + 1 := by
    simp [Arc.p, hs]
  simp [this]
structure WeightAttachedData (A : Arc (E := E) B (2 * n + 1)) (l : AlgebraicWeight A) (F : DefiniteUnitaryGroup.Frame (2 * n + 1) B (UnitaryLift.cA E) S) (Z : Fr E n B)
    (M : Rp (FiniteAdelicUnitaryGroup₃ E B)) (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E B → (∀ i, Fin (l.d i)) → ℂ)) (MH : Rp (FiniteAdelicUnits₃ E B)) (I : Module.End ℂ MH.Y) (m : ℕ)
    (s : Matrix (Fin m) (Fin m) ℂ) : Prop where
  ff : DefiniteUnitaryGroup.FrameFacts F
  fz : FZ F Z
  af : IsAlgebraicAutomorphicSpace l M i
  hm : IsSmoothAdmissibleUnitarisable M
  hp : UnitsSideCuspidalDecomposition Z l.a MH I m s
  mb : l.a = 0 → m ≤ 2 ^ ((2 * n + 1) * Fintype.card A.I)
  id : IdAll Z ∅ M MH I (2 ^ ((2 * n + 1) * Fintype.card A.I))
theorem pack (H : Hy) (A : UnitaryTraceComparison.Arch (2 * n + 1) (E := E) B) (unr : UnitaryLift.Unr E) (hn : 1 ≤ n)
    (D : DefiniteUnitaryGroup.Datum B (2 * n + 1) (UnitaryLift.cA E) S) (l : AlgebraicWeight (arcOf A D.central D.dim)) :
    ∃ F Z M i MH I m s, WeightAttachedData (S := S) (arcOf A D.central D.dim) l F Z M i MH I m s := by
  obtain ⟨F, Z, ff, zs, zψ, zk, -⟩ := frameEx E n B D.central D.dim unr S D.spl D.div D.split
  have fz : FZ F Z := ⟨zs, zψ, zk⟩
  have hsg : ∀ i p, (arcOf A D.central D.dim).sg i p = 1 := fun _ _ => rfl
  obtain ⟨M, i, hAF, hG⟩ := H.gd E n B _ Z l unr hn hsg
  have hcase : Case Z (arcOf A D.central D.dim) ∅ :=
    .inr ⟨fun x hx => hx.isUnit, zs ▸ D.ne, hsg⟩
  obtain ⟨MH, I, m, s, hpk, hmb, hH⟩ := H.hp E n B _ Z l unr hn
  have tg := hG ∅ hcase
  have th := hH ∅ hcase
  have hland : (arcOf A D.central D.dim).Land := H.land E B (2 * n + 1) _ ⟨n, rfl⟩ unr hsg fun w hw =>
    D.split w fun hS => (D.spl w hS).1 hw
  obtain ⟨hsoft, ham, hlm, -⟩ := H.inp
  have hid := H.ida H.cnt ham hlm hsoft E n B _ Z l unr hn hland ∅ M MH I 1 (one_mul 1) (by simp) tg th
  refine ⟨F, Z, M, i, MH, I, m, s, ff, fz, hAF, tg.1, hpk, hmb, ?_⟩
  have e : (1 * 2 ^ ((2 * n + 1) * Fintype.card (arcOf A D.central D.dim).I) /
      ∏ i, ((2 * n + 1).choose ((arcOf A D.central D.dim).p i) : ℂ)) =
      2 ^ ((2 * n + 1) * Fintype.card (arcOf A D.central D.dim).I) := by
    rw [Finset.prod_eq_one fun i _ => choose_one _ hsg i]; simp
  rwa [e] at hid
theorem isLoc_loc (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (2 * n + 1))) (w : Pl E) : Pi.IsLoc w (Pi.loc w) :=
  (LocalHarmonicAnalysis.StrongMultiplicityOne₂.lF LocalHarmonicAnalysis.flathAll E _ Pi w).1
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Rp (FiniteAdelicUnitaryGroup₃ E B)} {Φ : M.Y →ₗ[ℂ] (GG E B → κ → ℂ)} {N : Submodule ℂ M.Y}
  {F : DefiniteUnitaryGroup.Frame (2 * n + 1) B (UnitaryLift.cA E) S} {Z : Fr E n B} {a : EmbeddingWeights E n} {Pi : AutomorphicRepresentationsGL.Cusp E (Fin (2 * n + 1))}
theorem comap_map' (h : IsFormRealisation M Φ) : (N.map Φ).comap Φ = N := Submodule.comap_map_eq_of_injective h.inj _
theorem baseChange_of_isFormRealisation (gl : BaseChangeAndInduction.Glob) (fz : FZ F Z) (h : IsFormRealisation M Φ) (hN : IsIrreducibleSubrepresentation M N) (hM : IsSmoothAdmissibleUnitarisable M) (unr : UnitaryLift.Unr E) (rel : IsBaseChangeOfConstituent Z a M N Pi) :
    IsUnitaryBaseChangeOf (C := UnitaryLift.cA E) S a (N.map Φ) Pi := by
  refine ⟨rel.coh.1, rel.coh.2.1, rel.coh.2.2, fun w hS hc ψ => ?_, fun w hS σ hl => ?_, fun w hc ⟨H, hH, hf⟩ => ?_⟩
  · have hw : w ∉ Z.SB := fz.sb.symm ▸ hS
    have g := (gl E _ Pi w (by omega)).1
    exact ⟨Pi.loc w, comp_of h Z hw g (rel.split w hw hc) hc ψ, isLoc_loc Pi w⟩
  · obtain ⟨ρ, h1, h2⟩ := locG_of_localJacquetLanglandsComponent (n := n) h (LinearMap.map_le_range) hl
    rw [comap_map' h] at h1
    exact rel.div w (fz.sb.symm ▸ hS) ρ σ h1 h2
  · have e := chosenPlaceAbove_orbit hc
    have hv := orb_inert hc
    have hH' : Hyp B (2 * n + 1) (UnitaryLift.cA E) (chosenPlaceAbove₂ (orb w)).1 H := e.symm ▸ hH
    obtain ⟨σ, hl, hF⟩ := exists_spherical_component_of_fixed fz h hN hM unr hv hH' hf
    obtain ⟨z, -, hz⟩ := rel.unr _ hv σ hl hF
    have := (hz _ rfl).1
    rwa [e] at this
theorem definiteUnitary_ascent_of_hypotheses (H : Hy) : UnitaryBaseChangeAscent := by
  intro E _ _ B _ _ _ _ _ N C S A unr ho h1 D
  obtain ⟨n, rfl⟩ := ho
  obtain rfl : C = UnitaryLift.cA E := adConj_unique _ _
  intro l π hc ⟨w, hwS, σ, hl⟩
  have hn : 1 ≤ n := by omega
  obtain ⟨F, Z, M, i, MH, I, m, s, P⟩ := pack (S := S) H A unr hn D (archWeightOf l D.central D.dim)
  have rz := isFormRealisation_of_injective (M := M) (i := i) P.af.1 P.af.2.2
  have hr : π ≤ LinearMap.range (phiOf M i) := (algebraicAutomorphicForms_eq_range l P.af) ▸ hc.1
  have hN := irreducible_comap_of_isFormRealisation rz hr hc.2
  obtain ⟨ρ, l1, l2⟩ := locG_of_localJacquetLanglandsComponent (n := n) rz hr hl
  obtain ⟨Pi, rel⟩ := H.up H.inp E n B (arcOf A D.central D.dim) Z ∅ l.a M MH I _ m s unr hn P.id P.hp _ hN (fun w hw => by simp at hw)
    (.inr ⟨w, P.fz.sb.symm ▸ hwS, ρ, σ, l1, l2⟩)
  refine ⟨Pi, ?_⟩
  have := baseChange_of_isFormRealisation H.inp.2.2.2.2.2.2.2.2.2.2.1 P.fz rz hN P.hm unr rel
  rwa [map_comap hr] at this
end DefiniteUnitaryForms₃
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex cP Split LocalOddUnitary chosenPlaceAbove₂ orb)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (act HasNonzeroFixedVector Hyp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
theorem trace_le {m : ℕ} (s : Matrix (Fin m) (Fin m) ℂ) (h : s * s = 1) : ‖s.trace‖ ≤ m := by
  have hr : ∀ z ∈ s.charpoly.roots, ‖z‖ = 1 := fun z hz => by
    have h0 : s.charpoly.IsRoot z := (Polynomial.mem_roots'.1 hz).2
    have h1 : (Matrix.scalar (Fin m) z - s).det = 0 := by
      rw [← Matrix.eval_charpoly]; exact h0
    have h2 : (Matrix.scalar (Fin m) z - s) * (Matrix.scalar (Fin m) z + s) = Matrix.scalar (Fin m) (z ^ 2 - 1) := by
      have e1 : Matrix.scalar (Fin m) z * s = s * Matrix.scalar (Fin m) z := (Matrix.scalar_commute z (fun _ => mul_comm _ _) s)
      rw [sub_mul, mul_add, mul_add, h, e1, map_sub, sq, map_mul, map_one]
      abel
    have h3 := congrArg Matrix.det h2
    rw [Matrix.det_mul, h1, zero_mul, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h3
    by_cases hm : m = 0
    · subst hm
      simp at hz
    have h4 : z ^ 2 = 1 := by
      have := (pow_eq_zero_iff (by simpa using hm)).1 h3.symm
      exact sub_eq_zero.1 this
    have h5 := congrArg norm h4
    rw [norm_pow, norm_one] at h5
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5
  rw [Matrix.trace_eq_sum_roots_charpoly]
  refine (norm_multiset_sum_le _).trans ?_
  have hc : Multiset.card s.charpoly.roots = m := by
    have := (IsAlgClosed.splits s.charpoly).natDegree_eq_card_roots
    rw [← this, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [Multiset.map_congr rfl (g := fun _ => (1 : ℝ)) hr]
  simp [hc]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ}
def zeroAlgebraicWeight (A : Arc (E := E) B (2 * n + 1)) : AlgebraicWeight A where
  a := fun _ _ => 0
  anti _ := antitone_const
  cj _ _ := by simp
  d _ := 1
  ξ _ := 1
  hw _ := ⟨⟨0, fun _ _ => 1, fun g i j => by simp [Subsingleton.elim i j]⟩, DefiniteUnitaryGroup.irred_one _,
    fun _ => 1, fun e => one_ne_zero (congrFun e 0), fun b _ => by simp⟩
instance sub0 {A : Arc (E := E) B (2 * n + 1)} : Subsingleton (∀ i, Fin ((zeroAlgebraicWeight A).d i)) :=
  have : ∀ i, Subsingleton (Fin ((zeroAlgebraicWeight A).d i)) := fun i => (inferInstance : Subsingleton (Fin 1))
  inferInstance
def k0 {A : Arc (E := E) B (2 * n + 1)} : ∀ i, Fin ((zeroAlgebraicWeight A).d i) := fun i => (0 : Fin 1)
theorem coefficientRep_zeroAlgebraicWeight {A : Arc (E := E) B (2 * n + 1)} (γ : UnitarySubgroupOfUnits B) : (zeroAlgebraicWeight A).ρ γ = 1 := by
  ext a b
  have : a = b := Subsingleton.elim _ _
  subst this
  refine (Finset.prod_eq_one fun i _ => ?_).trans (Matrix.one_apply_eq a).symm
  exact Matrix.one_apply_eq (α := ℂ) (n := Fin 1) (a i)
def weightZeroFormMap {A : Arc (E := E) B (2 * n + 1)} (M : Rp (FiniteAdelicUnitaryGroup₃ E B)) (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E B → (∀ i, Fin ((zeroAlgebraicWeight A).d i)) → ℂ)) :
    M.Y →ₗ[ℂ] (GG E B → Fin 1 → ℂ) where
  toFun y g _ := i y (finAdelicUnitaryEquiv.symm g) k0
  map_add' y y' := by ext g a; simp
  map_smul' c y := by ext g a; simp
variable {A : Arc (E := E) B (2 * n + 1)} {M : Rp (FiniteAdelicUnitaryGroup₃ E B)} {i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E B → (∀ i, Fin ((zeroAlgebraicWeight A).d i)) → ℂ)}
theorem weightZeroFormMap_apply (y) (g : FiniteAdelicUnitaryGroup₃ E B) (a) : weightZeroFormMap M i y (finAdelicUnitaryEquiv g) a = i y g k0 := by
  simp [weightZeroFormMap]
theorem rz0 (h1 : Function.Injective i) (h2 : ∀ x y g, i (M.π x y) g = i y (g * x)) : IsFormRealisation M (weightZeroFormMap M i) where
  inj y y' e := h1 (funext fun g => funext fun c => by
    have := congrFun (congrFun e (finAdelicUnitaryEquiv g)) 0
    rw [weightZeroFormMap_apply, weightZeroFormMap_apply] at this
    rwa [Subsingleton.elim c k0])
  eqv x y := funext fun g => by
    obtain ⟨g, rfl⟩ := finAdelicUnitaryEquiv.surjective g
    funext c
    rw [act_t1, ← map_mul, weightZeroFormMap_apply, weightZeroFormMap_apply, h2]
theorem forms_eq_range_weightZeroFormMap {S : Finset (Pl E)} {F : DefiniteUnitaryGroup.Frame (2 * n + 1) B (UnitaryLift.cA E) S} (ff : DefiniteUnitaryGroup.FrameFacts F) (h : IsAlgebraicAutomorphicSpace (zeroAlgebraicWeight A) M i) :
    DefiniteUnitaryGroup.SmoothAlgebraicForms (DefiniteUnitaryGroup.RationalPoints B (UnitaryLift.cA E)) (UnitarySimilitudeShimura.tr1 _) = LinearMap.range (weightZeroFormMap M i) := by
  have := ff.top
  have key : {f : GG E B → Fin 1 → ℂ | (∀ γ ∈ DefiniteUnitaryGroup.RationalPoints B (UnitaryLift.cA E), ∀ x, f (γ * x) = f x) ∧
      ∃ V : Subgroup (GG E B), IsOpen (V : Set (GG E B)) ∧ IsCompact (V : Set (GG E B)) ∧
        ∀ u ∈ V, act (UnitarySimilitudeShimura.tr1 _) u f = f} = (LinearMap.range (weightZeroFormMap M i) : Set _) := by
    ext f
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range]
    constructor
    · rintro ⟨h1, V, ho, -, hV⟩
      obtain ⟨y, hy⟩ := (h.2.1 fun g _ => f (finAdelicUnitaryEquiv g) 0).2 ⟨fun γ g => by
        rw [coefficientRep_zeroAlgebraicWeight, Matrix.one_mulVec, finAdelicUnitaryEquiv_rational_mul, h1 _ (DefiniteUnitaryGroup.range_jG_eq_rationalPoints (B := B) (C := UnitaryLift.cA E) ▸ ⟨_, rfl⟩)],
        V.comap finAdelicUnitaryEquiv.toMulEquiv.toMonoidHom, ho.preimage finAdelicUnitaryEquiv.continuous, fun u hu g => by
          funext _
          have := congrFun (congrFun (hV _ hu) (finAdelicUnitaryEquiv g)) 0
          rw [act_t1] at this
          rw [map_mul]; exact this⟩
      refine ⟨y, funext fun g => ?_⟩
      obtain ⟨g, rfl⟩ := finAdelicUnitaryEquiv.surjective g
      funext a
      rw [weightZeroFormMap_apply, hy, Subsingleton.elim a 0]
    · rintro ⟨y, rfl⟩
      obtain ⟨c1, U, ho, hU⟩ := (h.2.1 (i y)).1 ⟨y, rfl⟩
      refine ⟨fun γ hγ g => ?_, (U.comap finAdelicUnitaryEquiv.symm.toMulEquiv.toMonoidHom) ⊓ F.K,
        (ho.preimage finAdelicUnitaryEquiv.symm.continuous).inter ff.K_open, ?_, fun u hu => funext fun g => ?_⟩
      · rw [← DefiniteUnitaryGroup.range_jG_eq_rationalPoints] at hγ
        obtain ⟨x, rfl⟩ := hγ
        obtain ⟨g, rfl⟩ := finAdelicUnitaryEquiv.surjective g
        funext a
        have := c1 (ofUnitaryElem x) g
        rw [coefficientRep_zeroAlgebraicWeight, Matrix.one_mulVec] at this
        rw [weightZeroFormMap_apply, ← this, ← weightZeroFormMap_apply _ _ a, finAdelicUnitaryEquiv_rational_mul, toUn_ofUn_eq_self]
      · refine ff.K_cpt.of_isClosed_subset ?_ Set.inter_subset_right
        exact Subgroup.isClosed_of_isOpen _ ((ho.preimage finAdelicUnitaryEquiv.symm.continuous).inter ff.K_open)
      · obtain ⟨g, rfl⟩ := finAdelicUnitaryEquiv.surjective g
        obtain ⟨u, rfl⟩ := finAdelicUnitaryEquiv.surjective u
        funext a
        rw [act_t1, ← map_mul, weightZeroFormMap_apply, weightZeroFormMap_apply]
        have hu' : finAdelicUnitaryEquiv.symm (finAdelicUnitaryEquiv u) ∈ U := hu.1
        rw [ContinuousMulEquiv.symm_apply_apply] at hu'
        rw [hU u hu' g]
  rw [DefiniteUnitaryGroup.SmoothAlgebraicForms, key, Submodule.span_coe_eq_restrictScalars]
  rfl
end DefiniteUnitaryForms₃
end UnitaryBaseChange
end
end
