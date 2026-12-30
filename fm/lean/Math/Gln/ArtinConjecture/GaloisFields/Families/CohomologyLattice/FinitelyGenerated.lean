import Gln.ArtinConjecture.GaloisFields.Families.CohomologyLattice.OpenCompactLevel
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyLattice.RestrictedScalars
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.Part02
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CohomologyLatticeFinite
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGalois.Fam.Intg groupCohomology

section
variable {k G : Type} [CommRing k] [Group G] {A : Rep k G}

theorem ico_inj (n : ℕ) : Function.Injective (iCocycles A n) :=
  (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance

theorem ico_mk {n : ℕ} (f : (Fin n → G) → A) (h : inhomogeneousCochains.d A n f = 0) :
    iCocycles A n (cocyclesMk f h) = f := iCocycles_mk f h

theorem pi_bd {n : ℕ} (z : cocycles A n) (y : (Fin (n - 1) → G) → A)
    (h : iCocycles A n z = ((inhomogeneousCochains A).d (n - 1) n).hom y) : π A n z = 0 := by
  have e : z = toCocycles A (n - 1) n y := ico_inj n (h.trans
    (congrArg (fun φ => φ.hom y) ((inhomogeneousCochains A).toCycles_i (n - 1) n)).symm)
  subst e
  exact congrArg (fun φ => φ.hom y) ((inhomogeneousCochains A).toCycles_comp_homologyπ (n - 1) n)
end

variable {B : Base} {D : Datum B} (W0 : BasicWeightData D) (U : Subgroup (FiniteAdelicGL₁₁ D)) (hU : ∀ u ∈ U, IsIntegralAboveP (pPart D u))

abbrev AFu {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {U : Subgroup (FiniteAdelicGL₁₁ D)} (ρ : Representation R U M) :
    Rep R (GL (Fin D.N) D.K) := Rep.of (EquivariantFunctionsRep D U ρ)

abbrev AV : Rep ℂ (GL (Fin D.N) D.K) := Rep.of (DiagonalInvariantFunctionsRep D U (complexWeightRep W0))

theorem cohomologyLattice_fg_and_span_eq_top (hO : IsOpen (U : Set (FiniteAdelicGL₁₁ D))) (hC : IsCompact (U : Set (FiniteAdelicGL₁₁ D))) (hT : HasTorsionFreeLocalFactor U)
    (hU : ∀ u ∈ U, IsIntegralAboveP (pPart D u)) (i : ℕ) :
    (IntegralCohomologySpan W0 U i).FG ∧ Submodule.span ℂ (IntegralCohomologySpan W0 U i : Set (HcV D U (complexWeightRep W0) i)) = ⊤ := by
  let AL := AFu (rhoL W0 U hU)
  let AT := AFu (latticeQuotientRepresentation W0 U hU)
  let q : AL →+ AV W0 U := LatticeToTwisted W0 U hU
  let p : AV W0 U →+ AT := TwistedToTorsion W0 U hU
  have hq : ∀ g a, q (AL.ρ g a) = (AV W0 U).ρ g (q a) := QL_equivariant W0 U hU
  have hp : ∀ g a, p ((AV W0 U).ρ g a) = AT.ρ g (p a) := PT_equiv W0 U hU
  have hdd : ∀ (z : (Fin i → GL (Fin D.N) D.K) → AV W0 U),
      ((inhomogeneousCochains (AV W0 U)).d i (i + 1)).hom z = 0 → inhomogeneousCochains.d (AV W0 U) i z = 0 :=
    fun z h => by rwa [inhomogeneousCochains.d_def] at h
  constructor
  · obtain ⟨C, top, -, hCs, ⟨e⟩⟩ := ArtinGalois.Fam.lem5A_holds B D U (rhoL W0 U hU) hT hO hC
    obtain ⟨T, hTf, hTc, hgen⟩ := coh_fg (rhoL W0 U hU) C hCs e i
    let Q : ((Fin i → GL (Fin D.N) D.K) → AL) → ((Fin i → GL (Fin D.N) D.K) → AV W0 U) := fun z t => q (z t)
    have hQc : ∀ z : (Fin i → GL (Fin D.N) D.K) → AL, ((inhomogeneousCochains AL).d i (i + 1)).hom z = 0 →
        inhomogeneousCochains.d (AV W0 U) i (Q z) = 0 := fun z h => hdd _ (by
      rw [d_nat q hq, h]; funext t; exact map_zero q)
    let Gs : Set (HcV D U (complexWeightRep W0) i) :=
      {x | ∃ w ∈ T, ∃ c, iCocycles (AV W0 U) i c = Q w ∧ π (AV W0 U) i c = x}
    have hGs : Gs.Finite := by
      refine (Set.Finite.image (fun w : (LevelCochainComplex₃ D U (rhoL W0 U hU)).X i =>
        if h : inhomogeneousCochains.d (AV W0 U) i (Q w) = 0 then π (AV W0 U) i (cocyclesMk (Q w) h) else 0) hTf).subset ?_
      rintro x ⟨w, hw, c, hc, rfl⟩
      refine ⟨w, hw, ?_⟩
      simp only [dif_pos (hQc w (hTc w hw))]
      exact congrArg _ (ico_inj i ((ico_mk _ _).trans hc.symm))
    refine ⟨hGs.toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro x ⟨w, hw, c, hc, rfl⟩
      refine Submodule.subset_span ⟨c, rfl, fun tup => ?_⟩
      rw [show iCocycles (AV W0 U) i c tup = q (w tup) from congrFun hc tup]
      exact inLat_QL W0 U hU _
    · rintro x ⟨c, rfl, hc⟩
      choose z hz using fun tup => QL_surjective_onto_lattice W0 U hU _ (hc tup)
      have hzQ : iCocycles (AV W0 U) i c = Q z := funext fun tup => (hz tup).symm
      have hzc : ((inhomogeneousCochains AL).d i (i + 1)).hom z = 0 := by
        funext t
        refine QL_injective W0 U hU ?_
        have h1 : ((inhomogeneousCochains (AV W0 U)).d i (i + 1)).hom (Q z) = 0 := by
          rw [← hzQ]
          exact congrArg (fun φ => φ.hom c) ((inhomogeneousCochains (AV W0 U)).iCycles_d i (i + 1))
        rw [d_nat q hq] at h1
        exact (congrFun h1 t).trans (map_zero q).symm
      obtain ⟨u, hu, v, ⟨y, rfl⟩, huv⟩ := Submodule.mem_sup.1 (hgen z hzc)
      have key : ∃ c', iCocycles (AV W0 U) i c' = Q u ∧ π (AV W0 U) i c' ∈ Submodule.span (PadicIntegersInComplex B) Gs := by
        clear huv
        induction hu using Submodule.span_induction with
        | mem w hw => exact ⟨cocyclesMk (Q w) (hQc w (hTc w hw)), ico_mk _ _,
            Submodule.subset_span ⟨w, hw, _, ico_mk _ _, rfl⟩⟩
        | zero => exact ⟨0, by rw [map_zero]; funext t; exact (map_zero q).symm, by rw [map_zero]; exact zero_mem _⟩
        | add a b _ _ ha hb =>
          obtain ⟨ca, ea, ma⟩ := ha
          obtain ⟨cb, eb, mb⟩ := hb
          exact ⟨ca + cb, by rw [map_add, ea, eb]; funext t; exact (map_add q (a t) (b t)).symm,
            by rw [map_add]; exact add_mem ma mb⟩
        | smul r a _ ha =>
          obtain ⟨ca, ea, ma⟩ := ha
          refine ⟨(B.iC (r : Ql B.p) : ℂ) • ca, by rw [map_smul, ea]; funext t; exact (QL_map_smul W0 U hU r (a t)).symm, ?_⟩
          rw [map_smul]
          exact Submodule.smul_mem _ (⟨_, ⟨(r : Ql B.p), r.2, rfl⟩⟩ : PadicIntegersInComplex B) ma
      obtain ⟨c', hc', hm⟩ := key
      have h0 : π (AV W0 U) i (c - c') = 0 := by
        refine pi_bd _ (fun t => q (y t)) ?_
        rw [map_sub, hzQ, hc', d_nat q hq, ← huv]
        funext t
        show q (u t + _) - q (u t) = _
        rw [map_add, add_sub_cancel_left]
      rw [map_sub, sub_eq_zero] at h0
      exact h0 ▸ hm
  · obtain ⟨C, top, -, hCs, ⟨e⟩⟩ := ArtinGalois.Fam.lem5A_holds B D U (latticeQuotientRepresentation W0 U hU) hT hO hC
    refine eq_top_iff.2 fun x _ => ?_
    induction x using groupCohomology_induction_on with
    | h c =>
      let F := iCocycles (AV W0 U) i c
      have hF : ((inhomogeneousCochains (AV W0 U)).d i (i + 1)).hom F = 0 :=
        congrArg (fun φ => φ.hom c) ((inhomogeneousCochains (AV W0 U)).iCycles_d i (i + 1))
      have hPc : ((inhomogeneousCochains AT).d i (i + 1)).hom (fun t => p (F t)) = 0 := by
        rw [d_nat p hp, hF]; funext t; exact map_zero p
      obtain ⟨a, ha, y, hy⟩ := coh_tors (latticeQuotientRepresentation W0 U hU) (quot_tors W0) C hCs e i _ hPc
      choose y' hy' using fun t => PT_surj W0 U hU (y t)
      let ac : ℂ := B.iC (a : Ql B.p)
      have hac : ac ≠ 0 := fun h => ha (Subtype.ext ((map_eq_zero_iff _ B.iC.injective).1 h))
      let c' := ac • c - toCocycles (AV W0 U) (i - 1) i y'
      have hπ : π (AV W0 U) i c' = ac • π (AV W0 U) i c := by
        show π (AV W0 U) i (ac • c - _) = _
        rw [map_sub, map_smul]
        rw [show π (AV W0 U) i (toCocycles (AV W0 U) (i - 1) i y') = 0 from
          congrArg (fun φ => φ.hom y') ((inhomogeneousCochains (AV W0 U)).toCycles_comp_homologyπ (i - 1) i), sub_zero]
      have hin : π (AV W0 U) i c' ∈ LatticeValuedClasses W0 U i := by
        refine ⟨c', rfl, fun tup => PT_zero W0 U hU ?_⟩
        have ec : iCocycles (AV W0 U) i c' tup =
            ac • F tup - ((inhomogeneousCochains (AV W0 U)).d (i - 1) i).hom y' tup := by
          show iCocycles (AV W0 U) i (ac • c - _) tup = _
          rw [map_sub, map_smul]
          rw [show iCocycles (AV W0 U) i (toCocycles (AV W0 U) (i - 1) i y') =
            ((inhomogeneousCochains (AV W0 U)).d (i - 1) i).hom y' from
            congrArg (fun φ => φ.hom y') ((inhomogeneousCochains (AV W0 U)).toCycles_i (i - 1) i)]
          rfl
        show p (iCocycles (AV W0 U) i c' tup) = 0
        rw [ec, map_sub]
        have h1 := congrFun (d_nat p hp (i - 1) i y') tup
        rw [show (fun t => p (y' t)) = y from funext hy', hy] at h1
        rw [← h1]
        show p (ac • F tup) - a • p (F tup) = 0
        rw [show p (ac • F tup) = a • p (F tup) from PT_smul W0 U hU a (F tup), sub_self]
      have hx : π (AV W0 U) i c = ac⁻¹ • π (AV W0 U) i c' := by rw [hπ, inv_smul_smul₀ hac]
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span hin))

end ArtinGaloisProofs.CohomologyLatticeFinite
