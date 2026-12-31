import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LevelsAndSemigroups
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.GeneralisedEigenspaceDimension
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.GenEigenspaceDimension
open AdelicMatching InertHeckeOperators UnitaryDescentAscent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
theorem gt_core (sf : Soft) (lm : InertPointwiseMatching) (A : Arc (E := E) 𝔅 (2 * n + 1)) (W : UnitaryTraceComparison.Half E) (L : FrameLevel₂ Z) (T : Finset (NonsplitPlace E))
    (z : NonsplitPlace E → Fin n → ℂˣ) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (hT : LvT L T) (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y)
    (hgi : ∀ y, y ∈ gen M L.U (ΛT Z T) nF (χT Z T z) ↔ y ∈ fx M L.U ∧
      ∀ v ∈ T, y ∈ restrictedGenHeckeEigenspace M (iG Z v.2) (UnitaryLevelPullback (L.Jv v.1)) (ΛI n v.1) nG (chT (uEig (z v))))
    (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) (ne : N ⊓ fx M L.U ≠ ⊥) (S : Finset (Pl E)) (ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ)
    (σ : ∀ v : NonsplitPlace E, Rp (LocalOddUnitary n v.1)) (h1 : ∀ w ∈ S, w ∈ W.W ∧ IsSplitLocalComponent₂ M N w (ρ w)) (h2 : ∀ v ∈ T, IsInertLocalComponent Z M N v.2 (σ v)) :
    ∃ m : ℕ, 1 ≤ m ∧ Module.finrank ℂ (N ⊓ gen M L.U (ΛT Z T) nF (χT Z T z) : Submodule ℂ M.Y) =
      m * (∏ w ∈ S, Module.finrank ℂ (fx (ρ w) (L.Jw w))) *
      ∏ v ∈ T, Module.finrank ℂ (gen (σ v) (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig (z v)))) := by
  obtain ⟨lG, lI⟩ := (loc sf E n 𝔅 A Z hE hn).1 M N hM hN
  have cS : ∀ w : S, cP w.1 ≠ w.1 := fun w => W_spl (h1 w.1 w.2).1
  have hJT : ∀ v : T, L.Jv v.1.1 = IwH n v.1.1 := fun v => by simpa [v.2] using hT v.1
  have kd : ∀ v : T, ∃ t, Kind (L.Jv v.1.1) t := fun v => kind_ex hT v.1.1 v.1.2
  have fv : ∀ v : T, Fin' (UnitaryLevelPullback (L.Jv v.1.1)) := fun v => by
    obtain ⟨t, k⟩ := kd v
    exact (finv lm hE hn v.1.2 k).2
  have ov : ∀ v : T, IsOpen (UnitaryLevelPullback (L.Jv v.1.1) : Set (LocalOddUnitary n v.1.1)) := fun v => by
    obtain ⟨t, k⟩ := kd v
    obtain ⟨a, -⟩ := lm E n v.1.1 hE v.1.2 hn _ t k
    exact a.preimage continuous_subtype_val
  let R := subrepOfInvariant M N hN.2.1
  have fdM : FiniteDimensional ℂ (fx M L.U) := fd_of hM.2.1 ((level_isOpen_and_isCompact L).1.preimage continuous_subtype_val)
  have fdR : FiniteDimensional ℂ (fx R L.U) := fd_sub hN.2.1
  have neR : fx R L.U ≠ ⊥ := ne_sub hN.2.1 ne
  have irR : IsIrreducibleSubrepresentation R ⊤ := irr_top hN
  let e : S ⊕ T → FiniteAdelicUnitaryGroup₃ E 𝔅 → FiniteAdelicUnitaryGroup₃ E 𝔅 := Sum.elim (fun w g => iS Z (cS w) (((prW w.1).comp (UnitarySubgroupOfUnits _).subtype) g))
    fun v g => iG Z v.1.2 (pG Z v.1.2 g)
  have sv : ∀ (w : S) (v : T) (a) (b), Commute (iS Z (cS w) a) (iG Z v.1.2 b) := fun w v a b =>
    (placeFactor_splitUnitary L (cS w)).comm _ _ (by
      show prW w.1 (iG Z v.1.2 b).1 = 1
      rw [coe_iG_eq_iH_inG, prW_iH_eq_one Z v.1.2 _ (spl_not v.1.2 (cS w))])
  have ec : ∀ p q, p ≠ q → ∀ g g', Commute (e p g) (e q g') := by
    rintro (w | v) (w' | v') ne g g'
    · have a : w.1 ≠ w'.1 := fun c => ne (congrArg Sum.inl (Subtype.ext c))
      refine (placeFactor_splitUnitary L (cS w)).comm _ _ ?_
      show prW w.1 (iS Z (cS w') _).1 = 1
      exact prW_iS_of_ne Z (cS w') _ a fun c => W.disj _ (h1 w'.1 w'.2).1 (by
        have := (h1 w.1 w.2).1
        rw [c] at this
        exact this)
    · exact sv w v' _ _
    · exact (sv w' v _ _).symm
    · have a : v.1.1 ≠ v'.1.1 := fun c => ne (congrArg Sum.inr (Subtype.ext (Subtype.ext c)))
      refine (placeFactor_unitary v.1.2 L).comm _ _ (inG_injective ?_)
      rw [inG_pG_eq_prI]
      show Z.prI v.1.2 (iH Z v'.1.2 _) = inG 1
      rw [cross Z v'.1.2 v.1.2 a, map_one]
  let t : S ⊕ T → ℕ := Sum.elim (fun w => Module.finrank ℂ (fx (ρ w.1) (L.Jw w.1)))
    fun v => Module.finrank ℂ (gen (σ v.1) (UnitaryLevelPullback (IwH n v.1.1)) (ΛI n v.1.1) nG (chT (uEig (z v.1))))
  let Q : S ⊕ T → Submodule ℂ R.Y := Sum.elim (fun _ => ⊤)
    fun v => restrictedGenHeckeEigenspace R (iG Z v.1.2) (UnitaryLevelPullback (L.Jv v.1.1)) (ΛI n v.1.1) nG (chT (uEig (z v.1)))
  have H : ∀ p, ∃ (d : ProjectorPlaceData R L.U (e p)) (a : Module.End ℂ R.Y), d.T a (t p) ∧ a * a = a ∧
      ∀ y ∈ fx R L.U, (a y = y ↔ y ∈ Q p) := by
    rintro (w | v)
    · obtain ⟨-, i2, j, j0, jN, jh⟩ := (h1 w.1 w.2).2
      have sm := (h1 w.1 w.2).2.1
      have ad := adm_of (lG w.1 (cS w)) (h1 w.1 w.2).2 sm
      have := fd_of ad (L.op w.1).1
      exact exists_idempotent_fixing_fixed_vectors (placeFactor_splitUnitary L (cS w)) (schur_of_admissible_irreducible ad i2) (codRestrict_mem_hom_subrep hN.2.1 jN fun a y => by
        have k := jh (iS Z (cS w) a) (fun u a1 a2 => prW_iS_of_ne Z (cS w) a a1 a2) y
        rwa [prW_iS] at k) (codRestrict_ne_zero jN j0) irR neR
    · obtain ⟨sm, i2, j, j0, jN, jh⟩ := h2 v.1 v.2
      have ad := adm_of (lI v.1.1 v.1.2) (h2 v.1 v.2) sm
      have := fd_of ad (ov v)
      have k := place_gen (placeFactor_unitary v.1.2 L) (schur_of_admissible_irreducible ad i2) (codRestrict_mem_hom_subrep hN.2.1 jN fun a y =>
        jh (iG Z v.1.2 a) a (fun u hu => by rw [coe_iG_eq_iH_inG, prW_iH_eq_one Z v.1.2 _ hu]) (by rw [coe_iG_eq_iH_inG, prI_iH_eq_self]) y)
        (codRestrict_ne_zero jN j0) irR neR (fv v) (ΛI n v.1.1) nG (chT (uEig (z v.1)))
      have e' : t (Sum.inr v) = Module.finrank ℂ (gen (σ v.1) (UnitaryLevelPullback (L.Jv v.1.1)) (ΛI n v.1.1) nG (chT (uEig (z v.1)))) := by
        simp only [t, Sum.elim_inr]
        rw [hJT v]
      rw [e']
      exact k
  let Vr : Submodule ℂ R.Y := (N ⊓ gen M L.U (ΛT Z T) nF (χT Z T z)).comap N.subtype
  have hV : ∀ y, y ∈ Vr ↔ y ∈ fx R L.U ∧ ∀ p, y ∈ Q p := fun y => by
    have a : y ∈ Vr ↔ y.1 ∈ gen M L.U (ΛT Z T) nF (χT Z T z) := ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
    rw [a, hgi, mem_fixed_subrep_iff hN.2.1]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h v hv => ?_⟩
    · rintro (w | v)
      · trivial
      · exact (gen_sub hN.2.1 (fv v)).2 (h v.1 v.2)
    · exact (gen_sub hN.2.1 (fv ⟨v, hv⟩)).1 (h (Sum.inr ⟨v, hv⟩))
  obtain ⟨m, m1, hm⟩ := tr_fin ec neR t Q H Vr hV
  refine ⟨m, m1, ?_⟩
  rw [← (Submodule.comapSubtypeEquivOfLe (inf_le_left : N ⊓ gen M L.U (ΛT Z T) nF (χT Z T z) ≤ N)).finrank_eq, mul_assoc]
  refine hm.trans ?_
  rw [Fintype.prod_sum_type]
  simp only [t, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.prod_coe_sort S fun w => Module.finrank ℂ (fx (ρ w) (L.Jw w)),
    Finset.prod_coe_sort T fun v => Module.finrank ℂ (gen (σ v) (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig (z v))))]
end UnitaryBaseChange.GenEigenspaceDimension
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators
theorem gt : GenEigenspaceDimension₂ := fun gi sf lm mu E _ _ n 𝔅 _ _ _ _ _ A Z W L T z hE hn hT M N hM hN ne S ρ σ h1 h2 =>
  GenEigenspaceDimension.gt_core sf lm A W L T z hE hn hT M N (fun y => (gi sf lm mu E n 𝔅 A Z W L T z hE hn hT).2 M y) hM hN ne S ρ σ h1 h2
end UnitaryBaseChange.UnitaryDescentAscent
