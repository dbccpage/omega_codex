import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Averaging.Statements
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
open Matrix NumberField Topology
open ArtinAllFields.Cx
open ArtinAllFields.Cx.Lc

namespace ArtinAllFieldsProofs.EfAuto.AvgLevelP2

variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem mem_localCongruenceSubgroup_iff {w : Pl E} {k : ℕ} {x : GL (Fin N) (AdelicSymplecticBasics.Fv E w)} :
    x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N k ↔ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ∧ SymplecticTransfer.Cong w k x.val := by
  have e : {g : GL (Fin N) (AdelicSymplecticBasics.Fv E w) | g ∈ UnitaryTraceFormula.Kw w N ∧ ∀ i j, ‖(g.val - 1) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ k} =
      (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) k : Set (GL (Fin N) (AdelicSymplecticBasics.Fv E w))) := Set.ext fun g => SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.symm
  rw [UnitaryTraceFormula.PrincipalCongruenceSubgroup₆, e, Subgroup.closure_eq, SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff]

theorem ev_sub_one (a : GA E N) (w : Pl E) (i j : Fin N) :
    ev w ((a.val - 1) i j) = ((evG w a).val - 1) i j := by
  simp [val_evalGL, Matrix.one_apply, apply_ite (ev w)]

def principalLevel₅ (m : Pl E → ℕ) : Subgroup (GA E N) := ArithmeticGroupCohomology.prodGL fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)

theorem mem_principalLevel_iff_forall {m : Pl E → ℕ} {g : GA E N} : g ∈ principalLevel₅ m ↔ ∀ w, evG w g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) :=
  Subgroup.mem_iInf

theorem mem_cong_one_of_mem_principalLevel {m : Pl E → ℕ} {g : GA E N} (h : g ∈ principalLevel₅ m) : g ∈ cong 1 E N := by
  refine mem_cong_one.2 ⟨fun i j w => ?_, fun i j w => ?_⟩
  · exact Valued.toNormedField.norm_le_one_iff.1 ((SymplecticTransfer.mem_integralGLSubgroup.1 (mem_localCongruenceSubgroup_iff.1 (mem_principalLevel_iff_forall.1 h w)).1).1 i j)
  · exact Valued.toNormedField.norm_le_one_iff.1
      ((SymplecticTransfer.mem_integralGLSubgroup.1 (mem_localCongruenceSubgroup_iff.1 (mem_principalLevel_iff_forall.1 (inv_mem h) w)).1).1 i j)

theorem evG_mem_integralGLSubgroup {g : GA E N} (h : g ∈ cong 1 E N) (w : Pl E) : evG w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) :=
  SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => Valued.toNormedField.norm_le_one_iff.2 ((mem_cong_one.1 h).1 i j w),
    fun i j => Valued.toNormedField.norm_le_one_iff.2 ((mem_cong_one.1 h).2 i j w)⟩

theorem mem_principalLevel_iff_of_support {m : Pl E → ℕ} {T : Set (Pl E)} (hm : ∀ w, w ∉ T → m w = 0) {g : GA E N} :
    g ∈ principalLevel₅ m ↔ g ∈ cong 1 E N ∧ ∀ w ∈ T, evG w g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) := by
  refine ⟨fun h => ⟨mem_cong_one_of_mem_principalLevel h, fun w _ => mem_principalLevel_iff_forall.1 h w⟩, fun h => mem_principalLevel_iff_forall.2 fun w => ?_⟩
  by_cases hw : w ∈ T
  · exact h.2 w hw
  refine mem_localCongruenceSubgroup_iff.2 ⟨evG_mem_integralGLSubgroup h.1 w, fun i j => ?_⟩
  rw [hm w hw, pow_zero, ← ev_sub_one]
  exact Valued.toNormedField.norm_le_one_iff.2 (((mem_cong.1 h.1).2 i j w).trans (by simp))

theorem isOpen_principalLevel {m : Pl E → ℕ} {T : Set (Pl E)} (fin : T.Finite) (hm : ∀ w, w ∉ T → m w = 0) :
    IsOpen (principalLevel₅ (N := N) m : Set (GA E N)) := by
  have e : (principalLevel₅ (N := N) m : Set (GA E N)) =
      (cong 1 E N : Set (GA E N)) ∩ ⋂ w ∈ T, evG w ⁻¹' (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) : Set (GL (Fin N) (AdelicSymplecticBasics.Fv E w))) :=
    Set.ext fun g => by simpa using mem_principalLevel_iff_of_support hm
  rw [e]
  refine isOpen_cong.inter (fin.isOpen_biInter fun w _ => IsOpen.preimage (continuous_evalGL w) ?_)
  have k : (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) : Set (GL (Fin N) (AdelicSymplecticBasics.Fv E w))) = SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) (m w) :=
    Set.ext fun x => mem_localCongruenceSubgroup_iff.trans SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.symm
  rw [k]
  exact SymplecticTransfer.principalCongruenceSubgroupGL_open _

theorem part_mem_cong_of_mem_principalLevel {m : Pl E → ℕ} {T : Set (Pl E)} {q : ℕ}
    (hq : ∀ w ∈ T, (SymplecticTransfer.qv w)⁻¹ ^ m w ≤ ‖(q : AdelicSymplecticBasics.Fv E w)‖) {g : GA E N} (h : g ∈ principalLevel₅ m) :
    part T g ∈ cong q E N := by
  refine mem_cong.2 ⟨(mem_cong_one.1 (part_mem_cong T (mem_cong_one_of_mem_principalLevel h))).2, fun i j w => ?_⟩
  rw [ArtinSoluble.Z.K.Ad.val_eq, ev_sub_one, evalGL_part]
  by_cases hw : w ∈ T
  · rw [if_pos hw]
    have b := Valued.toNormedField.norm_le_iff.1 (((mem_localCongruenceSubgroup_iff.1 (mem_principalLevel_iff_forall.1 h w)).2 i j).trans (hq w hw))
    refine b.trans (le_of_eq ?_)
    rw [← map_natCast (ev w) q, ← ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.val_nat]
  · simp [hw]

theorem exists_exp (w : Pl E) {q : ℕ} (hq : q ≠ 0) : ∃ k : ℕ, (SymplecticTransfer.qv w)⁻¹ ^ k ≤ ‖(q : AdelicSymplecticBasics.Fv E w)‖ := by
  have : CharZero (AdelicSymplecticBasics.Fv E w) := charZero_of_injective_algebraMap (algebraMap E (AdelicSymplecticBasics.Fv E w)).injective
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (Nat.cast_ne_zero.2 hq : (q : AdelicSymplecticBasics.Fv E w) ≠ 0))
    (SymplecticTransfer.inv_residueCard_lt_one₂ w)
  exact ⟨k, hk.le⟩

theorem finite_index {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {C P : Subgroup G}
    (hC : IsCompact (C : Set G)) (hP : IsOpen (P : Set G)) : Finite (C ⧸ P.subgroupOf C) := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  exact Subgroup.quotient_finite_of_isOpen _ (hP.preimage continuous_subtype_val)

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem coe_sup {T : Set (Pl E)} {J : Subgroup (GA E N)} (hJ : ∀ j ∈ J, part T j = j) :
    ((J ⊔ (cong p E N).map (part Tᶜ) : Subgroup (GA E N)) : Set (GA E N)) =
      (fun x : GA E N × GA E N => x.1 * x.2) '' ((J : Set (GA E N)) ×ˢ (part Tᶜ '' (cong p E N : Set (GA E N)))) := by
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · have le : J ⊔ (cong p E N).map (part Tᶜ) ≤
        J.comap (part T) ⊓ ((cong p E N).map (part Tᶜ)).comap (part Tᶜ) := by
      refine sup_le (fun j hj => ⟨?_, ?_⟩) ?_
      · show part T j ∈ J
        rwa [hJ j hj]
      · show part Tᶜ j ∈ (cong p E N).map (part Tᶜ)
        rw [← hJ j hj, part_part, Set.compl_inter_self, part_empty]
        exact one_mem _
      · rintro _ ⟨c, hc, rfl⟩
        refine ⟨?_, ?_⟩
        · show part T (part Tᶜ c) ∈ J
          rw [part_part, Set.inter_compl_self, part_empty]
          exact one_mem _
        · show part Tᶜ (part Tᶜ c) ∈ (cong p E N).map (part Tᶜ)
          rw [part_part, Set.inter_self]
          exact ⟨c, hc, rfl⟩
    exact ⟨(part T x, part Tᶜ x), ⟨(le hx).1, (le hx).2⟩, part_mul_compl T x⟩
  · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

end ArtinAllFieldsProofs.EfAuto.AvgLevelP2

namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison.LevelAveraging₂
open ArtinAllFieldsProofs.EfAuto.AvgLevelP2

theorem avgLevel_holds : AvgLevel := by
  intro p N _ E _ X T J hT hJ
  have eT : T = wild p E := Set.ext fun w => hT w
  have hU : X.nat ⁻¹' (part T ⁻¹' (J : Set (GA E N))) ∈ 𝓝 (1 : GA E N) :=
    (hJ.isOpen.preimage (continuous_nat X)).mem_nhds (by simp [one_mem])
  obtain ⟨q, q0, hq⟩ := hasBasis_cong.mem_iff.1 hU
  choose k hk using fun w : Pl E => exists_exp w q0
  let m : Pl E → ℕ := fun w => if w ∈ T then k w else 0
  have hm : ∀ w, w ∉ T → m w = 0 := fun w hw => if_neg hw
  have hq' : ∀ w ∈ T, (SymplecticTransfer.qv w)⁻¹ ^ m w ≤ ‖(q : AdelicSymplecticBasics.Fv E w)‖ := fun w hw => by simpa [m, hw] using hk w
  have le : principalLevel₅ m ≤ (J ⊔ (cong p E N).map (part Tᶜ)).map X.nat := by
    intro g hg
    refine ⟨X.nat g, ?_, X.nat_nat g⟩
    rw [SetLike.mem_coe, ← part_mul_compl T (X.nat g)]
    refine mul_mem (Subgroup.mem_sup_left ?_) (Subgroup.mem_sup_right ?_)
    · have := hq (part_mem_cong_of_mem_principalLevel hq' hg)
      rwa [Set.mem_preimage, Set.mem_preimage, X.nat_part, part_part, Set.inter_self] at this
    · refine ⟨part Tᶜ (X.nat g), part_mem_cong_of_tame (fun v hv => ?_) ?_, ?_⟩
      · rwa [← eT]
      · exact mix_mem_cong X.P (contra_mem_cong (mem_cong_one_of_mem_principalLevel hg)) (mem_cong_one_of_mem_principalLevel hg)
      · rw [part_part, Set.inter_self]
  have hC : IsCompact (((J ⊔ (cong p E N).map (part Tᶜ)).map X.nat : Subgroup (GA E N)) : Set (GA E N)) := by
    rw [Subgroup.coe_map, coe_sup hJ.at_]
    exact ((hJ.compact.prod (isCompact_cong.image (continuous_part _))).image continuous_mul).image (continuous_nat X)
  refine ⟨m, fun w hw => hm w (mt (hT w).1 hw), le, ?_⟩
  exact finite_index hC (isOpen_principalLevel (eT ▸ finite_wild p E) hm)

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison.LevelAveraging₂
