import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.TriangularFactorisation
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter
open AdelicSymplecticBasics (Pl Fv toV)
open scoped Topology
open ArtinAllFieldsProofs.P3_11
noncomputable section
namespace ArtinAllFieldsLemmas.TriangularLevelData

variable {E : Type} [Field E] [NumberField E] {N p b : ℕ}

theorem gl_ext {g h : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (e : ∀ w, ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w h) : g = h :=
  AutomorphicRepresentationsGL.Loc.gl_ext e

theorem cmp_val (w : Pl E) (g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (i j : Fin N) :
    (ArithmeticGroupCohomology.localComponentGL w g).val i j = AutomorphicRepresentationsGL.ev w (g.val i j) := rfl

theorem cmp_loc (w : Pl E) (x : GL (Fin N) (Fv E w)) : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {w w' : Pl E} (h : w' ≠ w) (x : GL (Fin N) (Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by simp [one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

theorem glue (S : Finset (Pl E)) (x : ∀ w : Pl E, GL (Fin N) (Fv E w)) :
    ∃ g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), (∀ w ∈ S, ArithmeticGroupCohomology.localComponentGL w g = x w) ∧ ∀ w ∉ S, ArithmeticGroupCohomology.localComponentGL w g = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun w hw => by simp at hw, fun w _ => map_one _⟩
  | insert v S hv ih =>
    obtain ⟨g, h1, h2⟩ := ih
    refine ⟨ArithmeticGroupCohomology.localToAdelicGL v (x v) * g, fun w hw => ?_, fun w hw => ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [map_mul, cmp_loc, h2 _ hv, mul_one]
      · rw [map_mul, cmp_loc_ne (fun (h : w = v) => hv (by rwa [h] at hw)), one_mul, h1 w hw]
    · rw [Finset.mem_insert, not_or] at hw
      rw [map_mul, cmp_loc_ne hw.1, one_mul, h2 w hw.2]

theorem cont_entry (w : Pl E) (i j : Fin N) :
    Continuous fun g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => (ArithmeticGroupCohomology.localComponentGL w g).val i j :=
  (AutomorphicRepresentationsGL.ev_cont w).comp (Units.continuous_val.matrix_elem i j)

theorem isClosed_unipotentAtP : IsClosed {g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) | ∀ w : Pl E,
    ((p : 𝓞 E) ∈ w.asIdeal → (ArithmeticGroupCohomology.localComponentGL w g).val.BlockTriangular id ∧ ∀ j, (ArithmeticGroupCohomology.localComponentGL w g).val j j = 1) ∧
    ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g = 1)} := by
  simp only [Units.ext_iff, ← Matrix.ext_iff, Matrix.BlockTriangular, Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun w => (isClosed_iInter fun _ =>
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (cont_entry w i j) continuous_const).inter
      (isClosed_iInter fun j => isClosed_eq (cont_entry w j j) continuous_const)).inter
    (isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (cont_entry w i j) continuous_const)

theorem J_compact_open [Fact p.Prime] (hb : 0 < b) {Kt : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))}
    (hKt : ArithmeticGroupCohomology.IsLev Kt) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
    (hJ : ∀ g, g ∈ J ↔ ∀ w : Pl E, ((p : 𝓞 E) ∈ w.asIdeal → IsCongruentOneModPrimePower p b w (ArithmeticGroupCohomology.localComponentGL w g).val) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g ∈ Kt w)) :
    IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) ∧ IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := by
  classical
  have hm : ∀ w : Pl E, ∃ m : ℕ, (SymplecticTransfer.qv w)⁻¹ ^ m ≤ ‖(p : Fv E w) ^ b‖ := fun w =>
    (exists_pow_lt_of_lt_one (norm_pos_iff.2 (pow_ne_zero b (p_ne w))) (SymplecticTransfer.inv_residueCard_lt_one₂ w)).imp fun _ h => h.le
  choose m hm using hm
  let J' : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w)) := fun w =>
    if (p : 𝓞 E) ∈ w.asIdeal then SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) (m w) else Kt w
  have hJ' : ArithmeticGroupCohomology.IsLev J' := by
    refine ⟨fun w => ?_, (hKt.2.union (finite_above (p := p))).subset fun w hw => ?_⟩
    · simp only [J']
      split_ifs
      exacts [⟨SymplecticTransfer.principalCongruenceSubgroupGL_open _, SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _⟩, hKt.1 w]
    · by_cases h : (p : 𝓞 E) ∈ w.asIdeal
      · exact Or.inr h
      · exact Or.inl (by simpa [J', h] using hw)
  have le1 : ArithmeticGroupCohomology.prodGL J' ≤ J := fun g hg => (hJ g).2 fun w => by
    have hgw : ArithmeticGroupCohomology.localComponentGL w g ∈ J' w := Subgroup.mem_iInf.1 hg w
    refine ⟨fun h i j => ?_, fun h => ?_⟩
    · simp only [J', if_pos h] at hgw
      have hne := pow_ne_zero b (p_ne (p := p) w)
      refine ⟨((ArithmeticGroupCohomology.localComponentGL w g).val i j - if i = j then 1 else 0) / (p : Fv E w) ^ b,
        (SymplecticTransfer.mem_int_iff _).2 ?_, by rw [mul_div_cancel₀ _ hne]; ring⟩
      rw [norm_div]
      refine (div_le_one (norm_pos_iff.2 hne)).2 ?_
      simpa [one_apply] using ((SymplecticTransfer.mem_principalCongruenceSubgroupGL.1 hgw).1 i j).trans (hm w)
    · simpa [J', h] using hgw
  have ho : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) :=
    Subgroup.isOpen_mono le1 (ModularityOverCMFields.PGLTwoReductionCM.prodGL_open hJ')
  refine ⟨AutomorphicRepresentationsGL.Loc.Kf_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) fun g hg => ?_, ho⟩
  refine AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => ?_
  by_cases h : (p : 𝓞 E) ∈ w.asIdeal
  · exact (exists_ldu_of_congruent_one hb h (((hJ g).1 hg w).1 h)).1
  · exact (hKt.1 w).2 (((hJ g).1 hg w).2 h)

theorem exists_small [Fact p.Prime] : ∃ x : AutomorphicRepresentationsGL.FiniteAdeles₄ E, Tendsto (fun l : ℕ => x ^ l) atTop (𝓝 0) ∧
    ∀ w : Pl E, ((p : 𝓞 E) ∈ w.asIdeal → AutomorphicRepresentationsGL.ev w x = (p : Fv E w)) := by
  classical
  let y : ∀ w : Pl E, Fv E w := fun w => if (p : 𝓞 E) ∈ w.asIdeal then (p : Fv E w) else 0
  have hy : ∀ w, ‖y w‖ < 1 := fun w => by
    simp only [y]; split_ifs with h
    exacts [norm_p h, by simp]
  let f : {u : ∀ w : Pl E, Fv E w // ∀ w, ‖u w‖ ≤ 1} → AutomorphicRepresentationsGL.FiniteAdeles₄ E := fun u =>
    AutomorphicRepresentationsGL.FiniteAdeles₄.mk' u.1 (Eventually.of_forall u.2)
  have hf : Continuous f := AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ ∅ (fun u w _ => by simpa [f] using u.2 w)
    (fun w => by simpa [f] using (continuous_apply w).comp' continuous_subtype_val)
  refine ⟨f ⟨y, fun w => (hy w).le⟩, ?_, fun w h => by simp [f, y, h]⟩
  let z : ℕ → {u : ∀ w : Pl E, Fv E w // ∀ w, ‖u w‖ ≤ 1} := fun l =>
    ⟨fun w => y w ^ l, fun w => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy w).le⟩
  have hz : Tendsto z atTop (𝓝 ⟨0, fun w => by simp⟩) :=
    tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun w => tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hy w))
  have e0 : f ⟨0, fun w => by simp⟩ = 0 := AutomorphicRepresentationsGL.ext_ev fun w => by simp [f]
  have h := (hf.tendsto _).comp hz
  rw [e0] at h
  refine h.congr fun l => AutomorphicRepresentationsGL.ext_ev fun w => ?_
  simp [f, z]

end ArtinAllFieldsLemmas.TriangularLevelData
