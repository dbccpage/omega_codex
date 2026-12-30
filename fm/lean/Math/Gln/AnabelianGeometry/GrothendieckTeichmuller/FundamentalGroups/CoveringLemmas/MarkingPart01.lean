import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.MarkingPart02

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set

theorem mk_eq_of_turn_univ {I : Type} {a : PlaneConfiguration I} {γ : Path a a} (h : Turn univ γ) (s : unitInterval) :
    mk (γ s) = mk a := by
  obtain ⟨z, r, -, -, h⟩ := h
  refine (Quotient.sound (s := affineSetoid I) ⟨Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)),
    z - Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * z, Complex.exp_ne_zero _,
    fun i => ?_⟩).symm
  rw [(h s).1 i trivial]; ring

theorem ker_mk_eq_range_pow_and_turn_comm (productStatement₂ : ProductStatement) (hU : UBas) (hTurnC : ClusterTurnsExistAndConjugate) {I W : Type} [Finite I]
    [TopologicalSpace W] (k : C(PlaneConfiguration I, W)) (hF : IsHomeomorph fun x => (mk x, k x))
    (a b : PlaneConfiguration I) (γ : Path a a) (δ : Path b b) (q : Joined (k a) (k b))
    (hc : Turn univ γ → ∀ u ∈ DiscretePathClasses (k a) (k a), ∃ m : ℤ, u = umap k (discretePathClass γ) ^ m) :
    SurjOn (umap mk) (DiscretePathClasses a b) (DiscretePathClasses (mk a) (mk b)) ∧ SurjOn (profinitePathMap mk) (P a b) (P (mk a) (mk b)) ∧
    (Turn univ γ → {g ∈ DiscretePathClasses a a | umap mk g = 1} = Subgroup.zpowers (discretePathClass γ) ∧
      {g ∈ P a a | profinitePathMap mk g = 1} = range (zp (cls γ)) ∧
      (Turn univ δ → ∀ t ∈ DiscretePathClasses a b, t * discretePathClass γ = discretePathClass δ * t)) := by
  have h1 := surjOn_pathMap_of_bijOn_prod productStatement₂ mk k hF a b q.somePath
  refine ⟨h1.1, h1.2, fun hγ => ?_⟩
  have h2 := LMkK_ker productStatement₂ hU mk k hF a b γ δ (mk_eq_of_turn_univ hγ) (hc hγ)
  exact ⟨h2.1, h2.2.1, fun hδ => h2.2.2 (mk_eq_of_turn_univ hδ) ((hTurnC I univ).2 a b γ δ hγ hδ)⟩

theorem moduli_quotient_ker_of (slc_holds : ConfigurationSlice) (productStatement₂ : ProductStatement) (hRing1 : AnnulusLoopsArePowersOfCircle) (homotopy_holds : HomotopyStatement) (hTurnC : ClusterTurnsExistAndConjugate) (convex_holds : Cvx) (hUBas : UBas) (hPiHat : PiHat) (hKerCl : KerCl) :
    MkK := by
  intro I _ a b γ δ
  rcases subsingleton_or_nontrivial I with hI | hI
  · have hM : ∀ x y : M I, x = y := by
      rintro ⟨x⟩ ⟨y⟩
      refine Quotient.sound (s := affineSetoid I) ?_
      rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
      · exact ⟨1, 0, one_ne_zero, fun i => h.elim i⟩
      · exact ⟨1, y.1 i - x.1 i, one_ne_zero, fun j => by rw [Subsingleton.elim j i]; ring⟩
    refine ker_mk_eq_range_pow_and_turn_comm productStatement₂ hUBas hTurnC (.id _) ?_ a b γ δ ?_ fun _ => ?_
    · exact isHomeomorph_iff_exists_inverse.2 ⟨mk.continuous.prodMk continuous_id, Prod.snd,
        fun _ => rfl, fun x => Prod.ext (hM _ _) rfl, continuous_snd⟩
    · have hc : Continuous fun v : I → ℂ =>
          (⟨v, Function.injective_of_subsingleton v⟩ : PlaneConfiguration I) := continuous_id.subtype_mk _
      exact ⟨(PathConnectedSpace.somePath a.1 b.1).map hc⟩
    · rintro _ ⟨p, rfl⟩
      have := Fintype.ofFinite I
      refine ⟨0, ?_⟩
      rw [zpow_zero]
      exact convex_holds (I → ℂ) Function.Injective univ convex_univ
        (fun v _ => Function.injective_of_subsingleton v) a p fun _ _ => trivial
  · obtain ⟨i, j, hij⟩ := exists_pair_ne I
    obtain ⟨-, -, -, hF⟩ := slc_holds I i j 0 1 hij zero_ne_one
    let k : C(PlaneConfiguration I, ℂ × {c : ℂ // c ≠ 0}) := ⟨_, continuous_snd.comp hF.continuous⟩
    have hk : ∀ x : PlaneConfiguration I, (k x).2.1 = x.1 j - x.1 i := fun x => by
      have h : x.1 j - x.1 i ≠ 0 := sub_ne_zero.2 fun e => hij (x.2 e).symm
      exact congrArg Subtype.val (dif_pos h)
    have : PathConnectedSpace {c : ℂ // c ≠ 0} :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ))
    refine ker_mk_eq_range_pow_and_turn_comm productStatement₂ hUBas hTurnC k hF a b γ δ (PathConnectedSpace.joined _ _) ?_
    rintro ⟨z, r, -, -, h⟩ _ ⟨p, rfl⟩
    have h1 : ∀ u ∈ DiscretePathClasses (k a).1 (k a).1, u = 1 := by
      rintro _ ⟨p, rfl⟩
      rw [ucls_eq_of_homotopic (SimplyConnectedSpace.paths_homotopic p (Path.refl _)), discretePathClass_const_path]
    obtain ⟨m, hm⟩ := hRing1 (fun c => c ≠ 0) 0 (Ioi 0) ordConnected_Ioi (by simp)
      (fun w hw => by simpa using hw) (k a).2 ((γ.map k.continuous).map continuous_snd)
      (p.map continuous_snd) (fun s => by
        change (k (γ s)).2.1 = _
        rw [hk, hk, (h s).1 i trivial, (h s).1 j trivial]; ring)
      (fun s => by simpa using (p s).2.2)
    have hz := zpow_mem_discretePathClasses hUBas (map_mem_discretePathClasses k (⟨γ, rfl⟩ : discretePathClass γ ∈ DiscretePathClasses a a)) m
    refine ⟨m, (productStatement₂ _ _ (k a) (k a)).1.injOn ⟨p, rfl⟩ hz (Prod.ext ?_ ?_)⟩
    · exact (h1 _ (map_mem_discretePathClasses ContinuousMap.fst ⟨p, rfl⟩)).trans
        (h1 _ (map_mem_discretePathClasses ContinuousMap.fst hz)).symm
    · simp only [map_zpow, discretePathMap_class_eq_map]
      exact hm

end PadicSections.GrothendieckTeichmullerTheory.T
