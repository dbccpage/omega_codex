import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X
open Polynomial

section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (ι : K →+* ℂ)
theorem sub_ne_zero_of_notMem_image {t : ℂ} (ht : t ∉ ι '' (D.S : Set K)) (l : D.Pl) : t - ι l.1.1 ≠ 0 :=
  sub_ne_zero.2 fun k => ht ⟨_, (D.sl _ l.2).1, k.symm⟩
theorem forall_fv_ne_zero_iff (t : ℂ) (ht : t ∉ ι '' (D.S : Set K)) (p : ℂ) :
    (∀ g ∈ D.SurfaceFormSet, fv ι g (t, p) ≠ 0) ↔ ∀ j, p ≠ D.u ι j t := by
  constructor
  · rintro h (g | l) e
    · exact h _ (Or.inl (Or.inr ⟨g, rfl⟩)) ((fv_g1_sub D ι g _).trans (sub_eq_zero.2 e))
    · refine h _ (Or.inr ⟨l.1, rfl⟩) ((fv_g2_sub D ι l.1 _).trans (sub_eq_zero.2 ?_))
      rw [e]; exact mul_div_cancel₀ _ (sub_ne_zero_of_notMem_image D ι ht _)
  · rintro h _ ((⟨x, rfl⟩ | ⟨g, rfl⟩) | ⟨l, rfl⟩) e
    · exact ht ⟨x, x.2, (sub_eq_zero.1 ((fv_g0_sub D ι x _).symm.trans e)).symm⟩
    · exact h (.inl g) (sub_eq_zero.1 ((fv_g1_sub D ι g _).symm.trans e))
    · have e' : (t - ι l.1.1) * p = l.1.2.eval₂ ι t := sub_eq_zero.1 ((fv_g2_sub D ι l _).symm.trans e)
      by_cases r : l.1.2.IsRoot l.1.1
      · obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 r
        refine h (.inl ⟨g, (D.sl _ l.2).2.2 g hg⟩) (mul_left_cancel₀ (sub_ne_zero_of_notMem_image D ι ht l) ?_)
        change _ = _ * g.eval₂ ι t
        rw [e', hg]; simp [eval₂_mul, eval₂_sub]
      · exact h (.inr ⟨l, r⟩) (eq_div_of_mul_eq (sub_ne_zero_of_notMem_image D ι ht l) (by rw [← e', mul_comm]))
theorem continuousOn_u_compl_image (j) : ContinuousOn (D.u ι j) (ι '' (D.S : Set K))ᶜ := by
  cases j with
  | inl g => exact (continuous_polynomial_eval2_complex ι _).continuousOn
  | inr l => exact (continuous_polynomial_eval2_complex ι _).continuousOn.div (by fun_prop) fun t ht => sub_ne_zero_of_notMem_image D ι ht _
end

theorem ru_holds : RulingStatement := by
  intro K _ ι d f _ _ _ _ _ D
  refine ⟨forall_fv_ne_zero_iff D ι, fun y ty => ?_⟩
  let A : D.Gr ⊕ D.UnsplitPlanes → K[X] := Sum.elim (fun g => g.1) fun l => l.1.1.2
  let B : D.Gr ⊕ D.UnsplitPlanes → K[X] := Sum.elim (fun _ => 1) fun l => X - C l.1.1.1
  have yS : y.1 ∉ D.S := fun h => ty.1 _ (Or.inl (Or.inl ⟨⟨_, h⟩, rfl⟩)) (by simp [fv, ClosedPlaneData.g0])
  have hy : ∀ i j, i ≠ j → (A i * B j - A j * B i).eval y.1 ≠ 0 := by
    rintro (g | l) (g' | l') n e
    · exact yS (D.gg _ g.2 _ g'.2 (fun k => n (congrArg _ (Subtype.ext k))) _ (by simpa [A, B] using e))
    · refine (ty.2 _ l'.1.2 l'.2).1 _ g.2 ?_
      simp [A, B] at e; linear_combination -e
    · refine (ty.2 _ l.1.2 l.2).1 _ g'.2 ?_
      simp [A, B] at e; linear_combination e
    · refine (ty.2 _ l.1.2 l.2).2 _ l'.1.2 (fun k => n (congrArg _ (Subtype.ext (Subtype.ext k.symm)))) ?_
      simpa [A, B, sub_eq_zero] using e
  have hu : ∀ t ∉ ι '' (D.S : Set K), ∀ j, (A j).eval₂ ι t = D.u ι j t * (B j).eval₂ ι t := by
    rintro t ht (g | l)
    · simp [A, B, ClosedPlaneData.u]
    · simp only [A, B, ClosedPlaneData.u, Sum.elim_inr, eval₂_sub, eval₂_X, eval₂_C]
      exact (div_mul_cancel₀ _ (sub_ne_zero_of_notMem_image D ι ht _)).symm
  refine ⟨ι '' (D.S : Set K) ∪ ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {t | ((A i * B j - A j * B i).map ι).IsRoot t},
    Set.subset_union_left, ?_, ?_, (D.S.finite_toSet.image _).union (Set.finite_iUnion fun i =>
      Set.finite_iUnion fun j => Set.finite_iUnion fun n => finite_setOfPred_isRoot
        (map_ne_zero fun k => hy i j n (by rw [k, eval_zero]))),
    fun j => (continuousOn_u_compl_image D ι j).mono fun t ht k => ht (Or.inl k), fun t ht =>
      ⟨fun i j e => ?_, forall_fv_ne_zero_iff D ι t fun k => ht (Or.inl k)⟩⟩
  · rintro (⟨x, hx, e⟩ | h)
    · exact yS (ι.injective e ▸ hx)
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq, IsRoot, eval_map, eval₂_hom, map_eq_zero] at h
      obtain ⟨i, j, n, h⟩ := h
      exact hy i j n h
  · simp only [Set.ofPred_forall]
    exact (finite_Fo D).isOpen_biInter fun g _ => isOpen_ne_fun (continuous_fv₂ ι g) continuous_const
  · by_contra n
    refine ht (Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨n, ?_⟩⟩⟩))
    have h := hu t fun k => ht (Or.inl k)
    simp only [Set.mem_ofPred_eq, IsRoot, eval_map, eval₂_sub, eval₂_mul, h] at e ⊢
    rw [e]; ring

theorem deltaClauseTwo_holds : deltaClauseTwo := by
  intro _ K _ ι d f _ _ _ _ _ D
  classical
  have pcc : ∀ A : Set ℂ, A.Finite → PathConnectedSpace ↥Aᶜ := fun A h =>
    isPathConnected_iff_pathConnectedSpace.1 (h.countable.isPathConnected_compl_of_one_lt_rank (by simp))
  have := pcc _ (D.S.finite_toSet.image ι)
  have hs : ∀ t j, ((1 + ∑ i, ‖D.u ι i t‖ : ℝ) : ℂ) ≠ D.u ι j t := fun t j e => by
    have h1 := Finset.single_le_sum (f := fun i => ‖D.u ι i t‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    linarith
  let σ : ↥(ι '' (D.S : Set K))ᶜ → FormSurface ι D.SurfaceFormSet := fun t => ⟨(t.1, _), (forall_fv_ne_zero_iff D ι t.1 t.2 _).2 (hs t.1)⟩
  have cσ : Continuous σ := (continuous_subtype_val.prodMk (Complex.continuous_ofReal.comp
    (continuous_const.add (continuous_finsetSum _ fun i _ => (continuousOn_u_compl_image D ι i).domRestrict.norm)))).subtype_mk _
  have zS : ∀ z : FormSurface ι D.SurfaceFormSet, z.1.1 ∉ ι '' (D.S : Set K) := by
    rintro z ⟨x, hx, e⟩
    exact z.2 _ (Or.inl (Or.inl ⟨⟨x, hx⟩, rfl⟩)) ((fv_g0_sub D ι _ _).trans (sub_eq_zero.2 e.symm))
  have j : ∀ z : FormSurface ι D.SurfaceFormSet, Joined z (σ ⟨_, zS z⟩) := fun z => by
    have := pcc _ (Set.finite_range fun j => D.u ι j z.1.1)
    let φ : ↥(Set.range fun j => D.u ι j z.1.1)ᶜ → FormSurface ι D.SurfaceFormSet := fun p =>
      ⟨(z.1.1, p.1), (forall_fv_ne_zero_iff D ι _ (zS z) _).2 fun j e => p.2 ⟨j, e.symm⟩⟩
    exact ⟨(PathConnectedSpace.somePath (⟨z.1.2, fun ⟨j, e⟩ => (forall_fv_ne_zero_iff D ι _ (zS z) _).1 z.2 j e.symm⟩ :
      ↥(Set.range fun j => D.u ι j z.1.1)ᶜ) ⟨_, fun ⟨j, e⟩ => hs _ j e.symm⟩).map (f := φ) (by fun_prop)⟩
  exact ⟨this.nonempty.map σ, fun a b => ((j a).trans
    ⟨(PathConnectedSpace.somePath _ _).map cσ⟩).trans (j b).symm⟩

end PadicSections.GrothendieckTeichmullerTheory.X
