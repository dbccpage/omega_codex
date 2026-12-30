import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

private theorem hat_map_of₃ {A B : Type} [Group A] [Group B] (f : A →* B) (x : A) :
    Hat.map f (Hat.of x) = Hat.of (f x) := Hat.lift_of _ _

private theorem rk_forgetConfiguration_perm (rk : T.BraidGroupFact1) (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    T.rk (Equiv.refl _) (forgetConfiguration τ.toEmbedding (e0 n)) = τ := by
  refine ((rk _ _ _ _).2 τ fun i j => ?_).symm
  change _ ↔ T.lx (((τ i).1 : ℕ) : ℂ) < T.lx (((τ j).1 : ℕ) : ℂ)
  simp [T.lx, Prod.Lex.toLex_lt_toLex]

private theorem rk_e0_eq_refl (rk : T.BraidGroupFact1) (n : ℕ) :
    T.rk (Equiv.refl _) (e0 n) = Equiv.refl _ := rk_forgetConfiguration_perm rk n (Equiv.refl _)

private theorem mo_self {I : Type} {n : ℕ} (e : I ≃ Fin (n + 1)) (a : PlaneConfiguration I) :
    T.mo e a a = 1 := Equiv.symm_trans_self _

private theorem hat_of_surjective_of_finite {A : Type} [Group A] [Finite A] (x : Hat A) : ∃ a, Hat.of a = x := by
  have h := (Hat.dense (G := A)).closure_range
  rw [(Set.finite_range _).isClosed.closure_eq] at h
  exact (h ▸ Set.mem_univ x : x ∈ Set.range _)

theorem firstProfiniteImplication_holds : ArtinFirstOf := by
  intro rk braidOfConfPair brp brf cos cox
  refine ⟨fun n => ?_, fun n τ g => ?_, fun n b => ?_, fun n g hg => ?_⟩
  · have h := brp _ n (Equiv.refl _) (e0 (n + 1)) (e0 (n + 1))
    rw [mo_self, map_one] at h
    have e1 : (ProfiniteFundamentalGroup (e0 (n + 1)) : Set _) = P (e0 (n + 1)) (e0 (n + 1)) := Set.ext fun _ => mem_Pi
    have e2 : (PureBraidSubgroup (sb n) : Set _) = {g | Hat.map (T.braidPermutation n) g = 1} :=
      Set.ext fun g => (cox n g).symm
    rw [e1, e2]; exact h
  · have h := (brf _ n (Equiv.refl _)).1 _ (Equiv.refl _) τ.toEmbedding
    refine congrFun (Hat.ext (f := fun g => bh n (profinitePathMap (forgetConfiguration τ.toEmbedding) g)) (g := bh n)
      ((bh n).continuous.comp (profinitePathMap _).continuous) (bh n).continuous fun x => ?_) g
    rw [profinitePathMap, Hat.lift_of, MonoidHom.comp_apply, bh, hat_map_of₃, hat_map_of₃]
    exact congrArg _ (DFunLike.congr_fun h x)
  · obtain ⟨τ, hτ⟩ := hat_of_surjective_of_finite (Hat.map (T.braidPermutation n) b)
    refine ⟨τ, (brp _ n (Equiv.refl _) _ _).surjOn ?_⟩
    change _ = _
    rw [T.mo, rk_e0_eq_refl rk, rk_forgetConfiguration_perm rk, ← hτ]; rfl
  · refine P.ind (S := {g | (bh (n + 1) g,
      bh n (profinitePathMap (forgetConfiguration Fin.castSuccEmb) g)) ∈ EraseStrandGraph n (sb (n + 1)) (sb n)})
      ((Subgroup.isClosed_topologicalClosure _).preimage ((bh _).continuous.prodMk
        ((bh n).continuous.comp (profinitePathMap _).continuous))) (fun p => ?_) (mem_Pi.1 hg)
    have h1 := (brf _ n (Equiv.refl _)).2 _ (Equiv.refl _) Fin.castSuccEmb (Fin.last _)
      (by rintro ⟨i, hi⟩; exact (Fin.castSucc_lt_last i).ne hi) _ _ (discretePathClass p) ⟨p, rfl⟩
    have h2 := (braidOfConfPair _ (n + 1) (Equiv.refl _)).2 _ _ (discretePathClass p) ⟨p, rfl⟩
    rw [rk_e0_eq_refl rk, Equiv.refl_apply] at h1
    rw [mo_self] at h2
    have h3 := cos n (T.br (Equiv.refl _) (discretePathClass p)) (by rw [h2]; rfl)
    change (_, _) ∈ EraseStrandGraph n (sb (n + 1)) (sb n)
    rw [cls, profinitePathMap, Hat.lift_of, MonoidHom.comp_apply, bh, bh, hat_map_of₃, hat_map_of₃, h1]
    refine Subgroup.le_topologicalClosure _ ?_
    refine (Subgroup.closure_le (Subgroup.comap (MonoidHom.prodMap Hat.of Hat.of)
      (Subgroup.closure ({x | ∃ i < n, x = (sb (n + 1) i, sb n i)} ∪
        {(sb (n + 1) n ^ 2, 1)})))).2 ?_ h3
    rintro x (⟨i, hi, rfl⟩ | rfl)
    · exact Subgroup.subset_closure (Or.inl ⟨i, hi, rfl⟩)
    · exact Subgroup.subset_closure (Or.inr (Prod.ext (map_pow Hat.of _ _) (map_one Hat.of)))

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
