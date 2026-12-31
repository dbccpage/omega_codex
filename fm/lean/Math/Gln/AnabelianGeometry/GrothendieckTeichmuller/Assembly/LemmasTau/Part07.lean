import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X
open Polynomial

theorem natDegree_rr_le_and_mul_le {K : Type} [Field K] {d : ℕ} (hd : 0 < d) (x a : K) :
    (rr d x).natDegree ≤ d ∧ ((X - C a) * rr d x).natDegree ≤ d := by
  have h : (rr d x).degree < d := by
    have := degree_sub_lt_left (p := (X : K[X]) ^ d) (q := (X - C x) ^ d) (by simp) (by simp)
      (by rw [monic_X_pow, (monic_X_sub_C x).pow d])
    simpa [rr] using this
  have h' : (rr d x).natDegree < d := by
    by_cases z : rr d x = 0
    · rw [z]; simpa using hd
    · exact (natDegree_lt_iff_degree_lt z).2 h
  exact ⟨h'.le, natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)⟩

theorem deltaClauseFive_holds : deltaClauseFive := by
  intro cl ty hs xh pc K _ ι d f h1 h2 h3 h4 h5
  classical
  have : CharZero K := ι.charZero
  refine ⟨fun Fo hF => ?_, fun D y hy => ?_⟩
  · let F := hF.1.toFinset
    have mF : ∀ g, g ∈ F ↔ g ∈ Fo := fun g => hF.1.mem_toFinset
    obtain ⟨D, s1, s2, s3⟩ := cl K ι d f h1 h2 h3 h4 h5 (F.biUnion fun g => g.2.2.roots.toFinset)
      (F.image fun g => C (-g.2.1⁻¹) * g.2.2) (F.image fun g => (-g.2.1 / g.1, C (-g.1⁻¹) * g.2.2))
      (Finset.forall_mem_image.2 fun g a => (natDegree_C_mul_le _ _).trans (hF.2 g ((mF g).1 a)).2)
      (Finset.forall_mem_image.2 fun g a => (natDegree_C_mul_le _ _).trans (hF.2 g ((mF g).1 a)).2)
    obtain ⟨D1, t1, t2, t3⟩ := cl K ι d f h1 h2 h3 h4 h5 D.S
      (D.Gr ∪ (D.S.image (rr d) ∪ D.S.image fun x => rr d x + 1))
      (D.Pl ∪ (D.S.image (fun x => (x, (X - C x) * rr d x)) ∪
        D.S.image fun x => (x + 1, (X - C (x + 1)) * rr d x)))
      (Finset.forall_mem_union.2 ⟨D.deg.1, Finset.forall_mem_union.2
        ⟨Finset.forall_mem_image.2 fun x _ => (natDegree_rr_le_and_mul_le h1 x 0).1, Finset.forall_mem_image.2 fun x _ =>
          (natDegree_add_le _ _).trans (max_le (natDegree_rr_le_and_mul_le h1 x 0).1 (by simp))⟩⟩)
      (Finset.forall_mem_union.2 ⟨D.deg.2, Finset.forall_mem_union.2
        ⟨Finset.forall_mem_image.2 fun x _ => (natDegree_rr_le_and_mul_le h1 x _).2,
          Finset.forall_mem_image.2 fun x _ => (natDegree_rr_le_and_mul_le h1 x _).2⟩⟩)
    obtain ⟨A, a1, a2⟩ := ty K ι d f h1 h2 h3 h4 h5 D
    obtain ⟨B, b1, b2⟩ := ty K ι d f h1 h2 h3 h4 h5 D1
    obtain ⟨t, ht⟩ := (a1.union b1).exists_notMem
    obtain ⟨p, hp⟩ := ((a2 t fun k => ht (Or.inl k)).union (b2 t fun k => ht (Or.inr k))).exists_notMem
    refine ⟨D, D1, fun g a => ⟨fun _ => s3 (Finset.mem_image_of_mem _ ((mF g).2 a)),
      fun _ _ => s2 (Finset.mem_image_of_mem _ ((mF g).2 a)), fun u v => ?_⟩,
      ⟨t1, Finset.subset_union_left.trans t2, Finset.subset_union_left.trans t3⟩, fun x a =>
      ⟨t2 (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ a))),
       t2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ a))),
       t3 (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ a))),
       t3 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ a)))⟩,
      (t, p), not_not.1 fun k => hp (Or.inl k), not_not.1 fun k => hp (Or.inr k)⟩
    have n : g.2.2 ≠ 0 := fun k => (hF.2 g a).1 (Prod.ext u (Prod.ext v k))
    exact ⟨n, fun x r => s1 (Finset.mem_biUnion.2 ⟨g, (mF g).2 a,
      Multiset.mem_toFinset.2 ((mem_roots n).2 r)⟩)⟩
  have nz : ∀ g : SurfaceForm₂ K, g.2.2.natDegree ≤ d → D.Has g → ∀ z : FormSurface ι D.SurfaceFormSet, fv ι g z.1 ≠ 0 := by
    intro g a b z e
    refine xh K ι d f h1 h2 h3 h4 h5 D g z.1.1 z.1.2 (z.1.1 * z.1.2) a b ?_ (fun _ _ h k e => ?_)
      (fun _ l k e => ?_) (Eq.trans (by rw [fv]; ring) e)
    · rintro ⟨x, hx, e⟩
      exact z.2 _ (Or.inl (Or.inl ⟨⟨x, hx⟩, rfl⟩)) ((fv_g0_sub D ι _ _).trans (sub_eq_zero.2 e.symm))
    · exact z.2 _ (Or.inl (Or.inr ⟨⟨h, k⟩, rfl⟩)) ((fv_g1_sub D ι _ _).trans (sub_eq_zero.2 e))
    · exact z.2 _ (Or.inr ⟨⟨l, k⟩, rfl⟩) ((fv_g2_sub D ι _ _).trans (by simp only; linear_combination e))
  have ex : ∀ (I : Type) (g : I → SurfaceForm₂ K), IsFormTuple d {h | D.Has h} g →
      ∃ φ : C(FormSurface ι D.SurfaceFormSet, M I), Rep φ fun z i => fv ι (g i) z.1 := fun I g l => by
    have inj : ∀ z : FormSurface ι D.SurfaceFormSet, Function.Injective fun i => fv ι (g i) z.1 := fun z i j e => by
      by_contra n
      refine nz (g i - g j) ((natDegree_sub_le _ _).trans (max_le (l.1 i) (l.1 j))) (l.2 i j n) z ?_
      simp only [fv, Prod.fst_sub, Prod.snd_sub, map_sub, eval₂_sub] at e ⊢
      linear_combination e
    exact ⟨mk.comp ⟨fun z => ⟨_, inj z⟩, (continuous_pi fun i =>
      (continuous_fv₂ ι _).comp continuous_subtype_val).subtype_mk _⟩, fun z => ⟨⟨_, inj z⟩, rfl, rfl⟩⟩
  obtain ⟨l0, l1, l2⟩ := hs K ι d f h1 h2 h3 h4 h5 D
  obtain ⟨f0, r0⟩ := ex _ _ l0
  obtain ⟨f1, r1⟩ := ex _ _ l1
  obtain ⟨f2, r2⟩ := ex _ _ l2
  refine ⟨⟨⟨f0, f1, f2, ⟨(ι y.1, ι y.2), fun g a e => hy.1 g a (ι.injective ?_)⟩, ⟨r0, r1, r2⟩, rfl⟩⟩,
    pc K ι d f h1 h2 h3 h4 h5 D, nz⟩
  rw [map_zero, ← e, fv, fv, eval₂_hom]; simp

end PadicSections.GrothendieckTeichmullerTheory.X
