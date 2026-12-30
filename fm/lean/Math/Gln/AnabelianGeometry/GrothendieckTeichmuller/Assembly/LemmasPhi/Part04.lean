import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Cut
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.X

private theorem nonempty_fin_equiv_roots_of_irreducible {K : Type} [Field K] (ι : K →+* ℂ) (d : ℕ) (f : K[X]) (hi : Irreducible f)
    (hd : f.natDegree = d + 1) : Nonempty (Fin (d + 1) ≃ Rts ι f) := by
  have : CharZero K := ι.charZero
  let : Algebra K ℂ := ι.toAlgebra
  have h := card_rootSet_eq_natDegree (K := ℂ) hi.separable (IsAlgClosed.splits _)
  rw [hd] at h
  refine ⟨(Fintype.equivFinOfCardEq h).symm.trans (Equiv.subtypeEquivRight fun z => ?_)⟩
  rw [mem_rootSet_of_ne hi.ne_zero]; rfl

private theorem eval_map_ne_zero_of_irreducible {K : Type} [Field K] (ι : K →+* ℂ) {d : ℕ} {f : K[X]} (h0 : 0 < d) (hi : Irreducible f)
    (hd : f.natDegree = d + 1) (x : K) : f.eval₂ ι (ι x) ≠ 0 := by
  intro h
  rw [eval₂_at_apply, map_eq_zero] at h
  have := natDegree_eq_of_degree_eq_some (n := 1) (degree_eq_one_of_irreducible_of_root hi h)
  omega

private theorem isClosed_Th {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K}
    (a : SurfaceSideData D ι y) (m : D.GG) : IsClosed (a.SubgroupOfMeridian m : Set D.GG) := by
  have h1 : IsClosed (a.H : Set D.GG) :=
    ((Subgroup.isClosed_topologicalClosure _).isCompact.image a.Φ.continuous).isClosed
  have h2 : IsClosed {g : D.GG | m.2.1 * g.2.1 = g.2.1 * m.2.1} := isClosed_eq (by fun_prop) (by fun_prop)
  convert h1.inter h2 using 1
  ext g
  simp [SurfaceSideData.SubgroupOfMeridian, Subgroup.mem_prod, Subgroup.mem_centralizer_iff]

private theorem Th_inf_Pq_eq_H_inf_Pq {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K}
    (a : SurfaceSideData D ι y) (m : D.GG) : a.SubgroupOfMeridian m ⊓ a.AuxiliaryProductSubgroup = a.H ⊓ a.AuxiliaryProductSubgroup := by
  refine le_antisymm (inf_le_inf_right _ inf_le_left) fun g hg => ⟨⟨hg.1, trivial, ?_, trivial⟩, hg.2⟩
  have : g.2.1 = 1 := hg.2.2.1
  show g.2.1 ∈ Subgroup.centralizer {m.2.1}
  rw [this]; exact one_mem _

private theorem prod_eq_prod_mul_prod_of_eq_one_off_ranges {A S T : Type} [CommGroup A] [Fintype S] [Fintype T] (Z : Finset ℂ) (F : ℂ → A)
    (u : S → ℂ) (v : T → ℂ) (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ x i, u x ≠ v i)
    (h1 : ∀ x, u x ∈ Z) (h2 : ∀ i, v i ∈ Z) (h : ∀ z ∈ Z, (∀ x, z ≠ u x) → (∀ i, z ≠ v i) → F z = 1) :
    ∏ z ∈ Z, F z = (∏ x, F (u x)) * ∏ i, F (v i) := by
  let e : S ⊕ T ↪ ℂ := ⟨Sum.elim u v, hu.sumElim hv huv⟩
  rw [← Finset.prod_subset (s₁ := Finset.univ.map e), Finset.prod_map, Fintype.prod_sum_type]
  · rfl
  · intro z hz
    obtain ⟨x | i, -, rfl⟩ := Finset.mem_map.1 hz
    · exact h1 x
    · exact h2 i
  · exact fun z hz hn => h z hz (fun x hx => hn (Finset.mem_map.2 ⟨.inl x, Finset.mem_univ _, hx.symm⟩))
      fun x hx => hn (Finset.mem_map.2 ⟨.inr x, Finset.mem_univ _, hx.symm⟩)

theorem k11_holds : CutAuxiliarySecond := by
  intro b0 b1 b3 b5 b6 b7 b8 b9 b10 K _ ι d f h0 hm hi hd hs D y a ty
  obtain ⟨-, ne, b0⟩ := b0 K ι d f h0 hm hi hd hs D y a ty
  obtain ⟨w, tw, fr, cΓ, cls, zz⟩ := b1 K ι d f h0 hm hi hd hs D y a ty
  replace b3 := b3 K ι d f h0 hm hi hd hs D y a ty
  replace b5 := b5 K ι d f h0 hm hi hd hs D y a ty
  obtain ⟨Z, hZ, b6⟩ := b6 K ι d f h0 hm hi hd hs D y a ty
  replace b7 := b7 K ι d f h0 hm hi hd hs D y a ty
  replace b8 := b8 K ι d f h0 hm hi hd hs D y a ty
  replace b9 := b9 K ι d f h0 hm hi hd hs D y a ty
  replace b10 := b10 K ι d f h0 hm hi hd hs D y a ty
  obtain ⟨rt⟩ := nonempty_fin_equiv_roots_of_irreducible ι d f hi hd
  have c10 := eventually_all.2 fun i => b10 (rt i) (rt i).2
  have c9 := (eventually_all_finset Z).2 fun z _ =>
    eventually_imp_distrib_left.2 fun h1 => eventually_imp_distrib_left.2 fun h2 => b9 z h1 h2
  filter_upwards [ne, b7, b8] with θ ⟨n⟩ b7 b8
  filter_upwards [b6, b7, b8, c9, c10] with ρ b6 b7 b8 b9 b10
  obtain ⟨me, mT, -, lo, -, ce⟩ := b0 θ n
  obtain ⟨g0, g, i0, ig, rel⟩ := b6 θ n
  obtain ⟨p, q, cu, fr2⟩ := b8 n
  choose r t hr ht hc h1 h2 h3 h4 using fun i => b10 i θ n
  refine ⟨rt, w, n.m, fun x => a.Φ (p x), r, t, tw, me,
    ⟨cΓ, isClosed_Th a _, le_sup_right, le_sup_of_le_left inf_le_left, fr, cls, ?_⟩, ⟨a.BaseSubgroup, b5 θ n _ fr2⟩,
    ⟨mT, fun x => (lo _ _ _ _ (cu x)).2, fun i => ((zz _ _ _).2 (hr i)).1, fun z ⟨_, _, h⟩ => h.1, ?_⟩,
    fun x => ⟨a.Φ (q x), ⟨p x, q x, (lo _ _ _ _ (cu x)).1, rfl, rfl⟩, ?_⟩,
    fun i => ⟨(zz _ _ _).2 (hr i), (lo _ _ _ _ (ht i)).1, hc i, h1 i, h2 i, h3 i⟩⟩
  · rw [Th_inf_Pq_eq_H_inf_Pq, b3]; simp only [zz]
  · intro N χ _ hχ hχm hz
    have ch : n.CyclicCharacterCondition χ := ⟨hχ, hχm, fun j hj z h => hz z ⟨j, hj, (zz _ _ _).2 h⟩⟩
    have m1 : ∀ x : D.S, ι x.1 ∈ Z := fun x => (hZ _).2 (Or.inl ⟨x.1, x.2, rfl⟩)
    have m2 : ∀ i, (rt i).1 ∈ Z := fun i => (hZ _).2 (Or.inr ⟨D.j0.1, D.j0.2, by
      have e := congrArg (eval₂ ι (rt i).1) D.hj.1
      rw [(rt i).2] at e
      simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C] at e
      linear_combination -e⟩)
    have R := rel N χ hχ
    rw [prod_eq_prod_mul_prod_of_eq_one_off_ranges Z (fun z => χ (g z)) (fun x : D.S => ι x.1) (fun i => (rt i).1)
      (ι.injective.comp Subtype.val_injective) (Subtype.val_injective.comp rt.injective)
      (fun x i h => eval_map_ne_zero_of_irreducible ι h0 hi hd x.1 (by rw [h]; exact (rt i).2)) m1 m2
      (fun z hz a1 a2 => b9 z hz (fun x hx => a1 ⟨x, hx⟩)
        (fun h => a2 (rt.symm ⟨z, h⟩) (by simp)) θ n _ (ig z hz) N χ ch)] at R
    have e0 : χ g0 = χ (a.Φ (p none)) := (b7 n none).2 _ _ _ (cu none) i0 N χ ch
    have e1 : ∀ x : D.S, χ (g (ι x.1)) = χ (a.Φ (p (some x))) := fun x =>
      (b7 n (some x)).2 _ _ _ (cu (some x)) (ig _ (m1 x)) N χ ch
    have e2 : ∀ i, χ (g (rt i).1) = χ (r i) := fun i =>
      ((h4 i N χ ch).2 _ (ig _ (m2 i))).trans (h4 i N χ ch).1
    simp only [e0, e1, e2] at R
    rw [Fintype.prod_option, mul_assoc, mul_comm]
    exact R
  · have c := cu x
    cases x with
    | none => exact (ce _ θ _ _ _ c).2
    | some x =>
      simp only [TubeData.IsSurfaceCuspPair, tor, Option.map_some, mul_right_comm (θ : ℂ) (unitCirclePoint₂ _)] at c
      exact (ce _ _ _ _ _ c).2
end PadicSections.GrothendieckTeichmullerTheory.X
