import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Representations.FixedVectors

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
theorem xa_z {C V N : Type} [Field C] [Ring V] [Algebra C V] [Group N] {A : Subalgebra C V} {L : N →* V} {G : Subgroup N} [n : G.Normal] {ζ : (N → C) →ₗ[C] C} {Z Z' : V} (ad : ∀ (l : Dual C V) B, (ζ fun x => l (L x * B * L x⁻¹)) = l (Z * B * Z'))
    (mA : ∀ x ∈ G, L x ∈ A) (st : ∀ K : Submodule C V, (∀ x ∈ Set.univ, x ∈ G → L x ∈ K) → ∀ a ∈ A, a ∈ K) (a) (m : a ∈ A) : Z * a * Z' ∈ A :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A.toSubmodule _).1 fun l u => (ad l a).symm.trans ((congrArg ζ (funext fun x => (Submodule.mem_dualAnnihilator l).1 u _
    (st (A.toSubmodule.comap (LinearMap.mulLeftRight _ (L x, L x⁻¹))) (fun y _ v => show L x * L y * L x⁻¹ ∈ A by rw [← map_mul, ← map_mul]; exact mA _ (n.conj_mem y v x)) a m))).trans (map_zero ζ))
theorem xa_of (k1 : K1) (k2 : K2) (pk : ConjugatingPairFirstFacts) (xc : InnerPartExistsMultiplicative) (ai : InnerMapLifting) : ConjugationByPointStatement := by
  rintro p _ g n X - o N _ _ _ q c ζ ξ ⟨b, i⟩ sj cq z cf h1 lk ι _ _ ρ cρ
  obtain ⟨b, rfl⟩ := X.M.surj.comp sj b
  obtain ⟨Z, hZ, sZ, ad⟩ := xn_ad k1 k2 z cρ
  set J := (X.M.π.comp q).toMonoidHom.ker
  replace ad := fun l B => (ad l B).2
  obtain ⟨k, U, A, nil, gd, mA, st⟩ := xa_st cq cρ i J
  have := gd.2.1
  have cZ := commute_unipotent_cusp_sub_one cq cρ k1 z ad h1 nil
  have jm : ∀ B, CommutesNearIdentity J ρ B → ∀ a ∈ A, Commute B a := fun B h => st _ h ((LinearMap.mulLeft _ B).eqLocus (LinearMap.mulRight _ B)) fun x u v => u v.2
  obtain ⟨ν, hν⟩ : ∃ ν, ν = lh ρ (c (ofAdd (p ^ k))) - 1 := ⟨_, rfl⟩
  have cν : ∀ a ∈ A, Commute ν a := hν ▸ jm _ (.of_forall fun x (m : X.M.π (q x) = 1) => (Commute.map (mul_inv_eq_iff_eq_mul.1 (by simpa [m] using (cq x).2 (p ^ k))).symm (lh ρ)).sub_left (.one_left _))
  have zA := xa_z (L := lh ρ) ad mA (st _ univ_mem)
  have νA : ν ∈ A := hν ▸ sub_mem (mA _ ⟨by simpa using gd.2.2.1 1, (congrArg X.M.π ((cq _).1.2 ⟨_, rfl⟩)).trans (map_one _)⟩) (one_mem A)
  have fx := fun w m => xa_fix nil (w := w) (m := m)
  obtain ⟨m, r, E, gm, hr⟩ := xa_r sj cq gd cρ
  replace hr : ∀ x ∈ U, ∀ w, ν w = 0 → li (r (q x)) (E w) = E (li (ρ x) w) := hν ▸ hr
  rw [← hν] at nil cZ fx
  obtain ⟨R, _, _, _, π, α, f, hπ, ker, hα, sα, hf⟩ := xa_q A Z ν sZ zA νA cν cZ
  obtain ⟨u, v, uv, hu, ⟨P, p1, p2⟩, nat⟩ := xa_u sj cq gd cρ k1 z ad pk xc o cf rfl mA st hν νA hπ ((ker _).2 ⟨1, one_mem A, (one_mul _).symm⟩) hα sα hf
  have Y := @lf_mem_ker_and_section_of_mem_yO _ _ _ _ _ _ _ _ _ _ _ _ _ sj gd
  obtain ⟨s, s1, s2, s3, s4, s5⟩ := xa_t ai sZ zA νA cν cZ nil hπ ker hα hf uv hu p1 p2
  rw [hZ] at s2 s4 s5
  refine ⟨s, s1, s2, mem_of_superset (gd.1.mem_nhds U.one_mem) fun x a m => s3 _ (mA x ⟨a, m⟩), fun B a => s4 B (jm B a), fun l w h a e => ?_⟩
  obtain ⟨O', ϖ, J', e'⟩ := lk.2 m r gm
  have w1 : ν w = 0 := by
    obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 a)
    exact fx _ _ (Subgroup.index_ne_zero_of_finite (H := V.toSubgroup)) (by rw [← map_pow]; exact interior_subset (v (V.toSubgroup.pow_index_mem _)) (by rw [map_pow, (cq _).1.2 ⟨_, rfl⟩, one_pow]))
  obtain ⟨w', w0, t, ψ, n2, hψ⟩ := s5 w w1
  have n1 := nat _ O' _ ϖ (E.toLinearMap ∘ₗ ψ) J' fun y a => hπ.forall.2 fun s => by
    rw [hf ⟨_, mA _ (Y a).1⟩, ← map_mul, LinearMap.comp_apply, LinearMap.comp_apply, hψ, hψ]
    have := hr _ (Y a).1.1 (s.1 w') (by rw [← End.mul_apply, (cν _ s.2).eq, End.mul_apply, w0, map_zero])
    rw [(Y a).2] at this; exact this.symm
  rw [← map_one π, LinearMap.comp_apply, LinearMap.comp_apply, hψ, n2] at n1
  rw [t]
  exact xa_d sj z lk.1 E (mem_of_superset (gd.1.mem_nhds U.one_mem) fun x m => ⟨hr x m _ w0, hr x m _ w1⟩) (by rw [e', End.mul_apply]; exact congrArg _ n1.symm) l e
end ProPGrothendieck.IR.J2
