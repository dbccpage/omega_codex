import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Part09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Kernel
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part14
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Quotient
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Automorphisms
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem isPointPushingLoop_of_isPairTwist (L : BaseFacts) {J : Type} [Finite J] (u : J) (w : Option J) (a : M J) (g : G (M J))
    (hw : w ≠ some u) (h : IsPairTwist u w a g) : IsPointPushingLoop a u g :=
  ((L.p3.cu J a u w hw).1 g (by cases w <;> exact h)).1

theorem gaugeActsByMatrix_of_baseFacts (L : BaseFacts) : GaugeActsByMatrix := by
  intro m B S e x c hc
  have k1 := k1_of_lib_k0 L (K0_of_Lib L)
  have c1 : C1 := C1_of_K0_K1_K2_RK L (K0_of_Lib L) k1 (monodromyKerImage_k2 L) fun e K _ x u =>
    ⟨fun y => mem_fibreImage_iff_pointPushing L e K x u y, monodromy_image_pointPushing L e K x u, fun K' _ j x' i h => monodromy_forget_subtuple e K x K' j x' i h,
      fun x' p hp y hy => monodromy_conj_path e K x x' u p hp y hy⟩
  have om := (e.omega_compatibility _ x ()).2
  have mu : ∀ y ∈ ProfiniteFundamentalGroup (e.Wm _ x), ∀ z ∈ ProfiniteFundamentalGroup (e.Wm _ x), e.om x () (tr B c c (y * z)) =
      e.om x () (tr B c c y) * e.om x () (tr B c c z) := fun y hy z hz => by
    rw [tr_diag_map_mul, om _ (tr_diag_mem_pi S hc hy) _ (tr_diag_mem_pi S hc hz)]
  have ct : Continuous (tr B c c) := by unfold tr; fun_prop
  let F := profinitePathMap (fg (Function.Embedding.subtype fun i : Fin 3 ⊕ Unit => i ≠ .inr ()))
  let U : Subgroup (G (MM Unit)) := ProfiniteFundamentalGroup (e.Wm _ x) ⊓ F.toMonoidHom.ker
  have im : e.om x () '' U = RaO := monodromy_image_pointPushing L e Unit x ()
  have hU : IsClosed (U : Set (G (MM Unit))) :=
    (Subgroup.isClosed_topologicalClosure _).inter (isClosed_singleton.preimage F.continuous)
  obtain ⟨φ, hφ, ev⟩ := exists_continuousOn_factor_of_ker_le U hU.isCompact (e.om x ()) (fun y => e.om x () (tr B c c y))
    ((e.omega_compatibility _ x ()).1.mono fun _ h => h.1)
    ((e.omega_compatibility _ x ()).1.comp ct.continuousOn fun y hy => tr_diag_mem_pi S hc hy.1)
    (fun a ha b hb => om a ha.1 b hb.1) (fun a ha b hb => mu a ha.1 b hb.1) (monodromy_one e x)
    fun a ha h => monodromy_transport_eq_one_of_squaredTwists L S e x hc
      (fibre_mem_normalClosure_squares (DF_of_Lib L) k1 c1 e x a ((mem_fibreImage_iff_pointPushing L e Unit x () a).2 ⟨ha, h⟩))
  obtain ⟨g, t, hu, h2, hA⟩ := exists_affine_intertwining φ (im ▸ hφ) (by
      rw [← im]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← om a ha.1 b hb.1, ev _ (mul_mem ha hb), ev a ha, ev b hb, mu a ha.1 b hb.1])
    (by
      rw [← im]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, hy, rfl⟩ := exists_pu_tr_diag_eq S hc (.inr ()) hz
      exact ⟨_, ⟨y, hy, rfl⟩, ev y hy⟩)
    fun p => by
      choose q r hq using fun n => (profiniteRingProperties_holds.2 2 two_pos).2.2.2.1 (p n)
      obtain ⟨w, hw⟩ := exists_isLatticeClassLabel Unit q
      obtain ⟨s, hs, os⟩ := exists_isPairTwist_monodromy_eq L e Unit x () q w hw
      obtain ⟨z, hz, oz⟩ : aff 1 (2 • r) ∈ e.om x () '' U := im ▸ ⟨1, r, by simp⟩
      have hs' : IsPairTwist (.inr ()) w _ _ := isClusterTwist_conj_path hs (mem_Pi.1 (inv_mem hz.1))
      have a2 := congrArg (e.om x ()) (show z * (z⁻¹ * s * z⁻¹⁻¹) = s * z by group)
      rw [om _ hz.1 _ (mem_fundamentalGroup_of_isClusterTwist hs'), om _ (mem_fundamentalGroup_of_isClusterTwist hs) _ hz.1, oz, os,
        show oo (-1) (zv q) = aff (-1) (2 • zv q) by simp [oo]] at a2
      have a3 := eq_affine_neg_one_of_intertwine 1 r _ _ isUnit_one a2
      have a4 : zv q ᵥ* (1 : M2) + 2 • r = p := by
        rw [vecMul_one]
        funext n
        have := hq n
        simp only [Pi.add_apply, zv, two_smul, Nat.cast_ofNat] at this ⊢
        linear_combination -this
      rw [a4] at a3
      obtain ⟨p', d, o⟩ := monodromy_transport_reflection L S e x hc hs' a3
      refine ⟨p', d, ?_⟩
      rw [← a3, ev _ (isPointPushingLoop_of_isPairTwist L _ w _ _ ?_ hs'), o]
      rcases hw with ⟨rfl, -⟩ | ⟨k, rfl, -⟩ <;> simp
  refine ⟨g, t, hu, h2, fun y hy => ?_⟩
  have hB : ∀ z ∈ U, aff g (2 • t) * e.om x () (tr B c c z) = e.om x () z * aff g (2 • t) :=
    fun z hz => by rw [← ev z hz]; exact hA _ (im ▸ ⟨z, hz, rfl⟩)
  obtain ⟨g', t', a1, a2⟩ := exists_affine_inverse g (2 • t) hu
  obtain ⟨g1, t1, v1, -, e1⟩ := exists_monodromy_eq_affine e Unit x () y hy
  obtain ⟨g2, t2, -, -, e2⟩ := exists_monodromy_eq_affine e Unit x () _ (tr_diag_mem_pi S hc hy)
  obtain ⟨g3, t3, u1, u2⟩ := exists_affine_inverse g1 (2 • t1) v1
  rw [← e1] at u1 u2
  have Z : aff g3 t3 * aff g (2 • t) * e.om x () (tr B c c y) * aff g' t' = 1 := by
    have cm : ∀ s r, Commute (aff g3 t3 * aff g (2 • t) * e.om x () (tr B c c y) * aff g' t')
        (oo s r) := fun s r => by
      obtain ⟨z, hz, oz⟩ : oo s r ∈ e.om x () '' U := im ▸ ⟨s, r, rfl⟩
      have hz' : y * z * y⁻¹ ∈ U := ⟨(ProfiniteFundamentalGroup _).mul_mem ((ProfiniteFundamentalGroup _).mul_mem hy hz.1) ((ProfiniteFundamentalGroup _).inv_mem hy),
        (MonoidHom.normal_ker _).conj_mem z hz.2 y⟩
      rw [← oz]
      refine commute_of_intertwining_relations a1 a2 u1 u2 (hB z hz) (hB _ hz') ?_ ?_
      · rw [← om _ hz'.1 _ hy, ← om _ hy _ hz.1, inv_mul_cancel_right]
      · rw [← mu _ hz'.1 _ hy, ← mu _ hy _ hz.1, inv_mul_cancel_right]
    rw [e2, affine_mul₂, affine_mul₂, affine_mul₂] at cm ⊢
    exact onePointMonodromy_co.2.2.2 _ _ cm
  have := congrArg (fun T => e.om x () y * T * aff g (2 • t)) Z
  simp only [← mul_assoc, u2, one_mul, mul_one] at this
  rwa [mul_assoc, a1, mul_one] at this

end PadicSections.GrothendieckTeichmullerTheory.R
