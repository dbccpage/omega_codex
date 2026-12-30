import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.TraceZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.StabilizerModPrimePower

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Filter Topology Matrix Module
theorem o2_of (la : ProPGrothendieck.MarkedExtensions₂.B.LA) : ProPGrothendieck.MarkedExtensions₂.B.O2 := by
  intro p _ G _ _ _ d τ ρ p2 c hρ inv fin m k
  let r : G →* Matrix (Fin d) (Fin d) ℚ_[p] := (PadicInt.Coe.ringHom (p := p)).mapMatrix.toMonoidHom.comp τ
  have rc : Continuous r := c.matrix_map continuous_subtype_val
  obtain ⟨g, g1, g2, -, g4, -⟩ := la p G d r p2 rc
  let φ : Matrix (Fin d) (Fin d) ℚ_[p] →ₐ[ℚ_[p]] End (PadicAlgCl p) (Fin d → PadicAlgCl p) := (Matrix.toLinAlgEquiv'.toAlgHom.restrictScalars ℚ_[p]).comp (Algebra.ofId ℚ_[p] (PadicAlgCl p)).mapMatrix
  obtain rfl : ρ = fun x => φ (r x) := funext hρ
  have nr : ∀ W W' : Submodule (PadicAlgCl p) (Fin d → PadicAlgCl p), W' ≤ W → (∀ A ∈ g, ∀ w ∈ W, φ A w ∈ W') → ∀ᶠ x in 𝓝 1, ∀ w ∈ W, φ (r x) w - w ∈ W' := fun W W' l h =>
    (g4 ⟨⟨⟨⟨{B | ∀ w ∈ W, φ B w ∈ W'}, fun a b w u => by simpa using add_mem (a w u) (b w u)⟩, fun w u => by simp⟩, fun a b w u => by simpa using a _ (l (b w u))⟩,
      fun c _ a w u => by simpa using W'.smul_of_tower_mem c (a w u)⟩ h).mono fun x a w u => by simpa using a w u
  have tr : ∀ (W : Submodule (PadicAlgCl p) (Fin d → PadicAlgCl p)) (s : ∀ X ∈ φ '' g, ∀ w ∈ W, X w ∈ W) X m, LinearMap.trace _ W (LinearMap.restrict X (s X m)) = 0 := by
    rintro W s _ ⟨A, a, rfl⟩
    let H : Subgroup G := ⟨⟨⟨{x | ∀ w ∈ W, φ (r x) w ∈ W ∧ φ (r x⁻¹) w ∈ W}, fun a b w u => by simpa using ⟨(a _ (b w u).1).1, (b _ (a w u).2).2⟩⟩, fun w u => by simpa using u⟩,
      fun a w u => by simpa using (a w u).symm⟩
    have n := (nr W W le_rfl fun A a => s _ ⟨A, a, rfl⟩).mono fun x h w u => (W.sub_mem_iff_left u).1 (h w u)
    have o : IsOpen (H : Set G) := H.isOpen_of_mem_nhds (g := 1) ((n.and ((continuous_inv.tendsto' 1 1 inv_one).eventually n)).mono fun x h w u => ⟨h.1 w u, h.2 w u⟩)
    obtain ⟨x, B, t, f, l⟩ := o2_seq (g2 A a)
    obtain ⟨π, q⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    let b := Module.finBasis (PadicAlgCl p) W
    let M : Matrix (Fin d) (Fin d) ℚ_[p] →ₗ[ℚ_[p]] Matrix _ _ (PadicAlgCl p) := ⟨⟨fun B => LinearMap.toMatrix b b (π ∘ₗ φ B ∘ₗ W.subtype), fun _ _ => by simp [LinearMap.comp_add, LinearMap.add_comp]⟩,
      fun c _ => by
        ext
        simp [LinearMap.toMatrix_apply, ← algebraMap_smul (PadicAlgCl p) c, -algebraMap_smul]⟩
    have e : ∀ B (h : ∀ w ∈ W, φ B w ∈ W), LinearMap.toMatrix b b ((φ B).restrict h) = M B := fun B h => congrArg _ (LinearMap.ext fun w => (LinearMap.congr_fun q _).symm)
    have e1 : M 1 = 1 := by simp [M, End.one_eq_id, q]
    rw [LinearMap.trace_eq_matrix_trace _ b, e]
    refine o2_det (s := fun n => algebraMap ℚ_[p] _ ((p : ℚ_[p]) ^ n)) (fun n => by simp [NeZero.ne p]) (((continuous_algebraMap _ _).tendsto' 0 0 (map_zero _)).comp o2_p)
      ((M.continuous_of_finiteDimensional.tendsto A).comp t) ((l.eventually ((o.isClosed_compl.isCompact.image rc).isClosed.isOpen_compl.mem_nhds fun ⟨y, y1, y2⟩ => y1 fun w u => ?_)).mono fun n h => ?_)
    · simpa [y2, show r y⁻¹ = 1 from r.ker.inv_mem y2] using u
    · have := fin ⟨H, o⟩ W (fun x a w u => (a w u).1) (x n) (not_not.1 fun z => h ⟨_, z, rfl⟩)
      rwa [← LinearMap.det_toMatrix b, e, f, map_add, e1, map_smul, ← algebraMap_smul (PadicAlgCl p)] at this
  have cp : IsCompact {v : Fin d → ℤ_[p] | ¬ ∀ i, (p : ℤ_[p]) ^ m ∣ v i} := by
    refine ((isClosed_compl_iff (s := {v : Fin d → ℤ_[p] | ∀ i, (p : ℤ_[p]) ^ m ∣ v i})).2 ?_).isCompact
    convert isOpen_iInter_of_finite fun i : Fin d => (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (zpow_ne_zero (-m : ℤ) (NeZero.ne (p : ℝ)))).preimage (continuous_apply (A := fun _ => ℤ_[p]) i) using 1
    ext v
    rw [Set.mem_iInter]
    exact forall_congr' fun i => by rw [Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  obtain ⟨s, s1, t, t1, st⟩ := mem_prod_iff.1 (cp.mem_prod_nhdsSet_of_forall fun v n => o2_two g2 fun Y y => by
    by_contra! h
    obtain ⟨u, u0, z⟩ := o2_alg (L := φ '' g) (Y := φ Y) (v := algebraMap ℚ_[p] _ ∘ integralVectorCoe v) (by rintro _ ⟨X, a, rfl⟩; exact ⟨_, g1 X a Y y, by simp⟩) (by
      rintro _ ⟨X, a, rfl⟩
      obtain ⟨c, h⟩ := h X a
      refine ⟨algebraMap ℚ_[p] _ c, ?_⟩
      rw [algebraMap_smul, ← map_smul, ← map_sub]
      exact ⟨⟨_, g.sub_mem a (g.smul_mem c y), rfl⟩, funext fun i => (RingHom.map_mulVec (algebraMap ℚ_[p] (PadicAlgCl p)) (X - c • Y) (integralVectorCoe v) i).symm.trans (by rw [h]; exact map_zero _)⟩) ⟨Y, y, rfl⟩
      (fun e => n fun i => by rw [show v i = 0 by simpa using congrFun e i]; exact dvd_zero _) tr
    exact u0 (inv u ((nr (.span _ {u}) ⊥ bot_le fun A a w m => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
      simp [z _ ⟨A, a, rfl⟩]).mono fun x h => sub_eq_zero.1 (h u (Submodule.mem_span_singleton_self u)))))
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 s1
  filter_upwards [eventually_ge_atTop (2 * N + k)] with n l v S a b
  rw [show S = o2S τ v n from Subgroup.ext fun x => (b x).trans (o2_mem τ v n x).symm]
  exact o2_count (fun i h => st (Set.mk_mem_prod (hN i h) (subset_of_mem_nhdsSet t1 a))) l
end ProPGrothendieck.MarkedExtensions₂.B
