import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GraphOfGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.LineScaling

namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup MulAut
open ProPGrothendieck.SO.U (Og)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
private theorem multiplier_unique_secondHomology {φ : MulAut Y.Q} {v : ℤ_[p]ˣ} {w : ℤ_[p]} (h : HasMultiplier₂ φ v) (h' : ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) φ w) : w = v := by
  obtain ⟨f, g, cf, cg, o⟩ := FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
  have a := h.2 f g cf cg
  have b : om p (φ ∘ Y.a) (φ ∘ Y.b) f g = w * om p Y.a Y.b f g := h' (fun z => (f z).toAdd) (fun z => (g z).toAdd) ⟨(continuous_toAdd.comp cf).continuousOn, fun x _ y _ => by simp⟩
    ⟨(continuous_toAdd.comp cg).continuousOn, fun x _ y _ => by simp⟩
  rw [o, mul_one] at a b
  exact b.symm.trans a
private theorem Cyc_eq_of_maxCyc_of_mem {c c' d : Y.Q} (m : MaxCyc c) (m' : MaxCyc c') (d1 : d ≠ 1) (h : d ∈ Cyc c) (h' : d ∈ Cyc c') : Cyc c' = Cyc c := by
  have cm : d ∈ Subgroup.centralizer {c'} := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 rfl)) (Set.isClosed_centralizer _) h'
  have e : c' * d * c'⁻¹ = d := by rw [← Subgroup.mem_centralizer_singleton_iff.1 cm, mul_inv_cancel_right]
  have k := cyc_le_cyc_of_mem ((malnormal_main p Y.Q Y.g _ _ (C.proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.1 c c' d m d1 h (e.symm ▸ h))
  exact le_antisymm k (m'.2 _ k)
private theorem maxCyc_map_of_continuous {φ : MulAut Y.Q} (h : Continuous φ) {c : Y.Q} (m : MaxCyc c) : MaxCyc (φ c) :=
  maxCyc_map_of_continuous_inverse φ.toMonoidHom φ⁻¹.toMonoidHom h (C.continuous_inv_mulAut_of_t2 h) (fun y => by simp) (fun y => by simp) m
private theorem exists_Kp_pow_of_permutes_edge_classes (fu : PowersKeepFlags) {k : ℕ} {G : CuspidalGraphOfGroups Y.Q k 0} (gd : G.Good p (nl _) Y.g) (rg : G.Rig) {φ : MulAut Y.Q} {v : ℤ_[p]ˣ} (h : HasMultiplier₂ φ v)
    (h1 : ∀ e, ∃ e', ConjCyc (G.c e') (φ (G.c e))) (h2 : ∀ e', ∃ e, ConjCyc (G.c e') (φ (G.c e))) : ∃ N ≠ (0 : ℕ), ∀ j : ℕ, KeepsFlagsWithExponent (φ ^ (N * j)) (v ^ (N * j)) G := by
  have hP : SecondMomentDistributions.ProP p Y.Q := C.proP_surfaceGroup Y
  have hM := isProPSurfaceGroup_surfaceSystem_top Y.sf
  obtain ⟨w, I, nb⟩ := nodal_tree_functoriality p Y.odd _ _ _ _ _ _ _ _ k k G G φ hP hM hM gd gd h.1 h1 h2
  obtain rfl : w = v := Units.ext (multiplier_unique_secondHomology h (nodal_link_theorem p Y.odd _ _ _ _ k G φ w I hP hM gd h.1 nb))
  exact fu p Y.Q k 0 Y.g G (nl _) Y.odd hP gd rg φ w I h.1 nb
private theorem conjCyc_pow_apply {ψ : MulAut Y.Q} (h : Continuous ψ) {c : Y.Q} (e : ConjCyc c (ψ c)) (j : ℕ) : ConjCyc c ((ψ ^ j) c) := by
  induction j with
  | zero => exact conjCyc_refl₂ _
  | succ j i => rw [pow_succ']; exact conjCyc_trans e (conjCyc_map ψ.toMonoidHom h i)
private theorem exists_pow_keeps_graph_of_single_map (fu : PowersKeepFlags) {S : Set Y.Q} {k : ℕ} {G : CuspidalGraphOfGroups Y.Q k 0} (gd : G.Good p (nl _) Y.g) (rg : G.Rig) (n1 : 1 ∉ S) (hc : ∀ c, M.tbR S c ↔ ∃ e, ConjCyc (G.c e) c) {φ : MulAut Y.Q} {v : ℤ_[p]ˣ} (h : HasMultiplier₂ φ v)
    (hk : (∀ a ∈ S, φ a ∈ S) ∨ ∀ a ∈ S, ∃ N ≠ (0 : ℕ), ∃ g, (φ ^ N) a ∈ Cyc (g * a * g⁻¹)) : ∃ N ≠ (0 : ℕ), ∀ j : ℕ, KeepsFlagsWithExponent (φ ^ (N * j)) (v ^ (N * j)) G := by
  have rt : ∀ e, M.tbR S (G.c e) := fun e => (hc _).2 ⟨e, conjCyc_refl₂ _⟩
  obtain H | H := hk
  · have f : ∀ e, ∃ e', ConjCyc (G.c e') (φ (G.c e)) := fun e => by
      obtain ⟨m, a, as, ac⟩ := rt e
      exact (hc _).1 ⟨maxCyc_map_of_continuous h.1 m, φ a, H a as, map_mem_cyc_map φ.toMonoidHom h.1 ac⟩
    choose σ hσ using f
    have inj : Function.Injective σ := fun e e' q => by
      by_contra n
      have := conjCyc_map φ⁻¹.toMonoidHom (C.continuous_inv_mulAut_of_t2 h.1) (conjCyc_trans (conjCyc_symm₂ (hσ e)) (q ▸ hσ e'))
      exact gd.2.1.2 e e' n (by simpa using this)
    exact exists_Kp_pow_of_permutes_edge_classes fu gd rg h (fun e => ⟨_, hσ e⟩) fun e' => by
      obtain ⟨e, rfl⟩ := Finite.injective_iff_surjective.1 inj e'
      exact ⟨e, hσ e⟩
  · have f : ∀ e, ∃ N ≠ (0 : ℕ), ConjCyc (G.c e) ((φ ^ N) (G.c e)) := fun e => by
      obtain ⟨m, a, as, ac⟩ := rt e
      obtain ⟨N, n0, g, hg⟩ := H a as
      have cN := C.continuous_coe_pow h.1 N
      exact ⟨N, n0, g, Cyc_eq_of_maxCyc_of_mem (maxCyc_conj_of_maxCyc g m) (maxCyc_map_of_continuous cN m) (fun q => n1 (by rwa [(map_eq_one_iff _ (φ ^ N).injective).1 q] at as))
        (cyc_le_cyc_of_mem (conj_mem_cyc_conj_of_mem₂ g ac) hg) (map_mem_cyc_map (φ ^ N).toMonoidHom cN ac)⟩
    choose N n0 hN using f
    have g : ∀ e, ConjCyc (G.c e) ((φ ^ ∏ e, N e) (G.c e)) := fun e => by
      obtain ⟨j, hj⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ e)
      rw [hj, pow_mul]
      exact conjCyc_pow_apply (C.continuous_coe_pow h.1 _) (hN e) j
    obtain ⟨B, b0, hB⟩ := exists_Kp_pow_of_permutes_edge_classes fu gd rg (C.hasMultiplier_pow h (∏ e, N e)) (fun e => ⟨e, g e⟩) fun e => ⟨e, g e⟩
    exact ⟨(∏ e, N e) * B, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun e _ => n0 e) b0, fun j => by rw [mul_assoc, pow_mul φ, pow_mul v]; exact hB j⟩
theorem family_graph_of_powers_keep_flags (fu : PowersKeepFlags) : FamilyGraphWithFlagPair := fun p _ Y τ s q u S tp ne n1 og cj hk => by
  obtain ⟨k, G, k0, gd, rg, hc⟩ := M.exists_graphOfGroups_edges_roots ne n1 og cj
  obtain ⟨a, a0, ha⟩ := exists_pow_keeps_graph_of_single_map fu gd rg n1 hc tp.2.1 (hk s (.inl rfl))
  obtain ⟨b, b0, hb⟩ := exists_pow_keeps_graph_of_single_map fu gd rg n1 hc (A.hasMultiplier_line_generator_one tp) (hk _ (.inr rfl))
  refine ⟨k, G, a * b, k0, mul_ne_zero a0 b0, gd, rg, ha b, ?_, fun x xs => ?_⟩
  · have := hb a
    rwa [one_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, mul_comm b a] at this
  · obtain ⟨z, z1, z2⟩ := (malnormal_main p Y.Q Y.g _ _ (C.proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).1 x fun e => n1 (e ▸ xs)
    obtain ⟨e, t, ht⟩ := (hc z).1 ⟨z1, x, xs, z2⟩
    have := conj_mem_cyc_conj_of_mem₂ t⁻¹ (ht.le z2)
    rw [show t⁻¹ * (t * G.c e * t⁻¹) * t⁻¹⁻¹ = G.c e by group] at this
    exact ⟨e, t⁻¹, this⟩
end ProPGrothendieck.SO.SurfaceGraphMultiplier
