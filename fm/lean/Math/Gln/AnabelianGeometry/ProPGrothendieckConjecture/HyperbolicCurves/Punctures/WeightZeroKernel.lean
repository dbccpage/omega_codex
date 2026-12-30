import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.WeightZeroWalls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q}
theorem galois_action_conj {s s' κ κ'} (h : A.IsCompatibleAutomorphismPair s κ) (h' : A.IsCompatibleAutomorphismPair s' κ') : A.IsCompatibleAutomorphismPair (s * s' * s⁻¹) (κ * κ' * κ⁻¹) := ⟨(h.1.comp h'.1).comp (continuous_mulAut_inv₃ h.1), fun g hg => by
  have b := (h.2 g hg).2.1
  have c := (h.2 _ b).2.2
  obtain ⟨a, b', c'⟩ := h'.2 _ b
  obtain ⟨a', -, d⟩ := h.2 _ a
  rw [show s * (s⁻¹ * g * s) * s⁻¹ = g by group] at c
  refine ⟨by convert a' using 1; group, by convert (h.2 _ b').1 using 1; group, ?_⟩
  rw [c, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self, ← c', ← d]
  exact congrArg _ (by group)⟩
theorem weightZero_galois_twist {O : Subgroup Y.Q} (ch : SubgroupLayerCondition O) {s κ e} (g : A.IsCompatibleAutomorphismPair s κ) (w : A.HasWeight₂ O 0 e) : A.HasWeight₂ O 0 fun u => (X.res s)⁻¹ • e (κ u) := by
  obtain ⟨z, S, f, h⟩ := w
  replace z := zc_comp_mulAut_of_mapsTo z g.1 fun u => (ch κ g.1 u).2
  refine ⟨e1_gal _ z fun u _ => (map_one (galoisRingHom₂ _)).symm, s.symm '' S, f.image _, fun s' m κ' g' u hu => ?_⟩
  · have := h _ (mem_Fx_iff_forall_apply_eq.2 fun x o => (congrArg s (mem_Fx_iff_forall_apply_eq.1 m _ ⟨x, o, rfl⟩)).trans (s.apply_symm_apply x)) _ (galois_action_conj g g') _ ((ch κ g.1 u).2 hu)
    simp only [MulAut.mul_apply, MulAut.inv_apply_self, pow_zero, one_mul, map_mul, map_inv] at this ⊢
    rw [this]
    generalize X.res s = a, X.res s' = b, e _ = c
    exact (mul_smul _ _ c).symm.trans ((congrArg (· • c) (by group)).trans (mul_smul b a⁻¹ c))
theorem bz_eq_zero_of_weight_zero (tg : A.IsProPGroupOfCurve₂) (O : OpenSubgroup Y.Q) {e} (w : A.HasWeight₂ O.toSubgroup 0 e) : A.bz 1 e = 0 := by
  obtain ⟨J, hJ, rc, -⟩ := (co_holds p X Y.odd _ _ _ _ _ A.mp O).1
  replace rc := rc 2 (fun u => !![1, e u; 0, 1]) (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
    fin_cases i <;> fin_cases j
    exacts [continuousOn_const, w.1.2.1, continuousOn_const, continuousOn_const]) (by rw [trivial_cocycle_map_one w.1, Matrix.one_fin_two]) fun a ha b hb => by simp [trivial_cocycle_map_mul w.1 ha hb, add_comm]
  refine funext fun V => f1_holds p X Y.odd _ _ J (e ∘ A.π) rc (nearOne_mono (nearOne_inter ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 ⊤).1 w.2) ?_) V V.2
  rintro s ⟨⟨κ, g, -⟩, h⟩
  refine (rc.2.2.2.2.2.1 1 one_pos).imp fun S a => ⟨a.1, fun u b => ?_⟩
  have m := (hJ u).1 (a.2 u b).1
  simpa [(g.2 u m.1).2.2] using h κ g _ m.2
variable (A) in
def weightZeroKernelSet : Set Y.Q := {u | ∀ (N : OpenSubgroup Y.Q) (k : ℕ) e, SubgroupLayerCondition N.toSubgroup → u ^ k ∈ N → A.HasWeight₂ N.toSubgroup 0 e → e (u ^ k) = 0}
theorem apply_mem_weightZeroKernelSet {κ u} (g : κ ∈ galoisInducedSubgroup A ∅) (h : u ∈ weightZeroKernelSet A) : κ u ∈ weightZeroKernelSet A := fun N k e ch m w => by
  obtain ⟨s, -, g⟩ := g
  rw [← map_pow] at m ⊢
  exact (smul_eq_zero_iff_eq _).1 (h N k _ ch ((ch κ g.1 _).1 m) (weightZero_galois_twist ch g w))
theorem hom_eq_zero_of_mem_weightZeroKernelSet (tg : A.IsProPGroupOfCurve₂) {u} (h : u ∈ weightZeroKernelSet A) (N : OpenSubgroup Y.Q) (m : u ∈ N) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 c) (b : A.bz 1 c = 0) : c u = 0 := by
  obtain ⟨O, le, ch⟩ := ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 N).2.1
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  obtain ⟨j, j0, -, hj⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite u
  obtain ⟨_, _, e, l, G, li, lw, he, hl, ex⟩ := weightsZeroAndOne_holds p X Y.odd _ A tg ⟨O, normal_of_ch ch⟩
  obtain ⟨⟨a, d⟩, hb, -⟩ := ex c (d1_mono le z fun _ _ => rfl)
  obtain rfl : d = 0 := eq_zero_of_sum_eval_eq_zero Y.odd A.mp.rc.1 A.mp.rc.2.1 li (fun i => ((lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1) fun V => (bz_eq_sum_ev O he hl hb V).symm.trans (congrFun b V)
  by_contra n
  refine hom_pow_ne_zero_of_pow_ne_zero z (k := 1) (by rwa [pow_one]) (by rwa [pow_one]) j0.ne' (le hj) ?_
  simp [hb _ hj, fun i => h O j _ ch hj (he i).1]
theorem cocycle_apply_eq_zero_of_form_eq_zero (tg : A.IsProPGroupOfCurve₂) {u} (h : u ∈ weightZeroKernelSet A) (O : OpenSubgroup Y.Q) (ξ : CharacterSpace₂ p O.toSubgroup) (c) (t : Tr ξ) (e : ξ.1 u = 1) (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ξ.1 c) (b : A.bz ξ.1 c = 0) : c u = 0 := by
  obtain ⟨m, t⟩ := t
  obtain ⟨K, hK⟩ := d1_ker O z t
  let N : Subgroup Y.Q :=
    { carrier := {v | v ∈ O ∧ ξ.1 v = 1}
      one_mem' := ⟨O.one_mem, z.2.2.1⟩
      mul_mem' := fun a b => ⟨O.mul_mem a.1 b.1, by rw [(z.2.2.2 _ a.1 _ b.1).1, a.2, b.2, one_mul]⟩
      inv_mem' := fun a => ⟨O.inv_mem a.1, by simpa [a.2, z.2.2.1] using (z.2.2.2 _ a.1 _ (O.inv_mem a.1)).1.symm⟩ }
  have o : IsOpen (N : Set Y.Q) := Subgroup.isOpen_mono (H₁ := K.toSubgroup) hK K.isOpen
  have z' : NodalCurveWithGroup.IsCharacterCocyclePair N 1 c := d1_mono (N := N) (fun _ a => a.1) z fun _ a => a.2.symm
  exact hom_eq_zero_of_mem_weightZeroKernelSet tg h ⟨N, o⟩ ⟨by_contra fun n => zero_ne_one ((ξ.2.2 u n).symm.trans e), e⟩ z'
    ((((co_holds p X Y.odd _ _ _ _ _ A.mp ⟨N, o⟩).2 1 c z').1 _ c (fun _ a => a.2.symm) fun _ _ => rfl).trans b)
theorem weightZeroSeesElements_reduction (w2 : W2) : WeightZeroSeesElements := by
  intro p _ X Y S A tg nc x x1
  by_contra! H
  have hp := Y.odd
  have xR : ∀ j, x ^ j ∈ weightZeroKernelSet A := fun j N k e ch m w => by
    rw [← pow_mul] at m ⊢
    exact H ⟨N, normal_of_ch ch⟩ _ e m w.1 (bz_eq_zero_of_weight_zero tg N w)
  have cN : ∀ n ∈ galoisInducedSubgroup A ∅, Continuous n := fun n ⟨_, _, g⟩ => g.1
  have mE : ∀ {s κ}, A.IsCompatibleAutomorphismPair s κ → κ ∈ galoisInducedSubgroup A ∅ := fun g => ⟨_, mem_Fx_iff_forall_apply_eq.2 nofun, g⟩
  obtain ⟨O₀, l, m0, zl, l0⟩ := (gr_holds p Y x 1).1 x1
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {x}ᶜ) isOpen_compl_singleton (Ne.symm x1)
  obtain ⟨K', gz⟩ := fourZerosIndependent_holds p X Y S A tg nc
  obtain ⟨O, le, ch, nb⟩ := j_eq4 j_p4 p X Y S A tg nc (K.toOpenSubgroup ⊓ K' ⊓ O₀)
  obtain ⟨h, z, sx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨r, i, e, -, en⟩ := exists_en_of_two_le (h := h) (by obtain ⟨-, _, -, f⟩ := sx; exact f.1)
  obtain ⟨δ, d1, d2, d3⟩ := (properPointwiseDichotomy_holds p Y S O h z sx ch X A tg nc (formInjectivity_statement_holds p X hp _ A ⟨O, normal_of_ch ch⟩ tg (gz O (fun u hu => (le hu).1.2) h z sx ch)) r i e (trivialOnHomsSubgroup₂ (p := p) ch _ cN) en (fun n h => h.1)
    (normalizes_trivialOnHomsSubgroup ch cN ⟨∅, Set.finite_empty, fun s _ κ g n hn => ⟨1, O.one_mem, by rw [map_one, one_mul]; exact mul_mem (mul_mem (mE g) hn) (inv_mem (mE g))⟩⟩)).resolve_left
    fun h => nb ⟨∅, Set.finite_empty, fun s _ κ g tv => h κ ⟨tv, mE g⟩⟩
  obtain ⟨ζ, so⟩ : ∃ ζ : CharacterSpace₂ p O.toSubgroup, MatricesSpanTop O.toSubgroup z i e (trivialOnHomsSubgroup₂ (p := p) ch _ cN) ζ := by
    by_contra k
    exact (qc_holds p Y S O h z sx ch).2.1 ⟨δ, d1, d2, fun ζ t d => k ⟨ζ, d3 ζ t d⟩⟩
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  obtain ⟨j, j0, -, hj⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite x
  have zl' := d1_mono (N := O.toSubgroup) (fun u hu => (le hu).2) zl fun _ _ => rfl
  have l1 := hom_pow_ne_zero_of_pow_ne_zero zl (k := 1) (by rwa [pow_one]) (by rwa [pow_one]) j0.ne' (le hj).2
  obtain ⟨W, hW⟩ := exists_openSubgroup_isProportionalOnHoms O.isOpen hj (fun u => IsSeenByHom p O.toSubgroup u ∧ u ∈ weightZeroKernelSet A) fun f hf => w2 p Y S O h z sx ch X A tg nc r i e _ ζ _ f en so
    (fun n h => ⟨h.1, fun u => apply_mem_weightZeroKernelSet (inv_mem h.2)⟩) (fun u m => cocycle_apply_eq_zero_of_form_eq_zero tg m O) hf
  obtain ⟨_, _, e, l', G, -, -, he, hl, ex⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨O, normal_of_ch ch⟩
  obtain ⟨⟨a, d⟩, hb, -⟩ := ex l zl'
  obtain ⟨k, hk⟩ : ∃ k, l' k (x ^ j) ≠ 0 := by
    by_contra! n
    exact l1 (by simp [hb _ hj, n, fun i => H ⟨O, normal_of_ch ch⟩ j _ hj (he i).1.1 (he i).2])
  obtain ⟨G, c, gd, zc, bc, c0⟩ := exists_good_form_hom_eq_zero S tg nc tt_holds galoisActionAndLayers_holds weightsZeroAndOne_holds (g1_of j_Y) axSenTateInvariants_holds O ch (fun m => hK (a := x) (le m).1.1 rfl) hj (by group)
    (nearOne_mono ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 W).1 fun s ⟨κ, g, t⟩ => ⟨κ, g, hW _ ⟨⟨(ch κ g.1 _).2 hj, _, zc_comp_mulAut_of_mapsTo zl' (continuous_mulAut_inv₃ g.1) fun u => (ch _ (continuous_mulAut_inv₃ g.1) u).2, by simpa using l1⟩, apply_mem_weightZeroKernelSet (mE g) (xR j)⟩ (t _)⟩) (hl k).1 hk
  obtain ⟨N, k, m, m2, zm, bm, n2⟩ := y1_of j_Y vanishingOnSubdisc_holds unramifiedParameter_statement_holds (field_map_lemma_of_lemmas j_Y kernelIsotropy_holds pairingMatrixExists_holds) p Y S O h z sx ch X A tg nc _ G c ⟨hj, l, zl', l1⟩ gd zc bc c0
  rw [← pow_mul] at m2 n2
  exact n2 (H N _ m m2 zm bm)
end ProPGrothendieck.HyperbolicCurves
