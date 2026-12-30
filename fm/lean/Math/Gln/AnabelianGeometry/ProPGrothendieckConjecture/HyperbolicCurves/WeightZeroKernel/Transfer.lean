import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.GermFilter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
section
variable {G A : Type} [Group G] [Field A] {T : G → A}
theorem fz_tr (H : Subgroup G) [Fintype (G ⧸ H)] (e : G → A) (he : ∀ a ∈ H, ∀ b ∈ H, e (a * b) = e a + e b) : ∃ T : G → A, (∀ a b, T (a * b) = T a + T b) ∧
    ∀ g, (∀ q : G ⧸ H, q.out⁻¹ * g * q.out ∈ H) → T g = ∑ q : G ⧸ H, e (q.out⁻¹ * g * q.out) := by
  have m : ∀ (g : G) (q : G ⧸ H), (g • q).out⁻¹ * g * q.out ∈ H := fun g q => by
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.coe_smul_out]
  refine ⟨fun g => ∑ q : G ⧸ H, e ((g • q).out⁻¹ * g * q.out), fun a b => ?_, fun g hg => Finset.sum_congr rfl fun q _ => ?_⟩
  · beta_reduce
    rw [← Equiv.sum_comp (MulAction.toPerm b) fun q : G ⧸ H => e ((a • q).out⁻¹ * a * q.out), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MulAction.toPerm_apply, ← he _ (m _ _) _ (m _ _), mul_smul]
    congr 1; group
  · have : g • q = q := by
      have := hg q
      rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.coe_smul_out] at this
      exact this.symm
    rw [this]
theorem fz_one (h : ∀ a b, T (a * b) = T a + T b) : T 1 = 0 := by
  have := h 1 1
  rw [mul_one] at this
  linear_combination -this
theorem fz_pow (h : ∀ a b, T (a * b) = T a + T b) (g : G) (m : ℕ) : T (g ^ m) = m * T g := by
  induction m with
  | zero => simp [fz_one h]
  | succ m k => rw [pow_succ, h, k]; push_cast; ring
theorem fz_cg {H : Subgroup G} (h : ∀ a ∈ H, ∀ b ∈ H, T (a * b) = T a + T b) {a g : G} (ha : a ∈ H) (hg : g ∈ H) : T (a⁻¹ * g * a) = T g := by
  have := h a ha _ (mul_mem (mul_mem (inv_mem ha) hg) ha)
  rw [show a * (a⁻¹ * g * a) = g * a by group, h g hg a ha] at this
  linear_combination -this
variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem fz_con [TopologicalSpace A] [IsTopologicalRing A] (h : ∀ a b, T (a * b) = T a + T b) (c : Tendsto T (𝓝 1) (𝓝 0)) : Continuous T :=
  continuous_of_continuousAt_one (MonoidHom.mk' (fun g => Multiplicative.ofAdd (T g)) h) (by
    change Tendsto T (𝓝 1) (𝓝 (T 1))
    rwa [fz_one h])
variable [CompactSpace G]
theorem fz_near {P : G → Prop} (h : ∀ᶠ g in 𝓝 1, P g) (g : G) : ∃ m : ℕ, m ≠ 0 ∧ P (g ^ m) :=
  let ⟨m, a, b⟩ := (((mapClusterPt_one_atTop_pow g).frequently h).and_eventually (eventually_ne_atTop 0)).exists
  ⟨m, b, a⟩
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem fz_geo (s : X.Au) {g : X.Au} (h : g ∈ X.PointwiseFixingSubgroup X.ConstantField₃) : s⁻¹ * g * s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := by
  rw [← res_eq_one_iff_fixes_Cs] at h ⊢
  simp [h]
theorem tendsto_conj_galois_filter (s : X.Au) : Tendsto (fun g => s⁻¹ * g * s) (automorphismGermFilter X) (automorphismGermFilter X) := fun A ⟨S, f, h⟩ =>
  ⟨s '' S, f.image _, fun g hg => h _ (mem_Fx_iff_forall_apply_eq.2 fun x hx => hx.elim (fun k => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 hg _ (.inl ⟨x, k, rfl⟩)]; exact s.symm_apply_apply x)
    (mem_Fx_iff_forall_apply_eq.1 (fz_geo s (Fx_le_Fx_of_subset Set.subset_union_right hg)) x))⟩
theorem fz_up {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (ι : G →* X.Au) (hι : Tendsto ι (𝓝 1) (automorphismGermFilter X)) (geo : ∀ g, ι g ∈ X.PointwiseFixingSubgroup X.ConstantField₃)
    {t B} {J : Subgroup X.Au} [Fintype (G ⧸ J.comap ι)] {e : X.Au → ℂ_[p]} (r : IsUnramifiedContinuousRep X t B J fun s => !![1, e s; 0, 1]) (w : F0 X e)
    (k : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ s ∈ J, s • V = V → e s = 0) : ∃ T : G → ℂ_[p], (∀ a b, T (a * b) = T a + T b) ∧ Continuous T ∧
      (∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ g, ι g • V = V → T g = 0) ∧ (∃ S : Set X.Ω, S.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup S, ∀ u v, ι v = s * ι u * s⁻¹ → T v = X.res s • T u) ∧
      ∀ᶠ g in 𝓝 1, T g = ∑ q : G ⧸ J.comap ι, e (ι (q.out⁻¹ * g * q.out)) := by
  have ad : ∀ a ∈ J, ∀ b ∈ J, e (a * b) = e a + e b := fun a ha b hb => by simpa using (cocycle_of_rc_affine (ψ := fun _ => 1) r ha hb).2
  obtain ⟨T, h1, h2⟩ := fz_tr (J.comap ι) (e ∘ ι) fun a ha b hb => by simpa using ad _ ha _ hb
  have tj : ∀ y : X.Au, Tendsto (fun g => y⁻¹ * ι g * y) (𝓝 1) (automorphismGermFilter X) := fun y => (tendsto_conj_galois_filter y).comp hι
  have h3 : ∀ᶠ g in 𝓝 (1 : G), ∀ q : G ⧸ J.comap ι, (ι q.out)⁻¹ * ι g * ι q.out ∈ J := eventually_all.2 fun q => tj _ (gm_mem_of_rc r)
  have h4 : ∀ᶠ g in 𝓝 1, T g = ∑ q : G ⧸ J.comap ι, e ((ι q.out)⁻¹ * ι g * ι q.out) := h3.mono fun g hg => by
    simpa using h2 g fun q => by simpa using hg q
  have te : Tendsto e (automorphismGermFilter X) (𝓝 0) := by
    simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_germFilter_one_of_rc r) 0) 1
  refine ⟨T, h1, fz_con h1 ?_, fun V v g hg => ?_, ?_, by simpa using h4⟩
  · have := tendsto_finsetSum Finset.univ fun (q : G ⧸ J.comap ι) _ => te.comp (tj (ι q.out))
    rw [Finset.sum_const_zero] at this
    exact this.congr' (h4.mono fun _ h => h.symm)
  · obtain ⟨m, m0, a, b⟩ := fz_near (h3.and h4) g
    rw [fz_pow h1, Finset.sum_eq_zero fun q _ => k ((ι q.out)⁻¹ • V) (Pl_smul_valuationSubring v _) _ (a q) (by
      rw [mul_smul, smul_inv_smul, mul_smul, map_pow, MulAction.mem_stabilizer_iff.1 (pow_mem (MulAction.mem_stabilizer_iff.2 hg) m)])] at b
    simpa [m0] using b
  obtain ⟨S, f, hS⟩ := w
  obtain ⟨R, f', hR⟩ := gm_mem_of_rc r
  refine ⟨S ∪ R ∪ ⋃ q : G ⧸ J.comap ι, ι q.out '' R, (f.union f').union (Set.finite_iUnion fun _ => f'.image _), fun s hs u v huv => ?_⟩
  have h5 : ∀ᶠ g in 𝓝 (1 : G), ∀ q : G ⧸ J.comap ι, e (s * ((s⁻¹ * ι q.out * s)⁻¹ * ι g * (s⁻¹ * ι q.out * s)) * s⁻¹) =
      X.res s • e ((s⁻¹ * ι q.out * s)⁻¹ * ι g * (s⁻¹ * ι q.out * s)) :=
    eventually_all.2 fun q => tj _ (hS s (Fx_le_Fx_of_subset (Set.subset_union_left.trans Set.subset_union_left) hs))
  obtain ⟨m, m0, ⟨a, b, c⟩, d⟩ := fz_near (G := G × G) (((h3.and (h4.and h5)).prod_nhds h4)) (u, v)
  simp only [Prod.pow_fst, Prod.pow_snd] at a b c d
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ_[p] →+* ℂ_[p], ∀ z, X.res s • z = σ z := ⟨MulSemiringAction.toRingHom _ _ (X.res s), fun _ => rfl⟩
  simp only [hσ] at c ⊢
  have key : T (v ^ m) = σ (T (u ^ m)) := by
    rw [d, b, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hj : (ι q.out)⁻¹ * (s⁻¹ * ι q.out * s) ∈ J := hR _ (mem_Fx_iff_forall_apply_eq.2 fun x hx => hx.elim (fun k => by
      have k1 := mem_Fx_iff_forall_apply_eq.1 hs x (.inl (.inr k))
      have k2 := mem_Fx_iff_forall_apply_eq.1 (inv_mem hs) _ (.inr (Set.mem_iUnion.2 ⟨q, x, k, rfl⟩))
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, k1, k2]; exact (ι q.out).symm_apply_apply x)
      (mem_Fx_iff_forall_apply_eq.1 (mul_mem (inv_mem (geo _)) (fz_geo s (geo _))) x))
    rw [← fz_cg ad hj (a q)]
    convert c q using 2
    · rw [map_pow, huv, conj_pow, map_pow]; group
    · group
  rw [fz_pow h1, fz_pow h1] at key
  simpa [m0] using key
end ProPGrothendieck.HyperbolicCurves
