import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.TraceTransitivity

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
theorem traceOne_map_mul {G G' E E' : Type} [Group G] [Group G'] [Ring E] [Ring E'] [MulSemiringAction G E] [MulSemiringAction G' E'] (i : G →* G') (φ : E' →+* E)
    (hφ : Function.Injective φ) (e : ∀ s z, φ (i s • z) = s • φ z) {I S N : Subgroup G} [(N.subgroupOf I).FiniteIndex] {x : E} {y : E'} (hN : ∀ s, s ∈ N ↔ s ∈ S ∧ s • x = x)
    (hx : T1 (I ⊓ i.ker) S x) (hy : T1 (I.map i) ((I ⊓ N).map i) y) : T1 I N (φ y * x) := by
  let K := ((I ⊓ N).map i).comap i
  have hK : I ⊓ N ≤ K := Subgroup.le_comap_map _ _
  have h1 : ∀ s ∈ I ⊓ K, s • φ y = φ y := fun s hs => by rw [← e, hy.1 _ ⟨⟨s, hs.1, rfl⟩, hs.2⟩]
  have h2 : ∀ s ∈ I ⊓ N, s • (φ y * x) = φ y * x := fun s hs => by rw [smul_mul', h1 s ⟨hs.1, hK hs⟩, ((hN s).1 hs.2).2]
  have : (N.subgroupOf (I ⊓ K)).FiniteIndex := ⟨fun h0 => Subgroup.FiniteIndex.index_ne_zero (H := N.subgroupOf I) (Subgroup.relIndex_eq_zero_of_le_right inf_le_left h0)⟩
  have h3 : relativeGroupTrace (I ⊓ K) N x = 1 := by
    refine (relativeGroupTrace_restrict (H := I ⊓ K) (N := N) (J := I ⊓ i.ker) (K := S) (inf_le_inf_left I (Subgroup.ker_le_comap _ _))
      (fun s hs => (hN s).trans (and_iff_left_of_imp fun h => hx.1 s ⟨hs, h⟩)) (fun s hs => ?_) fun s hs => ((hN s).1 hs.2).2).trans hx.2
    obtain ⟨n, hn, en⟩ := hs.2
    exact ⟨s * n⁻¹, ⟨I.mul_mem hs.1 (I.inv_mem hn.1), by simp [en]⟩, by simpa using hn.2⟩
  refine traceOne_iff_fixed_and_trace_eq_one.2 ⟨h2, ?_⟩
  rw [← relativeGroupTrace_trans hK h2, relativeGroupTrace_mul_left h1, h3, mul_one]
  refine (relativeGroupTrace_map_comap i (H := I.map i) (N := (I ⊓ N).map i) (fun s hs => ⟨s, hs, rfl⟩) (fun _ _ => Iff.rfl) ?_ φ.toAddMonoidHom hφ (fun s _ => e s y) hy.1).trans ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, hs, by simp⟩
  · rw [(traceOne_iff_fixed_and_trace_eq_one.1 hy).2]; exact φ.map_one
theorem valuation_apply_le_of_finite_inertia_orbit {F E : Type} [Field F] [Field E] [Algebra F E] (w : Valuation E NNReal) (I : Subgroup (E ≃ₐ[F] E)) (h : ∀ s ∈ I, ∀ x, w x ≤ 1 → w (s x - x) < 1) (x : E)
    (hx : {g | ∃ s ∈ I, s x = g}.Finite) : ∀ s ∈ I, w (s x) ≤ w x := by
  have h1 : ∀ s ∈ I, ∀ a b, w a ≤ w b → w (s a) ≤ w (s b) := fun s hs a b l => by
    rcases eq_or_ne b 0 with rfl | hb
    · simpa using l
    have l1 : w (a / b) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ l zero_le
    have l2 := w.map_add_le (h s hs _ l1).le l1
    rwa [sub_add_cancel, map_div₀, map_div₀, div_le_one (zero_lt_iff.2 (by simpa))] at l2
  obtain ⟨_, ⟨g, hg, rfl⟩, m⟩ := Set.exists_max_image _ w hx ⟨x, 1, one_mem _, rfl⟩
  intro s hs
  simpa using h1 _ (I.inv_mem hg) _ _ (m _ ⟨g * s, I.mul_mem hg hs, rfl⟩)
section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]
theorem isOpen_setOf_algEquiv_apply (x : E) (P : E → Prop) : IsOpen {s : E ≃ₐ[F] E | P (s x)} := by
  refine isOpen_iff_forall_mem_open.2 fun u hu => ⟨_, fun s hs => ?_, (isOpen_setOf_fixes_of_finite (Set.finite_singleton x)).preimage (continuous_const_mul u⁻¹), by simp⟩
  have : s x = u x := by simpa using congrArg u (hs x rfl)
  simpa [this] using hu
set_option synthInstance.maxSize 512 in
theorem exists_finset_fixing_algEquiv_approx {ι : Type} (P : E → E → Prop) (a : ι → E) {S : Set E} (hS : S.Finite) : ∃ T : Finset ι, ∀ s : E ≃ₐ[F] E, (∀ x, P x (s x)) → (∀ i ∈ T, s (a i) = a i) →
    ∃ u : E ≃ₐ[F] E, ((∀ x, P x (u x)) ∧ ∀ i, u (a i) = a i) ∧ ∀ x ∈ S, s x = u x := by
  have cl : ∀ x (Q : E → Prop), IsClosed {s : E ≃ₐ[F] E | Q (s x)} := fun x Q => ⟨isOpen_setOf_algEquiv_apply x fun y => ¬ Q y⟩
  let O : Set (E ≃ₐ[F] E) := ⋃ u : E ≃ₐ[F] E, ⋃ _ : (∀ x, P x (u x)) ∧ ∀ i, u (a i) = a i, ⋂ x ∈ S, {s | s x = u x}
  have hO : IsOpen O := isOpen_iUnion fun u => isOpen_iUnion fun _ => hS.isOpen_biInter fun x _ => isOpen_setOf_algEquiv_apply x (· = u x)
  obtain ⟨T, hT⟩ := ((isClosed_iInter fun x => cl x (P x)).inter hO.isClosed_compl).isCompact.elim_finite_subfamily_closed _ (fun i => cl (a i) (· = a i))
    (Set.disjoint_iff_inter_eq_empty.2 (Set.eq_empty_iff_forall_notMem.2 fun s hs => hs.1.2 (Set.mem_iUnion₂.2 ⟨s, ⟨Set.mem_iInter.1 hs.1.1, Set.mem_iInter.1 hs.2⟩, by simp⟩)))
  refine ⟨T, fun s h1 h2 => ?_⟩
  by_contra hn
  convert Set.eq_empty_iff_forall_notMem.1 hT.inter_eq s ⟨⟨Set.mem_iInter.2 h1, fun ho => hn ?_⟩, Set.mem_iInter₂.2 h2⟩
  obtain ⟨u, hu, h⟩ := Set.mem_iUnion₂.1 ho
  exact ⟨u, hu, Set.mem_iInter₂.1 h⟩
end
theorem rootOfUnity_eq_of_norm_sub_lt_one₃ {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : ¬ p ∣ n) {a b : Qb p} (ha : a ^ n = 1) (hb : b ^ n = 1) (h : ‖a‖ ≤ 1 → ‖b - a‖ < 1) : b = a := by
  have n0 : n ≠ 0 := fun e => hn (e ▸ dvd_zero _)
  have nm : ∀ z : Qb p, z ^ n = 1 → ‖z‖ = 1 := fun z hz => (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [← norm_pow, hz, norm_one])
  have a0 : a ≠ 0 := fun e => by simpa [e] using nm a ha
  have hu : (b / a) ^ n = 1 := by rw [div_pow, ha, hb, div_one]
  have h1 : ‖b / a - 1‖ < 1 := by rw [div_sub_one a0, norm_div, nm a ha, div_one]; exact h (nm a ha).le
  by_contra ne
  have h2 : ∑ i ∈ Finset.range n, (b / a) ^ i = 0 := by
    have := geom_sum_mul (b / a) n
    rw [hu, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 fun e => ne ((div_eq_one_iff_eq a0).1 e))
  have h3 : ‖∑ i ∈ Finset.range n, ((b / a) ^ i - 1)‖ ≤ ‖b / a - 1‖ := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => by
    rw [← geom_sum_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by rw [norm_pow, nm _ hu, one_pow])
  have h4 : ‖(n : Qb p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hn)
  rw [Finset.sum_sub_distrib, h2] at h3
  simp [h4] at h3
  linarith
theorem mem_padicInertiaSubgroup_of_norm_sub_lt_one {p : ℕ} [Fact p.Prime] {σ : padicAbsGaloisGroup p} (h : ∀ a, ‖a‖ ≤ 1 → ‖σ a - a‖ < 1) : σ ∈ padicInertiaSubgroup p := by
  refine (mem_fixingSubgroup_adjoin_iff _ _).2 fun a ha => ?_
  obtain ⟨n, -, hn, e⟩ := ha
  exact rootOfUnity_eq_of_norm_sub_lt_one₃ hn e (by rw [← map_pow, e, map_one]) (h a)
theorem towerGroupStatement_of_geometricTowerGroupStatement : PlaceValuesAndConjugacy → KummerTowerGroup → GeometricTowerGroupStatement → GBa → TowerGroupStatement := by
  intro ev _ ga gba p _ X hp c w hw I S M hI hS hM
  have hIG : I ≤ c.G := fun s hs => tower_H_le_G c ((hI s).1 hs).1
  have hm : 1 < NNReal.sqrt M := by rw [← NNReal.sqrt_one]; exact NNReal.sqrt_lt_sqrt.2 hM
  obtain ⟨x, hx, wx⟩ := ga p X hp c w hw (I ⊓ X.res.ker) S _ (fun s => by
    rw [Subgroup.mem_inf, hI, MonoidHom.mem_ker, res_eq_one_iff_mem_Fx_Cs, Hg_eq_H_inf_Fx_Cs, Subgroup.mem_inf, and_right_comm]) hS hm
  have hf := hS.1.insert x
  have := finiteIndex_Fx_subgroupOf ev hp c.tr hIG hf
  have := isGalois_intermediateField_of_mem ev hp c.tr (mem_adjoin_simple_self ℚ_[p] (c.τ 0))
  let P : X.Ω → X.Ω → Prop := fun a b => (a ∈ Set.range c.τ ∪ Set.range (X.c ∘ X.ζ) → b = a) ∧ (w a ≤ 1 → w (b - a) < 1)
  have hP : ∀ s, s ∈ I ↔ ∀ a, P a (s a) := fun s => by rw [hI, AnnulusChart.H, mem_pointwiseFixer_iff, ← forall_and]
  obtain ⟨T, hT⟩ := exists_finset_fixing_algEquiv_approx (F := ℚ_[p]⟮c.τ 0⟯) P X.c hf
  obtain ⟨y, hy, ny⟩ := gba p hp (I.map X.res) ((I ⊓ X.PointwiseFixingSubgroup (insert x S)).map X.res)
    ⟨fixingSubgroup _ (T : Set (Qb p)), by convert isOpen_setOf_fixes_of_finite (F := ℚ_[p]) T.finite_toSet using 1; exact Set.ext fun s => _root_.mem_fixingSubgroup_iff _⟩ (NNReal.sqrt M) (by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨mem_padicInertiaSubgroup_of_norm_sub_lt_one fun a ha => ?_, ((mem_H_iff_fixes_tau_and_chi_eq_one c).1 ((hI s).1 hs).1).2⟩
      have := ((hI s).1 hs).2 (X.c a) (by rw [hw.1]; exact ha)
      rwa [← c_res_apply, ← map_sub, hw.1] at this) (by
      rintro _ ⟨⟨s, hs, rfl⟩, h⟩
      obtain ⟨s', e⟩ := (galEquivFixingSubgroup ℚ_[p]⟮c.τ 0⟯).surjective ⟨s, by rw [Fx_adjoin_eq]; exact hIG hs⟩
      have e' : ∀ a, s' a = s a := fun a => by rw [← galEquivFixingSubgroup_apply, e]
      obtain ⟨u, hu, h'⟩ := hT s' (by simpa only [e'] using (hP s).1 hs) fun a ha => by
        rw [e', ← c_res_apply]; exact congrArg _ ((_root_.mem_fixingSubgroup_iff _).1 h a ha)
      refine ⟨(galEquivFixingSubgroup _ u).1⁻¹ * s, ⟨I.mul_mem (I.inv_mem ((hP _).2 hu.1)) hs, mem_pointwiseFixer_iff.2 fun a ha => ?_⟩, ?_⟩
      · rw [AlgEquiv.mul_apply, ← e', h' a ha, ← galEquivFixingSubgroup_apply _ u, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      · rw [map_mul, map_inv, res_eq_one_iff_mem_Fx_Cs.2 (mem_Fx_Cs_iff.2 hu.2), inv_one, one_mul]) hm
  have h := traceOne_map_mul X.res X.c X.c.injective c_res_apply (N := X.PointwiseFixingSubgroup (insert x S)) (fun s => mem_Fx_insert_iff.trans and_comm) hx hy
  refine ⟨_, traceOne_relativeGroupTrace (inf_le_right.trans (pointwiseFixer_antitone (Set.subset_insert x S))) h, relativeGroupTrace_induction (fun z => w z ≤ M) (by simp) (fun a b => w.map_add_le) fun s hs => ?_⟩
  refine (valuation_apply_le_of_finite_inertia_orbit w I (fun s hs => ((hI s).1 hs).2) _ ((finite_orbit_Fx_singleton ev hp c.tr _).subset fun g ⟨s, hs, e⟩ => ⟨s, hIG hs, e⟩) s hs.1).trans ?_
  rw [map_mul, hw.1, ← NNReal.mul_self_sqrt M]
  exact mul_le_mul' ny wx
end ProPGrothendieck.SenTheoryCharts
