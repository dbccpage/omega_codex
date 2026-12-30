import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.DoubleCosetOrdering
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Mathlib.Analysis.Complex.Cardinality
import Gln.Functoriality.SmallRank.PadicGroups.GeometricLemma.SubgroupHaarMeasures
section
open Set Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
theorem spec_pt {V : Type} [AddCommGroup V] [Module ℂ V] (hV : Module.rank ℂ V ≤ Cardinal.aleph0)
    (R : Module.End ℂ V) (e : V) (he : ∀ p : ℂ[X], aeval R p e = 0 → aeval R p = 0)
    (h : ∀ c : ℂ, c ≠ 0 → Function.Surjective (R - c • (1 : Module.End ℂ V))) [Nontrivial V] : IsNilpotent R := by
  classical
  choose x hx using fun c : {c : ℂ // c ≠ 0} => h c c.2 e
  have : ¬ LinearIndependent ℂ x := fun li => by
    have h2 : ({c : ℂ | c ≠ 0}).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable]; exact li.cardinal_le_rank.trans hV
    exact not_countable_complex ((h2.insert 0).mono fun c _ => by by_cases k : c = 0 <;> simp [k])
  obtain ⟨s, g, hs, i, hi, gi⟩ := not_linearIndependent_iff.1 this
  let p : ℂ[X] := ∑ a ∈ s, C (g a) * ∏ b ∈ s.erase a, (X - C b.1)
  have p0 : p ≠ 0 := fun z => by
    have := congrArg (eval i.1) z
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_zero] at this
    rw [Finset.sum_eq_single i (fun a _ k => by
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨k.symm, hi⟩) (sub_self _), mul_zero]) (fun k => (k hi).elim)] at this
    exact mul_ne_zero gi (Finset.prod_ne_zero_iff.2 fun b hb =>
      sub_ne_zero.2 fun k => (Finset.mem_erase.1 hb).1 (Subtype.ext k.symm)) this
  have p1 : aeval R p = 0 := he p (by
    have := congrArg (aeval R (∏ b ∈ s, (X - C b.1))) hs
    rw [map_zero, map_sum] at this
    rw [← this, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.prod_erase_mul s _ ha, map_mul, map_mul, map_smul, Module.End.mul_apply, Module.End.mul_apply,
      aeval_C, Module.algebraMap_end_apply, ← hx a]
    simp [Algebra.algebraMap_eq_smul_one])
  obtain ⟨q, e1, e2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p p0 0
  have sj : ∀ q : ℂ[X], q.eval 0 ≠ 0 → Function.Surjective (aeval R q) := fun q => by
    induction hq : q.natDegree generalizing q with
    | zero =>
      intro h0
      rw [eq_C_of_natDegree_eq_zero hq] at h0 ⊢
      intro y; exact ⟨(q.coeff 0)⁻¹ • y, by simp at h0; simp [smul_smul, h0]⟩
    | succ k ih =>
      intro h0
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (by
        rw [degree_eq_natDegree (by rintro rfl; simp at h0), hq]; exact_mod_cast Nat.succ_ne_zero k)
      obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 hc
      rw [eval_mul, mul_ne_zero_iff] at h0
      have r0 : r ≠ 0 := by rintro rfl; simp at h0
      rw [natDegree_mul (X_sub_C_ne_zero c) r0, natDegree_X_sub_C] at hq
      rw [map_mul]
      refine Function.Surjective.comp (g := aeval R (X - C c)) ?_ (ih r (by omega) h0.2)
      simpa [Algebra.algebraMap_eq_smul_one] using h c (by simpa using h0.1)
  refine ⟨rootMultiplicity 0 p, LinearMap.ext fun y => ?_⟩
  obtain ⟨y, rfl⟩ := sj q (mt dvd_iff_isRoot.2 e2) y
  rw [e1] at p1
  simpa using LinearMap.congr_fun p1 y
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
theorem exists_biinv {h : G → ℂ} (hl : IsLocallyConstant h) (hc : HasCompactSupport h) :
    ∀ᶠ j in 𝓝 (1 : G), ∀ x, h (x * j) = h x ∧ h (j * x) = h x := by
  have key : ∀ m : G × G → G, Continuous m → (∀ x, m (1, x) = x) → ∀ᶠ j in 𝓝 (1 : G), ∀ x ∈ tsupport h,
      h (m (j, x)) = h x := fun m c e => hc.eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [(hl.comp_continuous c).eventually_eq (1, x), (hl.comp_continuous continuous_snd).eventually_eq (1, x)]
      with p a b
    exact a.trans ((congrArg h (e x)).trans b.symm)
  filter_upwards [key (fun p => p.2 * p.1) (by fun_prop) (by simp), key (fun p => p.1 * p.2) (by fun_prop) (by simp),
    key (fun p => p.2 * p.1⁻¹) (by fun_prop) (by simp), key (fun p => p.1⁻¹ * p.2) (by fun_prop) (by simp)]
    with j a b c d x
  by_cases k : x ∈ tsupport h
  · exact ⟨a x k, b x k⟩
  refine ⟨not_not.1 fun z => ?_, not_not.1 fun z => ?_⟩
  · rw [image_eq_zero_of_notMem_tsupport k] at z
    exact z ((c _ (subset_tsupport _ z)).symm.trans (by simpa using image_eq_zero_of_notMem_tsupport k))
  · rw [image_eq_zero_of_notMem_tsupport k] at z
    exact z ((d _ (subset_tsupport _ z)).symm.trans (by simpa using image_eq_zero_of_notMem_tsupport k))
def aR (k f : G → ℂ) (x : G) : ℂ := ∫ y, k y * f (x * y) ∂μ
def aL (k f : G → ℂ) (x : G) : ℂ := ∫ y, k y * f (y * x) ∂μ
theorem exists_mem_span_translate_eq_integral {X : Type} [AddCommGroup X] [Module ℂ X] {k : G → ℂ} (hl : IsLocallyConstant k)
    (hc : HasCompactSupport k) {f : G → X} (hf : FSmooth f) : ∃ u ∈ Submodule.span ℂ (range fun g => rt g f),
      ∀ L : (G → X) →ₗ[ℂ] ℂ, L u = ∫ y, k y * L (rt y f) ∂μ := by
  obtain ⟨s, r, c, e⟩ := quad' μ (isLocallyConstant_rt_of_fSmooth hf) hl hc
  exact ⟨∑ m ∈ s, c m • rt (r m) f, Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, rfl⟩), fun L => by simpa using (e L).symm⟩
theorem integral_aL_adjoint {k f f' : G → ℂ} (k1 : Continuous k) (k2 : HasCompactSupport k) (f1 : Continuous f)
    (f1' : Continuous f') (f2' : HasCompactSupport f') :
    ∫ x, aL μ k f x * starRingEnd ℂ (f' x) ∂μ =
      ∫ x, f x * starRingEnd ℂ (aL μ (fun y => starRingEnd ℂ (k y⁻¹)) f' x) ∂μ := by
  simp only [aL, ← integral_mul_const, ← integral_conj, ← integral_const_mul, map_mul, Complex.conj_conj]
  have c : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  rw [integral_integral_swap_of_hasCompactSupport (by unfold Function.uncurry; fun_prop)
    (HasCompactSupport.intro (f2'.prod k2) fun p hp => by
      by_contra z
      simp only [Function.uncurry, mul_eq_zero, not_or, map_eq_zero] at z
      exact hp ⟨subset_tsupport _ z.2, subset_tsupport _ z.1.1⟩)]
  rw [integral_integral_swap_of_hasCompactSupport (f := fun x y => f x * (k y⁻¹ * starRingEnd ℂ (f' (y * x))))
    (by unfold Function.uncurry; fun_prop)
    (HasCompactSupport.intro ((k2.prod f2').image (f := fun p : G × G => (p.1 * p.2, p.1⁻¹)) (by fun_prop)) fun p hp => by
      by_contra z
      simp only [Function.uncurry, mul_eq_zero, not_or, map_eq_zero] at z
      exact hp ⟨(p.2⁻¹, p.2 * p.1), ⟨subset_tsupport _ z.2.1, subset_tsupport _ z.2.2⟩, by simp⟩),
    ← integral_inv_eq_self]
  congr 1; ext y
  rw [← integral_mul_left_eq_self _ y]
  congr 1; ext x; simp; ring
end WhittakerFunctionals
end
end
section
open Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (K : Subgroup G) [CompactSpace K]
def eK (f : G → ℂ) (x : G) : ℂ := ∫ k : K, f (x * k.1) ∂normalizedHaar K univ
variable {K}
theorem compactAverage_mem_of_smooth {𝒲 : Submodule ℂ (G → ℂ)} (hR : IsRightInvariantSpace 𝒲) {f} (m : f ∈ 𝒲) (hs : FSmooth f) : eK K f ∈ 𝒲 := by
  obtain ⟨s, r, c, -, e⟩ := quad (G := K) _ ((isLocallyConstant_rt_of_fSmooth hs).comp_continuous continuous_subtype_val)
    (normalizedHaar K univ) _ isCompact_univ
  rw [show eK K f = ∑ x ∈ s, c x • rt (r x).1 f from funext fun g => by simpa [rt, eK] using e fun f => f g]
  exact 𝒲.sum_mem fun x _ => 𝒲.smul_mem _ (hR _ _ m)
theorem translate_eK_of_mem (f : G → ℂ) {k} (hk : k ∈ K) : rt k (eK K f) = eK K f := funext fun x => by
  simpa [rt, eK, mul_assoc] using integral_mul_left_eq_self (μ := normalizedHaar K univ) (fun j : K => f (x * j.1)) ⟨k, hk⟩
theorem eK_translate_of_mem (f : G → ℂ) {k} (hk : k ∈ K) : eK K (rt k f) = eK K f := funext fun x => by
  simpa [rt, eK, mul_assoc] using integral_mul_right_eq_self (μ := normalizedHaar K univ) (fun j : K => f (x * j.1)) ⟨k, hk⟩
theorem eK_eq_self_of_invariant {f : G → ℂ} (h : ∀ k ∈ K, rt k f = f) : eK K f = f := funext fun x => by
  have : ∀ k : K, f (x * k.1) = f x := fun k => congrFun (h k k.2) x
  simp [eK, this]
theorem integrable_right_translate_of_smooth {f : G → ℂ} (hs : FSmooth f) (x) : Integrable (fun k : K => f (x * k.1)) (normalizedHaar K univ) :=
  Continuous.integrable_of_hasCompactSupport (hs.isLocallyConstant.continuous.comp (by fun_prop))
    (HasCompactSupport.of_compactSpace _)
theorem eK_add_of_fSmooth {f f' : G → ℂ} (h : FSmooth f) (h' : FSmooth f') : eK K (f + f') = eK K f + eK K f' :=
  funext fun x => integral_add (integrable_right_translate_of_smooth h x) (integrable_right_translate_of_smooth h' x)
theorem eK_map_smul (c : ℂ) (f : G → ℂ) : eK K (c • f) = c • eK K f := funext fun _ => integral_const_mul _ _
theorem eK_translate_comm (hG : ∀ g : G, ∃ k ∈ K, ∃ k' ∈ K, g⁻¹ = k * g * k') {f : G → ℂ} (hs : FSmooth f)
    (hf : ∀ k ∈ K, rt k f = f) (g h : G) : eK K (rt g (eK K (rt h f))) = eK K (rt h (eK K (rt g f))) := by
  ext x
  let φ : G → ℂ := fun y => eK K (rt y f) x
  have p1 : ∀ k ∈ K, ∀ k' ∈ K, ∀ y, φ (k * y * k') = φ y := fun k hk k' hk' y => by
    simp only [φ, rightTranslate_mul₂, hf k' hk', eK_translate_of_mem _ hk]
  have p2 : ∀ y, φ y⁻¹ = φ y := fun y => let ⟨k, hk, k', hk', e⟩ := hG y; e ▸ p1 k hk k' hk' y
  have p3 : ∀ g h, eK K (rt g (eK K (rt h f))) x = ∫ k : K, φ (g * k.1 * h) ∂normalizedHaar K univ := fun g h => by
    simp only [eK, rt, φ, mul_assoc]
    have := hs.isLocallyConstant.continuous
    exact integral_integral_swap_of_hasCompactSupport (by unfold Function.uncurry; fun_prop)
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨a, ha, b, hb, e⟩ := hG g
  obtain ⟨c, hc, d, hd, e'⟩ := hG h
  rw [p3, p3, ← integral_inv_eq_self, ← integral_mul_left_eq_self (fun k : K => φ (h * k.1 * g)) ⟨d, hd⟩,
    ← integral_mul_right_eq_self (fun k : K => φ (h * (⟨d, hd⟩ * k : K).1 * g)) ⟨a, ha⟩]
  congr 1; ext k
  rw [← p2, ← p1 c hc b hb (h * _ * g)]
  simp [e, e', mul_assoc]
theorem sph_line (ho : IsOpen (K : Set G)) (hG : ∀ g : G, ∃ k ∈ K, ∃ k' ∈ K, g⁻¹ = k * g * k')
    {𝒲 : Submodule ℂ (G → ℂ)} (h : IrrAdmFn 𝒲) {f f'} (m : f ∈ 𝒲) (m' : f' ∈ 𝒲) (h0 : f ≠ 0)
    (hf : ∀ k ∈ K, rt k f = f) (hf' : ∀ k ∈ K, rt k f' = f') : ∃ c : ℂ, f' = c • f := by
  obtain ⟨hR, -, hs, hi, ha⟩ := h
  obtain ⟨W, fW, hW⟩ := ha K ho
  let X : Submodule ℂ (G → ℂ) := 𝒲 ⊓ ⨅ k : K, LinearMap.eqLocus (rtL k.1) LinearMap.id
  have hX : ∀ x, x ∈ X ↔ x ∈ 𝒲 ∧ ∀ k ∈ K, rt k x = x := fun x => by
    simp only [X, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_eqLocus, Subtype.forall]; rfl
  have : FiniteDimensional ℂ X := Submodule.finiteDimensional_of_le fun x hx => hW x ((hX x).1 hx).1 ((hX x).1 hx).2
  let T : G → Module.End ℂ X := fun g =>
    { toFun := fun x => ⟨eK K (rt g x.1), (hX _).2 ⟨compactAverage_mem_of_smooth hR (hR g _ x.2.1) ((hs _ x.2.1).rt g),
        fun _ => translate_eK_of_mem _⟩⟩
      map_add' := fun x y => Subtype.ext (eK_add_of_fSmooth ((hs _ x.2.1).rt g) ((hs _ y.2.1).rt g))
      map_smul' := fun c x => Subtype.ext (eK_map_smul c (rt g x.1)) }
  have simple : ∀ Y : Submodule ℂ X, (∀ g, ∀ y ∈ Y, T g y ∈ Y) → ∀ y ∈ Y, y ≠ 0 → ∀ x, x ∈ Y := by
    intro Y hY y hy y0 x
    have le : Submodule.span ℂ (range fun g => rt g y.1) ≤ 𝒲 :=
      Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hR g _ y.2.1)
    have := (hi _ le (isRightInvariantSpace_span (by rintro g _ ⟨g', rfl⟩; exact Submodule.subset_span ⟨g * g', rightTranslate_mul₂ _ _ _⟩))).resolve_left
      fun e => y0 (Subtype.ext ((Submodule.eq_bot_iff _).1 e _ (Submodule.subset_span ⟨1, rightTranslate_one₃ _⟩)))
    have k : ∀ u ∈ Submodule.span ℂ (range fun g => rt g y.1), ∃ z ∈ Y, z.1 = eK K u := fun u hu => by
      induction hu using Submodule.span_induction with
      | mem _ h => obtain ⟨g, rfl⟩ := h; exact ⟨_, hY g y hy, rfl⟩
      | zero => exact ⟨0, zero_mem _, (eK_eq_self_of_invariant fun _ _ => rfl).symm⟩
      | add a b ha hb h h' =>
        obtain ⟨z, p, q⟩ := h
        obtain ⟨z', p', q'⟩ := h'
        exact ⟨z + z', add_mem p p', by rw [eK_add_of_fSmooth (hs _ (le ha)) (hs _ (le hb)), ← q, ← q']; rfl⟩
      | smul c a _ h =>
        obtain ⟨z, p, q⟩ := h
        exact ⟨c • z, Y.smul_mem c p, by rw [eK_map_smul, ← q]; rfl⟩
    obtain ⟨z, p, q⟩ := k x.1 (this ▸ x.2.1)
    rwa [show x = z from Subtype.ext (by rw [q, eK_eq_self_of_invariant ((hX _).1 x.2).2])]
  let y : X := ⟨f, (hX f).2 ⟨m, hf⟩⟩
  have y0 : y ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  have : Nontrivial X := ⟨y, 0, y0⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (simple (Submodule.span ℂ {y}) (fun g x _ => by
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T g)
    obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
    have := simple ((T g).eigenspace c) (fun g' u hu => by
      rw [Module.End.mem_eigenspace_iff] at hu ⊢
      rw [← map_smul, ← hu]
      exact Subtype.ext (eK_translate_comm hG (hs _ u.2.1) ((hX _).1 u.2).2 g g')) z hz.1 hz.2 x
    rw [Module.End.mem_eigenspace_iff.1 this]
    exact Submodule.smul_mem _ _ ‹_›) y (Submodule.mem_span_singleton_self y) y0 ⟨f', (hX f').2 ⟨m', hf'⟩⟩)
  exact ⟨c, (congrArg Subtype.val hc).symm⟩
end WhittakerFunctionals
end
end
