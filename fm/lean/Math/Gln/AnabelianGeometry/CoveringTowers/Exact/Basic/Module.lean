import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Translation
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Regular

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters IsLocalRing Topology

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}

namespace DualModule

section Integral

variable {T : Type} [Group T] [TopologicalSpace T] {V : Type*} [AddCommGroup V]

variable (p) in
theorem exists_integral [IsTopologicalGroup T] [CompactSpace T] [Module (ZMod p) V] {f : T → V}
    (hf : IsLocallyConstant f) :
    ∃ F : Iwasawa p T →+ V, IsLocallyConstant F ∧ ∀ x, F (Iwasawa.of p x) = f x := by
  classical
  let _ : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  obtain ⟨N, hN⟩ := Iwasawa.exists_forall_sub_mem ⟨f, hf.continuous⟩ ⟨⊥, isOpen_discrete _⟩
  have := Fintype.ofFinite (T ⧸ N.toSubgroup)
  let F : Iwasawa p T →+ V := .mk' (fun a => ∑ x, ((Iwasawa.proj p N a).coeff x).toZMod • f x.out)
    (by simp [add_smul, Finset.sum_add_distrib])
  refine ⟨F, (IsLocallyConstant.iff_continuous _).2 (continuous_of_tendsto_nhds_zero F
    (tendsto_nhds_of_eventually_eq ?_)), fun x => ?_⟩
  · filter_upwards [(Iwasawa.isOpen_openIdeal (p := p) N 1).mem_nhds (Submodule.zero_mem _)] with a ha
    refine Finset.sum_eq_zero fun x _ => ?_
    obtain ⟨c, hc⟩ := Iwasawa.mem_openIdeal.1 ha x
    simp [hc]
  · have : f (x : T ⧸ N.toSubgroup).out = f x := sub_eq_zero.1 (hN x)
    simpa [F, Finsupp.single_apply] using this

theorem integral_ext {F F' : Iwasawa p T → V} (hF : IsLocallyConstant F) (hF' : IsLocallyConstant F')
    (ha : ∀ a b, F (a + b) = F a + F b) (ha' : ∀ a b, F' (a + b) = F' a + F' b)
    (h : ∀ x, F (Iwasawa.of p x) = F' (Iwasawa.of p x)) (a : Iwasawa p T) : F a = F' a :=
  Iwasawa.induction_on (P := fun a => F a = F' a) a ⟨hF.prodMk hF' (Set.diagonal V)ᶜ⟩ h
    fun a b h₁ h₂ => by rw [ha, ha', h₁, h₂]

end Integral

variable (Φ) in
theorem exists_ringHom : ∃ F : Iwasawa p (Layer Φ.kernel) →+* Module.End (ZMod p) (DualModule Φ),
    (∀ s, IsLocallyConstant fun a => F a s) ∧ ∀ x, F (Iwasawa.of p x) = translation Φ x⁻¹ := by
  choose I hI hx using fun s =>
    exists_integral p ((isLocallyConstant_translation Φ s).comp_continuous continuous_inv)
  simp only [Function.comp_apply] at hx
  have hadd (a s t) : I (s + t) a = I s a + I t a :=
    integral_ext (F' := ⇑(I s + I t)) (hI _) ((hI s).add (hI t)) (map_add _) (map_add _) (by simp [hx]) a
  have hof (s x b) : I s (Iwasawa.of p x * b) = translation Φ x⁻¹ (I s b) :=
    integral_ext ((hI s).comp_continuous (continuous_const_mul (Iwasawa.of p x)))
      ((hI s).comp (translation Φ x⁻¹)) (by simp [mul_add]) (by simp)
      (fun y => by simp only [Function.comp_apply, ← map_mul, hx, translation_translation, mul_inv]) b
  have hmul (s a b) : I s (a * b) = I (I s b) a :=
    integral_ext ((hI s).comp_continuous (continuous_mul_const b)) (hI _) (by simp [add_mul]) (map_add _)
      (by simp [hof, hx]) a
  exact ⟨{ toFun a := (AddMonoidHom.mk' (I · a) (hadd a)).toZModLinearMap p
           map_one' := LinearMap.ext fun s => by simpa using hx s 1
           map_mul' a b := LinearMap.ext fun s => hmul s a b
           map_zero' := LinearMap.ext fun s => map_zero (I s)
           map_add' a b := LinearMap.ext fun s => map_add (I s) a b }, hI,
    fun x => LinearMap.ext (hx · x)⟩

variable (Φ) in
def scalar : Iwasawa p (Layer Φ.kernel) →+* Module.End (ZMod p) (DualModule Φ) := (exists_ringHom Φ).choose

instance module : Module (Iwasawa p (Layer Φ.kernel)) (DualModule Φ) := .compHom _ (scalar Φ)

variable (a : Iwasawa p (Layer Φ.kernel)) (s : DualModule Φ)

@[simp]
theorem scalar_apply : scalar Φ a s = a • s := rfl

instance instSMulCommClassIwasawaLayerCarrierToTopTotallyDisconnectedSpaceToProfiniteGroupSurfaceGroupKernelZMod : SMulCommClass (Iwasawa p (Layer Φ.kernel)) (ZMod p) (DualModule Φ) :=
  ⟨fun a => (scalar Φ a).map_smul⟩

instance instSMulCommClassZModIwasawaLayerCarrierToTopTotallyDisconnectedSpaceToProfiniteGroupSurfaceGroupKernel : SMulCommClass (ZMod p) (Iwasawa p (Layer Φ.kernel)) (DualModule Φ) := .symm ..

theorem of_smul (x : Layer Φ.kernel) (s : DualModule Φ) : Iwasawa.of p x • s = translation Φ x⁻¹ s :=
  LinearMap.congr_fun ((exists_ringHom Φ).choose_spec.2 x) s

theorem translation_eq_smul (x : Layer Φ.kernel) (s : DualModule Φ) :
    translation Φ x s = Iwasawa.of p x⁻¹ • s := by
  rw [of_smul, inv_inv]

theorem isLocallyConstant_smul : IsLocallyConstant fun a : Iwasawa p (Layer Φ.kernel) => a • s :=
  (exists_ringHom Φ).choose_spec.1 s

theorem eventually_smul_eq_zero : ∀ᶠ a : Iwasawa p (Layer Φ.kernel) in 𝓝 0, a • s = 0 := by
  simpa only [zero_smul] using (isLocallyConstant_smul s).eventually_eq 0

@[simp]
theorem p_smul : (p : Iwasawa p (Layer Φ.kernel)) • s = 0 := by
  rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

variable {a} in
theorem smul_eq_zero_of_dvd (h : (p : Iwasawa p (Layer Φ.kernel)) ∣ a) (s : DualModule Φ) : a • s = 0 := by
  obtain ⟨b, rfl⟩ := h
  rw [mul_smul, p_smul]

theorem algebraMap_smul (c : ℤ_[p]) (s : DualModule Φ) :
    algebraMap ℤ_[p] (Iwasawa p (Layer Φ.kernel)) c • s = c.toZMod • s := by
  have h := c.toZMod_spec
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ZMod.cast_eq_val] at h
  have h := map_dvd (algebraMap ℤ_[p] (Iwasawa p (Layer Φ.kernel))) h
  rw [map_natCast, map_sub, map_natCast] at h
  have h := smul_eq_zero_of_dvd h s
  rwa [sub_smul, sub_eq_zero, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_zmod_val] at h

theorem act_smul (e : Φ.group) (a : Iwasawa p (Layer Φ.kernel)) (s : DualModule Φ) :
    act e (a • s) = Iwasawa.map p (layerAction Φ e) a • act e s :=
  integral_ext ((isLocallyConstant_smul s).comp (act e))
    ((isLocallyConstant_smul (act e s)).comp_continuous (Iwasawa.continuous_map (layerAction Φ e)))
    (by simp [add_smul]) (by simp [add_smul]) (by simp [of_smul, act_translation]) a

theorem commute_translation_iff {f : Module.End (ZMod p) (DualModule Φ)} :
    (∀ x, Commute f (translation Φ x)) ↔ ∀ (a : Iwasawa p (Layer Φ.kernel)) s, f (a • s) = a • f s := by
  refine ⟨fun h a s => ?_, fun h x => LinearMap.ext fun s => by simp [translation_eq_smul, h]⟩
  exact integral_ext ((isLocallyConstant_smul s).comp f) (isLocallyConstant_smul (f s)) (by simp [add_smul])
    (by simp [add_smul]) (fun x => by simpa [of_smul] using LinearMap.congr_fun (h x⁻¹).eq s) a

theorem exists_mem_span_translation {S : Set (DualModule Φ)} (hS : S.Finite) :
    ∃ b ∈ Submodule.span (ZMod p) (Set.range (translation Φ)), ∀ s ∈ S, b s = a • s := by
  induction a using Iwasawa.induction_on with
  | closed =>
    refine isClosed_iff_frequently.2 fun a ha => ?_
    obtain ⟨a', ⟨b, hb, h⟩, h'⟩ := (ha.and_eventually
      (hS.eventually_all.2 fun s _ => (isLocallyConstant_smul s).eventually_eq a)).exists
    exact ⟨b, hb, fun s hs => (h s hs).trans (h' s hs)⟩
  | of x => exact ⟨_, Submodule.subset_span ⟨x⁻¹, rfl⟩, fun s _ => (of_smul x s).symm⟩
  | add a a' ha ha' =>
    obtain ⟨⟨b, hb, h⟩, b', hb', h'⟩ := And.intro ha ha'
    exact ⟨_, add_mem hb hb', fun s hs => by rw [LinearMap.add_apply, h s hs, h' s hs, add_smul]⟩

theorem exists_scalar_eq {b : Module.End (ZMod p) (DualModule Φ)}
    (hb : b ∈ Submodule.span (ZMod p) (Set.range (translation Φ))) : ∃ a, scalar Φ a = b :=
  (Submodule.span_le (p := AddSubgroup.toZModSubmodule p (scalar Φ).range.toAddSubgroup)).2
    (Set.range_subset_iff.2 fun x =>
      ⟨Iwasawa.of p x⁻¹, LinearMap.ext fun s => (translation_eq_smul x s).symm⟩) hb

variable {s} in
theorem smul_mem_of_translation {A : Submodule (ZMod p) (DualModule Φ)} (h : ∀ x, translation Φ x s ∈ A)
    (a : Iwasawa p (Layer Φ.kernel)) : a • s ∈ A :=
  Iwasawa.induction_on (P := fun a => a • s ∈ A) a ⟨isLocallyConstant_smul s {t | t ∉ A}⟩
    (fun x => of_smul x s ▸ h _) fun a b ha hb => add_smul a b s ▸ add_mem ha hb

variable {s}

variable (Φ) in
def filtration (n : ℕ) : Submodule (Iwasawa p (Layer Φ.kernel)) (DualModule Φ) :=
  Submodule.torsionBySet _ _ (maximalIdeal (Iwasawa p (Layer Φ.kernel)) ^ n : Ideal _)

variable {n : ℕ}

theorem mem_filtration :
    s ∈ filtration Φ n ↔ ∀ a ∈ maximalIdeal (Iwasawa p (Layer Φ.kernel)) ^ n, a • s = 0 :=
  (Submodule.mem_torsionBySet_iff _ _).trans Subtype.forall

@[simp]
theorem filtration_zero : filtration Φ 0 = ⊥ :=
  eq_bot_iff.2 fun s hs => by simpa using mem_filtration.1 hs 1 (by simp)

theorem mem_filtration_add {d : ℕ} : s ∈ filtration Φ (n + d) ↔
    ∀ a ∈ maximalIdeal (Iwasawa p (Layer Φ.kernel)) ^ d, a • s ∈ filtration Φ n := by
  simp only [mem_filtration, pow_add, smul_smul]
  exact (Ideal.mul_le (K := LinearMap.ker (LinearMap.toSpanSingleton (Iwasawa p (Layer Φ.kernel)) _ s))).trans
    forall₂_comm

theorem forall_maximalIdeal_smul_mem {A : Submodule (Iwasawa p (Layer Φ.kernel)) (DualModule Φ)} :
    (∀ a ∈ maximalIdeal (Iwasawa p (Layer Φ.kernel)), a • s ∈ A) ↔ ∀ x, translation Φ x s - s ∈ A := by
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · simpa only [translation_eq_smul, sub_smul, one_smul] using
      h _ ((Iwasawa.augmentationIdeal_lt_maximalIdeal p _).le (Iwasawa.of_sub_one_mem x⁻¹))
  change maximalIdeal _ ≤ A.comap (LinearMap.toSpanSingleton _ _ s)
  rw [Iwasawa.maximalIdeal_eq_span_sup, sup_le_iff, Ideal.span_singleton_le_iff_mem]
  refine ⟨by simp, Iwasawa.augmentationIdeal_le (Iwasawa.isClosed_ideal _)
    ((topologicallyGenerates_generator Φ).image _ (Layer.mk_surjective _)) fun x _ => ?_⟩
  simpa [sub_smul, of_smul] using h x⁻¹

theorem mem_filtration_succ : s ∈ filtration Φ (n + 1) ↔ ∀ x, translation Φ x s - s ∈ filtration Φ n := by
  rw [mem_filtration_add, pow_one, forall_maximalIdeal_smul_mem]

theorem exists_subset_filtration {S : Set (DualModule Φ)} (hS : S.Finite) : ∃ n, S ⊆ filtration Φ n := by
  obtain ⟨n, -, h⟩ := (Iwasawa.hasBasis_nhds_zero_maximalIdeal_pow p _).eventually_iff.1
    (hS.eventually_all.2 fun s _ => eventually_smul_eq_zero s)
  exact ⟨n, fun s hs => mem_filtration.2 fun a ha => h ha s hs⟩

theorem exists_mem_filtration (s : DualModule Φ) : ∃ n, s ∈ filtration Φ n :=
  (exists_subset_filtration (Set.finite_singleton s)).imp fun _ h => h rfl

theorem exists_smul_fixed (hs : s ≠ 0) :
    ∃ a : Iwasawa p (Layer Φ.kernel), a • s ≠ 0 ∧ ∀ x, translation Φ x (a • s) = a • s := by
  obtain ⟨n, hn⟩ := exists_mem_filtration s
  induction n with
  | zero => simp_all
  | succ n ih =>
    by_cases h : s ∈ filtration Φ n
    · exact ih h
    obtain ⟨a, ha, h⟩ := not_forall₂.1 (mt mem_filtration.2 h)
    rw [add_comm, mem_filtration_add] at hn
    exact ⟨a, h, by simpa [sub_eq_zero] using (mem_filtration_succ (n := 0)).1 (hn a ha)⟩

theorem annihilator_le_iff {η : DualModule Φ} {S : Finset (DualModule Φ)} :
    (∀ a ∈ Submodule.span (ZMod p) (Set.range (translation Φ)), a η = 0 → ∀ s ∈ S, a s = 0) ↔
      ∀ a : Iwasawa p (Layer Φ.kernel), a • η = 0 → ∀ s ∈ S, a • s = 0 := by
  refine ⟨fun h a ha s hs => ?_, fun h b hb => ?_⟩
  · obtain ⟨b, hb, e⟩ := exists_mem_span_translation a (Set.toFinite {η, s})
    rw [← e s (.inr rfl), h b hb ((e η (.inl rfl)).trans ha) s hs]
  · obtain ⟨a, rfl⟩ := exists_scalar_eq hb
    exact h a

end DualModule

end MainClauses.AnabelianReciprocity.Tower.Exact
