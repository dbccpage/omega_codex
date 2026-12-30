import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.GraphCharacters

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Roots
open NumberField Filter Topology Matrix Module GoodPlaces Levels Layers.Classes Weights.Filling

section groups
variable {G : Type} [Group G] {U P : Subgroup G} {c : G} {n : ℕ}

theorem fixedCosets_le_relIndex [hU : U.Normal] {H : Subgroup G} (h : (U ⊔ H).relIndex P ≠ 0)
    (g : G) : fixedCosets U P H g ≤ (U ⊔ H).relIndex P := by
  have : ((U ⊔ H).subgroupOf P).FiniteIndex := ⟨h⟩
  let φ (x : P ⧸ (U ⊔ H).subgroupOf P) := DoubleCoset.doubleCoset x.out.1 U H
  refine (Set.ncard_le_ncard ?_ (Set.finite_range φ)).trans (Finite.card_range_le φ)
  rintro _ ⟨x, hx, rfl, -⟩
  obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul ((U ⊔ H).subgroupOf P) ⟨x, hx⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.1 (Subgroup.mem_subgroupOf.1 y.2)
  exact ⟨(⟨x, hx⟩ : P), DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.2
    ⟨_, hU.conj_mem a ha x, b, hb, by simp [hy, ← hab, mul_assoc]⟩)⟩

theorem mul_fixedCosets_le [U.Normal] (hU : U ≤ P) (h0 : U.relIndex P ≠ 0) (hc : c ∈ P)
    (h : ∀ m : ℕ, c ^ m ∈ U → n ∣ m) (g : G) :
    n * fixedCosets U P (Subgroup.zpowers c) g ≤ U.relIndex P := by
  rw [← U.relIndex_mul_relIndex _ P le_sup_left (sup_le hU (Subgroup.zpowers_le.2 hc))] at h0 ⊢
  exact Nat.mul_le_mul (Nat.le_of_dvd (left_ne_zero_of_mul h0).bot_lt
    (h _ (U.pow_relIndex_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers c)))))
    (fixedCosets_le_relIndex (right_ne_zero_of_mul h0) g)

variable [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime] {f : G → ℤ_[p]}
  (hU : IsClosed (U : Set G)) (hf : f ∈ homs ℤ_[p] U ∅)
include hU hf

theorem dvd_apply_of_mem (hc : c ∈ homologyKernel n U) : (n : ℤ_[p]) ∣ f c := by
  let H : Subgroup G :=
    { carrier := {x | x ∈ U ∧ (n : ℤ_[p]) ∣ f x}
      one_mem' := ⟨one_mem U, by simp [apply_one hf]⟩
      mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, hf.2.1 _ hx.1 _ hy.1 ▸ hx.2.add hy.2⟩
      inv_mem' hx := ⟨inv_mem hx.1, apply_inv hf hx.1 ▸ hx.2.neg_right⟩ }
  have hn : IsClosed {z : ℤ_[p] | (n : ℤ_[p]) ∣ z} := by
    convert (isCompact_range (continuous_const_mul (n : ℤ_[p]))).isClosed using 1
    exact Set.ext fun z => exists_congr fun _ => eq_comm
  refine ((homologyKernel_le_iff (H := H) (hf.1.preimage_isClosed_of_isClosed hU hn)).2
    ⟨fun x hx => ⟨pow_mem hx n, _, apply_pow hf hx n⟩, fun x hx y hy => ?_⟩ hc).2
  have h := mul_mem (mul_mem hx hy) (inv_mem hx)
  refine ⟨mul_mem h (inv_mem hy), ?_⟩
  simp [hf.2.1 _ h _ (inv_mem hy), hf.2.1 _ (mul_mem hx hy) _ (inv_mem hx), hf.2.1 x hx y hy,
    apply_inv hf hx, apply_inv hf hy]

theorem pow_dvd_of_primitive (hc : f (c ^ n) = 1) {j m : ℕ}
    (hm : c ^ m ∈ homologyKernel (p ^ j) U) : p ^ j ∣ m := by
  have hn : c ^ n ∈ U := by_contra fun h => zero_ne_one ((hf.2.2.1 _ h).symm.trans hc)
  have := map_dvd (PadicInt.toZModPow j) (dvd_apply_of_mem hU hf (pow_mem hm n))
  rwa [pow_right_comm, apply_pow hf hn, hc, mul_one, map_natCast, map_natCast, ZMod.natCast_self,
    zero_dvd_iff, ZMod.natCast_eq_zero_iff] at this

end groups

variable {K : Type} [Field K] {X : Extension K} {ℓ : ℕ} [Fact ℓ.Prime]

section graph
variable [NumberField K] {u : Place K} (Γ : DualGraph X u)

theorem finrank_le_edges (hX : X.IsHyperbolic) {U : Subgroup X.E} (ht : IsTame X u U ℓ) :
    finrank ℚ_[ℓ] (homs ℚ_[ℓ] U (conjugates X.Δ Γ.D)) ≤
      1 + ∑ i, fixedCosets U X.Δ (Subgroup.zpowers (Γ.c i)) 1 := by
  have := finite_homs hX ht.isOpenIn ℚ_[ℓ] (conjugates X.Δ Γ.D)
  have h := Γ.trace U ℓ ht 1 (one_mem _) 1 (by simp)
  rw [LinearMap.trace_one, sub_add_eq_add_sub, eq_sub_iff_add_eq] at h
  norm_cast at h
  omega

theorem finrank_le_relIndex (hX : X.IsClosedSurface) {p j : ℕ} [Fact p.Prime]
    (hp : (p : 𝓞 K) ∉ u.asIdeal) (hj : Γ.edges * (squares X.Δ).relIndex X.Δ < p ^ j)
    {U : Subgroup X.E} (hU : U = homologyKernel (p ^ j) (squares X.Δ)) (ht : IsTame X u U ℓ) :
    finrank ℚ_[ℓ] (homs ℚ_[ℓ] U (conjugates X.Δ Γ.D)) ≤ U.relIndex (squares X.Δ) := by
  have := ht.normal
  have hc : IsClosed (squares X.Δ : Set X.E) := isClosed_closure
  have h0 := relIndex_ne_zero ht.isOpenIn X.isClosed_Δ
  have h := Finset.sum_le_sum (s := .univ) fun i _ =>
    mul_fixedCosets_le (n := p ^ j) ht.isOpenIn.le h0 (Γ.mem i) (fun m hm =>
      let ⟨_, _, hf, h⟩ := Γ.primitive hX.cuspGroups p hp i
      pow_dvd_of_primitive hc hf h (hU.le hm)) 1
  rw [← U.relIndex_mul_relIndex _ _ (hU.trans_le (homologyKernel_le hc))
    (isOpenIn_squares hX.isHyperbolic).le, mul_comm] at h0 h
  rw [← Finset.mul_sum, Fin.sum_const, smul_eq_mul, ← mul_assoc] at h
  exact (finrank_le_edges Γ hX.isHyperbolic ht).trans <| Nat.one_add_le_iff.2 <|
    Nat.lt_of_mul_lt_mul_left <| h.trans_lt <|
      Nat.mul_lt_mul_of_pos_right hj (right_ne_zero_of_mul h0).bot_lt

end graph

section levels
variable {Y Y' : X.Level} {V : Y.Layer ℓ} {ρ : X.E →ₜ* GL (Fin V.N) ℚ_[ℓ]} {e e' : X.E}

theorem rootPart_eq_of_proj (hρ : V.ExtendsTo ρ) {d : ℕ} (hd : d ≠ 0) (h : X.proj e' = X.proj e ^ d) :
    rootPart (ρ e).val = rootPart (ρ e').val :=
  (rootPart_map_pow ρ e hd).symm.trans (rootPart_eq_of_mem hρ.eventually_eq_one (by simp [h]))

theorem rootPart_eq_bot_of_le (hρ : V.ExtendsTo ρ) {V' : Y'.Layer ℓ} {ρ'} (hρ' : V'.ExtendsTo ρ')
    (hY : Y'.geom.Normal) (hle : Y'.R ≤ Y.R) (h : rootPart (ρ' e).val = ⊥) :
    rootPart (ρ e).val = ⊥ := by
  obtain ⟨q, hq, -, hc, -⟩ := V.exists_surjection V' hle
  have key (g) : toLin' (ρ g).val ∘ₗ q = q ∘ₗ toLin' (ρ' g).val :=
    linearMap_ext_cls V' fun x hx => by
      simp [← hρ' g x hx, hc _ (hY.conj_mem x hx g), hc x hx, hρ g x ⟨hle hx.1, hx.2⟩]
  rw [rootPart_eq_bot_iff] at h ⊢
  intro n hn
  specialize h n hn
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit,
    ← Units.val_pow_eq_pow_val, ← map_pow] at h ⊢
  intro y
  obtain ⟨x, rfl⟩ := hq.comp h y
  refine ⟨q x, ?_⟩
  simp only [Function.comp_apply, sub_mulVec, one_mulVec, map_sub, sub_left_inj]
  exact LinearMap.congr_fun (key _) x

theorem finrank_rootPart_le (V V' : Y.Layer ℓ) (σ : GaloisGroup Y.L) :
    finrank ℚ_[ℓ] (rootPart (V.ρ σ).val) ≤ finrank ℚ_[ℓ] (rootPart (V'.ρ σ).val) := by
  obtain ⟨φ, hφ⟩ := V.exists_equiv V'
  rw [← φ.finrank_map_eq]
  exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 fun _ =>
    map_mem_rootPart φ.toLinearMap (hφ σ))

end levels

variable {Y : X.Level} {X' : Extension Y.L} (F : Y.Filling X') (Z : X'.Level)

theorem map_mem_Δ (r : Y.R) : F.map r ∈ X'.Δ ↔ r.1 ∈ X.Δ :=
  (F.proj_map r).congr_left.trans (Y.mem_ker_proj r)

theorem geom_pullback : (pullback F Z).geom = (Z.geom.comap F.map).map (SubgroupClass.subtype Y.R) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨r, hr, rfl⟩, h⟩
    exact ⟨r, ⟨hr, (map_mem_Δ F r).2 h⟩, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr.1, rfl⟩, (map_mem_Δ F r).1 hr.2⟩

theorem relIndex_pullback (Z' : X'.Level) :
    (pullback F Z).geom.relIndex (pullback F Z').geom = Z.geom.relIndex Z'.geom := by
  rw [geom_pullback, geom_pullback,
    Subgroup.relIndex_map_map_of_injective _ _ (SubgroupClass.subtype_injective _),
    Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective F.surjective]

theorem normal_pullback (hX : X.IsHyperbolic) (hY : Y.R.toSubgroup.Normal)
    (h : ∀ α : X'.E →* X'.E, Continuous α → X'.Δ ≤ X'.Δ.comap α → Z.geom ≤ Z.geom.comap α) :
    (pullback F Z).geom.Normal := by
  rw [geom_pullback]
  constructor
  rintro _ ⟨r, hr, rfl⟩ g
  have : CompactSpace Y.R := Y.toExtension.compact
  let γ : Y.R →* Y.R := (MulAut.conjNormal (H := Y.R.toSubgroup) g).toMonoidHom
  have hγ : Continuous (F.map.comp γ) := F.continuous.comp
    (((IsTopologicalGroup.continuous_conj g).comp continuous_subtype_val).subtype_mk _)
  have hker : F.map.ker ≤ (F.map.comp γ).ker := fun x hx =>
    closure_minimal ((Subgroup.closure_le (F.map.comp γ).ker).2 fun y hy =>
      map_cuspidal F (γ y) (hX.conj_mem g _ hy)) (isClosed_singleton.preimage hγ) (F.ker.le hx)
  obtain ⟨α, hα⟩ : ∃ α : X'.E →* X'.E, ∀ x, α (F.map x) = F.map (γ x) :=
    ⟨F.map.liftOfSurjective F.surjective ⟨_, hker⟩, F.map.liftOfRightInverse_comp_apply _ _ _⟩
  have hc : Continuous α := (F.continuous.isClosedMap.isQuotientMap F.continuous
    F.surjective).continuous_iff.2 (hγ.congr fun x => (hα x).symm)
  refine ⟨γ r, show F.map (γ r) ∈ Z.geom from hα r ▸ h α hc (fun x hx => ?_) hr, rfl⟩
  obtain ⟨x, rfl⟩ := F.surjective x
  rw [Subgroup.mem_comap, hα, map_mem_Δ]
  exact X.proj.normal_ker.conj_mem _ ((map_mem_Δ F x).1 hx) g

variable {Z} in
theorem finrank_rootPart_pullback (hX : X'.IsHyperbolic) {w : Place Y.L} (Γ : DualGraph X' w)
    {V : (pullback F Z).Layer ℓ} {ρ} (hρ : V.ExtendsTo ρ) (ht : IsTame X' w Z.geom ℓ) {r : Y.R}
    (hr : IsFrobenius w (Y.proj r)) : finrank ℚ_[ℓ] (rootPart (ρ r).val) =
      finrank ℚ_[ℓ] (homs ℚ_[ℓ] Z.geom (conjugates X'.Δ Γ.D)) := by
  obtain ⟨V'⟩ := hX.nonempty_layer Z ℓ
  obtain ⟨ρ', hρ'⟩ := V'.exists_extendsTo hX ht.normal
  obtain ⟨n, hn, h⟩ := exists_forall_pow (p := (· ∈ (pullback F Z).R)) (OpenSubgroup.mem_nhds_one _)
  have h' : ρ' (F.map (r ^ n)) = _ := hρ'.apply_coe (preimageMap F Z ⟨_, h r⟩)
  rw [← finrank_rootPart Γ hρ' ht (e := F.map r) (by rwa [F.proj_map]), ← rootPart_map_pow ρ _ hn,
    ← rootPart_map_pow ρ' _ hn, ← map_pow F.map, h', hρ.apply_coe ⟨_, h r⟩]
  exact (finrank_rootPart_le V (pullbackLayer F V') _).antisymm
    (finrank_rootPart_le (pullbackLayer F V') V _)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Roots
