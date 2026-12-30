import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Topology
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
namespace LyndonResolution
open Filter Function CompletedGroupRing Layers.Cusps Multiplicative

section algebra
variable {S P A M : Type} [Group S] [Group P] [Ring A] [AddCommGroup M] {g n : ℕ}

theorem foxDerivative_comp (r : S →* A) (f : P →* S) (a b : Fin g → P) (c : Fin n → P) :
    foxDerivative (r.comp f) a b c = foxDerivative r (f ∘ a) (f ∘ b) (f ∘ c) := by
  simp only [foxDerivative, MonoidHom.comp_apply, map_mul f, map_inv f, map_list_prod f,
    List.map_drop, List.map_ofFn, comp_def]

theorem cocycle_surfaceWord (r : S →* A) (δ : S → A →+ M)
    (hδ : ∀ s t u, δ (s * t) u = δ s (r t * u) + δ t u) (a b : Fin g → S) (c : Fin n → S) (u : A) :
    δ (surfaceWord a b c) u =
      ∑ i, δ (Sum.elim (Sum.elim a b) c i) (foxDerivative r a b c i * u) := by
  have one (u) : δ 1 u = 0 := by simpa using hδ 1 1 u
  have inv (s u) : δ s⁻¹ u = -δ s (r s⁻¹ * u) :=
    eq_neg_of_add_eq_zero_right (by rw [← hδ, mul_inv_cancel, one])
  have prod {m} (x : Fin m → S) (u) :
      δ (List.ofFn x).prod u = ∑ i, δ (x i) (r ((List.ofFn x).drop (i + 1)).prod * u) := by
    induction m with
    | zero => simp [one]
    | succ m ih => simp [List.ofFn_succ, Fin.sum_univ_succ, hδ, ih]
  rw [surfaceWord, hδ, prod, prod, Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) rfl
  simp only [foxDerivative, Sum.elim_inl, Sum.elim_inr, hδ, inv, map_mul, sub_mul, map_sub, mul_assoc,
    one_mul]
  abel

theorem fundamental_formula (r : S →* A) (a b : Fin g → S) (c : Fin n → S) (u : A) :
    (r (surfaceWord a b c) - 1) * u =
      ∑ i, (r (Sum.elim (Sum.elim a b) c i) - 1) * (foxDerivative r a b c i * u) :=
  cocycle_surfaceWord r (fun s => .mulLeft (r s - 1)) (fun s t u => by simp [sub_mul, mul_assoc])
    a b c u

theorem exists_coboundary {X : Type} [MulAction S X] (δ : S → X → M)
    (hδ : ∀ s t x, δ (s * t) x = δ s (t • x) + δ t x) (h : ∀ s x, s • x = x → δ s x = 0) :
    ∃ φ : X → M, ∀ s x, φ (s • x) - φ x = δ s x := by
  let base (x : X) : X := (Quotient.mk (MulAction.orbitRel S X) x).out
  have base_smul (s : S) (x) : base (s • x) = base x :=
    congrArg Quotient.out (Quotient.sound (MulAction.mem_orbit x s))
  have orbit (x : X) : ∃ s : S, s • x = base x := Quotient.mk_out (s := MulAction.orbitRel S X) x
  choose σ hσ using orbit
  refine ⟨fun x => -δ (σ x) x, fun s x => ?_⟩
  have fix : ((σ x)⁻¹ * (σ (s • x) * s)) • x = x := by
    rw [mul_smul, mul_smul, hσ, base_smul, inv_smul_eq_iff, hσ]
  have key := hδ (σ x) ((σ x)⁻¹ * (σ (s • x) * s)) x
  rw [fix, h _ _ fix, mul_inv_cancel_left, add_zero, hδ] at key
  simp [← key]

def wreathCocycle (w : RegularWreathProduct (Multiplicative M) P) (q : P) : M :=
  (w.left (w.right * q)).toAdd

theorem wreathCocycle_mul (v w : RegularWreathProduct (Multiplicative M) P) (q : P) :
    wreathCocycle (v * w) q = wreathCocycle v (w.right * q) + wreathCocycle w q := by
  simp [wreathCocycle, mul_assoc]

end algebra

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable (ℓ) in
theorem mem_of_forall_finite {V : Type} [AddCommGroup V] [Module ℤ_[ℓ] V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℤ_[ℓ] V] [CompactSpace V] [TotallyDisconnectedSpace V]
    (W : AddSubgroup V) (hW : IsClosed (W : Set V)) {v : V}
    (h : ∀ (M : Type) [AddCommGroup M] [Module ℤ_[ℓ] M] [TopologicalSpace M] [DiscreteTopology M]
      [ContinuousSMul ℤ_[ℓ] M] [Finite M] (Φ : V →L[ℤ_[ℓ]] M), (∀ w ∈ W, Φ w = 0) → Φ v = 0) :
    v ∈ W := by
  refine (ProfiniteGrp.closedAddSubgroup_eq_sInf_open ⟨W, hW⟩).ge
    (AddSubgroup.mem_sInf.2 fun U ⟨hU, hWU⟩ => ?_)
  let U' : Submodule ℤ_[ℓ] V := ⟨U.toAddSubmonoid, fun c x hx =>
    PadicInt.denseRange_natCast.induction_on (p := fun c => c • x ∈ U) c
      ((U.isClosed_of_isOpen hU).preimage (continuous_id.smul continuous_const))
      fun m => (Nat.cast_smul_eq_nsmul ℤ_[ℓ] m x).symm ▸ U.nsmul_mem hx m⟩
  have : DiscreteTopology (V ⧸ U') := QuotientAddGroup.discreteTopology hU
  have : Finite (V ⧸ U') := U.quotient_finite_of_isOpen hU
  exact (Submodule.Quotient.mk_eq_zero U').1 (h (V ⧸ U') U'.mkQL
    fun w hw => (Submodule.Quotient.mk_eq_zero U').2 (hWU hw))

variable {S G M : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [AddCommGroup M] [Module ℤ_[ℓ] M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul ℤ_[ℓ] M]

theorem integral_of_mul_add (N : OpenNormalSubgroup G) (φ ψ : G ⧸ N.toSubgroup → M) (x : G)
    (u : CompletedGroupRing ℓ G) : integral ℓ N φ (of ℓ x * u) + integral ℓ N ψ u =
      integral ℓ N (fun q => φ (x * q) + ψ q) u := by
  induction u using induction_closed with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | group y => simp only [← map_mul, integral_of, QuotientGroup.mk_mul]
  | add u v hu hv => simp only [mul_add, map_add, ← hu, ← hv, add_add_add_comm]
  | smul c u hu => simp only [mul_smul_comm, map_smul, ← hu, smul_add]

variable (ℓ) in
theorem exists_primitive (j : S →* G) (N N' : OpenNormalSubgroup G) (δ : S → G ⧸ N.toSubgroup → M)
    (hδ : ∀ s t q, δ (s * t) q = δ s (j t * q) + δ t q) (h : ∀ s, j s ∈ N' → ∀ q, δ s q = 0) :
    ∃ Φ : CompletedGroupRing ℓ G →L[ℤ_[ℓ]] M,
      ∀ s u, Φ ((of ℓ (j s) - 1) * u) = integral ℓ N (δ s) u := by
  let _ : MulAction S (G ⧸ (N ⊓ N').toSubgroup) := .compHom _ ((QuotientGroup.mk' (N ⊓ N').toSubgroup).comp j)
  let π := QuotientGroup.map (N ⊓ N').toSubgroup N.toSubgroup (.id G) fun _ hx => hx.1
  obtain ⟨φ, hφ⟩ := exists_coboundary (fun s q => δ s (π q))
    (by rintro s t ⟨x⟩; exact hδ s t x) fun s q hq =>
      h s ((QuotientGroup.eq_one_iff (N := (N ⊓ N').toSubgroup) (j s)).1 (mul_eq_right.1 hq)).2 _
  refine ⟨integral ℓ (N ⊓ N') φ, fun s u => ?_⟩
  induction u using induction_closed with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | group x =>
    simp only [sub_mul, one_mul, ← map_mul, map_sub, integral_of]
    exact hφ s x
  | add u v hu hv => simp only [mul_add, map_add, hu, hv]
  | smul c u hu => simp only [mul_smul_comm, map_smul, hu]

theorem eq_zero_of_mul_eq_self {x : G}
    (hx : ∀ m : ℕ, m ≠ 0 → ∃ N : OpenNormalSubgroup G, ∀ k : ℤ, x ^ k ∈ N → (m : ℤ) ∣ k)
    {t : CompletedGroupRing ℓ G} (ht : of ℓ x * t = t) : t = 0 := by
  refine mem_of_forall_finite ℓ ⊥ isClosed_singleton fun M _ _ _ _ _ _ Ψ _ => ?_
  have : Nonempty (OpenNormalSubgroup G) := ⟨wholeGroup G⟩
  obtain ⟨N, ψ, rfl⟩ := (eventually_eq_integral Ψ).exists
  obtain ⟨m, hm, hxm⟩ := (isOfFinOrder_of_finite (x : G ⧸ N.toSubgroup)).exists_pow_eq_one
  obtain ⟨N', hN'⟩ := hx (m * Nat.card M) (mul_ne_zero hm.ne' Nat.card_pos.ne')
  obtain ⟨Φ, hΦ⟩ := exists_primitive ℓ (zpowersHom G (x ^ m)) N N' (fun k q => k.toAdd • ψ q)
    (fun s t q => by simp [hxm, add_smul]) fun k hk q => by
      have := hN' (m * k.toAdd) (by simpa [zpow_mul] using hk)
      rw [Nat.cast_mul, mul_dvd_mul_iff_left (by positivity)] at this
      obtain ⟨d, hd⟩ := this
      rw [hd, mul_smul, natCast_zsmul, card_nsmul_eq_zero']
  have fix : of ℓ x ^ m * t = t := (MulAction.stabilizerSubmonoid _ t).pow_mem (x := of ℓ x) ht m
  simpa [sub_mul, fix] using (hΦ (ofAdd 1) t).symm

variable [TopologicalSpace S] [CompactSpace S] {g n : ℕ} {a b : Fin g → S} {c : Fin n → S} {j : S →* G}

theorem exists_dotProduct_eq [IsTopologicalGroup S] [TotallyDisconnectedSpace S]
    (h : IsSurfacePresentation a b c) (hj : Continuous j) {t : CompletedGroupRing ℓ G}
    (ht : ∀ (M : Type) [AddCommGroup M] [Module ℤ_[ℓ] M] [TopologicalSpace M] [DiscreteTopology M]
      [ContinuousSMul ℤ_[ℓ] M] (Φ : CompletedGroupRing ℓ G →L[ℤ_[ℓ]] M),
      (∀ s x, Φ (of ℓ (j s * x)) = Φ (of ℓ x)) → Φ t = 0) :
    ∃ u, (fun i => of ℓ (j (Sum.elim (Sum.elim a b) c i)) - 1) ⬝ᵥ u = t := by
  let d := AddMonoidHom.mk' _ (dotProduct_add fun i => of ℓ (j (Sum.elim (Sum.elim a b) c i)) - 1)
  have hd : Continuous d := continuous_const.dotProduct continuous_id
  refine mem_of_forall_finite ℓ d.range (isCompact_range hd).isClosed
    fun M _ _ _ _ _ _ Φ hΦ => ht M Φ fun s => ?_
  let T : Subgroup S :=
    { carrier := {s | ∀ x, Φ (of ℓ (j s * x)) = Φ (of ℓ x)}
      one_mem' := by simp
      mul_mem' := fun hs ht x => by rw [map_mul j, mul_assoc, hs, ht]
      inv_mem' := fun hs x => by rw [← hs, map_inv, mul_inv_cancel_left] }
  have hT : IsClosed (T : Set S) := by
    change IsClosed {s | ∀ x, _}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq (Φ.continuous.comp (continuous_of.comp (hj.mul continuous_const))) continuous_const
  have mem (i) : Sum.elim (Sum.elim a b) c i ∈ T := fun x => by
    simpa [d, sub_mul, sub_eq_zero] using hΦ _ ⟨Pi.single i (of ℓ x), rfl⟩
  exact T.topologicalClosure_minimal le_rfl hT ((topologicalClosure_eq_top h
    (fun i => mem (.inl (.inl i))) (fun i => mem (.inl (.inr i))) fun i => mem (.inr i)).ge trivial)

omit [CompactSpace S] in
theorem exists_wreath_hom [Finite M] (h : IsSurfacePresentation a b c) (hj : Continuous j)
    (N : OpenNormalSubgroup G) (ψ : (Fin g ⊕ Fin g) ⊕ Fin n → G ⧸ N.toSubgroup → M)
    (hψ : ∀ t, ∑ i, integral ℓ N (ψ i) (foxDerivative ((of ℓ).comp j) a b c i * t) = 0) :
    ∃ f : S →* RegularWreathProduct (Multiplicative M) (G ⧸ N.toSubgroup), IsLocallyConstant f ∧
      (∀ s, (f s).right = j s) ∧ ∀ i, wreathCocycle (f (Sum.elim (Sum.elim a b) c i)) = ψ i := by
  let x := Sum.elim (Sum.elim a b) c
  let ρ := (QuotientGroup.mk' N.toSubgroup).comp j
  let w (i) : RegularWreathProduct (Multiplicative M) (G ⧸ N.toSubgroup) :=
    ⟨fun q => ofAdd (ψ i ((ρ (x i))⁻¹ * q)), ρ (x i)⟩
  have hw (i) : wreathCocycle (w i) = ψ i := funext fun q => by simp [wreathCocycle, w]
  have right (p) : (FreeGroup.lift w p).right = j (FreeGroup.lift x p) :=
    DFunLike.congr_fun (FreeGroup.ext_hom (RegularWreathProduct.rightHom.comp (FreeGroup.lift w))
      (ρ.comp (FreeGroup.lift x)) fun i => by simp [w]) p
  let W := surfaceWord (fun i => w (.inl (.inl i))) (fun i => w (.inl (.inr i))) fun i => w (.inr i)
  have hρ : surfaceWord (ρ ∘ a) (ρ ∘ b) (ρ ∘ c) = 1 := by rw [← map_surfaceWord, h.1, map_one]
  have hright : W.right = 1 := (map_surfaceWord RegularWreathProduct.rightHom).trans hρ
  have hleft (y : G) : wreathCocycle W y = 0 := by
    have := cocycle_surfaceWord (((of ℓ).comp j).comp (FreeGroup.lift x))
      (fun p => (integral ℓ N (wreathCocycle (FreeGroup.lift w p))).toAddMonoidHom)
      (fun s t u => by
        refine Eq.trans ?_ (integral_of_mul_add N _ _ (j (FreeGroup.lift x t)) u).symm
        simp only [← right, ← wreathCocycle_mul, map_mul]
        rfl)
      (fun i => .of (.inl (.inl i))) (fun i => .of (.inl (.inr i))) (fun i => .of (.inr i)) (of ℓ y)
    rw [foxDerivative_comp, map_surfaceWord] at this
    rw [← hψ (of ℓ y)]
    simpa [comp_def, hw, x] using this
  have hW : W = 1 := RegularWreathProduct.ext (funext (QuotientGroup.mk_surjective.forall.2 fun y => by
    simpa [wreathCocycle, hright] using hleft y)) hright
  obtain ⟨f, ⟨hf, ha, hb, hc⟩, -⟩ := h.2 _ _ _ _ hW
  have hfρ : RegularWreathProduct.rightHom.comp f = ρ := (h.2 _ _ _ _ hρ).unique
    ⟨hf.comp RegularWreathProduct.right, congrArg (RegularWreathProduct.right ∘ ·) ha,
      congrArg (RegularWreathProduct.right ∘ ·) hb, congrArg (RegularWreathProduct.right ∘ ·) hc⟩
    ⟨(IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp hj), rfl, rfl, rfl⟩
  refine ⟨f, hf, DFunLike.congr_fun hfρ, fun i => (congrArg _ ?_).trans (hw i)⟩
  rcases i with (i | i) | i
  exacts [congrFun ha i, congrFun hb i, congrFun hc i]

variable [TotallyDisconnectedSpace G]

theorem exists_level (hj : Continuous j) (hi : Injective j) {Q : Type} [Group Q] {f : S →* Q}
    (hf : IsLocallyConstant f) : ∃ N : OpenNormalSubgroup G, ∀ s, j s ∈ N → f s = 1 := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((hf.isOpen_fiber 1).isClosed_compl.isCompact.image hj).isClosed.isOpen_compl
    (by simp [map_eq_one_iff j hi])
  exact ⟨N, fun s hs => by_contra fun h => hN hs ⟨s, h, rfl⟩⟩

theorem exact_one (h : IsSurfacePresentation a b c) (hj : Continuous j) (hi : Injective j)
    (u : (Fin g ⊕ Fin g) ⊕ Fin n → CompletedGroupRing ℓ G) :
    (fun i => of ℓ (j (Sum.elim (Sum.elim a b) c i)) - 1) ⬝ᵥ u = 0 ↔
      ∃ t, ∀ i, foxDerivative ((of ℓ).comp j) a b c i * t = u i := by
  simp only [← funext_iff]
  refine ⟨fun hu => ?_, ?_⟩
  swap
  · rintro ⟨t, rfl⟩
    exact (fundamental_formula ((of ℓ).comp j) a b c t).symm.trans (by simp [h.1])
  let d := AddMonoidHom.mk' (fun t i => foxDerivative ((of ℓ).comp j) a b c i * t)
    fun _ _ => funext fun _ => mul_add ..
  have hd : Continuous d := continuous_pi fun _ => continuous_const.mul continuous_id
  refine mem_of_forall_finite ℓ d.range (isCompact_range hd).isClosed fun M _ _ _ _ _ _ Ψ hΨ => ?_
  have : Nonempty (OpenNormalSubgroup G) := ⟨wholeGroup G⟩
  obtain ⟨N, hN⟩ := (eventually_all.2 fun i =>
    eventually_eq_integral (Ψ ∘L .single ℤ_[ℓ] (fun _ => CompletedGroupRing ℓ G) i)).exists
  choose ψ hψ using hN
  have sum (v) : Ψ v = ∑ i, integral ℓ N (ψ i) (v i) := by
    simp only [hψ, ContinuousLinearMap.sum_comp_single]
  obtain ⟨f, hf, hright, hx⟩ := exists_wreath_hom h hj N ψ fun t => (sum (d t)).symm.trans (hΨ _ ⟨t, rfl⟩)
  obtain ⟨N', hN'⟩ := exists_level hj hi hf
  obtain ⟨Φ, hΦ⟩ := exists_primitive ℓ j N N' (fun s => wreathCocycle (f s))
    (fun s t q => by rw [map_mul, wreathCocycle_mul, hright])
    fun s hs q => by simp [hN' s hs, wreathCocycle]
  simpa only [dotProduct, map_sum, hΦ, hx, map_zero, ← sum] using congrArg Φ hu

theorem exact_two (h : IsSurfacePresentation a b c) (hgn : 0 < g + n) (hj : Continuous j)
    (hi : Injective j) (t : CompletedGroupRing ℓ G)
    (ht : ∀ i, foxDerivative ((of ℓ).comp j) a b c i * t = 0) : t = 0 := by
  have cancel (s : S) : of ℓ (j s) * t = 0 → t = 0 := ((Group.isUnit _).map (of ℓ)).mul_right_eq_zero.1
  rcases Nat.add_pos_iff_pos_or_pos.1 hgn with hg | hn
  swap
  · exact cancel _ (ht (.inr ⟨0, hn⟩))
  obtain ⟨s, hs⟩ : ∃ s, (of ℓ (j (b ⟨0, hg⟩)) - 1) * of ℓ (j s) * t = 0 := ⟨_, ht (.inl (.inl ⟨0, hg⟩))⟩
  rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at hs
  refine cancel s (eq_zero_of_mul_eq_self (fun m hm => ?_) hs)
  have : NeZero m := ⟨hm⟩
  obtain ⟨f, ⟨hf, -, hb, -⟩, -⟩ := h.2 (Multiplicative (ZMod m)) (fun _ => 1) (fun _ => ofAdd 1)
    (fun _ => 1) (by simp [surfaceWord])
  obtain ⟨N, hN⟩ := exists_level hj hi hf
  refine ⟨N, fun k hk => ?_⟩
  have := hN (b ⟨0, hg⟩ ^ k) (by rwa [map_zpow])
  rw [map_zpow, show f (b _) = ofAdd 1 from congrFun hb _] at this
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using congrArg toAdd this

variable (ℓ) [IsTopologicalGroup S] [TotallyDisconnectedSpace S]

theorem isExact_augmentation (h : IsSurfacePresentation a b c) (hgn : 0 < g + n) :
    IsExact (augmentation ℓ S).toRingHom (fun i => of ℓ (Sum.elim (Sum.elim a b) c i) - 1)
      (foxDerivative (of ℓ) a b c) where
  surjective z := ⟨_, (augmentation ℓ S).commutes z⟩
  exact₀ t := by
    refine ⟨fun ht => exists_dotProduct_eq (j := .id S) h continuous_id fun M _ _ _ _ _ Φ hΦ => ?_,
      by rintro ⟨u, rfl⟩; simp [dotProduct]⟩
    have : Φ = .smulRight ⟨(augmentation ℓ S).toLinearMap, continuous_augmentation⟩ (Φ 1) :=
      continuousLinearMap_ext fun s =>
        show _ = augmentation ℓ S (of ℓ s) • Φ 1 by simpa using hΦ s 1
    rw [this]
    exact smul_eq_zero_of_left ht _
  exact₁ := exact_one (j := .id S) h continuous_id injective_id
  injective := exact_two (j := .id S) h hgn continuous_id injective_id

theorem isExact {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (h : IsSurfacePresentation a b c) (hgn : 0 < g + n) (hj : Continuous j) (hi : Injective j)
    {f : G →* H} (hf : Continuous f) (hs : Surjective f) (hker : j.range = f.ker) :
    IsExact (map ℓ f hf) (fun i => of ℓ (j (Sum.elim (Sum.elim a b) c i)) - 1)
      (foxDerivative ((of ℓ).comp j) a b c) where
  surjective := map_surjective f hf hs
  exact₀ t := by
    have hfj (s) : f (j s) = 1 := hker.le ⟨s, rfl⟩
    refine ⟨fun ht => exists_dotProduct_eq h hj fun M _ _ _ _ _ Φ hΦ => ?_,
      by rintro ⟨u, rfl⟩; simp [dotProduct, hfj]⟩
    have := hs.compactSpace hf
    have : Nonempty (OpenNormalSubgroup G) := ⟨wholeGroup G⟩
    obtain ⟨N, φ, rfl⟩ := (eventually_eq_integral Φ).exists
    simp only [integral_of] at hΦ
    let N' : OpenNormalSubgroup H :=
      ⟨⟨N.toSubgroup.map f, f.isOpenMap_of_sigmaCompact hs hf _ N.isOpen⟩, N.isNormal'.map f hs⟩
    have factors : FactorsThrough (fun x : G => φ x) fun x => (f x : H ⧸ N'.toSubgroup) := by
      intro x y hxy
      obtain ⟨z, hz, hfz⟩ := QuotientGroup.eq.1 hxy
      obtain ⟨s, hs⟩ := hker.ge (show y * (x * z)⁻¹ ∈ f.ker by simp [hfz, mul_assoc])
      have := hΦ s (x * z)
      rwa [hs, inv_mul_cancel_right, QuotientGroup.mk_mul_of_mem x hz, eq_comm] at this
    obtain ⟨ψ, hψ⟩ := (factorsThrough_iff _).1 factors
    have : integral ℓ N φ = integral ℓ N' ψ ∘L
        ⟨⟨⟨map ℓ f hf, map_add _⟩, map_const_smul f hf⟩, continuous_map f hf⟩ :=
      continuousLinearMap_ext fun x => by simpa using congrFun hψ x
    simp [this, ht]
  exact₁ := exact_one h hj hi
  injective := exact_two h hgn hj hi

end LyndonResolution

theorem foxResolution : FoxResolution := fun K _ _ X p ℓ _ =>
  have : CompactSpace X.Δ :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage X.continuous).isCompact
  LyndonResolution.isExact ℓ (j := X.Δ.subtype) p.isPresentation (by have := p.hyperbolic; omega)
    continuous_subtype_val X.Δ.subtype_injective X.continuous X.surjective X.Δ.range_subtype

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
