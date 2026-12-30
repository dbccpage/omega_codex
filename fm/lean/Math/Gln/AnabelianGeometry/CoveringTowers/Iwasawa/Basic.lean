import Gln.AnabelianGeometry.CoveringTowers.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Iwasawa

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {H H' H'' : Type} [Group H] [TopologicalSpace H] [Group H']
  [TopologicalSpace H'] [Group H''] [TopologicalSpace H'']

@[simp]
theorem proj_of (N : OpenNormalSubgroup H) (x : H) :
    proj p N (of p x) = MonoidAlgebra.single (x : H ⧸ N.toSubgroup) 1 := rfl

theorem isUnit_of (x : H) : IsUnit (of p x) := (Group.isUnit x).map _

theorem proj_eq_of_le {N N' : OpenNormalSubgroup H} (h : N.toSubgroup ≤ N'.toSubgroup)
    {a b : Iwasawa p H} (hab : proj p N a = proj p N b) : proj p N' a = proj p N' b := by
  rw [← mapDomain_proj h, hab, mapDomain_proj h]

variable (p H) in
def ofGroupRing : MonoidAlgebra ℤ_[p] H →ₐ[ℤ_[p]] Iwasawa p H := MonoidAlgebra.lift _ _ _ (of p)

@[simp]
theorem ofGroupRing_single (x : H) (c : ℤ_[p]) :
    ofGroupRing p H (MonoidAlgebra.single x c) = c • of p x := by
  simp [ofGroupRing]

theorem exists_proj_ofGroupRing (N : OpenNormalSubgroup H)
    (b : MonoidAlgebra ℤ_[p] (H ⧸ N.toSubgroup)) : ∃ a, proj p N (ofGroupRing p H a) = b := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add b b' h h' =>
    obtain ⟨⟨a, rfl⟩, a', rfl⟩ := And.intro h h'
    exact ⟨a + a', by simp⟩
  | single x c => exact ⟨.single x.out c, by simp⟩

theorem proj_surjective (N : OpenNormalSubgroup H) : Function.Surjective (proj p N) := by
  intro b
  obtain ⟨a, h⟩ := exists_proj_ofGroupRing N b
  exact ⟨_, h⟩

theorem apply_proj_eq {R : Type*} [Semiring R] [Algebra ℤ_[p] R] {N N' : OpenNormalSubgroup H}
    (f : MonoidAlgebra ℤ_[p] (H ⧸ N.toSubgroup) →ₐ[ℤ_[p]] R)
    (f' : MonoidAlgebra ℤ_[p] (H ⧸ N'.toSubgroup) →ₐ[ℤ_[p]] R)
    (h : ∀ x : H, f (.single x 1) = f' (.single x 1)) (a : Iwasawa p H) :
    f (proj p N a) = f' (proj p N' a) := by
  obtain ⟨b, hb⟩ := exists_proj_ofGroupRing (N ⊓ N') (proj p _ a)
  rw [← proj_eq_of_le (inf_le_left : N ⊓ N' ≤ N) hb, ← proj_eq_of_le (inf_le_right : N ⊓ N' ≤ N') hb]
  clear hb
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b b' h h' => simp only [map_add, h, h']
  | single x c => simp only [ofGroupRing_single, map_smul, proj_of, h]

theorem proj_map (f : H →ₜ* H') (N : OpenNormalSubgroup H') (a : Iwasawa p H) :
    proj p N (map p f a) = MonoidAlgebra.mapDomainAlgHom ℤ_[p] ℤ_[p]
      (QuotientGroup.map (preimage f N).toSubgroup N.toSubgroup f.toMonoidHom le_rfl)
        (proj p (preimage f N) a) := rfl

@[simp]
theorem map_of (f : H →ₜ* H') (x : H) : map p f (of p x) = of p (f x) := by
  refine ext fun N => ?_
  simp [proj_map]

@[simp]
theorem map_id : map p (.id H) = .id _ _ := by
  refine AlgHom.ext fun a => ext fun N => ?_
  exact mapDomain_proj (N := preimage (.id H) N) (N' := N) le_rfl a

theorem map_map (g : H' →ₜ* H'') (f : H →ₜ* H') (a : Iwasawa p H) :
    map p g (map p f a) = map p (g.comp f) a := by
  refine ext fun N => ?_
  simp only [proj_map]
  rw [← AlgHom.comp_apply]
  apply apply_proj_eq
  simp

theorem map_comp (g : H' →ₜ* H'') (f : H →ₜ* H') :
    map p (g.comp f) = (map p g).comp (map p f) :=
  AlgHom.ext fun a => (map_map g f a).symm

theorem map_eq_self {f : H →ₜ* H} (h : ∀ x, f x = x) (a : Iwasawa p H) : map p f a = a := by
  obtain rfl : f = .id H := ContinuousMonoidHom.ext h
  simp

theorem map_leftInverse {g : H' →ₜ* H} {f : H →ₜ* H'} (h : Function.LeftInverse g f) :
    Function.LeftInverse (map p g) (map p f) :=
  fun a => (map_map g f a).trans (map_eq_self (f := g.comp f) h a)

variable (p) in
def mapEquiv (e : H ≃ₜ* H') : Iwasawa p H ≃ₐ[ℤ_[p]] Iwasawa p H' :=
  .ofAlgHom (map p (e : H →ₜ* H')) (map p (e.symm : H' →ₜ* H))
    (AlgHom.ext fun a => (AlgHom.comp_apply ..).trans
      (map_leftInverse (g := (e : H →ₜ* H')) (f := (e.symm : H' →ₜ* H)) e.apply_symm_apply a))
    (AlgHom.ext fun a => (AlgHom.comp_apply ..).trans
      (map_leftInverse (f := (e : H →ₜ* H')) (g := (e.symm : H' →ₜ* H)) e.symm_apply_apply a))

@[simp]
theorem mapEquiv_apply (e : H ≃ₜ* H') (a : Iwasawa p H) :
    mapEquiv p e a = map p (e : H →ₜ* H') a := rfl

@[simp]
theorem mapEquiv_symm (e : H ≃ₜ* H') : (mapEquiv p e).symm = mapEquiv p e.symm := rfl

section Eval

variable {R R' : Type*} [Ring R] [Algebra ℤ_[p] R] [Ring R'] [Algebra ℤ_[p] R']

@[simp]
theorem eval_of (χ : H →* R) (hχ : IsOpen (χ.ker : Set H)) (x : H) :
    eval p χ hχ (of p x) = χ x :=
  MonoidAlgebra.lift_of _ _

theorem eval_eq_apply_proj (χ : H →* R) (hχ : IsOpen (χ.ker : Set H)) {N : OpenNormalSubgroup H}
    (f : MonoidAlgebra ℤ_[p] (H ⧸ N.toSubgroup) →ₐ[ℤ_[p]] R) (h : ∀ x : H, f (.single x 1) = χ x)
    (a : Iwasawa p H) : eval p χ hχ a = f (proj p N a) :=
  apply_proj_eq (N := ⟨⟨χ.ker, hχ⟩, χ.normal_ker⟩)
    (MonoidAlgebra.lift ℤ_[p] R (H ⧸ χ.ker) (QuotientGroup.lift χ.ker χ le_rfl)) f
    (fun x => (eval_of χ hχ x).trans (h x).symm) a

theorem eval_eq_lift_proj (χ : H →* R) (hχ : IsOpen (χ.ker : Set H)) (N : OpenNormalSubgroup H)
    (h : N.toSubgroup ≤ χ.ker) (a : Iwasawa p H) :
    eval p χ hχ a = MonoidAlgebra.lift ℤ_[p] R _ (QuotientGroup.lift _ χ h) (proj p N a) :=
  eval_eq_apply_proj χ hχ _ (by simp) a

theorem eval_eq_sum (χ : H →* R) (hχ : IsOpen (χ.ker : Set H)) (N : OpenNormalSubgroup H)
    [Fintype (H ⧸ N.toSubgroup)] (h : N.toSubgroup ≤ χ.ker) (a : Iwasawa p H) :
    eval p χ hχ a = ∑ x : H ⧸ N.toSubgroup, (proj p N a).coeff x • χ x.out := by
  rw [eval_eq_lift_proj χ hχ N h, MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← QuotientGroup.lift_mk' _ h, QuotientGroup.out_eq']

theorem isOpen_ker_comp {χ : H' →* R} (hχ : IsOpen (χ.ker : Set H')) (f : H →ₜ* H') :
    IsOpen ((χ.comp f.toMonoidHom).ker : Set H) := hχ.preimage f.continuous

theorem eval_map (χ : H' →* R) (hχ : IsOpen (χ.ker : Set H')) (f : H →ₜ* H') (a : Iwasawa p H) :
    eval p χ hχ (map p f a) = eval p (χ.comp f.toMonoidHom) (isOpen_ker_comp hχ f) a := by
  rw [eval_eq_lift_proj χ hχ ⟨⟨χ.ker, hχ⟩, χ.normal_ker⟩ le_rfl, proj_map, ← AlgHom.comp_apply]
  symm
  apply eval_eq_apply_proj
  simp

theorem eval_map_of_eq {χ' : H' →* R} (hχ' : IsOpen (χ'.ker : Set H')) {χ : H →* R}
    (hχ : IsOpen (χ.ker : Set H)) {f : H →ₜ* H'} (h : ∀ x, χ' (f x) = χ x) (a : Iwasawa p H) :
    eval p χ' hχ' (map p f a) = eval p χ hχ a := by
  obtain rfl : χ'.comp f.toMonoidHom = χ := MonoidHom.ext h
  exact eval_map ..

theorem algHom_eval (φ : R →ₐ[ℤ_[p]] R') {χ : H →* R} (hχ : IsOpen (χ.ker : Set H)) {χ' : H →* R'}
    (hχ' : IsOpen (χ'.ker : Set H)) (h : ∀ x, φ (χ x) = χ' x) (a : Iwasawa p H) :
    φ (eval p χ hχ a) = eval p χ' hχ' a := by
  rw [eval_eq_lift_proj χ hχ ⟨⟨χ.ker, hχ⟩, χ.normal_ker⟩ le_rfl, ← AlgHom.comp_apply]
  symm
  apply eval_eq_apply_proj
  simpa using h

@[simp]
theorem eval_trivial (h : IsOpen ((1 : H →* R).ker : Set H)) (a : Iwasawa p H) :
    eval p (1 : H →* R) h a = algebraMap ℤ_[p] R (augmentation p H a) :=
  (algHom_eval (Algebra.ofId ℤ_[p] R) _ h (by simp) a).symm

end Eval

@[simp]
theorem augmentation_of (x : H) : augmentation p H (of p x) = 1 := eval_of ..

@[simp]
theorem augmentation_map (f : H →ₜ* H') (a : Iwasawa p H) :
    augmentation p H' (map p f a) = augmentation p H a := eval_map ..

theorem augmentation_eq_sum (N : OpenNormalSubgroup H) [Fintype (H ⧸ N.toSubgroup)]
    (a : Iwasawa p H) : augmentation p H a = ∑ x, (proj p N a).coeff x := by
  rw [augmentation, eval_eq_sum _ _ N (by simp)]
  simp

theorem augmentation_surjective : Function.Surjective (augmentation p H) :=
  fun c => ⟨algebraMap _ _ c, AlgHom.commutes _ c⟩

theorem mem_augmentationIdeal {a : Iwasawa p H} :
    a ∈ augmentationIdeal p H ↔ augmentation p H a = 0 := Iff.rfl

theorem of_sub_one_mem (x : H) : of p x - 1 ∈ augmentationIdeal p H := by
  simp [mem_augmentationIdeal]

theorem sub_augmentation_mem (a : Iwasawa p H) :
    a - algebraMap ℤ_[p] _ (augmentation p H a) ∈ augmentationIdeal p H := by
  simp [mem_augmentationIdeal]

instance instIsTwoSidedAugmentationIdeal : (augmentationIdeal p H).IsTwoSided := inferInstanceAs (RingHom.ker _).IsTwoSided

instance instIsPrimeAugmentationIdeal : (augmentationIdeal p H).IsPrime := RingHom.ker_isPrime _

instance instCharZero : CharZero (Iwasawa p H) := (augmentation p H).toRingHom.charZero

instance instIsTorsionFreePadicInt : Module.IsTorsionFree ℤ_[p] (Iwasawa p H) :=
  inferInstanceAs (Module.IsTorsionFree ℤ_[p] (compatibleSystems p H))

instance instIsAddTorsionFree : IsAddTorsionFree (Iwasawa p H) :=
  .of_isTorsionFree ℤ_[p] _

theorem isEmbedding_coeff :
    IsEmbedding fun (a : Iwasawa p H) (N : OpenNormalSubgroup H) x => (proj p N a).coeff x := by
  refine ⟨⟨rfl⟩, fun a b h => ?_⟩
  ext N x
  exact congrFun₂ h N x

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Iwasawa p H} :
    Continuous f ↔ ∀ N x, Continuous fun t => (proj p N (f t)).coeff x := by
  simp only [isEmbedding_coeff.continuous_iff, continuous_pi_iff, Function.comp_apply]

theorem tendsto_iff {X : Type*} {l : Filter X} {f : X → Iwasawa p H} {a : Iwasawa p H} :
    Tendsto f l (𝓝 a) ↔
      ∀ N x, Tendsto (fun t => (proj p N (f t)).coeff x) l (𝓝 ((proj p N a).coeff x)) := by
  simp only [isEmbedding_coeff.tendsto_nhds_iff, tendsto_pi_nhds, Function.comp_apply]

theorem continuous_coeff (N : OpenNormalSubgroup H) (x : H ⧸ N.toSubgroup) :
    Continuous fun a : Iwasawa p H => (proj p N a).coeff x := continuous_iff.1 continuous_id N x

instance instT2Space : T2Space (Iwasawa p H) := isEmbedding_coeff.t2Space

instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (Iwasawa p H) :=
  isEmbedding_coeff.isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (Iwasawa p H) := by
  refine { continuous_add := continuous_iff.2 fun N x => ?_
           continuous_neg := continuous_iff.2 fun N x => ?_ }
  · exact (continuous_coeff N x).fst'.add (continuous_coeff N x).snd'
  · exact (continuous_coeff N x).neg

instance instContinuousSMulPadicInt : ContinuousSMul ℤ_[p] (Iwasawa p H) :=
  ⟨continuous_iff.2 fun N x => continuous_fst.mul (continuous_coeff N x).snd'⟩

theorem exists_fibre_subset {a : Iwasawa p H} {s : Set (Iwasawa p H)} (hs : s ∈ 𝓝 a) :
    ∃ N : OpenNormalSubgroup H, ∀ b, proj p N b = proj p N a → b ∈ s := by
  have : Nonempty (OpenNormalSubgroup H) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  by_contra! h
  choose b hb hbs using h
  have : Tendsto b atBot (𝓝 a) := tendsto_iff.2 fun N x => tendsto_nhds_of_eventually_eq <|
    (eventually_le_atBot N).mono fun N' h => by rw [proj_eq_of_le h (hb N')]
  obtain ⟨N, h⟩ := (this.eventually_mem hs).exists
  exact hbs N h

theorem denseRange_ofGroupRing : DenseRange (ofGroupRing p H) := by
  refine fun a => mem_closure_iff_nhds.2 fun s hs => ?_
  obtain ⟨N, h⟩ := exists_fibre_subset hs
  obtain ⟨b, hb⟩ := exists_proj_ofGroupRing N (proj p N a)
  exact ⟨_, h _ hb, b, rfl⟩

@[elab_as_elim]
theorem induction_on {P : Iwasawa p H → Prop} (a : Iwasawa p H) (closed : IsClosed {a | P a})
    (of : ∀ x, P (of p x)) (add : ∀ a b, P a → P b → P (a + b)) : P a := by
  have key (x : H) (c : ℤ_[p]) : P ((c + 1) • Iwasawa.of p x) := by
    refine PadicInt.denseRange_natCast.induction_on c
      (closed.preimage (f := fun c : ℤ_[p] => (c + 1) • Iwasawa.of p x) (by fun_prop)) fun n => ?_
    induction n with
    | zero => simpa using of x
    | succ n h => simpa [add_smul] using add _ _ h (of x)
  refine denseRange_ofGroupRing.induction_on a closed fun b => ?_
  induction b using MonoidAlgebra.induction_linear with
  | zero => simpa using key 1 (-1)
  | add b b' h h' => simpa using add _ _ h h'
  | single x c => simpa using key x (c - 1)

theorem hom_ext {F M : Type*} [Add M] [TopologicalSpace M] [T2Space M] [FunLike F (Iwasawa p H) M]
    [AddHomClass F (Iwasawa p H) M] {f g : F} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f (of p x) = g (of p x)) : f = g :=
  DFunLike.ext _ _ fun a => induction_on a (isClosed_eq hf hg) h fun _ _ h h' => by
    rw [map_add, map_add, h, h']

variable (p) in
def openIdeal (N : OpenNormalSubgroup H) (n : ℕ) : Ideal (Iwasawa p H) :=
  RingHom.ker ((MonoidAlgebra.mapRingHom _ (PadicInt.toZModPow n)).comp (proj p N).toRingHom)

instance instIsTwoSidedOpenIdeal (N : OpenNormalSubgroup H) (n : ℕ) : (openIdeal p N n).IsTwoSided :=
  inferInstanceAs (RingHom.ker _).IsTwoSided

theorem mem_openIdeal {N : OpenNormalSubgroup H} {n : ℕ} {a : Iwasawa p H} :
    a ∈ openIdeal p N n ↔ ∀ x, (p : ℤ_[p]) ^ n ∣ (proj p N a).coeff x := by
  simp only [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  simp [openIdeal, MonoidAlgebra.ext_iff, Finsupp.ext_iff]

theorem exists_proj_eq_smul {N : OpenNormalSubgroup H} {c : ℤ_[p]} {a : Iwasawa p H}
    (h : ∀ x, c ∣ (proj p N a).coeff x) : ∃ b : Iwasawa p H, proj p N a = proj p N (c • b) := by
  choose d hd using h
  obtain ⟨b, hb⟩ := proj_surjective N ((proj p N a).coeff.sum fun x _ => .single x (d x))
  refine ⟨b, ?_⟩
  rw [map_smul, hb, Finsupp.smul_sum]
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (proj p N a)]
  exact Finset.sum_congr rfl fun x _ => by simp [hd]

theorem openIdeal_mono {N N' : OpenNormalSubgroup H} {n n' : ℕ} (hN : N ≤ N') (hn : n' ≤ n) :
    openIdeal p N n ≤ openIdeal p N' n' := by
  intro a ha
  obtain ⟨b, hb⟩ := exists_proj_eq_smul (mem_openIdeal.1 ha)
  rw [mem_openIdeal, proj_eq_of_le hN hb]
  exact fun x => (pow_dvd_pow _ hn).trans ⟨_, rfl⟩

variable [IsTopologicalGroup H]

@[fun_prop]
theorem continuous_of : Continuous (of p : H → Iwasawa p H) :=
  continuous_iff.2 fun N x => (continuous_of_discreteTopology (f := fun y : H ⧸ N.toSubgroup =>
    (MonoidAlgebra.single y (1 : ℤ_[p])).coeff x)).comp QuotientGroup.continuous_mk

variable [CompactSpace H]

theorem of_injective [TotallyDisconnectedSpace H] :
    Function.Injective (of p : H → Iwasawa p H) := by
  refine (injective_iff_map_eq_one _).2 fun x hx => by_contra fun h => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_ne (x := x)) (Ne.symm h)
  exact hN ((QuotientGroup.eq_one_iff x).1
    (MonoidAlgebra.of_injective (R := ℤ_[p]) (congrArg (proj p N) hx))) rfl

theorem continuous_apply_proj {M : Type*} [AddCommMonoid M] [Module ℤ_[p] M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul ℤ_[p] M] {N : OpenNormalSubgroup H}
    (f : MonoidAlgebra ℤ_[p] (H ⧸ N.toSubgroup) →ₗ[ℤ_[p]] M) :
    Continuous fun a => f (proj p N a) := by
  let e := (MonoidAlgebra.basis (H ⧸ N.toSubgroup) ℤ_[p]).equivFun
  refine ((f ∘ₗ e.symm.toLinearMap).continuous_on_pi.comp
    (continuous_pi (continuous_coeff N))).congr fun a => ?_
  exact congrArg f (e.symm_apply_apply (proj p N a))

instance instIsTopologicalRing : IsTopologicalRing (Iwasawa p H) := by
  refine { continuous_mul := continuous_iff.2 fun N x => ?_ }
  have := Fintype.ofFinite (H ⧸ N.toSubgroup)
  simp only [map_mul, MonoidAlgebra.coeff_mul_apply_left, zero_mul, implies_true, Finsupp.sum_fintype]
  exact continuous_finsetSum _ fun y _ => (continuous_coeff N _).fst'.mul (continuous_coeff N _).snd'

theorem isClosed_range_coeff : IsClosed
    (Set.range fun (a : Iwasawa p H) (N : OpenNormalSubgroup H) x => (proj p N a).coeff x) := by
  have (N : OpenNormalSubgroup H) : ∃ e : MonoidAlgebra ℤ_[p] (H ⧸ N.toSubgroup) ≃ₗ[ℤ_[p]]
      (H ⧸ N.toSubgroup → ℤ_[p]), ∀ a x, a.coeff x = e a x :=
    ⟨(MonoidAlgebra.basis _ _).equivFun, fun _ _ => rfl⟩
  choose e he using this
  simp only [he]
  refine isClosed_of_closure_subset fun c hc => ?_
  suffices h : (fun N => (e N).symm (c N)) ∈ compatibleSystems p H from
    ⟨⟨_, h⟩, funext fun N => (e N).apply_symm_apply (c N)⟩
  intro N N' h
  have hπ := mapDomain_proj (p := p) h
  generalize MonoidAlgebra.mapDomainAlgHom ℤ_[p] ℤ_[p] (QuotientGroup.map _ _ (.id H) h) = π at *
  have hl := ((e N').toLinearMap ∘ₗ π.toLinearMap ∘ₗ (e N).symm.toLinearMap).continuous_on_pi
  have hs : IsClosed {c : ∀ N : OpenNormalSubgroup H, H ⧸ N.toSubgroup → ℤ_[p] |
      e N' (π ((e N).symm (c N))) = c N'} :=
    isClosed_eq (hl.comp (continuous_apply N)) (continuous_apply N')
  have := closure_minimal (by rintro _ ⟨a, rfl⟩; simp [hπ]) hs hc
  exact (e N').eq_symm_apply.2 this

instance instCompactSpace : CompactSpace (Iwasawa p H) :=
  IsClosedEmbedding.compactSpace ⟨isEmbedding_coeff, isClosed_range_coeff⟩

@[fun_prop]
theorem continuous_map (f : H →ₜ* H') : Continuous (map p f) := by
  refine continuous_iff.2 fun N x => ?_
  simp only [proj_map]
  exact continuous_apply_proj (N := preimage f N) ((MonoidAlgebra.basis _ ℤ_[p]).coord x ∘ₗ
    (MonoidAlgebra.mapDomainAlgHom ℤ_[p] ℤ_[p]
      (QuotientGroup.map (preimage f N).toSubgroup N.toSubgroup f.toMonoidHom le_rfl)).toLinearMap)

@[fun_prop]
theorem continuous_eval {R : Type*} [Ring R] [Algebra ℤ_[p] R] [TopologicalSpace R] [ContinuousAdd R]
    [ContinuousSMul ℤ_[p] R] (χ : H →* R) (hχ : IsOpen (χ.ker : Set H)) :
    Continuous (eval p χ hχ) :=
  continuous_apply_proj (N := ⟨⟨χ.ker, hχ⟩, χ.normal_ker⟩)
    (MonoidAlgebra.lift ℤ_[p] R (H ⧸ χ.ker) (QuotientGroup.lift χ.ker χ le_rfl)).toLinearMap

@[fun_prop]
theorem continuous_augmentation : Continuous (augmentation p H) := continuous_eval ..

theorem isOpen_openIdeal (N : OpenNormalSubgroup H) (n : ℕ) :
    IsOpen (openIdeal p N n : Set (Iwasawa p H)) := by
  have h : (0 : ℝ) < (p : ℝ) ^ (-n : ℤ) := zpow_pos (mod_cast (Fact.out : p.Prime).pos) _
  convert isOpen_iInter_of_finite fun x =>
    (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) h.ne').preimage (continuous_coeff N x)
  ext a
  simp only [SetLike.mem_coe, mem_openIdeal, Set.mem_iInter, Set.mem_preimage,
    mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

theorem hasBasis_nhds_zero : (𝓝 (0 : Iwasawa p H)).HasBasis (fun _ : OpenNormalSubgroup H × ℕ => True)
    fun i => (openIdeal p i.1 i.2 : Set (Iwasawa p H)) := by
  refine ⟨fun s => ⟨fun hs => ?_, fun ⟨i, _, h⟩ =>
    mem_of_superset ((isOpen_openIdeal i.1 i.2).mem_nhds (zero_mem _)) h⟩⟩
  have : Nonempty (OpenNormalSubgroup H) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  by_contra! h
  choose b hb hbs using fun i => Set.not_subset.1 (h i trivial)
  have : Tendsto b (atBot ×ˢ atTop) (𝓝 0) := by
    refine tendsto_iff.2 fun N x => NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    filter_upwards [(eventually_le_atBot N).prod_mk (eventually_ge_atTop n)] with i hi
    exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (Ideal.mem_span_singleton.2
      (mem_openIdeal.1 (openIdeal_mono hi.1 hi.2 (hb i)) x))).trans_lt hn
  obtain ⟨i, h⟩ := (this.eventually_mem hs).exists
  exact hbs i h

instance instIsLinearTopology : IsLinearTopology (Iwasawa p H) (Iwasawa p H) :=
  .mk_of_hasBasis _ hasBasis_nhds_zero

instance instNonarchimedeanRing : NonarchimedeanRing (Iwasawa p H) := by
  refine ⟨fun s hs => ?_⟩
  obtain ⟨i, -, h⟩ := hasBasis_nhds_zero.mem_iff.1 hs
  exact ⟨⟨(openIdeal p i.1 i.2).toAddSubgroup, isOpen_openIdeal _ _⟩, h⟩

end MainClauses.AnabelianReciprocity.Tower.Iwasawa
