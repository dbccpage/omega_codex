import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Basic
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Cocycles
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Conductor
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Monsky

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

open Function MonoidAlgebra Submodule

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))
local notation "𝕜" => PadicAlgCl p

namespace Magnus

attribute [local instance] groupRingTopology isTopologicalRing_groupRing t2Space_groupRing

variable {κ Δ : Type} [Group Δ]

def adjoint : Matrix κ κ 𝕜[Δ] →ₗ[𝕜] Matrix κ κ 𝕜[Δ] :=
  (HopfAlgebra.antipode 𝕜).mapMatrix ∘ₗ (Matrix.transposeLinearEquiv κ κ 𝕜 _).toLinearMap

theorem adjoint_apply (X : Matrix κ κ 𝕜[Δ]) (i j : κ) : adjoint X i j = HopfAlgebra.antipode 𝕜 (X j i) := rfl

theorem coeff_antipode (a : 𝕜[Δ]) (y : Δ) : (HopfAlgebra.antipode 𝕜 a).coeff y = a.coeff y⁻¹ := by
  classical
  induction a using MonoidAlgebra.induction_linear <;> simp [*, Finsupp.single_apply, inv_eq_iff_eq_inv]

theorem lift_antipode (θ : Δ →* Matrix (Fin n) (Fin n) 𝕜) (a : 𝕜[Δ]) :
    lift 𝕜 _ Δ θ (HopfAlgebra.antipode 𝕜 a) = (lift 𝕜 _ Δ (contragredient θ) a).transpose := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single x a => simp [contragredient]

variable [Fintype κ]

theorem adjoint_mul (X Y : Matrix κ κ 𝕜[Δ]) : adjoint (X * Y) = adjoint Y * adjoint X :=
  Matrix.ext fun i j => by simp only [adjoint_apply, Matrix.mul_apply, map_sum, HopfAlgebra.antipode_mul_antidistrib]

variable [DecidableEq κ]

theorem Frame.memberTrace_eq {θ : Φ.kernel →* Matrix (Fin n) (Fin n) 𝕜} {t : 𝕜} (F : Frame κ (contragredient θ) t)
    (ht : t ≠ 0) (hθ : IsOpen (θ.ker : Set Φ.kernel)) (c : fixer θ) :
    memberTrace (homologyTrace p) θ 1 c = (t ^ 2)⁻¹ * (F.matrix (MulAut.conjNormal c.1)).trace.trace := by
  have : ContinuousSMul (Matrix (Fin n) (Fin n) 𝕜) (Fin n → 𝕜) := ⟨continuous_fst.matrix_mulVec continuous_snd⟩
  have hc := (fixer_contragredient θ).ge c.2
  have hle := range_coboundary_le (isOpen_ker_contragredient hθ)
  let q := LinearMap.funLeft 𝕜 _ F.cycle ∘ₗ (cocycles (contragredient θ)).subtype
  have hq : Surjective q := fun v =>
    have h := F.isCrossedHom_sum ((t ^ 2)⁻¹ • v)
    ⟨⟨_, h.1, h.2⟩, funext fun l => (F.sum_cocycle_cycle _ l).trans (smul_inv_smul₀ (pow_ne_zero 2 ht) (v l))⟩
  have hexact : Function.Exact (inclusion hle) q := fun z => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨v, hv⟩ := F.exists_smul_eq (.of_ne_zero ht) ⟨z.2.1, z.2.2⟩ (congrFun h)
      exact ⟨⟨z, (smul_mem_iff _ ht).1 ⟨v, (funext hv).symm⟩⟩, rfl⟩
    · rintro ⟨⟨_, v, rfl⟩, rfl⟩
      exact funext fun l => (coboundary_apply _ v (F.cycle l)).trans (by simp [F.map_cycle])
  have := Module.Finite.of_exact hexact hq
  rw [memberTrace_eq_trace_cocycleMap hθ, Lefschetz.trace_eq_add_of_exact (inclusion_injective hle) hexact hq (a := 1)
    (c := (t ^ 2)⁻¹ • .pi fun l => ∑ m, (F.matrix (MulAut.conjNormal c.1) l m).toLin' ∘ₗ .proj m), map_smul,
    Lefschetz.trace_pi, LinearMap.trace_one, add_sub_cancel_left]
  · simp only [Matrix.trace_toLin'_eq, ← Matrix.trace_sum]
    rfl
  · exact fun z => cocycleMap_of_mem c _ z.2
  · refine fun z => funext fun l => ?_
    rw [LinearMap.smul_apply, Pi.smul_apply, eq_inv_smul_iff₀ (pow_ne_zero 2 ht), LinearMap.pi_apply,
      LinearMap.sum_apply]
    exact (F.sum_cocycle_smul (.of_ne_zero ht) ⟨z.2.1, z.2.2⟩ ((hc _).trans (F.map_cycle l))).symm

theorem Frame.exists_representation [Finite Δ] {d : Φ.kernel →* Δ} {s : Λ}
    (F : Frame κ (diagonal (universalCharacter Φ) d) s) (hd : IsOpen (d.ker : Set Φ.kernel)) {χ : Φ.kernel →* 𝕜}
    (hχ : IsOpen (χ.ker : Set Φ.kernel)) {φ : Λ →+* 𝕜} (hφ : Continuous φ)
    (hφχ : ∀ x, φ (Iwasawa.of p (Layer.mk _ x)) = χ x⁻¹) (hs : φ s ≠ 0) :
    ∃ R : ↥(fixer χ ⊓ fixer d) →* Matrix κ κ 𝕜[Δ],
      (∀ c i j y, (R c i j).coeff y = (φ s ^ 2)⁻¹ * φ ((F.matrix (MulAut.conjNormal c.1) j i).coeff y⁻¹)) ∧
      ∀ (n : ℕ) (θ : Δ →* Matrix (Fin n) (Fin n) 𝕜) c,
        (lift 𝕜 _ _ θ (R c).trace).trace = memberTrace (homologyTrace p) (twistBy χ (θ.comp d)) 1 c := by
  let ψ := diagonal (φ.toMonoidHom.comp (universalCharacter Φ)) d
  have hψ (x) : ψ x = single (d x) (χ x⁻¹) := congrArg (single (d x)) (hφχ x)
  have hfix (c : ↥(fixer χ ⊓ fixer d)) : c.1 ∈ fixer ψ := fun x => by
    rw [hψ, hψ, c.2.2 x, ← map_inv, c.2.1 x⁻¹]
  let F' : Frame κ ψ (φ s) := F.map _ (continuous_mapRingHom hφ) (fun _ => mapRingHom_single ..) (by simp)
  have hs₂ := pow_ne_zero 2 hs
  refine ⟨⟨⟨fun c => (φ s ^ 2)⁻¹ • adjoint (F'.matrix (MulAut.conjNormal c.1)), ?_⟩, fun c c' => ?_⟩,
    fun c i j y => ?_, fun n θ c => ?_⟩
  · rw [OneMemClass.coe_one, map_one, MulAut.coe_one, F'.matrix_id, map_smul, inv_smul_smul₀ hs₂]
    exact Matrix.ext fun i j => by simp [adjoint_apply, Matrix.one_apply, eq_comm (a := i), apply_ite]
  · dsimp only
    rw [smul_mul_smul_comm, ← adjoint_mul, F'.matrix_mul (.of_ne_zero hs) (continuous_conj _) (hfix c) (hfix c'),
      map_smul, mul_smul, inv_smul_smul₀ hs₂, ← map_mul, Subgroup.coe_mul]
  · exact congrArg (_ * ·) ((coeff_antipode _ y).trans (coeff_mapRingHom φ _ _))
  let a := lift 𝕜 _ Δ (contragredient θ)
  let F'' : Frame κ (contragredient (twistBy χ (θ.comp d))) (φ s) :=
    F'.map a.toRingHom (IsModuleTopology.continuous_of_linearMap a.toLinearMap)
      (fun x => by simp [a, hψ, contragredient, twistBy]) (a.commutes _)
  rw [F''.memberTrace_eq hs (isOpen_ker_twistBy hχ (Subgroup.isOpen_mono (fun x (hx : d x = 1) => by simp [hx]) hd))
    ⟨c, fun x => congr($(c.2.1 x) • θ $(c.2.2 x))⟩, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_smul, map_smul,
    Matrix.trace_smul]
  simp only [Matrix.trace.eq_1 (n := κ), Matrix.diag, map_sum, Matrix.trace_sum, adjoint_apply, lift_antipode,
    Matrix.trace_transpose]
  rfl

theorem eventually_exists_pow_ne_one (e : SurfaceGroup p g ≃ₜ* Φ.kernel) {m : Fin g ⊕ Fin g → ℕ} (hm : ∀ i, 0 < m i) :
    ∀ᶠ χ : Φ.kernel →* 𝕜 in Filter.cofinite, IsOpen (χ.ker : Set Φ.kernel) →
      ∃ i, χ (e (SurfaceGroup.gen p g i)) ^ m i ≠ 1 := by
  rw [Filter.eventually_cofinite]
  push Not
  refine .of_injOn (f := fun χ i => χ (e (SurfaceGroup.gen p g i))) ?_ (fun χ hχ χ' hχ' h => ?_)
    (Set.Finite.pi' fun i => (Polynomial.nthRootsFinset (m i) (1 : 𝕜)).finite_toSet)
  · exact fun χ hχ i => (Polynomial.mem_nthRootsFinset (hm i) _).2 (hχ.2 i)
  have : IsOpen (χ.eqLocus χ' : Set Φ.kernel) :=
    Subgroup.isOpen_mono (H₁ := χ.ker ⊓ χ'.ker) (fun _ hx => hx.1.trans hx.2.symm) (hχ.1.inter hχ'.1)
  exact MonoidHom.ext <| e.surjective.forall.2 <| (SurfaceGroup.topologicallyGenerates p g).mem
    (U := (χ.eqLocus χ').comap e.toMonoidHom) ((Subgroup.isClosed_of_isOpen _ this).preimage e.continuous)
    (Set.range_subset_iff.2 (congrFun h))

theorem one_le_mul_norm_eval {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
    [IsFree p T] {χ : T →* 𝕜} (hχ : IsOpen (χ.ker : Set T)) {x : T} {k : ℕ} (hx : χ (x ^ p ^ k) ≠ 1) (hn : n < k)
    (b : Iwasawa p T) : 1 ≤ p * ‖Iwasawa.eval p χ hχ ((Iwasawa.of p x - 1) ^ n + b * p)‖ := by
  have h : ‖(p : 𝕜)‖ < ‖Iwasawa.eval p χ hχ ((Iwasawa.of p x - 1) ^ n)‖ := by
    rw [map_pow, map_sub, map_one, Iwasawa.eval_of, norm_pow]
    exact ((Iwasawa.Monsky.norm_p_le hχ hx).trans (Iwasawa.Monsky.norm_pow_prime_pow_sub_one_le hχ hx)).trans_lt
      (pow_lt_pow_right_of_lt_one₀ (norm_sub_pos_iff.2 fun h => hx (by simp [h]))
        (Iwasawa.Monsky.norm_sub_one_lt hχ x) hn)
  have hb := Iwasawa.norm_eval_le_of_dvd hχ (dvd_mul_left (p : Iwasawa p T) b)
  rw [map_natCast] at hb
  rw [map_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hb.trans_lt h).ne',
    ← inv_le_iff_one_le_mul₀' (Nat.cast_pos.2 (Fact.out : p.Prime).pos), ← Padic.norm_p, ← norm_algebraMap' 𝕜,
    map_natCast]
  exact le_max_of_le_left h.le

theorem exists_subgroup_le_fixer (h : Setting ρ Φ) {d : Φ.kernel →* Δ} (hd : IsOpen (d.ker : Set Φ.kernel))
    {s : Set Φ.group} (hs : s ∈ large p Φ.group) :
    ∃ C : Subgroup Φ.group, C.Normal ∧ IsClosed (C : Set Φ.group) ∧ (C : Set Φ.group) ∈ large p Φ.group ∧
      (C : Set Φ.group) ⊆ s ∧ C ≤ fixer (Layer.mk Φ.kernel) ⊓ fixer d := by
  obtain ⟨C, h₁, h₂, h₃, hC⟩ := Large.exists_subgroup (Filter.inter_mem hs
    (Filter.inter_mem (Large.ker_mem (ρ.hom.comp Φ.proj)) (Large.mem_of_isOpen (isOpen_fixer hd))))
  exact ⟨C, h₁, h₂, h₃, fun _ hc => (hC hc).1, fun c hc =>
    ⟨fun x => DFunLike.congr_fun ((layerAction_eq_id_iff h.liesOver).2 (hC hc).2.1) (Layer.mk _ x), (hC hc).2.2⟩⟩

theorem fixer_layer_le {χ : Φ.kernel →* 𝕜} (hχ : IsOpen (χ.ker : Set Φ.kernel)) :
    fixer (Layer.mk Φ.kernel) ≤ fixer χ := by
  obtain ⟨χ, -, rfl⟩ := Layer.exists_character χ hχ
  exact fun _ hc x => congrArg χ (hc x)

end Magnus

open Magnus

attribute [local instance] groupRingTopology isTopologicalRing_groupRing in
theorem spanStep (h : Setting ρ Φ) : SpanStep Φ := by
  intro N _ hN S hS
  classical
  have := (N.subgroupOf Φ.kernel).quotient_finite_of_isOpen hN.isOpen
  set d := QuotientGroup.mk' (N.subgroupOf Φ.kernel)
  have hd : IsOpen (d.ker : Set Φ.kernel) := by rw [QuotientGroup.ker_mk']; exact hN.isOpen
  obtain ⟨m, hm, hdm⟩ : ∃ m, 0 < m ∧ ∀ x, d x ^ m = 1 := ⟨_, Nat.card_pos, fun x => pow_card_eq_one' (x := d x)⟩
  obtain ⟨C, _, -, hC, hCS, hle⟩ := exists_subgroup_le_fixer h hd hS
  obtain ⟨e⟩ : Nonempty (SurfaceGroup p g ≃ₜ* Φ.kernel) := Φ.nonempty_equiv.map .symm
  obtain ⟨Ψ, hΨ, hψ⟩ := exists_ringHom p (χ := universalCharacter Φ)
    (Iwasawa.continuous_of.comp (Layer.mk _).continuous) hd
  let x i := Layer.mk _ (e (SurfaceGroup.gen p g i)) ^ m
  let s i := Iwasawa.of p (x i) - 1
  have F i := (nonempty_frame e Ψ hΨ hψ (i := i) (n := m) (s := s i) (by simp [s, x, hdm])).some
  choose k b hb using fun i => (F i).exists_conductor h hC (IsProP.isPGroup_quotient p _ hN.isOpen) hd
    (QuotientGroup.mk'_surjective _) hle
  filter_upwards [eventually_exists_pow_ne_one e fun i => Nat.mul_pos hm (NeZero.pos (p ^ (k i + 3)))] with χ hi hχ
  obtain ⟨i, hi⟩ := hi hχ
  obtain ⟨χ', hχ', hinv⟩ := Layer.exists_character (invMonoidHom.comp χ) (by convert hχ using 1; ext; simp)
  let φ := (Iwasawa.eval p χ' hχ').toRingHom
  replace hinv (y) : χ' (Layer.mk _ y) = χ y⁻¹ := (DFunLike.congr_fun hinv y).trans (map_inv χ y).symm
  have hnorm {j} (hj : j < k i + 3) (b) : φ (s i ^ j + b * p) ≠ 0 ∧ ∀ a, ‖(φ (s i ^ j + b * p))⁻¹ * φ a‖ ≤ p := by
    have : 1 ≤ p * ‖φ (s i ^ j + b * p)‖ := one_le_mul_norm_eval hχ' (by simpa [x, hinv, pow_mul] using hi) hj b
    refine ⟨fun h => by norm_num [h] at this, fun a => ?_⟩
    rw [inv_mul_eq_div, norm_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) p.cast_nonneg ((Iwasawa.norm_eval_le_one hχ' a).trans this)
  obtain ⟨hs, hs'⟩ := hnorm (j := 2) (by omega) 0
  obtain ⟨hu, hu'⟩ := hnorm (j := k i) (by omega) (b i)
  rw [zero_mul, add_zero, map_pow] at hs hs'
  specialize hb i
  generalize s i ^ k i + b i * p = u at hb hu hu'
  obtain ⟨R, hR, htrace⟩ := (F i).exists_representation hd hχ (φ := φ) (Iwasawa.continuous_eval_character hχ')
    (fun y => (Iwasawa.eval_of _ _ _).trans (hinv y)) (ne_zero_pow two_ne_zero hs)
  refine ⟨R, fun c l l' y => hR c l l' y ▸ hs' _, fun l l' y => ?_, htrace⟩
  obtain ⟨a, ha, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination Λ
    (v := fun c : ↥(fixer χ ⊓ fixer d) => (F i).matrix (MulAut.conjNormal c.1)) (s := {c | c.1 ∈ S})).1 <|
      span_mono (Set.range_subset_iff.2 fun c => by
        exact ⟨⟨c, fixer_layer_le hχ (hle c.2).1, (hle c.2).2⟩, hCS c.2, rfl⟩) (hb (.single l' l (of _ _ y⁻¹)))
  refine ⟨a.mapRange (fun t => (φ u)⁻¹ * φ (t * s i ^ 2)) (by simp),
    fun c hc => ⟨ha (Finsupp.support_mapRange hc), hu' _⟩, ?_⟩
  rw [Finsupp.sum_mapRange_index (by simp)]
  ext j j' z
  convert congr((φ u)⁻¹ * φ (($hsum j' j).coeff z⁻¹)) using 1
  · simp [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_apply, hR, Finset.mul_sum, mul_assoc,
      mul_inv_cancel_left₀ hs]
  · by_cases h : l = j <;> by_cases h' : l' = j' <;> simp [h, h', Finsupp.single_apply, apply_ite φ, hu]

theorem eventually_isIrreducibleCharacter (h : Setting ρ Φ)
    {θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)} (hθ : IsOpen (θ.ker : Set Φ.kernel))
    (hspan : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤) {s : Set Φ.group} (hs : s ∈ large p Φ.group) :
    ∃ C : Subgroup Φ.group, C.Normal ∧ IsClosed (C : Set Φ.group) ∧ (C : Set Φ.group) ∈ large p Φ.group ∧
      (C : Set Φ.group) ⊆ s ∧ C ≤ fixer θ ∧
      (∀ χ : Φ.kernel →* PadicAlgCl p, IsOpen (χ.ker : Set Φ.kernel) → C ≤ fixer χ) ∧
      ∀ᶠ χ : Φ.kernel →* PadicAlgCl p in Filter.cofinite, IsOpen (χ.ker : Set Φ.kernel) →
        IsIrreducibleCharacter C ((2 * g - 2) * n) (memberTrace (homologyTrace p) (twistBy χ θ) 1) := by
  obtain ⟨N, _, hN, hNθ⟩ := exists_normal_le hθ
  obtain ⟨σ, rfl⟩ : ∃ σ : _ →* _, σ.comp (QuotientGroup.mk' (N.subgroupOf Φ.kernel)) = θ :=
    ⟨QuotientGroup.lift _ θ hNθ, rfl⟩
  obtain ⟨C, h₁, h₂, hC, hCs, hle⟩ := exists_subgroup_le_fixer h (d := QuotientGroup.mk' (N.subgroupOf Φ.kernel))
    (by rw [QuotientGroup.ker_mk']; exact hN.isOpen) hs
  refine ⟨C, h₁, h₂, hC, hCs, fun c hc x => congrArg σ ((hle hc).2 x), fun χ hχ c hc => fixer_layer_le hχ (hle hc).1, ?_⟩
  filter_upwards [spanStep h N hN C hC] with χ hR hχ
  obtain ⟨R, -, hR, htrace⟩ := hR hχ
  let e := (Matrix.compAlgEquiv (Fin (2 * g - 2)) (Fin n) 𝕜 𝕜).trans (Matrix.reindexAlgEquiv 𝕜 𝕜 finProdFinEquiv)
  let f := e.toAlgHom.comp (lift 𝕜 _ _ σ).mapMatrix
  have hσ : Surjective (lift 𝕜 _ _ σ).toLinearMap := LinearMap.range_eq_top.1 <| top_unique <|
    hspan.ge.trans (span_le.2 (Set.range_subset_iff.2 fun x => ⟨_, lift_of σ _⟩))
  have hf : Surjective f := e.surjective.comp hσ.comp_left.comp_left
  let r : C →* _ := (f.toMonoidHom.comp R).comp (Subgroup.inclusion (hle.trans (inf_le_inf_right _ (fixer_layer_le hχ))))
  have hr : span 𝕜 (Set.range r) = ⊤ := by
    suffices (span 𝕜 (Set.range r)).comap f.toLinearMap = ⊤ from eq_top_iff'.2 (hf.forall.2 (eq_top_iff'.1 this))
    refine (eq_top_iff_forall_basis_mem ((basis _ 𝕜).matrix _ _)).2 fun ⟨i, j, y⟩ => ?_
    obtain ⟨a, ha, hsum⟩ := hR i j y
    rw [Module.Basis.matrix_apply, basis_apply, ← of_apply, ← hsum]
    exact sum_mem fun c hc => smul_mem _ _ (subset_span (s := Set.range r) ⟨⟨c, (ha c hc).1⟩, rfl⟩)
  have hft (X) : (lift 𝕜 _ _ σ X.trace).trace = (f X).trace := by
    rw [Matrix.trace.eq_1 X, map_sum, Matrix.trace_sum, Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp [f, e, Matrix.trace, -finProdFinEquiv_symm_apply]
  have ht (c : C) := (htrace n σ ⟨c, fixer_layer_le hχ (hle c.2).1, (hle c.2).2⟩).symm.trans (hft _)
  have hc (X) : Continuous fun c => (r c * X).trace := by
    induction (hr.ge trivial : X ∈ _) using span_induction with
    | mem _ hX =>
      obtain ⟨c', rfl⟩ := hX
      exact (((isIntegralOn_homologyTrace h).continuous_memberTrace (isOpen_ker_twistBy hχ hθ) 1).comp
        (continuous_subtype_val.mul_const c'.1)).congr fun c => (ht (c * c')).trans (congrArg _ (map_mul r c c'))
    | zero => simpa using continuous_const
    | add _ _ _ _ hX hY => simpa [mul_add] using hX.fun_add hY
    | smul a _ _ hX => simpa using hX.const_mul a
  exact ⟨⟨r, continuous_matrix fun i j => by simpa [Matrix.trace_mul_single] using hc (.single j i 1)⟩, hr, ht⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
