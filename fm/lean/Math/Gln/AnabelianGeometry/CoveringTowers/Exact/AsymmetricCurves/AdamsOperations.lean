import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Asymmetry
import Gln.AnabelianGeometry.CoveringTowers.First.Points

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve

open Function PowerSeries First IsFree
open Iwasawa (of proj)

variable {p : ℕ} [Fact p.Prime]

namespace Adams

theorem finite_of_apply_eq {F ι : Type} [Field F] {σ : ι → F⟦X⟧ →ₐ[F] F⟦X⟧} (hσ : Injective σ) {d : ℕ}
    {u : F⟦X⟧} (hd : d ≠ 0) (hu : constantCoeff u ≠ 0) (h : ∀ i, σ i (X ^ d * u) = X ^ d * u) : Finite ι := by
  refine LinearIndependent.finite (R := F⟦X⟧) (f := fun i (k : Fin d) => σ i (X ^ k.1)) <|
    linearIndependent_iff'.2 fun s c hc => linearIndependent_iff'.1
      ((linearIndependent_monoidHom F⟦X⟧ F⟦X⟧).comp (fun i => (σ i : F⟦X⟧ →* F⟦X⟧))
        (AlgHom.coe_monoidHom_injective.comp hσ)) s c (funext fun f => ?_)
  obtain ⟨L, hL⟩ : ∃ L : F⟦X⟧ →ₗ[F] F⟦X⟧, ∀ f, L f = ∑ i ∈ s, c i * σ i f :=
    ⟨∑ i ∈ s, c i • (σ i).toLinearMap, by simp⟩
  have low (k) (hk : k ∈ Finset.range d) : L (X ^ k) = 0 := by
    simpa [hL] using congrFun hc ⟨k, Finset.mem_range.1 hk⟩
  suffices ∀ n f, X ^ n ∣ L f by simpa [hL] using eq_zero_of_forall_X_pow_dvd (this · f)
  refine Nat.rec (by simp) fun n ih f => ?_
  obtain ⟨f', hf⟩ : X ^ d * u ∣ f - ∑ k ∈ .range d, coeff k f • X ^ k :=
    (isUnit_iff_constantCoeff.2 hu.isUnit).mul_right_dvd.2 (X_pow_dvd_iff.2 fun k hk => by simp [coeff_X_pow, hk])
  rw [sub_eq_iff_eq_add.1 hf, map_add, map_sum, Finset.sum_eq_zero fun k hk => by rw [map_smul, low k hk, smul_zero],
    add_zero, pow_succ']
  simpa only [hL, map_mul _ (X ^ d * u), h, Finset.mul_sum, mul_left_comm (X ^ d * u)] using
    mul_dvd_mul ((dvd_pow_self X hd).mul_right u) (ih f')

theorem exists_operation (m : ℤ_[p]) : ∃ σ : (ZMod p)⟦X⟧ →ₐ[ZMod p] (ZMod p)⟦X⟧,
    ∀ a, σ (lineReduction p a) = lineReduction p (Iwasawa.map p (powerMap m) a) := by
  let σ := (lineReduction p).liftOfSurjective (isBasis_padicInt p).reduction_surjective
    ⟨point (powerMap m), (isBasis_padicInt p).ker_reduction.trans_le
      ((Ideal.span_singleton_le_iff_mem _).2 (point_p _))⟩
  exact ⟨⟨σ, RingHom.congr_fun (RingHom.ext_zmod (σ.comp (algebraMap _ _)) _)⟩,
    fun a => RingHom.liftOfRightInverse_comp_apply (lineReduction p) ..⟩

def operation (m : ℤ_[p]) : (ZMod p)⟦X⟧ →ₐ[ZMod p] (ZMod p)⟦X⟧ := (exists_operation m).choose

theorem operation_lineReduction (m : ℤ_[p]) (a) :
    operation m (lineReduction p a) = lineReduction p (Iwasawa.map p (powerMap m) a) :=
  (exists_operation m).choose_spec a

theorem operation_point {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T]
    (ξ : T →ₜ* Multiplicative ℤ_[p]) (m : ℤ_[p]) (a : Iwasawa p T) :
    operation m (point ξ a) = point ξ (Iwasawa.map p (powerMap m) a) := by
  rw [point_map, show ξ.comp (powerMap m) = (powerMap m).comp ξ from ContinuousMonoidHom.ext (map_powerMap ξ m),
    ← point_map]
  exact operation_lineReduction m _

theorem operation_pow (m : ℤ_[p]) (n : ℕ) (f : (ZMod p)⟦X⟧) : operation (m ^ n) f = (operation m)^[n] f := by
  obtain ⟨a, rfl⟩ : ∃ a, lineReduction p a = f := (isBasis_padicInt p).reduction_surjective f
  induction n with
  | zero => rw [pow_zero, operation_lineReduction, Iwasawa.map_eq_self powerMap_one]; rfl
  | succ n ih =>
    simp only [iterate_succ_apply', ← ih, operation_lineReduction, Iwasawa.map_map, pow_succ']
    congr 3
    exact ContinuousMonoidHom.ext (powerMap_mul _ _)

theorem operation_X (m : ℤ_[p]) : operation m X = lineReduction p (of p (powerMap m (.ofAdd 1))) - 1 := by
  rw [← Iwasawa.map_of, ← operation_lineReduction, lineReduction_of_one, map_add, map_one, add_sub_cancel_left]

theorem exists_operation_X (m : ℤ_[p]) : ∃ c, operation m X = X * c ∧ constantCoeff c = m.toZMod := by
  have : (powerMap m (Multiplicative.ofAdd (1 : ℤ_[p]))).toAdd = m :=
    (toAdd_map_powerMap (.id (Multiplicative ℤ_[p])) m _).trans (mul_one m)
  simpa only [operation_X, map_sub, map_one, point_of, this] using
    exists_point_of_sub_one (powerMap m) (Multiplicative.ofAdd (1 : ℤ_[p]))

theorem operation_injective : Injective (operation (p := p)) := fun m n h => by
  by_contra hne
  obtain ⟨c, hc, hc'⟩ := exists_operation_X (PadicInt.unitCoeff (sub_ne_zero.2 hne)).1
  have : lineReduction p (of p (powerMap (m - n) (.ofAdd 1))) = 1 := by
    have := congr($h X)
    rw [operation_X, operation_X, sub_left_inj] at this
    rw [powerMap_sub, div_eq_mul_inv, map_mul, map_mul, this, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  have _ : CharP (ZMod p)⟦X⟧ p := charP_of_injective_ringHom C_injective p
  rw [PadicInt.unitCoeff_spec (sub_ne_zero.2 hne), powerMap_mul, ← Nat.cast_pow, powerMap_natCast, map_pow, map_pow,
    map_pow, ← sub_eq_zero, ← one_pow (M := (ZMod p)⟦X⟧) (p ^ (m - n).valuation), ← sub_pow_char_pow,
    ← operation_X, hc] at this
  rw [(mul_eq_zero.1 (eq_zero_of_pow_eq_zero this)).resolve_left X_ne_zero, map_zero] at hc'
  exact ((Units.isUnit _).map _).ne_zero hc'.symm

variable {m : ℤ_[p]} {d : ℕ} {u : (ZMod p)⟦X⟧}

theorem toZMod_pow_eq_one (hu : constantCoeff u ≠ 0) (h : operation m (X ^ d * u) = X ^ d * u) :
    m.toZMod ^ d = 1 := by
  obtain ⟨c, hc, hc'⟩ := exists_operation_X m
  have : constantCoeff (operation m u) = constantCoeff u := by
    conv_lhs => rw [eq_X_mul_shift_add_const u, map_add, map_mul, hc, C_eq_algebraMap, AlgHom.commutes]
    simp
  rw [map_mul, map_pow, hc, mul_pow, mul_assoc] at h
  simpa [this, hc', hu] using congrArg constantCoeff (X_pow_mul_cancel h)

theorem eq_one (hp : p ≠ 2) (hm : m.toZMod = 1) (hd : d ≠ 0) (hu : constantCoeff u ≠ 0)
    (h : operation m (X ^ d * u) = X ^ d * u) : m = 1 := by
  by_contra hne
  have dvd (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ x.toZMod = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have key := emultiplicity_pow_prime_pow_sub_pow_prime_pow (x := m) (y := 1) PadicInt.prime_p
    (Nat.Prime.odd_of_ne_two Fact.out hp) (by simp [dvd, hm]) (by simp [dvd, hm])
  simp only [one_pow, (FiniteMultiplicity.of_prime_left PadicInt.prime_p (sub_ne_zero.2 hne)).emultiplicity_eq_multiplicity]
    at key
  refine (finite_of_apply_eq (σ := fun k : ℕ => operation (m ^ p ^ k)) (fun k l e => ?_) hd hu
    fun k => (operation_pow ..).trans (iterate_fixed h _)).false
  have := key k
  rw [operation_injective e, key] at this
  norm_cast at this
  omega

theorem dvd_map_sub {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [IsFree p T] {m : ℤ_[p]ˣ}
    {a : Iwasawa p T} (h : ∀ V : OpenNormalSubgroup T, ∃ (W : OpenNormalSubgroup T) (j : ℕ),
      W.toSubgroup ≤ V.toSubgroup ∧ (W.toSubgroup.index : ℤ_[p]) ∣ j - m ∧
        ∀ t, (p : ℤ_[p]) ∣ (proj p W (of p (t ^ j) * a)).coeff 1 - (proj p W (of p t * a)).coeff 1) :
    (p : Iwasawa p T) ∣ Iwasawa.map p (powerMap m.1) a - a := by
  refine (Iwasawa.Rigidity.isClosed_dvd (d := (p : Iwasawa p T)) continuous_id).closure_subset
    (mem_closure_iff_nhds.2 fun s hs => ?_)
  obtain ⟨V, hV⟩ := Iwasawa.exists_fibre_subset hs
  obtain ⟨W, j, hW, ⟨k, hk⟩, h⟩ := h V
  suffices ∀ x, (p : ℤ_[p]) ∣ (proj p W (Iwasawa.map p (powerMap m.1) a - a)).coeff x by
    obtain ⟨b, hb⟩ := Iwasawa.exists_proj_eq_smul this
    exact ⟨_, hV _ (Iwasawa.proj_eq_of_le hW hb.symm), b, by simp [Algebra.smul_def]⟩
  refine inv_surjective.forall.2 <| QuotientGroup.forall_mk.2 <| (isPowerMap m.1).bijective.2.forall.2 fun t => ?_
  have : ((t ^ j : T) : T ⧸ W.toSubgroup) = (powerMap m.1 t : T) := by
    rw [QuotientGroup.eq_iff_div_mem, ← powerMap_natCast (p := p), ← powerMap_sub, hk, powerMap_mul, powerMap_natCast]
    exact W.toSubgroup.pow_index_mem _
  specialize h t
  rw [← Image.coeff_one_map_powerMap W m (of p t * a), map_mul, Iwasawa.proj_of, this, dvd_sub_comm] at h
  simpa using h

end Adams

variable {g : ℕ} {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {Φ : Extension (SurfaceGroup p g) G}

theorem isAsymmetric_of_dvd_trace (h : Φ.LiesOver ρ) (M : Model Φ)
    (H : ∀ m : ℤ_[p]ˣ, (∀ c ∈ commutator (torelli Φ), (p : Iwasawa p (Layer Φ.kernel)) ∣
      Iwasawa.map p (powerMap m.1) (M.complex.trace (M.magnus c)) - M.complex.trace (M.magnus c)) → m = 1) :
    Φ.IsAsymmetric ρ := fun m hm => by
  contrapose! hm
  refine H m fun c hc => Adams.dvd_map_sub fun V => ?_
  have hn : c.1 ∈ derived (ρ.hom.comp Φ.proj).toMonoidHom.ker 1 := torelli_eq_ker h ▸
    Subgroup.le_topologicalClosure _ ((torelli Φ).map_subtype_commutator.le ⟨c, hc, rfl⟩)
  let U := V.toSubgroup.comap (Layer.mk Φ.kernel).toMonoidHom
  let N := (U.map Φ.kernel.subtype).normalCore
  have hN : IsOpenIn N Φ.kernel :=
    (IsOpenIn.map_subtype (W := U) (V.isOpen.preimage (Layer.mk Φ.kernel).continuous)).normalCore
  have hd : derived Φ.kernel 1 ≤ N := Subgroup.normal_le_normalCore.2 fun x hx =>
    ⟨⟨x, derived_kernel_le Φ 1 hx⟩, Subgroup.ker_le_comap _ _ (Layer.mk_eq_one_iff.2 hx), rfl⟩
  let W : OpenNormalSubgroup (Layer Φ.kernel) := ⟨⟨(N.subgroupOf Φ.kernel).map (Layer.mk Φ.kernel).toMonoidHom,
    QuotientGroup.isOpenMap_coe (G := Φ.kernel) _ hN.isOpen⟩, inferInstance⟩
  have hW : W.toSubgroup.comap (Layer.mk Φ.kernel).toMonoidHom = N.subgroupOf Φ.kernel :=
    Subgroup.comap_map_eq_self fun y hy => hd (Layer.mk_eq_one_iff.1 hy)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (N.relIndex Φ.kernel : ℤ_[p]) ∣ j - m := by
    obtain ⟨l, hl⟩ : ∃ l, N.relIndex Φ.kernel = p ^ l := IsProP.exists_index_eq p hN.isOpen
    rw [hl, Nat.cast_pow]
    exact ⟨_, dvd_sub_comm.1 (Ideal.mem_span_singleton.1 (PadicInt.appr_spec _ _))⟩
  refine ⟨W, j, Subgroup.map_le_iff_le_comap.2 fun x hx =>
    (Subgroup.mem_map_iff_mem Φ.kernel.subtype_injective).1 (Subgroup.normalCore_le _ hx), ?_,
    (Layer.mk_surjective _).forall.2 fun x => ?_⟩
  · rwa [Subgroup.relIndex, ← hW, Subgroup.index_comap_of_surjective _ (Layer.mk_surjective _)] at hj
  have hnorm := hm N j inferInstance hN hd hj x x.2 c hn
  have key (y : Φ.kernel) := Image.homologyTrace_sub_eq M hN hW (⟨y, kernel_le_torelli Φ y.2⟩ * c)
  simp only [map_mul M.magnus, M.magnus_kernel, ← Algebra.smul_def, M.complex.trace.map_smul, smul_eq_mul,
    Subgroup.coe_mul, homologyTrace_mul_of_mem (SetLike.coe_mem _), map_mul (Iwasawa.eval p 1 _), Iwasawa.eval_of,
    MonoidHom.one_apply, one_mul, sub_eq_iff_eq_add] at key
  rw [← Subgroup.coe_pow, key, key, add_sub_add_left_eq_sub, ← mul_sub, ← map_sub, map_pow (Layer.mk _),
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (hN.relIndex_ne_zero Φ.isClosed_kernel)),
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p], norm_algebraMap'] at hnorm
  exact (PadicInt.norm_lt_one_iff_dvd _).1 ((PadicInt.norm_le_one _).lt_of_ne hnorm)

theorem isAsymmetric_of_leading_trace (h : Φ.LiesOver ρ) (M : Model Φ) (hp : p ≠ 2)
    (ξ : Layer Φ.kernel →ₜ* Multiplicative ℤ_[p])
    (H : ∀ μ : ZMod p, μ ≠ 0 → μ ≠ 1 → ∃ (d : ℕ) (u : (ZMod p)⟦X⟧), μ ^ d ≠ 1 ∧ constantCoeff u ≠ 0 ∧
      X ^ d * u ∈ Submodule.span (ZMod p)
        ((fun c => First.point ξ (M.complex.trace (M.magnus c))) '' commutator (torelli Φ))) :
    Φ.IsAsymmetric ρ := isAsymmetric_of_dvd_trace h M fun m hm => by
  have fixed := LinearMap.eqOn_span' (f := (Adams.operation m.1).toLinearMap) (g := .id)
    (s := (fun c => point ξ (M.complex.trace (M.magnus c))) '' commutator (torelli Φ)) <|
    Set.forall_mem_image.2 fun c hc => (Adams.operation_point ..).trans <| by
      simpa only [point_p, zero_dvd_iff, map_sub, sub_eq_zero, LinearMap.id_apply] using map_dvd (point ξ) (hm c hc)
  obtain ⟨d, u, hd, hu, mem⟩ := H (-1) (by simp) (Ring.neg_one_ne_one_of_char_ne_two (by rwa [ZMod.ringChar_zmod_n]))
  refine Units.ext (Adams.eq_one hp (by_contra fun h1 => ?_) (fun h0 => hd (by rw [h0, pow_zero])) hu (fixed mem))
  obtain ⟨d, u, hd, hu, mem⟩ := H _ (m.isUnit.map _).ne_zero h1
  exact hd (Adams.toZMod_pow_eq_one hu (fixed mem))

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve
