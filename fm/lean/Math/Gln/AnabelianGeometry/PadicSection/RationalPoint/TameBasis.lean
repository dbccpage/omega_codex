import Gln.AnabelianGeometry.PadicSection.RationalPoint.TameDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Tame
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SenTheoryCharts Filter Topology Matrix

section Representatives
variable {G V ι : Type} [Group G] [AddCommMonoid V] {K H : Subgroup G} {r : ι → G}

theorem exists_representatives (K H : Subgroup G) [H.FiniteIndex] :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → G), IsCosetRepresentativeSystem₂ K H r ∧ Nat.card ι = H.relIndex K :=
  ⟨_, Fintype.ofFinite _, _, isCosetRepresentativeSystem_out K H, rfl⟩

theorem eq_of_inv_mul_mem (hr : IsCosetRepresentativeSystem₂ K H r) {i j : ι} (h : (r i)⁻¹ * r j ∈ H) : i = j :=
  (hr.2 _ (hr.1 j)).unique h (by simp)

variable [Fintype ι]

theorem sum_representatives_congr (hr : IsCosetRepresentativeSystem₂ K H r) {F : G → V}
    (hF : ∀ τ ∈ K, ∀ σ ∈ K, σ ∈ H → F (τ * σ) = F τ) {r' : ι → G} (hK : ∀ i, r' i ∈ K)
    (hr' : ∀ i j, (r' i)⁻¹ * r' j ∈ H → i = j) : ∑ i, F (r' i) = ∑ i, F (r i) := by
  choose e he using fun i => (hr.2 _ (hK i)).exists
  have : Function.Injective e := fun i j h => hr' i j (by
    simpa [h, mul_assoc] using H.mul_mem (H.inv_mem (he i)) (he j))
  refine Fintype.sum_bijective e this.bijective_of_finite _ _ fun i => ?_
  simpa using hF _ (hr.1 (e i)) _ (K.mul_mem (K.inv_mem (hr.1 _)) (hK i)) (he i)

end Representatives

section Field
variable {G C ι κ : Type} [Group G] [Field C] [MulSemiringAction G C] [Fintype ι] [Fintype κ]
  {K U H : Subgroup G} {r : κ → G} {x y : ι → C}

structure IsDualPair (U H : Subgroup G) (x y : ι → C) : Prop where
  left : ∀ i, ∀ σ ∈ H, σ • x i = x i
  right : ∀ i, ∀ σ ∈ H, σ • y i = y i
  sum_eq_one : ∑ i, x i * y i = 1
  sum_eq_zero : ∀ τ ∈ U, τ ∉ H → ∑ i, x i * τ • y i = 0

theorem IsDualPair.descent (h : IsDualPair U H x y) (hKU : K ≤ U) (hr : IsCosetRepresentativeSystem₂ K H r) {V : Type}
    [AddCommGroup V] [Module C V] (a : G → V →+ V) (hs : ∀ σ (c : C) v, a σ (c • v) = (σ • c) • a σ v)
    (hm : ∀ σ ∈ K, ∀ τ ∈ K, ∀ v, a (σ * τ) v = a σ (a τ v)) {v : V}
    (hv : ∀ σ ∈ K, σ ∈ H → a σ v = v) :
    ∑ i, x i • ∑ j, a (r j) (y i • v) = v ∧
      ∀ i, ∀ σ ∈ K, a σ (∑ j, a (r j) (y i • v)) = ∑ j, a (r j) (y i • v) := by
  refine ⟨?_, fun i σ hσ => ?_⟩
  · obtain ⟨j, hj, hu⟩ := hr.2 1 K.one_mem
    simp only [mul_one, inv_mem_iff] at hj hu
    simp only [hs, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Fintype.sum_eq_single j fun k hk => by
      rw [← Finset.sum_smul, h.sum_eq_zero _ (hKU (hr.1 k)) (mt (hu k) hk), zero_smul]]
    simp only [h.right _ _ hj, ← Finset.sum_smul, h.sum_eq_one, one_smul, hv _ (hr.1 j) hj]
  · simp only [map_sum, ← hm σ hσ _ (hr.1 _)]
    refine sum_representatives_congr hr (F := fun τ => a τ (y i • v)) (fun τ hτ s hK hH => ?_)
      (fun j => K.mul_mem hσ (hr.1 j)) fun j k e => eq_of_inv_mul_mem hr (by simpa [mul_assoc] using e)
    simp only [hm τ hτ s hK, hs s, h.right i s hH, hv s hK hH]

theorem IsDualPair.coordinates (h : IsDualPair U H x y) (hKU : K ≤ U) (hr : IsCosetRepresentativeSystem₂ K H r) {f : C}
    (hf : ∀ σ ∈ K, σ ∈ H → σ • f = f) :
    ∑ i, x i * ∑ j, r j • (y i * f) = f ∧
      ∀ i, ∀ σ ∈ K, σ • ∑ j, r j • (y i * f) = ∑ j, r j • (y i * f) :=
  h.descent hKU hr (DistribSMul.toAddMonoidHom C) smul_mul' (fun σ _ τ _ => mul_smul σ τ) hf

variable [DecidableEq κ]

theorem exists_isDualPair_of_det (hHU : H ≤ U) (hr : IsCosetRepresentativeSystem₂ U H r) {x : κ → C}
    (hx : ∀ i, ∀ σ ∈ H, σ • x i = x i) (hd : (of fun i j => r j • x i).det ≠ 0) :
    ∃ y, IsDualPair U H x y := by
  classical
  have hu := (isUnit_iff_isUnit_det _).2 hd.isUnit
  obtain ⟨y, hy⟩ := vecMul_surjective_iff_isUnit.2 hu fun j => if r j ∈ H then 1 else 0
  have key : ∀ τ ∈ U, ∑ i, y i * τ • x i = if τ ∈ H then 1 else 0 := fun τ hτ => by
    obtain ⟨j, hj, -⟩ := hr.2 τ hτ
    rw [← mul_inv_cancel_left (r j) τ]
    simp only [mul_smul (r j), hx _ _ hj, H.mul_mem_cancel_right hj]
    exact congrFun hy j
  refine ⟨y, hx, fun i σ hσ => ?_, by simpa [mul_comm] using key 1 U.one_mem, fun τ hτ hH => ?_⟩
  · refine congrFun (vecMul_injective_iff_isUnit.2 hu (a₁ := fun i => σ • y i) (a₂ := y) ?_) i
    refine Eq.trans (funext fun j => ?_) hy.symm
    have := congrArg (σ • ·) (key (σ⁻¹ * r j) (U.mul_mem (U.inv_mem (hHU hσ)) (hr.1 j)))
    simpa [Finset.smul_sum, smul_mul', mul_smul, H.mul_mem_cancel_left (H.inv_mem hσ), vecMul,
      dotProduct] using this
  · simpa [Finset.smul_sum, smul_mul', hH, mul_comm] using congrArg (τ • ·) (key τ⁻¹ (U.inv_mem hτ))

theorem exists_det_ne_zero (hr : IsCosetRepresentativeSystem₂ U H r)
    (hH : ∀ τ : G, (∀ x : C, (∀ σ ∈ H, σ • x = x) → τ • x = x) → τ ∈ H) :
    ∃ x : κ → C, (∀ i, ∀ σ ∈ H, σ • x i = x i) ∧ (of fun i j => r j • x i).det ≠ 0 := by
  let L := FixedPoints.subfield H C
  let e (j : κ) : L →* C := (MulDistribMulAction.toMonoidHom C (r j)).comp L.subtype.toMonoidHom
  have he : Function.Injective e := fun i j h => eq_of_inv_mul_mem hr <| hH _ fun x hx => by
    rw [mul_smul, inv_smul_eq_iff]
    exact (DFunLike.congr_fun h ⟨x, fun σ => hx σ σ.2⟩).symm
  have hs := (span_flip_eq_top_iff_linearIndependent.2
    ((linearIndependent_monoidHom L C).comp e he)).ge
  let b := Module.Basis.ofSpan hs
  let k := (Pi.basisFun C κ).indexEquiv b
  choose x hx using fun i => Module.Basis.ofSpan_subset hs ⟨k i, rfl⟩
  refine ⟨fun i => x i, fun i σ hσ => (x i).2 ⟨σ, hσ⟩, IsUnit.ne_zero ?_⟩
  rw [← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit]
  have : (of fun i j => r j • (x i).1).row = b ∘ k := funext hx
  exact this ▸ b.linearIndependent.comp k k.injective

end Field

section Norm
variable {G C ι : Type} [Group G] [NormedField C] [MulSemiringAction G C] [Fintype ι]
  {U H : Subgroup G}

theorem exists_isDualPair [H.FiniteIndex] (hHU : H ≤ U) (iso : ∀ (σ : G) (x : C), ‖σ • x‖ = ‖x‖)
    (hH : ∀ τ : G, (∀ x : C, (∀ σ ∈ H, σ • x = x) → τ • x = x) → τ ∈ H) {π : C} (hπ : 1 < ‖π‖)
    (fπ : ∀ σ : G, σ • π = π) : ∃ (ι : Type) (_ : Fintype ι) (x y : ι → C), IsDualPair U H x y ∧
      (‖(H.relIndex U : C)‖ = 1 → ∀ i, ‖x i‖ ≤ 1 ∧ ‖y i‖ ≤ ‖π‖) := by
  classical
  obtain ⟨κ, _, r, hr, hκ⟩ := exists_representatives U H
  have π0 : 0 < ‖π‖ := one_pos.trans hπ
  let B := {z : C // (∀ σ ∈ H, σ • z = z) ∧ ‖z‖ ≤ 1}
  let D (x : κ → B) : Matrix κ κ C := of fun i j => r j • (x i).1
  have bdd : BddAbove (Set.range fun x => ‖(D x).det‖) := ⟨_, Set.forall_mem_range.2 fun x =>
    det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : C → ℝ)) (A := D x) (x := 1)
      fun i j => (iso _ _).trans_le (x i).2.2⟩
  obtain ⟨x₀, h₀⟩ : ∃ x, (D x).det ≠ 0 := by
    obtain ⟨x, hx, hd⟩ := exists_det_ne_zero hr hH
    choose m hm using fun i => pow_unbounded_of_one_lt ‖x i‖ hπ
    refine ⟨fun i => ⟨(π ^ m i)⁻¹ * x i, fun σ hσ => by simp [smul_mul', fπ, hx i σ hσ], ?_⟩, ?_⟩
    · rw [norm_mul, norm_inv, norm_pow]
      exact inv_mul_le_one_of_le₀ (hm i).le (by positivity)
    · have := det_mul_column (fun i => (π ^ m i)⁻¹) (of fun i j => r j • x i)
      simp only [of_apply] at this
      simp only [D, smul_mul', smul_inv'', smul_pow', fπ, this]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => by simp [norm_pos_iff.1 π0]) hd
  have : Nonempty (κ → B) := ⟨x₀⟩
  have pos := (norm_pos_iff.2 h₀).trans_le (le_ciSup bdd x₀)
  obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (div_lt_self pos hπ)
  obtain ⟨y, h⟩ := exists_isDualPair_of_det hHU hr (fun i => (x i).2.1)
    (norm_pos_iff.1 ((div_pos pos π0).trans hx))
  refine ⟨κ, inferInstance, _, y, h, fun he i => ⟨(x i).2.2, le_of_not_gt fun hy => ?_⟩⟩
  have y0 := π0.trans hy
  let z : B := ⟨(y i)⁻¹ * π, fun σ hσ => by simp [smul_mul', fπ, h.right i σ hσ], by
    rw [norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ hy.le y0.le⟩
  obtain ⟨hz, hc⟩ := h.coordinates le_rfl hr fun σ _ => z.2.1 σ
  have e : D (Function.update x i z) = (D x).updateRow i (∑ k, (∑ j, r j • (y k * z.1)) • D x k) := by
    ext k j
    by_cases hk : k = i
    · simp only [D, hk, of_apply, Function.update_self, updateRow_self, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [← hz, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_mul', hc l _ (hr.1 j), mul_comm]
    · simp [D, hk]
  have hle := le_ciSup bdd (Function.update x i z)
  rw [e, det_updateRow_sum, show y i * z.1 = π from mul_inv_cancel_left₀ (norm_pos_iff.1 y0) π] at hle
  simp only [fπ, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hκ, nsmul_eq_mul,
    smul_eq_mul, norm_mul, he, one_mul] at hle
  exact hle.not_gt ((div_lt_iff₀' π0).1 hx)

theorem IsDualPair.tateBound [IsUltrametricDist C] [H.FiniteIndex] {x y : ι → C}
    (h : IsDualPair U H x y) (hHU : H ≤ U) (iso : ∀ (σ : G) (x : C), ‖σ • x‖ = ‖x‖) {c M : ℝ}
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hb : ∀ i, ‖x i‖ ≤ 1 ∧ ‖y i‖ ≤ c) {N : Subgroup G} [hN : N.Normal]
    {g : G} (hg : g ∈ H) (hs : KernelImageSplittingBound nb g (FixedElements₂ (U ⊓ N) (Set.univ : Set C)) M) :
    KernelImageSplittingBound nb g (FixedElements₂ (H ⊓ N) (Set.univ : Set C)) (c * M) := by
  obtain ⟨κ, _, r, hr, -⟩ := exists_representatives (U ⊓ N) H
  let T (i : ι) (f : C) := ∑ j, r j • (y i * f)
  have hT : ∀ f ∈ FixedElements₂ (H ⊓ N) (Set.univ : Set C), ∑ i, x i * T i f = f ∧
      ∀ i, ∀ σ ∈ U ⊓ N, σ • T i f = T i f := fun f hf =>
    h.coordinates inf_le_left hr fun σ hσ hH => hf.2 σ ⟨hH, hσ.2⟩
  have act : ∀ σ ∈ H, ∀ a : ι → C, σ • ∑ i, x i * a i = ∑ i, x i * σ • a i := fun σ hσ a => by
    simp only [Finset.smul_sum, smul_mul', h.left _ σ hσ]
  refine ⟨fun f hf R (hR : ‖f‖ ≤ R) => ?_, fun f hf e => ?_⟩
  · have R0 := (norm_nonneg f).trans hR
    choose a ha b hb' ga e na nb' using fun i => hs.1 (T i f) ⟨trivial, (hT f hf).2 i⟩ (c * R)
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => by
        rw [iso]; exact norm_mul_le_of_le (hb i).2 hR)
    have mem (a : ι → C) (ha : ∀ i, a i ∈ FixedElements₂ (U ⊓ N) (Set.univ : Set C)) :
        ∑ i, x i * a i ∈ FixedElements₂ (H ⊓ N) (Set.univ : Set C) := ⟨trivial, fun σ hσ => by
      simp only [act σ hσ.1, (ha _).2 σ ⟨hHU hσ.1, hσ.2⟩]⟩
    have le (a : ι → C) (ha : ∀ i, ‖a i‖ ≤ M * (c * R)) : ‖∑ i, x i * a i‖ ≤ c * M * R :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ =>
        (norm_mul_le_of_le (hb i).1 (ha i)).trans_eq (by ring)
    refine ⟨_, mem a ha, _, mem b hb', by simp only [act g hg, ga], (hT f hf).1.symm.trans ?_,
      le a na, le b nb'⟩
    simp only [e, act g hg, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  · have conj {K : Subgroup G} (hg : g ∈ K) {σ : G} (hσ : σ ∈ K ⊓ N) : g⁻¹ * σ * g ∈ K ⊓ N :=
      ⟨K.mul_mem (K.mul_mem (K.inv_mem hg) hσ.1) hg, hN.conj_mem' σ hσ.2 g⟩
    have comm (i : ι) (f : C) (hf : ∀ σ ∈ H ⊓ N, σ • f = f) : g • T i f = T i (g • f) := by
      have := sum_representatives_congr hr (F := fun τ => τ • (y i * f))
        (fun τ _ σ hσ hH => by simp only [mul_smul, smul_mul' σ, h.right i σ hH, hf σ ⟨hH, hσ.2⟩])
        (fun j => conj (hHU hg) (hr.1 j)) fun j k e => eq_of_inv_mul_mem hr (by
          simpa [mul_assoc] using H.mul_mem (H.mul_mem hg e) (H.inv_mem hg))
      simp only [T, ← this, Finset.smul_sum, mul_smul, smul_inv_smul, smul_mul' g, h.right i g hg]
    have hgf : ∀ σ ∈ H ⊓ N, σ • g • f = g • f := fun σ hσ => by
      simpa only [mul_smul, inv_smul_eq_iff] using hf.2 _ (conj hg hσ)
    have sub (i : ι) (a b : C) : T i a - T i b = T i (a - b) := by
      simp only [T, mul_sub, smul_sub, Finset.sum_sub_distrib]
    have fix (i : ι) : g • T i f = T i f := hs.2 _ ⟨trivial, (hT f hf).2 i⟩ <| by
      rw [smul_sub, comm i f hf.2, comm i _ hgf, sub, sub, ← smul_sub, e]
    rw [← (hT f hf).1]
    simp only [act g hg, fix]

theorem tateBound_congr {A : Type} [Group A] {χ : G →* A} {g g' : G} (hg : g ∈ U) (hg' : g' ∈ U)
    (e : χ g' = χ g) {M : ℝ} (h : KernelImageSplittingBound nb g (FixedElements₂ (U ⊓ χ.ker) (Set.univ : Set C)) M) :
    KernelImageSplittingBound nb g' (FixedElements₂ (U ⊓ χ.ker) (Set.univ : Set C)) M := by
  have same : ∀ f ∈ FixedElements₂ (U ⊓ χ.ker) (Set.univ : Set C), ∀ σ ∈ U, ∀ τ ∈ U, χ σ = χ τ →
      σ • f = τ • f := fun f hf σ hσ τ hτ e => by
    rw [← inv_smul_eq_iff, ← mul_smul]
    exact hf.2 _ ⟨U.mul_mem (U.inv_mem hτ) hσ, χ.eq_iff.1 e⟩
  refine ⟨fun f hf R hR => ?_, fun f hf => ?_⟩
  · obtain ⟨a, ha, b, hb, k⟩ := h.1 f hf R hR
    exact ⟨a, ha, b, hb, by rwa [same a ha _ hg' _ hg e, same b hb _ hg' _ hg e]⟩
  · rw [smul_sub, ← mul_smul, same f hf _ hg' _ hg e,
      same f hf _ (U.mul_mem hg' hg') _ (U.mul_mem hg hg) (by simp only [_root_.map_mul, e]),
      mul_smul, ← smul_sub]
    exact h.2 f hf

end Norm

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {U H : Subgroup (padicInertiaSubgroup p)}

theorem finiteIndex_of_isOpen (hH : IsOpen (H : Set (padicInertiaSubgroup p))) : H.FiniteIndex :=
  have := H.quotient_finite_of_isOpen hH
  Subgroup.finiteIndex_of_finite_quotient

theorem exists_isDualPair_inertia (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHU : H ≤ U) :
    ∃ (ι : Type) (_ : Fintype ι) (x y : ι → ℂ_[p]), IsDualPair U H x y ∧
      (¬ p ∣ H.relIndex U → ∀ i, ‖x i‖ ≤ 1 ∧ ‖y i‖ ≤ p) := by
  have := finiteIndex_of_isOpen hH
  have hp : p.Prime := Fact.out
  have nat (m : ℕ) : ‖(m : ℂ_[p])‖ = ‖(m : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  have np : ‖(p : ℂ_[p])⁻¹‖ = p := by rw [norm_inv, nat, Padic.norm_p, inv_inv]
  have sep (τ : padicInertiaSubgroup p) (hτ : ∀ x : ℂ_[p], (∀ σ ∈ H, σ • x = x) → τ • x = x) : τ ∈ H := by
    let V : ClosedSubgroup (padicAbsGaloisGroup p) := ⟨H.map (padicInertiaSubgroup p).subtype,
      ((H.isClosed_of_isOpen hH).isCompact.image continuous_subtype_val).isClosed⟩
    have act (σ : padicInertiaSubgroup p) (a : PadicAlgCl p) : σ • (a : ℂ_[p]) = (σ.1 a : PadicAlgCl p) :=
      padicAbsGalois_smul_coe σ.1 a
    obtain ⟨σ, hσ, e⟩ := (InfiniteGalois.fixingSubgroup_fixedField V).le (x := τ.1) fun a =>
      UniformSpace.Completion.coe_injective _ <| (act τ a).symm.trans <| hτ _ fun σ hσ =>
        (act σ a).trans (congrArg _ (a.2 ⟨σ.1, σ, hσ, rfl⟩))
    exact Subtype.ext e ▸ hσ
  obtain ⟨ι, _, x, y, h, hb⟩ := exists_isDualPair hHU (fun σ => norm_padicAbsGalois_smul σ.1) sep
    (π := (p : ℂ_[p])⁻¹) (by rw [np]; exact_mod_cast hp.one_lt) fun σ =>
      (map_inv₀ (MulSemiringAction.toRingHom _ ℂ_[p] σ) _).trans (by rw [map_natCast])
  refine ⟨ι, inferInstance, x, y, h, fun hi => np ▸ hb ?_⟩
  rwa [nat, Padic.norm_natCast_eq_one_iff, hp.coprime_iff_not_dvd]

theorem IsHodgeTate.span_eq_top {ρ : padicInertiaSubgroup p → Matrix n n ℚ_[p]} (h : IsHodgeTate ρ)
    (hρ : IsRepOn H ρ) : Submodule.span ℂ_[p] {v | ∃ k ≤ 1, ∀ σ ∈ H, FixesTwist ρ k σ v} = ⊤ := by
  refine top_unique (h.ge.trans (Submodule.span_le.2 ?_))
  rintro v ⟨k, hk, hv⟩
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_of_eventually_nhds_one hv
  have ho : IsOpen ((H ⊓ N.toSubgroup : Subgroup _) : Set (padicInertiaSubgroup p)) := hρ.isOpen.inter N.isOpen
  have := finiteIndex_of_isOpen ho
  obtain ⟨ι, _, x, y, hd, -⟩ := exists_isDualPair_inertia ho inf_le_left
  obtain ⟨κ, _, r, hr, -⟩ := exists_representatives H (H ⊓ N.toSubgroup)
  let m (σ : padicInertiaSubgroup p) := ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) ^ k • ρ σ
  let φ (σ : padicInertiaSubgroup p) : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p] := ⟨galoisExtendCompletion σ.1, padicAbsGalois_smul_algebraMap σ.1⟩
  have hφ (σ τ c) : φ (σ * τ) c = φ σ (φ τ c) := mul_smul σ τ c
  let a (σ : padicInertiaSubgroup p) : (n → ℂ_[p]) →+ n → ℂ_[p] := .mk' (fun w i => ∑ j, m σ i j • φ σ (w j))
    fun _ _ => funext fun _ => by
      simp only [Pi.add_apply, _root_.map_add, smul_add, Finset.sum_add_distrib]
  have ha (σ w i) : a σ w i = ∑ j, m σ i j • φ σ (w j) := rfl
  have fix (σ w) : FixesTwist ρ k σ w ↔ a σ w = w := Eq.congr_left <| funext fun i => by
    simp only [ha, m, Pi.smul_apply, mulVec, dotProduct, map_apply, ← Algebra.smul_def,
      Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul]
    rfl
  have hm : ∀ σ ∈ H, ∀ τ ∈ H, ∀ w, a (σ * τ) w = a σ (a τ w) := fun σ hσ τ hτ w => funext fun i => by
    have : m (σ * τ) = m σ * m τ := by
      simp only [m, hρ.map_mul σ hσ τ hτ, _root_.map_mul, Units.val_mul, PadicInt.coe_mul, mul_pow,
        smul_mul_smul_comm]
    have lin (q : ℚ_[p]) (c : ℂ_[p]) : φ σ (q • c) = q • φ σ c := (φ σ).toLinearMap.map_smul q c
    simp only [ha, this, mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul, hφ, map_sum, lin]
    exact Finset.sum_comm
  have hs (σ) (c : ℂ_[p]) (w) : a σ (c • w) = φ σ c • a σ w := funext fun i => by
    simp only [ha, Pi.smul_apply, smul_eq_mul, _root_.map_mul, Finset.mul_sum, mul_smul_comm]
  obtain ⟨e, hw⟩ := hd.descent le_rfl hr a hs hm fun σ _ hσ => (fix σ v).1 (hN σ hσ.2)
  rw [← e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, hk, fun σ hσ => (fix _ _).2 (hw i σ hσ)⟩)

theorem exists_cyclotomic_eq (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hi : ¬ p ∣ H.relIndex U)
    {g : padicInertiaSubgroup p} (hg : g ∈ U) (hχ : ‖(inertiaCyclotomicChar p g : ℤ_[p]) - 1‖ < 1) :
    ∃ g' ∈ H, inertiaCyclotomicChar p g' = inertiaCyclotomicChar p g := by
  let N := (H.map (inertiaCyclotomicChar p)).comap (inertiaCyclotomicChar p)
  have hN : H ≤ N := Subgroup.le_comap_map _ _
  have ho := ((Subgroup.isOpen_mono hN hH).isClosed_compl.isCompact.image
    (inertiaCyclotomicChar_cont (p := p))).isClosed.isOpen_compl
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 ho 1 fun ⟨σ, hσ, e⟩ =>
    hσ ⟨1, H.one_mem, (map_one _).trans (Units.ext e.symm)⟩
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p ε0
  have hpow : g ^ p ^ m ∈ N := by_contra fun h => by
    refine hε (mem_ball_iff_norm.2 (lt_of_le_of_lt ?_ hm)) ⟨_, h, rfl⟩
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    simpa using (pow_dvd_pow _ m.le_succ).trans
      (dvd_sub_pow_of_dvd_sub ((PadicInt.norm_lt_one_iff_dvd _).1 hχ) m)
  have hc := (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hi).coprime_dvd_right
    (Subgroup.relIndex_dvd_of_le_left U hN)).pow_left m
  exact (QuotientGroup.eq_one_iff (N := N) g).1 ((pow_eq_one_iff_of_coprime hc).1
    ⟨(QuotientGroup.eq_one_iff _).2 hpow, (QuotientGroup.eq_one_iff _).2 (N.pow_relIndex_mem hg)⟩)

theorem exists_tateBound (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hHU : H ≤ U) (hi : ¬ p ∣ H.relIndex U) (hχ : ∀ s ∈ U, ‖(inertiaCyclotomicChar p s : ℤ_[p]) - 1‖ < 1)
    {g : padicInertiaSubgroup p} (hg : g ∈ U) {M : ℝ} (hM : 1 ≤ M)
    (h : KernelImageSplittingBound nb g (FixedElements₂ (U ⊓ (inertiaCyclotomicChar p).ker) (Set.univ : Set ℂ_[p])) M) :
    ∃ g' ∈ H, inertiaCyclotomicChar p g' = inertiaCyclotomicChar p g ∧
      KernelImageSplittingBound nb g' (FixedElements₂ (H ⊓ (inertiaCyclotomicChar p).ker) (Set.univ : Set ℂ_[p])) (p * M) := by
  have := finiteIndex_of_isOpen hH
  obtain ⟨g', hg', e⟩ := exists_cyclotomic_eq hH hi hg (hχ g hg)
  obtain ⟨ι, _, x, y, hd, hb⟩ := exists_isDualPair_inertia hH hHU
  exact ⟨g', hg', e, hd.tateBound hHU (fun σ => norm_padicAbsGalois_smul σ.1) p.cast_nonneg (zero_le_one.trans hM)
    (hb hi) hg' (tateBound_congr hg (hHU hg') e h)⟩

end MainClauses.AnabelianReciprocity.PadicSection.Point.Tame
