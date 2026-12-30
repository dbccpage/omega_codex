import Gln.AnabelianGeometry.TeichmullerForms.Transfer.TopForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer

variable {F : Type} [Field F] [Algebra Qbar F] {X K K' : IntermediateField Qbar F} {t : Set F}
  {s f : F} {z : Point F} {d : ℕ}

def Point.IsUnramified (z : Point F) (X K : IntermediateField Qbar F) (t : Set F) : Prop :=
  ∀ σ : F ≃ₐ[X] F, z.IsFixedBy ⊤ t σ → ∀ f ∈ K, σ f = f

theorem isGalois_of_le [IsGalois X F] (h : X ≤ K) : IsGalois K F := by
  let _ : Algebra X K := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower X K F := .of_algebraMap_eq' rfl
  exact IsGalois.tower_top_of_isGalois X K F

namespace Inertia

def restrictBase (h : X ≤ K) (σ : F ≃ₐ[K] F) : F ≃ₐ[X] F :=
  { σ.toRingEquiv with commutes' := fun x => σ.commutes ⟨x, h x.2⟩ }

def fixedBy (σ : F ≃ₐ[X] F) : IntermediateField Qbar F :=
  (RingHom.eqLocusField (σ : F →+* F) (.id F)).toIntermediateField (σ.restrictScalars Qbar).commutes

theorem apply_const (σ : F ≃ₐ[X] F) (c : Qbar) : σ (algebraMap Qbar F c) = algebraMap Qbar F c :=
  (σ.restrictScalars Qbar).commutes c

theorem mem_of_forall_apply_eq [IsGalois X F] (h : ∀ σ : F ≃ₐ[X] F, σ f = f) : f ∈ X := by
  obtain ⟨x, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed f).2 h
  exact x.2

theorem isLocallyConstant_apply [IsGalois X F] (f : F) : IsLocallyConstant fun σ : F ≃ₐ[X] F => σ f :=
  (IsLocallyConstant.iff_exists_open _).2 fun σ =>
    ⟨_, (stabilizer_isOpen_of_isIntegral f).preimage (continuous_const_mul σ⁻¹), by simp,
      fun _ h => σ.symm_apply_eq.1 h⟩

theorem apply_mem_chart (ht : IsLinearSystem X t) (hs : s ∈ t) (σ : F ≃ₐ[X] F) (hf : f ∈ chart K t s) :
    σ f ∈ chart ⊤ t s :=
  map_mem_chart (σ := σ.toRingEquiv) ht.finite (fun s hs => σ.commutes ⟨s, ht.subset hs⟩) hs hf trivial

theorem value_map_eq (σ : F ≃ₐ[X] F) (z : Point F) (f : F) : z.map σ.toRingEquiv f = z (σ.symm f) := by
  rw [Point.value_map, constants_algEquiv]
  rfl

theorem value_sub_const (hf : f ∈ z.ring) (c : Qbar) : z (f - algebraMap Qbar F c) = z f - c := by
  rw [z.value_sub hf (z.algebraMap_mem c), z.value_algebraMap]

theorem value_apply (ht : IsLinearSystem X t) (hs : z.InChart t s) {σ : F ≃ₐ[X] F} (h : z.IsFixedBy K t σ)
    (hf : f ∈ chart K t s) : z (σ f) = z f := by
  have := h s hs _ (sub_mem hf (Subalgebra.algebraMap_mem _ (z f)))
    (by rw [value_sub_const (hs.chart_le hf), sub_self])
  rwa [map_sub, apply_const, value_sub_const (hs.chart_le (apply_mem_chart ht hs.1 σ hf)), sub_eq_zero] at this

open Polynomial in
theorem exists_lagrange [IsGalois X F] (ht : IsLinearSystem X t) (hs : z.InChart t s) {y : F}
    (hy : y ∈ chart K t s) (hσ : ∀ σ : F ≃ₐ[X] F, z y = z (σ y) → σ y = y) :
    ∃ P : (chart X t s)[X], P.Monic ∧ aeval y P = 0 ∧ z (aeval y P.derivative) ≠ 0 ∧
      ∀ f ∈ chart K t s, (∀ σ : F ≃ₐ[X] F, σ y = y → σ f = f) →
        ∃ R : (chart X t s)[X], aeval y R = aeval y P.derivative * f := by
  classical
  let H := MulAction.stabilizer (F ≃ₐ[X] F) y
  let I := (F ≃ₐ[X] F) ⧸ H
  have : Finite I := H.quotient_finite_of_isOpen (stabilizer_isOpen_of_isIntegral y)
  let _ := Fintype.ofFinite I
  let o : I := QuotientGroup.mk 1
  have out {f : F} (hf : ∀ σ : F ≃ₐ[X] F, σ y = y → σ f = f) (σ : F ≃ₐ[X] F) :
      (QuotientGroup.mk σ : I).out f = σ f := by
    obtain ⟨τ, e⟩ := QuotientGroup.mk_out_eq_mul H σ
    rw [e, AlgEquiv.mul_apply, hf τ τ.2]
  have smul {f : F} (hf : ∀ σ : F ≃ₐ[X] F, σ y = y → σ f = f) (σ : F ≃ₐ[X] F) (q : I) :
      (σ • q).out f = σ (q.out f) := by
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
    exact (out hf (σ * τ)).trans (congrArg σ (out hf τ)).symm
  have ho : o.out y = y := out (fun _ => id) 1
  let B := liftsRing (algebraMap (chart ⊤ t s) F)
  have hC {f : F} (hf : f ∈ chart K t s) (q : I) : C (q.out f) ∈ B :=
    ⟨C ⟨_, apply_mem_chart ht hs.1 q.out hf⟩, map_C _⟩
  let N (J : Finset I) : F[X] := Lagrange.nodal J fun q => q.out y
  have hN (J) : N J ∈ B := prod_mem fun q _ => sub_mem ⟨.X, map_X _⟩ (hC hy q)
  have mapN (σ : F ≃ₐ[X] F) (J J' : Finset I) (h : ∀ q, q ∈ J ↔ σ • q ∈ J') :
      (N J).map (σ : F →+* F) = N J' := by
    refine (Polynomial.map_prod ..).trans (Finset.prod_equiv (MulAction.toPerm σ) h fun q _ => ?_)
    simp [smul (f := y) fun _ => id]
  have lift {R : F[X]} (hR : R ∈ B) (h : ∀ σ : F ≃ₐ[X] F, R.map (σ : F →+* F) = R) :
      R ∈ lifts (algebraMap (chart X t s) F) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨R.coeff n, mem_of_forall_apply_eq fun σ => ?_, ?_⟩, rfl⟩
    · simpa using congrArg (coeff · n) (h σ)
    · obtain ⟨R, rfl⟩ := hR
      rw [coe_mapRingHom, coeff_map]
      exact (R.coeff n).2.2
  obtain ⟨P, hP, -, hm⟩ := lifts_and_degree_eq_and_monic
    (lift (hN .univ) fun σ => mapN σ _ _ (by simp)) Lagrange.nodal_monic
  have zero {J : Finset I} (h : o ∈ J) : (N J).eval y = 0 := by
    simpa only [ho] using Lagrange.eval_nodal_at_node (v := fun q : I => q.out y) h
  have hP' : aeval y P.derivative = (N (Finset.univ.erase o)).eval y := by
    rw [← eval_map_algebraMap, ← derivative_map, hP]
    simpa only [ho] using
      Lagrange.eval_nodal_derivative_eval_node_eq (v := fun q : I => q.out y) (Finset.mem_univ o)
  refine ⟨P, hm, by rw [← eval_map_algebraMap, hP, zero (Finset.mem_univ o)], ?_, fun f hf hfix => ?_⟩
  · have mem (q : I) : q.out y ∈ z.ring := hs.chart_le (apply_mem_chart ht hs.1 _ hy)
    have hy : y ∈ z.ring := hs.chart_le hy
    rw [hP', Lagrange.eval_nodal, z.value_prod _ fun q _ => sub_mem hy (mem q)]
    refine Finset.prod_ne_zero_iff.2 fun q hq e => Finset.ne_of_mem_erase hq ?_
    rw [z.value_sub hy (mem q), sub_eq_zero] at e
    exact ((QuotientGroup.eq (s := H) (a := 1)).2 (hσ _ e) |>.trans q.out_eq).symm
  · obtain ⟨R, hR⟩ := (mem_lifts _).1 <| lift (R := ∑ q : I, N (Finset.univ.erase q) * C (q.out f))
      (sum_mem fun q _ => mul_mem (hN _) (hC hf q)) fun σ => by
        refine (Polynomial.map_sum ..).trans (Fintype.sum_equiv (MulAction.toPerm σ) _ _ fun q => ?_)
        rw [Polynomial.map_mul, mapN σ (Finset.univ.erase q) (Finset.univ.erase (σ • q))
          (fun _ => by simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, smul_left_cancel_iff]), map_C,
          MulAction.toPerm_apply, smul hfix]
        rfl
    refine ⟨R, ?_⟩
    rw [hP', ← eval_map_algebraMap, hR, eval_finsetSum, Fintype.sum_eq_single o, eval_mul, eval_C, out hfix 1]
    · rfl
    · exact fun q hq => by rw [eval_mul, zero (by simpa using hq.symm), zero_mul]

theorem apply_eq_of_mem_stalk {C : Coordinates F d} (h : C.IsEtaleAt K t z) (ht : IsLinearSystem X t)
    (htK : IsLinearSystem K t) (hK : K.FG) (hx : ∀ i, C.x i ∈ X) {σ : F ≃ₐ[X] F} (hσ : z.IsFixedBy ⊤ t σ)
    (hf : f ∈ z.stalk K t) : σ f = f := by
  classical
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain ⟨S, hS⟩ := chart_fg htK hs.1 hK
  let v := z.ring.valuation
  obtain ⟨g, hg, max⟩ := (insert 0 S).exists_max_image (fun g => v (σ g - g)) (by simp)
  have mul {a b : F} (ha : a ∈ z.ring) (hb : v b ≤ v (σ g - g)) : v (a * b) ≤ v (σ g - g) :=
    (v.map_mul a b).trans_le (mul_le_of_le_one_of_le ((z.ring.valuation_le_one_iff a).2 ha) hb)
  have onChart {a : F} (ha : a ∈ Algebra.adjoin Qbar (S : Set F)) : v (σ a - a) ≤ v (σ g - g) := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact max a (Finset.mem_insert_of_mem ha)
    | algebraMap c => simp [apply_const]
    | add a b _ _ ha hb => simpa only [map_add, add_sub_add_comm] using v.map_add_le ha hb
    | mul a b ha' hb' ha hb =>
      rw [show σ (a * b) - a * b = σ a * (σ b - b) + b * (σ a - a) by rw [map_mul]; ring]
      exact v.map_add_le (mul (hs.chart_le (apply_mem_chart ht hs.1 σ (hS.le ha'))) hb)
        (mul (hs.chart_le (hS.le hb')) ha)
  have onStalk {a : F} (ha : a ∈ z.stalk K t) : v (σ a - a) ≤ v (σ g - g) := by
    obtain ⟨b, hb, hb₀, hba⟩ := (hs.mem_stalk_iff htK).1 ha
    rw [← value_apply ht hs hσ (chart_mono le_top hb)] at hb₀
    rw [show σ a - a = (σ b)⁻¹ * (σ (b * a) - b * a - a * (σ b - b)) by
      rw [eq_inv_mul_iff_mul_eq₀ (z.ne_zero_of_value_ne_zero hb₀), map_mul]; ring]
    exact mul (z.inv_mem hb₀)
      (v.map_sub_le (onChart (hS.ge hba)) (mul (Point.mem_ring_of_mem_stalk ha) (onChart (hS.ge hb))))
  suffices e : v (σ g - g) = 0 from sub_eq_zero.1 (v.zero_iff.1 (le_zero_iff.1 (e ▸ onStalk hf)))
  by_contra ne
  have hg : g ∈ chart K t s :=
    (Finset.mem_insert.1 hg).elim (fun e => e ▸ zero_mem _) fun hg => hS.le (Algebra.subset_adjoin hg)
  obtain ⟨a, ha, e⟩ := h.exists_eq_sum htK (hs.mem_stalk (sub_mem hg (Subalgebra.algebraMap_mem _ (z g))))
    (by rw [value_sub_const (hs.chart_le hg), sub_self])
  have fix (i) : σ (C.x i) = C.x i := σ.commutes ⟨_, hx i⟩
  have e' : σ g - g = ∑ i, (σ (a i) - a i) * (C.x i - algebraMap Qbar F (z (C.x i))) := by
    have := congrArg σ e
    simp only [map_sub, map_sum, map_mul, apply_const, fix] at this
    simp only [sub_mul, Finset.sum_sub_distrib, ← this, ← e, sub_sub_sub_cancel_right]
  refine (v.map_sum_lt ne fun i _ => ?_).ne' (congrArg v e')
  rw [map_mul]
  refine (mul_le_mul_left (onStalk (ha i)) _).trans_lt (mul_lt_of_lt_one_right (zero_lt_iff.2 ne) ?_)
  exact (z.value_eq_iff (Point.mem_ring_of_mem_stalk (h.x_mem i))).1 rfl

end Inertia

open Inertia

namespace Point.IsUnramified

theorem of_le (h : K ≤ X) : z.IsUnramified X K t := fun σ _ f hf => σ.commutes ⟨f, h hf⟩

theorem mono {X' : IntermediateField Qbar F} (h : z.IsUnramified X K t) (hX : X ≤ X') (hK : K' ≤ K) :
    z.IsUnramified X' K' t := fun σ hσ f hf => h (restrictBase hX σ) hσ f (hK hf)

theorem sup (h : z.IsUnramified X K t) (h' : z.IsUnramified X K' t) : z.IsUnramified X (K ⊔ K') t :=
  fun σ hσ _ hf => (sup_le (h σ hσ) (h' σ hσ) : K ⊔ K' ≤ fixedBy σ) hf

variable [IsGalois X F]

theorem apply_eq (h : z.IsUnramified X K t) (ht : IsLinearSystem X t) (hK : X ≤ K) (hs : z.InChart t s)
    {σ : F ≃ₐ[X] F} (hσ : ∀ y ∈ chart K t s, z (σ y) = 0 → z y = 0) (hf : f ∈ K) : σ f = f := by
  have := isGalois_of_le hK
  have same : SameCentre K t (z.map σ.symm.toRingEquiv) z := by
    refine ⟨s, (sameCentre_map ht σ.symm z).inChart ht hs, hs, fun y hy => ?_⟩
    have := hσ _ (sub_mem hy (Subalgebra.algebraMap_mem _ (z (σ y)))) (by
      rw [map_sub, apply_const, value_sub_const (hs.chart_le (apply_mem_chart ht hs.1 σ hy)), sub_self])
    rw [value_sub_const (hs.chart_le hy), sub_eq_zero] at this
    rw [value_map_eq, this, AlgEquiv.symm_symm]
  obtain ⟨τ, hτ⟩ := same.exists_map (ht.mono hK)
  refine (congrArg σ (τ.symm.commutes ⟨f, hf⟩)).symm.trans
    (h (σ * restrictBase hK τ.symm) (fun s' hs' y hy hy₀ => ?_) f hf)
  rwa [hτ.symm.value_eq (ht.mono le_top) (hs'.mem_stalk hy), value_map_eq, value_map_eq] at hy₀

theorem exists_separating (h : z.IsUnramified X K t) (ht : IsLinearSystem X t) (hK : X ≤ K)
    (hs : z.InChart t s) {u : Set F} (hu : u.Finite) (huK : u ⊆ K) :
    ∃ y ∈ chart K t s, z y ≠ 0 ∧ ∀ σ : F ≃ₐ[X] F, z (σ y) ≠ 0 → σ y = y ∧ ∀ f ∈ u, σ f = f := by
  let L := X ⊔ IntermediateField.adjoin Qbar u
  have hL : L ≤ K := sup_le hK (IntermediateField.adjoin_le_iff.2 huK)
  obtain ⟨I, hI⟩ := (hu.isOpen_biInter fun f _ =>
      (isLocallyConstant_apply (X := X) f).isOpen_fiber f).isClosed_compl.isCompact.elim_finite_subcover
    (fun y : {y // y ∈ chart L t s ∧ z y ≠ 0} => {σ | z (σ y) = 0})
    (fun y => isLocallyConstant_apply y.1 {f | z f = 0}) fun σ hσ => by
      by_contra hn
      exact hσ <| Set.mem_iInter₂.2 fun f hf => (h.mono le_rfl hL).apply_eq ht le_sup_left hs
        (fun y hy e => not_not.1 fun ne => hn (Set.mem_iUnion.2 ⟨⟨y, hy, ne⟩, e⟩))
        ((le_sup_right : _ ≤ L) (IntermediateField.subset_adjoin _ _ hf))
  have hy : ∏ y ∈ I, y.1 ∈ chart L t s := prod_mem fun y _ => y.2.1
  refine ⟨_, chart_mono hL hy, ?_, fun σ hσ => ?_⟩
  · rw [z.value_prod I fun y _ => hs.chart_le y.2.1]
    exact Finset.prod_ne_zero_iff.2 fun y _ => y.2.2
  rw [map_prod, z.value_prod I fun y _ => hs.chart_le (apply_mem_chart ht hs.1 σ y.2.1)] at hσ
  have fix : ∀ f ∈ u, σ f = f := by
    by_contra hn
    obtain ⟨y, hy, e⟩ := Set.mem_iUnion₂.1 (hI (a := σ) fun h => hn (Set.mem_iInter₂.1 h))
    exact hσ (Finset.prod_eq_zero hy e)
  exact ⟨(sup_le (fun f hf => σ.commutes ⟨f, hf⟩) (IntermediateField.adjoin_le_iff.2 fix) :
    L ≤ fixedBy σ) hy.1, fix⟩

theorem exists_standard (h : z.IsUnramified X K t) (ht : IsLinearSystem X t) (hK : X ≤ K) (hs : z.InChart t s)
    {u : Set F} (hu : u.Finite) (hz : u ⊆ z.stalk K t) :
    ∃ y ∈ chart K t s, ∃ P Q : Polynomial (chart X t s), P.Monic ∧ Polynomial.aeval y P = 0 ∧
      z (Polynomial.aeval y P.derivative) ≠ 0 ∧ z (Polynomial.aeval y Q) ≠ 0 ∧
      ∀ f ∈ u, ∃ R : Polynomial (chart X t s), Polynomial.aeval y Q * f = Polynomial.aeval y R := by
  obtain ⟨b, hb, hb₀, hbu⟩ := hs.exists_denominator (ht.mono hK) hu hz
  obtain ⟨y, hy, hy₀, hσ⟩ := h.exists_separating ht hK hs ((hu.image (b * ·)).insert b)
    (Set.insert_subset hb.1 (Set.image_subset_iff.2 fun f hf => (hbu f hf).1))
  obtain ⟨P, hP, hPy, hP', hR⟩ := exists_lagrange ht hs hy fun σ e => (hσ σ (e ▸ hy₀)).1
  obtain ⟨Q, hQ⟩ := hR b hb fun σ e => (hσ σ (e.symm ▸ hy₀)).2 b (.inl rfl)
  refine ⟨y, hy, P, Q, hP, hPy, hP', ?_, fun f hf => ?_⟩
  · rw [hQ, z.value_mul (z.mem_of_value_ne_zero hP') (hs.chart_le hb)]
    exact mul_ne_zero hP' hb₀
  · obtain ⟨R, e⟩ := hR _ (hbu f hf) fun σ e => (hσ σ (e.symm ▸ hy₀)).2 _ (.inr ⟨f, hf, rfl⟩)
    exact ⟨R, by rw [hQ, e, mul_assoc]⟩

theorem isEtaleAt (h : z.IsUnramified X K t) (ht : IsLinearSystem X t) (hK : X ≤ K) {C : Coordinates F d}
    (hC : C.IsEtaleAt X t z) : C.IsEtaleAt K t z := by
  refine ⟨fun i => stalk_mono hK (hC.x_mem i), fun i f hf => ?_⟩
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain ⟨y, hy, P, Q, -, hP, hP', hQ, hR⟩ :=
    h.exists_standard ht hK hs (Set.finite_singleton f) (Set.singleton_subset_iff.2 hf)
  obtain ⟨R, hR⟩ := hR f rfl
  let O := z.localRing (ht.mono hK)
  have hyO : y ∈ O := hs.mem_stalk hy
  have mem (R : Polynomial (chart X t s)) : Polynomial.aeval y R ∈ O := by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem fun n _ => O.mul_mem (stalk_mono hK (hs.mem_stalk (R.coeff n).2)) (pow_mem hyO n)
  have chain (R : Polynomial (chart X t s)) :
      C.D i (Polynomial.aeval y R) - Polynomial.aeval y R.derivative * C.D i y ∈ O := by
    induction R using Polynomial.induction_on' with
    | add R R' h h' =>
      convert add_mem h h' using 1
      simp only [map_add]
      ring
    | monomial n a =>
      convert O.mul_mem (stalk_mono hK (hC.D_mem i _ (hs.mem_stalk a.2))) (pow_mem hyO n) using 1
      simp [Polynomial.derivative_monomial]
      ring
  have cancel {a g : F} (ha : a ∈ O) (ha₀ : z a ≠ 0) (hg : a * g ∈ O) : g ∈ O := by
    simpa [z.ne_zero_of_value_ne_zero ha₀] using O.mul_mem (inv_mem_stalk ha ha₀) hg
  have hDy : C.D i y ∈ O := cancel (mem _) hP' (by simpa [hP] using chain P)
  have hD (R : Polynomial (chart X t s)) : C.D i (Polynomial.aeval y R) ∈ O := by
    simpa only [sub_add_cancel] using add_mem (chain R) (mul_mem (mem R.derivative) hDy)
  refine cancel (mem Q) hQ ?_
  simpa only [← hR, Derivation.leibniz, smul_eq_mul, add_sub_cancel_right] using
    sub_mem (hD R) (O.mul_mem hf (hD Q))

end Point.IsUnramified

theorem Coordinates.IsEtaleAt.isUnramified {C : Coordinates F d} (h : C.IsEtaleAt K t z)
    (ht : IsLinearSystem X t) (hK : X ≤ K) (hx : ∀ i, C.x i ∈ X) : z.IsUnramified X K t := by
  intro σ hσ f hf
  let W := IntermediateField.adjoin Qbar (insert f (t ∪ Set.range C.x))
  have sub : _ ⊆ (W : Set F) := IntermediateField.subset_adjoin _ _
  have htW : IsLinearSystem W t := { ht with subset := fun s hs => sub (.inr (.inl hs)) }
  have hW := h.of_le htW (IntermediateField.adjoin_le_iff.2 <| Set.insert_subset hf <|
    Set.union_subset (ht.mono hK).subset (Set.range_subset_iff.2 fun i => hK (hx i)))
    fun i => sub (.inr (.inr ⟨i, rfl⟩))
  have fix (g : F) (hg : g ∈ z.stalk W t) : σ g = g := apply_eq_of_mem_stalk hW ht htW
    (IntermediateField.fg_adjoin_of_finite ((ht.finite.union (Set.finite_range _)).insert f)) hx hσ hg
  obtain ⟨b, hb₀, hb⟩ := (C.isTranscendenceBasis.isAlgebraic.isAlgebraic f).exists_integral_multiple
  have le : Algebra.adjoin Qbar (Set.range C.x) ≤ z.localRing htW :=
    Algebra.adjoin_le (Set.range_subset_iff.2 hW.x_mem)
  have := fix (b * f) <| (Point.mem_stalk_iff_forall htW).2
    ⟨mul_mem (Point.mem_of_mem_stalk (le b.2)) (sub (.inl rfl)), fun z' hz' =>
      z'.mem_of_isIntegral (fun g hg => ((Point.mem_stalk_iff_forall htW).1 (le hg)).2 z' hz') hb⟩
  rw [map_mul, fix b (le b.2)] at this
  exact mul_left_cancel₀ (by simpa using hb₀) this

theorem IsSmoothLevel.of_isUnramified [IsGalois X F] (hX : IsSmoothLevel X t) (hK : X ≤ K) (hfg : K.FG)
    (h : ∀ z : Point F, z.IsUnramified X K t) : IsSmoothLevel K t := by
  obtain ⟨d, C, -⟩ := hX.exists_coordinates
  exact isSmoothLevel_of_isEtaleAt hfg (hX.isLinearSystem.mono hK) fun z =>
    (hX.exists_isEtaleAt C z).imp fun _ => (h z).isEtaleAt hX.isLinearSystem hK

end MainClauses.AnabelianReciprocity.Forms.Transfer
