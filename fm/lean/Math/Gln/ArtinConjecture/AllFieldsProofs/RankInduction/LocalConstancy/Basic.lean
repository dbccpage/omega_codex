import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.FirstOrderGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocallyConstantExtension
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Pres ArtinSoluble ArtinSoluble.CA IsLocalRing

section top
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_open_ker [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {M : Type} [Monoid M]
    (H : Subgroup G) (ρ : H →* M) (hρ : IsLocallyConstant ρ) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ h : H, (h : G) ∈ U → ρ h = 1 := by
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 (hρ.isOpen_fiber 1)
  have h1 : (1 : G) ∈ V := by
    have : (1 : H) ∈ Subtype.val ⁻¹' V := by rw [hVe]; exact map_one ρ
    exact this
  obtain ⟨W, hW, h1W, hWV⟩ := (isTopologicalBasis_isClopen (X := G)).mem_nhds_iff.1 (hV.mem_nhds h1)
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hW h1W
  refine ⟨U, U.isOpen, fun h hh => ?_⟩
  have : h ∈ Subtype.val ⁻¹' V := hWV (hU hh)
  rw [hVe] at this
  exact this

theorem exists_ext_of_open {M X : Type} [Monoid M] (H U : Subgroup G) (hU : IsOpen (U : Set G)) (ρ : H →* M)
    (hρ : ∀ h : H, (h : G) ∈ U → ρ h = 1) (ψ : M → X) (x₀ : X) :
    ∃ Y : G → X, IsLocallyConstant Y ∧ ∀ h : H, Y h = ψ (ρ h) := by
  classical
  let Y : G → X := fun a => if hx : ∃ d : H, (d : G)⁻¹ * a ∈ U then ψ (ρ hx.choose) else x₀
  have key : ∀ d d' : H, ((d : G)⁻¹ * d' : G) ∈ U → ρ d = ρ d' := by
    intro d d' hm
    have : ρ (d⁻¹ * d') = 1 := hρ _ (by simpa using hm)
    calc ρ d = ρ d * ρ (d⁻¹ * d') := by rw [this, mul_one]
      _ = ρ d' := by rw [← map_mul, mul_inv_cancel_left]
  refine ⟨Y, ?_, fun h => ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro a
    refine ⟨(fun x => a⁻¹ * x) ⁻¹' (U : Set G), hU.preimage (continuous_const_mul _), by simp [U.one_mem], fun x hx => ?_⟩
    have hx' : a⁻¹ * x ∈ U := hx
    have iff : (∃ d : H, (d : G)⁻¹ * x ∈ U) ↔ ∃ d : H, (d : G)⁻¹ * a ∈ U := by
      constructor
      · rintro ⟨d, hd⟩; refine ⟨d, ?_⟩
        have := U.mul_mem hd (U.inv_mem hx'); simpa [mul_assoc] using this
      · rintro ⟨d, hd⟩; refine ⟨d, ?_⟩
        have := U.mul_mem hd hx'; simpa [mul_assoc] using this
    by_cases hxa : ∃ d : H, (d : G)⁻¹ * a ∈ U
    · have hxx := iff.2 hxa
      simp only [Y, dif_pos hxa, dif_pos hxx]
      congr 1
      apply key
      have h1 := hxx.choose_spec
      have h2 := hxa.choose_spec
      have := U.mul_mem (U.mul_mem h1 (U.inv_mem hx')) (U.inv_mem h2)
      simpa [mul_assoc] using this
    · have hxx : ¬ ∃ d : H, (d : G)⁻¹ * x ∈ U := fun h => hxa (iff.1 h)
      simp only [Y, dif_neg hxa, dif_neg hxx]
  · have hx : ∃ d : H, (d : G)⁻¹ * h ∈ U := ⟨h, by simp [U.one_mem]⟩
    simp only [Y, dif_pos hx]
    congr 1
    exact key _ _ hx.choose_spec

theorem exists_ext [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {M X : Type} [Monoid M]
    (H : Subgroup G) (ρ : H →* M) (hρ : IsLocallyConstant ρ) (ψ : M → X) (x₀ : X) :
    ∃ Y : G → X, IsLocallyConstant Y ∧ ∀ h : H, Y h = ψ (ρ h) := by
  obtain ⟨U, hU, hρU⟩ := exists_open_ker H ρ hρ
  exact exists_ext_of_open H U hU ρ hρU ψ x₀
end top

section ring
variable {n : ℕ} {C : Type} [CommRing C]

theorem exists_pow_eq_bot [IsLocalRing C] [IsArtinianRing C] : ∃ K : ℕ, maximalIdeal C ^ K = ⊥ := by
  obtain ⟨K, hK⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := C)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hK
  exact ⟨K, hK⟩

theorem lc_of_cont [IsLocalRing C] [IsArtinianRing C] {T : Type} [TopologicalSpace T] {x : T → El n C}
    (h : ∀ a : ElementCoordinate n, IsCont C fun g => a.val (x g)) : IsLocallyConstant x := by
  obtain ⟨K, hK⟩ := exists_pow_eq_bot (C := C)
  have hc : ∀ a : ElementCoordinate n, IsLocallyConstant fun g => a.val (x g) := fun a => Rep.smooth hK (h a)
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨⋂ a : ElementCoordinate n, {g' | a.val (x g') = a.val (x g)}, isOpen_iInter_of_finite fun a => (hc a).isOpen_fiber _,
    by simp, fun g' hg' => ?_⟩
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hg'
  rw [← Rep.of_val (x g'), ← Rep.of_val (x g)]
  simp only [hg']

theorem isUnit_of_map_one [IsLocalRing C] {x : C} (h : Ideal.Quotient.mk (maximalIdeal C) x = 1) : IsUnit x := by
  by_contra hx
  have : Ideal.Quotient.mk (maximalIdeal C) x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hx
  rw [h] at this
  exact one_ne_zero this

theorem isUnit_of_res [IsLocalRing C] (t : Fin n → C) {g : El n C} (hg : g - 1 ∈ el (maximalIdeal C)) :
    IsUnit (TriangularMonoid.of t g) := by
  set f := Ideal.Quotient.mk (maximalIdeal C)
  have hr : g.map f = 1 := res_iff.1 hg
  rw [TriangularMonoid.isUnit_iff]
  refine ⟨isUnit_of_map_one ?_, fun j => isUnit_of_map_one ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, map_toMat]
    have : g.y.map f = 1 := by rw [← El.map_y, hr, El.one_y]
    rw [this, toMat_one, Matrix.det_one]
  · rw [Rep.map_a, hr, a_one]

theorem res_of_val {I : Ideal C} {g : El n C} (h : ∀ c : ElementCoordinate n, c.val g ∈ I) : g - 1 ∈ el I :=
  ⟨fun i k => by simpa [ElementCoordinate.val] using h (.y i k), fun j => by simpa [ElementCoordinate.val] using h (.e j)⟩

def transportedGroupPow (t : Fin n → C) (g : El n C) (k : ℕ) : El n C := (TriangularMonoid.of t).symm (TriangularMonoid.of t g ^ k)

theorem transportedGroupPow_zero (t : Fin n → C) (g : El n C) : transportedGroupPow t g 0 = 1 := by simp [transportedGroupPow]; rfl
theorem gpow_succ_eq_gmul (t : Fin n → C) (g : El n C) (k : ℕ) : transportedGroupPow t g (k + 1) = groupLaw₂ t g (transportedGroupPow t g k) := by
  simp only [transportedGroupPow, pow_succ']; rfl
theorem transportedGroupPow_one (t : Fin n → C) (g : El n C) : transportedGroupPow t g 1 = g := by
  rw [gpow_succ_eq_gmul, transportedGroupPow_zero, groupMul_one]
theorem gpow_mul_eq_gpow_gpow (t : Fin n → C) (g : El n C) (a b : ℕ) : transportedGroupPow t g (a * b) = transportedGroupPow t (transportedGroupPow t g a) b := by
  simp only [transportedGroupPow, pow_mul]; rfl
theorem map_gpow_eq_gpow_map {C' : Type} [CommRing C'] (f : C →+* C') (t : Fin n → C) (g : El n C) (k : ℕ) :
    (transportedGroupPow t g k).map f = transportedGroupPow (f ∘ t) (g.map f) k := by
  induction k with
  | zero => simp [transportedGroupPow_zero]
  | succ k ih => rw [gpow_succ_eq_gmul, gpow_succ_eq_gmul, map_groupMul, ih]

theorem nsmul_y (k : ℕ) (z : El n C) : (k • z).y = k • z.y := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, add_y, ih, succ_nsmul]
theorem nsmul_e (k : ℕ) (z : El n C) : (k • z).e = k • z.e := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, add_e, ih, succ_nsmul]

theorem gpow_prime_sub_one_mem_maximalIdeal_pow_succ [IsLocalRing C] (t : Fin n → C) {p : ℕ} (hp : (p : C) ∈ maximalIdeal C) {i : ℕ} (hi : 1 ≤ i)
    {g : El n C} (hg : g - 1 ∈ el (maximalIdeal C ^ i)) : transportedGroupPow t g p - 1 ∈ el (maximalIdeal C ^ (i + 1)) := by
  set I := maximalIdeal C ^ (i + 1)
  set f := Ideal.Quotient.mk I
  set 𝔪 := (maximalIdeal C).map f
  set J := (maximalIdeal C ^ i).map f
  have hJ : ∀ a ∈ 𝔪, ∀ z ∈ J, a * z = 0 := by
    intro a ha z hz
    have : a * z ∈ 𝔪 * J := Ideal.mul_mem_mul ha hz
    rw [← Ideal.map_mul, ← pow_succ', Ideal.map_quotient_self, Ideal.mem_bot] at this
    exact this
  have hJm : J ≤ 𝔪 := Ideal.map_mono (Ideal.pow_le_self (by omega))
  set g' := g.map f
  set z := g' - 1
  have hz : z ∈ el J := by
    have := res_map (f := f) hg
    simpa [g', z] using this
  have hzm : z ∈ el 𝔪 := idealElements_mono hJm hz
  have hpow : ∀ k : ℕ, transportedGroupPow (f ∘ t) g' k = 1 + k • z := by
    intro k
    induction k with
    | zero => simp [transportedGroupPow_zero]
    | succ k ih =>
      rw [gpow_succ_eq_gmul, ih]
      have hg1 : g' = 1 + z := by simp [z]
      rw [hg1, groupMul_add_left hJ (by simp) (by simpa using nsmul_mem hzm k) hz, one_groupMul, succ_nsmul]
      abel
  have hpz : p • z = 0 := by
    have hpm : (p : C ⧸ I) ∈ 𝔪 := by
      have := Ideal.mem_map_of_mem f hp
      simpa using this
    refine El.ext (Matrix.ext fun a b => ?_) (funext fun j => ?_)
    · rw [nsmul_y, Matrix.smul_apply, nsmul_eq_mul]
      exact hJ _ hpm _ (hz.1 a b)
    · rw [nsmul_e, Pi.smul_apply, nsmul_eq_mul]
      exact hJ _ hpm _ (hz.2 j)
  rw [res_iff, map_gpow_eq_gpow_map, hpow p, hpz, add_zero]

theorem gpow_prime_pow_eq_one_of_residually_trivial [IsLocalRing C] (t : Fin n → C) {p : ℕ} (hp : (p : C) ∈ maximalIdeal C) {K : ℕ}
    (hK : maximalIdeal C ^ K = ⊥) {g : El n C} (hg : g - 1 ∈ el (maximalIdeal C)) : transportedGroupPow t g (p ^ K) = 1 := by
  have h : ∀ j : ℕ, transportedGroupPow t g (p ^ j) - 1 ∈ el (maximalIdeal C ^ (j + 1)) := by
    intro j
    induction j with
    | zero => simpa [transportedGroupPow_one] using hg
    | succ j ih =>
      rw [show p ^ (j + 1) = p ^ j * p from pow_succ p j, gpow_mul_eq_gpow_gpow]
      exact gpow_prime_sub_one_mem_maximalIdeal_pow_succ t hp (by omega) ih
  have := idealElements_mono (Ideal.pow_le_pow_right (Nat.le_succ K)) (h K)
  rw [hK, mem_idealElements_bot, sub_eq_zero] at this
  exact this
end ring

section tame
variable {n : ℕ} {C : Type} [CommRing C]

theorem orderPolyShift_one (t : Fin n → C) (η : Fin (n + 1) → C) : orderPolyShift t η 1 = η 0 • (1 : Mat n C) := by
  rw [orderPolyShift, sub_self, Fin.sum_univ_succ]
  have h : ∀ i : Fin n, opow t (0 : Mat n C) ((Fin.succ i : Fin (n + 1)) : ℕ) = 0 := by
    intro i
    rw [Fin.val_succ, opow_succ, orderMul_zero]
  simp only [h, smul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, opow_zero]

theorem chart_constCoeff_mem_maximalIdeal [IsLocalRing C] (t : Fin n → C) {N : Ideal C} (hN : N ≤ maximalIdeal C) (η : Fin (n + 1) → C)
    {A B : Mat n C} (hA : A.map (Ideal.Quotient.mk (maximalIdeal C)) = 1) (hB : B.map (Ideal.Quotient.mk (maximalIdeal C)) = 1)
    (h : A.map (Ideal.Quotient.mk N) = 1 + orderPolyShift (Ideal.Quotient.mk N ∘ t) (Ideal.Quotient.mk N ∘ η) (B.map (Ideal.Quotient.mk N))) :
    η 0 ∈ maximalIdeal C := by
  set π := Ideal.Quotient.mk (maximalIdeal C)
  set φ := Ideal.Quotient.factor hN
  have hφ : ∀ c, φ (Ideal.Quotient.mk N c) = π c := fun c => Ideal.Quotient.factor_mk hN c
  have e1 : ∀ M : Mat n C, (M.map (Ideal.Quotient.mk N)).map φ = M.map π := fun M => by
    ext i k; simp [hφ]
  have h' := congrArg (fun M => φ.mapMatrix M) h
  simp only [map_add, map_one, RingHom.mapMatrix_apply, map_orderPolyShift, e1, hA, hB, orderPolyShift_one] at h'
  have h0 := congrFun (congrFun h' 0) 0
  simp only [Matrix.one_apply_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_one, Function.comp_apply, hφ,
    left_eq_add] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

theorem pow_mod_eq {M : Type} [Monoid M] {x : M} {e : ℕ} (h : x ^ e = 1) (m : ℕ) : x ^ (m % e) = x ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m e, pow_add, pow_mul, h, one_pow, mul_one]

theorem lc_toZModPow {p : ℕ} [Fact p.Prime] (k : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) k) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  refine ⟨Metric.closedBall x ((p : ℝ) ^ (-(k : ℤ))), IsUltrametricDist.isOpen_closedBall x hpos.ne',
    Metric.mem_closedBall_self hpos.le, fun y hy => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero] at hy
  exact hy

theorem exists_locallyConstant_hom_of_commute {p : ℕ} [hp : Fact p.Prime] {M : Type} [Monoid M] (a b : M) (hab : Commute a b) (K : ℕ)
    (ha : a ^ (p ^ (K + 1)) = 1) (hb : b ^ (p ^ (K + 1)) = 1) :
    ∃ χ : Multiplicative (ℤ_[p] × ℤ_[p]) →* M, IsLocallyConstant χ ∧ χ (.ofAdd (1, 0)) = a ∧ χ (.ofAdd (0, 1)) = b := by
  have h1 : 1 < p ^ (K + 1) := Nat.one_lt_pow (by omega) hp.out.one_lt
  have : Fact (1 < p ^ (K + 1)) := ⟨h1⟩
  have : NeZero (p ^ (K + 1)) := ⟨by omega⟩
  let u : ℤ_[p] → ℕ := fun z => (PadicInt.toZModPow (K + 1) z).val
  have hu : ∀ x y, u (x + y) = (u x + u y) % p ^ (K + 1) := fun x y => by
    simp only [u, map_add, ZMod.val_add]
  let χ : Multiplicative (ℤ_[p] × ℤ_[p]) →* M :=
    { toFun := fun z => a ^ u (Multiplicative.toAdd z).1 * b ^ u (Multiplicative.toAdd z).2
      map_one' := by simp [u]
      map_mul' := fun z w => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
        rw [hu, hu, pow_mod_eq ha, pow_mod_eq hb, pow_add a, pow_add b]
        simp only [mul_assoc]
        congr 1
        exact (hab.pow_pow _ _).left_comm _ }
  refine ⟨χ, ?_, ?_, ?_⟩
  · have c1 : IsLocallyConstant fun z : Multiplicative (ℤ_[p] × ℤ_[p]) => PadicInt.toZModPow (K + 1) (Multiplicative.toAdd z).1 :=
      (lc_toZModPow (K + 1)).comp_continuous (continuous_fst.comp continuous_toAdd)
    have c2 : IsLocallyConstant fun z : Multiplicative (ℤ_[p] × ℤ_[p]) => PadicInt.toZModPow (K + 1) (Multiplicative.toAdd z).2 :=
      (lc_toZModPow (K + 1)).comp_continuous (continuous_snd.comp continuous_toAdd)
    exact c1.comp₂ c2 fun i j => a ^ ZMod.val i * b ^ ZMod.val j
  · simp [χ, u, ZMod.val_one]
  · simp [χ, u, ZMod.val_one]
end tame

end ArtinAllFieldsProofs.LocallyConstantExtension
