import Gln.Functoriality.SmallRank.Lattices.LatticeTypes.ReductionOfSubspaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.ReductionSystems
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
noncomputable section
namespace ModularityOverCMFields
namespace LatticeReductionBounds
variable {E : Type} [Field E] [NumberField E] {w : Pl E}

theorem exists_pow_mul_valuation_le_one {l : ℕ} (hl : Valued.v (l : Ew E w) = WithZero.exp (-1 : ℤ)) (x : Ew E w) :
    ∃ r : ℕ, ∀ r' ≥ r, Valued.v ((l : Ew E w) ^ r' * x) ≤ 1 := by
  by_cases hx : Valued.v x = 0
  · exact ⟨0, fun r' _ => by rw [map_mul, hx, mul_zero]; exact zero_le⟩
  · refine ⟨(WithZero.log (Valued.v x)).toNat, fun r' hr => ?_⟩
    rw [map_mul, map_pow, hl, ← WithZero.exp_log hx, ← WithZero.exp_nsmul, ← WithZero.exp_add,
      ← WithZero.exp_zero, WithZero.exp_le_exp]
    simp only [nsmul_eq_mul]
    omega

theorem exists_pow_mul_matrix_valuation_le_one {l : ℕ} (hl : Valued.v (l : Ew E w) = WithZero.exp (-1 : ℤ))
    (A : Matrix (Fin 4) (Fin 4) (Ew E w)) :
    ∃ r : ℕ, ∀ r' ≥ r, ∀ i j, Valued.v ((l : Ew E w) ^ r' * A i j) ≤ 1 := by
  choose r hr using fun p : Fin 4 × Fin 4 => exists_pow_mul_valuation_le_one hl (A p.1 p.2)
  exact ⟨Finset.univ.sup r, fun r' h i j =>
    hr (i, j) r' ((Finset.le_sup (Finset.mem_univ (i, j))).trans h)⟩

theorem integralMatrix_of_mem_heckeCoset {j : ℕ} {δ : GLw w 4 } (h : δ ∈ HeckeDoubleCoset₂ w 4 j) : IsIntegralLocalMatrix₂ δ.val := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_Tset_iff_doubleCoset_dj.1 h
  have hd : IsIntegralLocalMatrix₂ (dj w 4 j).val := fun r s => by
    rw [diagUniformizer_val, diagonal_apply]
    split_ifs
    · exact valuation_uniformizer_lt_one₄.le
    · simp
    · simp
  rw [Units.val_mul, Units.val_mul]
  exact isIntegralLocalMatrix_mul_square (isIntegralLocalMatrix_mul_square (mem_integralGL_iff.1 ha).1 hd) (mem_integralGL_iff.1 hb).1

theorem uniformizerScalar_mul_apply (g : GLw w 4) (a b : Fin 4) : (zs w 4 * g).val a b = (pw w).val * g.val a b := by
  rw [Units.val_mul, scalarUniformizer_val₂, Matrix.smul_mul, Matrix.one_mul]
  rfl

theorem v_det_inv {j : ℕ} (hj : j ≤ 4) {δ : GLw w 4} (h : δ ∈ HeckeDoubleCoset₂ w 4 j) :
    Valued.v (δ⁻¹).val.det = WithZero.exp (j : ℤ) := by
  have h1 : Valued.v δ.val.det * Valued.v (δ⁻¹).val.det = 1 := by
    rw [← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, map_one]
  rw [v_det_T hj h] at h1
  rw [eq_inv_of_mul_eq_one_right h1, WithZero.exp_neg, inv_inv]

theorem mem_lattice_iff_uniformizer_smul_mem {η : GLw w 4} (y : Fin 4 → Ew E w) :
    y ∈ lat w 4 η ↔ (pw w).val • y ∈ lat w 4 (zs w 4 * η) := by
  have hf : ((zs w 4).val *ᵥ ·) = ((pw w).val • · : (Fin 4 → Ew E w) → _) := by
    funext z
    rw [scalarUniformizer_val₂, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [UnitarySimilitudeShimura.CC.lat_mul, hf]
  exact (Function.Injective.mem_set_image (smul_right_injective _ (pw w).ne_zero)).symm

theorem flat_one {U : Submodule (Ew E w) (Fin 4 → Ew E w)} {δ : GLw w 4} :
    MiddleDegreeVanishing.IsFLat U 1 δ ↔ lat w 4 δ = Lam (ReducedSubspace₂ U) := by
  unfold MiddleDegreeVanishing.IsFLat
  rw [lat_K (one_mem _), Set.ext_iff]
  simp only [mem_lattice_reducedSubspace]

theorem flat_inv {U : Submodule (Ew E w) (Fin 4 → Ew E w)} {η : GLw w 4}
    {P : Submodule (kw w) (Fin 4 → kw w)} (hl : lat w 4 (zs w 4 * η) = Lam P)
    (hR : Module.finrank (kw w) (ReducedSubspace₂ U) = 2) (hP : Module.finrank (kw w) P = 2) :
    MiddleDegreeVanishing.IsFLat U η 1 ↔ IsCompl (ReducedSubspace₂ U) P := by
  unfold MiddleDegreeVanishing.IsFLat
  rw [lat_K (one_mem _)]
  exact key (M := lat w 4 η) (fun y => by rw [mem_lattice_iff_uniformizer_smul_mem, hl]) hR hP

theorem count {U : Submodule (Ew E w) (Fin 4 → Ew E w)} (hR : Module.finrank (kw w) (ReducedSubspace₂ U) = 2) :
    Nat.card {η : GLw w 4 ⧸ KOs w 4 // η.out⁻¹ ∈ HeckeDoubleCoset₂ w 4 2 ∧ MiddleDegreeVanishing.IsFLat U η.out 1} =
      Nat.card {P : Submodule (kw w) (Fin 4 → kw w) // IsCompl (ReducedSubspace₂ U) P} := by
  have hS : ∀ η : {η : GLw w 4 ⧸ KOs w 4 // η.out⁻¹ ∈ HeckeDoubleCoset₂ w 4 2 ∧ MiddleDegreeVanishing.IsFLat U η.out 1},
      ∃ P : {P : Submodule (kw w) (Fin 4 → kw w) // IsCompl (ReducedSubspace₂ U) P},
        lat w 4 (zs w 4 * η.1.out) = Lam P.1 := fun η => by
    have h : zs w 4 * η.1.out ∈ HeckeDoubleCoset₂ w 4 2 := (inv_T (j := 2) (by norm_num) _).1 η.2.1
    obtain ⟨S, hSf, hSl⟩ := exists_subspace_lat_eq_of_mem_Tset (j := 2) (n := 4) (by norm_num) h
    exact ⟨⟨S, (flat_inv hSl hR hSf).1 η.2.2⟩, hSl⟩
  choose f hf using hS
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun η η' e => ?_, fun P => ?_⟩)
  · have h0 := lat_inj (((hf η).trans (by rw [e])).trans (hf η').symm)
    have h1 : (η'.1.out)⁻¹ * η.1.out ∈ KOs w 4 := by
      have : (zs w 4 * η'.1.out)⁻¹ * (zs w 4 * η.1.out) = (η'.1.out)⁻¹ * η.1.out := by group
      rwa [this] at h0
    apply Subtype.ext
    rw [← QuotientGroup.out_eq' η.1, ← QuotientGroup.out_eq' η'.1]
    exact (QuotientGroup.eq.2 h1).symm
  · obtain ⟨P, hP⟩ := P
    have hPf : Module.finrank (kw w) P = 2 := by
      have := Submodule.finrank_add_eq_of_isCompl hP
      rw [Module.finrank_fin_fun, hR] at this
      omega
    obtain ⟨δ, hδ, hl⟩ := exists_mem_Tset_lat_eq_Lam (j := 2) (n := 4) (by norm_num) P hPf
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KOs w 4) ((zs w 4)⁻¹ * δ)
    have h1 : zs w 4 * ((((zs w 4)⁻¹ * δ : GLw w 4) : GLw w 4 ⧸ KOs w 4)).out = δ * k := by
      rw [hk]; group
    have hlat : lat w 4 (zs w 4 * ((((zs w 4)⁻¹ * δ : GLw w 4) : GLw w 4 ⧸ KOs w 4)).out) = Lam P := by
      rw [h1, lat_mul_K _ k.2, hl]
    have hT := (inv_T (j := 2) (by norm_num) _).2 (h1 ▸ LocalHeckeLift.mul_mem_Tset_right k.2 hδ)
    refine ⟨⟨_, hT, (flat_inv hlat hR hPf).2 hP⟩, Subtype.ext (Lam_inj ?_)⟩
    exact (hf _).symm.trans hlat

end LatticeReductionBounds
end ModularityOverCMFields

open ModularityOverCMFields.LatticeReductionBounds in
theorem MiddleDegreeVanishing.latticeTypes_holds : MiddleDegreeVanishing.HeckeTypeLattices := by
  intro E _ _ u l hd
  have hl := hd.2
  refine ⟨fun δ => ?_, fun j hj δ hδ => ⟨⟨?_, ?_⟩, integralMatrix_of_mem_heckeCoset hδ, ?_⟩, fun U hU => ?_⟩
  · obtain ⟨r, hr⟩ := exists_pow_mul_matrix_valuation_le_one hl δ.val
    obtain ⟨r₂, hr₂⟩ := exists_pow_mul_matrix_valuation_le_one hl (δ⁻¹).val
    exact ⟨max r r₂, fun r' h => ⟨hr r' (le_of_max_le_left h), hr₂ r' (le_of_max_le_right h)⟩⟩
  · intro a b
    rw [pow_one, map_mul]
    exact mul_le_one' (by rw [hl]; exact (WithZero.exp_le_exp.2 (by omega)).trans_eq WithZero.exp_zero) (integralMatrix_of_mem_heckeCoset hδ a b)
  · intro a b
    have h : UnitarySimilitudeShimura.CC.zs u 4 * δ⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u 4 (4 - j) := (UnitarySimilitudeShimura.CC.inv_T hj _).1 (by rwa [inv_inv])
    have := integralMatrix_of_mem_heckeCoset h a b
    rwa [uniformizerScalar_mul_apply, map_mul, UnitarySimilitudeShimura.CC.valuation_uniformizer₃, ← hl, ← map_mul, ← pow_one (l : DefiniteUnitaryGroup.Ew E u)] at this
  · rw [map_mul, map_pow, hl, v_det_inv hj hδ, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 1
    push_cast [Nat.cast_sub hj]
    simp
    ring
  · have hR := finrank_reducedSubspace_eq_two hU
    obtain ⟨δ', hδ', hl'⟩ := UnitarySimilitudeShimura.CC.exists_mem_Tset_lat_eq_Lam (j := 2) (n := 4) (by norm_num) (ReducedSubspace₂ U) hR
    refine ⟨fun δ h => ?_, ⟨δ', flat_one.2 hl'⟩, ?_⟩
    · have h0 := UnitarySimilitudeShimura.CC.lat_inj ((flat_one.1 h).trans hl'.symm)
      have := UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right h0 hδ'
      rwa [mul_inv_cancel_left] at this
    · rw [count hR, card_compl (ReducedSubspace₂ U) hR (b := 2) (by simp), Nat.card_eq_fintype_card, UnitarySimilitudeShimura.CC.card_residueField_eq, hd.1]

end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace ModularityOverCMFields
namespace AdaptedLatticeKernels
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem upper_Wd {T : Matrix (Fin n) (Fin n) (Ew E w)} {d : ℕ} (h : ∀ i j, j < i → T i j = 0)
    {x : Fin n → Ew E w} (hx : x ∈ FirstCoordsSubspace (Ew E w) n d) : T *ᵥ x ∈ FirstCoordsSubspace (Ew E w) n d := by
  refine mem_Wd.2 fun i hi => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j < i
  · rw [h i j hj, zero_mul]
  · rw [mem_Wd.1 hx j (by have : i.val ≤ j.val := not_lt.1 hj; omega), mul_zero]

theorem adapted (U : Submodule (Ew E w) (Fin n → Ew E w)) :
    ∃ k ∈ KOs w n, ∀ x, x ∈ U ↔ (k⁻¹).val *ᵥ x ∈ FirstCoordsSubspace (Ew E w) n (Module.finrank (Ew E w) U) := by
  have hd : Module.finrank (Ew E w) U ≤ n := by
    have := Submodule.finrank_le U
    rwa [Module.finrank_fin_fun] at this
  obtain ⟨e, he⟩ := exists_equiv' (FirstCoordsSubspace (Ew E w) n (Module.finrank (Ew E w) U)) U (finrank_Wd hd)
  have hu : IsUnit (LinearMap.toMatrix' e.toLinearMap).det := by
    rw [LinearMap.det_toMatrix']; exact LinearEquiv.isUnit_det' e
  let h : GLw w n := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hu.ne_zero
  obtain ⟨k, hk, H⟩ := SymplecticTransfer.exists_upper h⁻¹ n
  have hk' : k ∈ KOs w n := by rw [LocalHeckeLift.kos_eq]; exact hk
  refine ⟨k, hk', ?_⟩
  have hsub : ∀ x ∈ FirstCoordsSubspace (Ew E w) n (Module.finrank (Ew E w) U), k.val *ᵥ x ∈ U := fun x hx => by
    have e1 : k.val = h.val * (h⁻¹ * k).val := by rw [← Units.val_mul, mul_inv_cancel_left]
    rw [e1, ← Matrix.mulVec_mulVec]
    have hT := upper_Wd (T := (h⁻¹ * k).val) (fun i j hij => H i j hij (by omega)) hx
    show LinearMap.toMatrix' e.toLinearMap *ᵥ _ ∈ U
    rw [LinearMap.toMatrix'_mulVec, ← he]
    exact ⟨_, hT, rfl⟩
  have hinj : Function.Injective k.val.mulVecLin := fun a b hab => by
    have := congrArg ((k⁻¹).val *ᵥ ·) hab
    simpa [Matrix.mulVec_mulVec] using this
  have heq : (FirstCoordsSubspace (Ew E w) n (Module.finrank (Ew E w) U)).map k.val.mulVecLin = U := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hsub x hx
    · rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, finrank_Wd hd]
  intro x
  constructor
  · intro hx
    rw [← heq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa [Matrix.mulVec_mulVec] using hy
  · intro hx
    simpa [Matrix.mulVec_mulVec] using hsub _ hx

theorem valuation_dotProduct_le_one₂ {x y : Fin n → Ew E w} (hx : ∀ i, Valued.v (x i) ≤ 1) (hy : ∀ i, Valued.v (y i) ≤ 1) :
    Valued.v (x ⬝ᵥ y) ≤ 1 :=
  Valuation.map_sum_le _ fun i _ => by
    rw [map_mul]; exact mul_le_one' (hx i) (hy i)

theorem lt_one_le {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

variable {u : Pl E}
open MiddleDegreeVanishing (VLf LocalGL4 perp)

theorem exists_int_sub (U : Submodule (Ew E u) (VLf u)) (y : VLf u)
    (h : ∀ m, MiddleDegreeVanishing.IsIntegralVector₄ m → m ∈ perp U → Valued.v (y ⬝ᵥ m) ≤ 1) : ∃ a ∈ U, MiddleDegreeVanishing.IsIntegralVector₄ (y - a) := by
  obtain ⟨k, hk, H⟩ := adapted U
  obtain ⟨h1, h2⟩ := mem_integralGL_iff.1 hk
  set d := Module.finrank (Ew E u) U
  set t := (k⁻¹).val *ᵥ y with ht
  have hti : ∀ j : Fin 4, ¬ j.val < d → Valued.v (t j) ≤ 1 := fun j hj => by
    have e : t j = y ⬝ᵥ (((k⁻¹).val)ᵀ *ᵥ Pi.single j 1) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ht, dotProduct_comm]; simp
    rw [e]
    refine h _ (fun i => ?_) (fun z hz => ?_)
    · simp only [Matrix.mulVec_single_one, Matrix.col_apply]
      exact h2 j i
    · rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      simpa using mem_Wd.1 ((H z).1 hz) j hj
  let a' : VLf u := fun i => if i.val < d then t i else 0
  refine ⟨k.val *ᵥ a', (H _).2 ?_, ?_⟩
  · have : (k⁻¹).val *ᵥ (k.val *ᵥ a') = a' := by simp [Matrix.mulVec_mulVec]
    rw [this]; exact mem_Wd.2 fun i hi => by simp [a', hi]
  · have e : y - k.val *ᵥ a' = k.val *ᵥ (t - a') := by
      rw [Matrix.mulVec_sub, ht]; simp [Matrix.mulVec_mulVec]
    rw [e]
    refine (isIntegralLocalVector_mulVec_and_integralLift h1 fun i => ?_).1
    by_cases hi : i.val < d
    · simp [a', hi]
    · simpa [a', hi] using hti i hi

theorem int_of_exists (U : Submodule (Ew E u) (VLf u)) {y m : VLf u} (h : ∃ a ∈ U, MiddleDegreeVanishing.IsIntegralVector₄ (y - a))
    (hm : MiddleDegreeVanishing.IsIntegralVector₄ m) (hp : m ∈ perp U) : Valued.v (y ⬝ᵥ m) ≤ 1 := by
  obtain ⟨a, ha, hy⟩ := h
  have : y ⬝ᵥ m = (y - a) ⬝ᵥ m := by
    rw [sub_dotProduct, dotProduct_comm a m, hp a ha, sub_zero]
  rw [this]; exact valuation_dotProduct_le_one₂ hy hm

theorem dual_iff {δ : LocalGL4 u} {W U : Submodule (Ew E u) (VLf u)} (hU : perp U = W.comap δ.val.mulVecLin) (y : VLf u) :
    (∃ a ∈ U, MiddleDegreeVanishing.IsIntegralVector₄ (δ.valᵀ *ᵥ y - a)) ↔
      ∀ m ∈ UnitarySimilitudeShimura.lat u 4 δ ∩ (W : Set (VLf u)), Valued.v (y ⬝ᵥ m) ≤ 1 := by
  have key : ∀ n, y ⬝ᵥ (δ.val *ᵥ n) = (δ.valᵀ *ᵥ y) ⬝ᵥ n := fun n => by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  constructor
  · rintro h m ⟨⟨n, hn, rfl⟩, hmW⟩
    rw [key]
    exact int_of_exists U h hn (by rw [hU]; exact hmW)
  · intro h
    refine exists_int_sub U _ fun n hn hp => ?_
    rw [← key]
    rw [hU] at hp
    exact h _ ⟨⟨n, hn, rfl⟩, hp⟩

theorem dual_same {δ δ' : LocalGL4 u} {W U U' : Submodule (Ew E u) (VLf u)} (hU : perp U = W.comap δ.val.mulVecLin)
    (hU' : perp U' = W.comap δ'.val.mulVecLin) (hl : UnitarySimilitudeShimura.lat u 4 δ ∩ (W : Set (VLf u)) = UnitarySimilitudeShimura.lat u 4 δ' ∩ (W : Set (VLf u)))
    (y : VLf u) : (∃ a ∈ U, MiddleDegreeVanishing.IsIntegralVector₄ (δ.valᵀ *ᵥ y - a)) ↔ ∃ a ∈ U', MiddleDegreeVanishing.IsIntegralVector₄ (δ'.valᵀ *ᵥ y - a) := by
  rw [dual_iff hU, dual_iff hU', hl]

theorem quot_iff {δ : LocalGL4 u} (W : Submodule (Ew E u) (VLf u)) (y : VLf u) :
    (∃ a ∈ W.comap δ.val.mulVecLin, MiddleDegreeVanishing.IsIntegralVector₄ ((δ⁻¹).val *ᵥ y - a)) ↔ W.mkQ y ∈ W.mkQ '' UnitarySimilitudeShimura.lat u 4 δ := by
  have hc : ∀ x : VLf u, δ.val *ᵥ ((δ⁻¹).val *ᵥ x) = x := fun x => by simp [Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨a, ha, hi⟩
    refine ⟨_, ⟨_, hi, rfl⟩, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Matrix.mulVec_sub, hc]
    have : y - δ.val *ᵥ a - y = - (δ.val *ᵥ a) := by abel
    rw [this]; exact W.neg_mem ha
  · rintro ⟨_, ⟨n, hn, rfl⟩, e⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at e
    refine ⟨(δ⁻¹).val *ᵥ y - n, ?_, ?_⟩
    · show δ.val *ᵥ ((δ⁻¹).val *ᵥ y - n) ∈ W
      rw [Matrix.mulVec_sub, hc]
      have : y - δ.val *ᵥ n = - (δ.val *ᵥ n - y) := by abel
      rw [this]; exact W.neg_mem e
    · have : (δ⁻¹).val *ᵥ y - ((δ⁻¹).val *ᵥ y - n) = n := by abel
      rw [this]; exact hn
end AdaptedLatticeKernels
end ModularityOverCMFields
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace ModularityOverCMFields
namespace AdaptedLatticeKernels
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem integralMatrix_adjugate₂ {M : Matrix (Fin n) (Fin n) (Ew E w)} (hM : IsIntegralLocalMatrix₂ M) : IsIntegralLocalMatrix₂ M.adjugate := by
  have e : M.adjugate = (integralLiftMatrix M).adjugate.map (co w) := by
    conv_lhs => rw [← co_integralLiftMatrix hM]
    exact (RingHom.map_adjugate (co w) (integralLiftMatrix M)).symm
  rw [e]; exact fun i j => int_co _

theorem K_of_sub {γ δ : GLw w n} (h : lat w n δ ⊆ lat w n γ) (hd : Valued.v δ.val.det = Valued.v γ.val.det) :
    γ⁻¹ * δ ∈ KOs w n := by
  have hI : IsIntegralLocalMatrix₂ (γ⁻¹ * δ).val := fun i j => by
    have h1 : δ.val *ᵥ Pi.single j 1 ∈ lat w n δ := ⟨Pi.single j 1, fun k => by
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk], rfl⟩
    obtain ⟨y, hy, hy'⟩ := h h1
    have h2 : (γ⁻¹ * δ).val *ᵥ Pi.single j 1 = y := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hy', Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    have h3 := congrFun h2 i
    rw [Matrix.mulVec_single_one] at h3
    have h4 : (γ⁻¹ * δ).val i j = y i := by rw [← h3]; rfl
    rw [h4]; exact hy i
  have hγ0 : Valued.v γ.val.det ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (γ.isUnit.map Matrix.detMonoidHom).ne_zero
  have hdet : Valued.v (γ⁻¹ * δ).val.det = 1 := by
    have e : γ.val.det * (γ⁻¹ * δ).val.det = δ.val.det := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel_left]
    have e2 := congrArg Valued.v e
    rw [map_mul, hd] at e2
    exact mul_left_cancel₀ hγ0 (e2.trans (mul_one _).symm)
  refine mem_integralGL_iff.2 ⟨hI, fun i j => ?_⟩
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul,
    map_inv₀, hdet, inv_one, one_mul]
  exact integralMatrix_adjugate₂ hI i j

variable {u : Pl E}
open MiddleDegreeVanishing (VLf LocalGL4 IsFLat)

theorem lat_one (y : VLf u) : y ∈ UnitarySimilitudeShimura.lat u 4 (1 : LocalGL4 u) ↔ MiddleDegreeVanishing.IsIntegralVector₄ y := by
  constructor
  · rintro ⟨z, hz, e⟩
    have : y = z := by simpa using e
    rw [this]; exact hz
  · intro h; exact ⟨y, h, by simp⟩

theorem flat_iff {δ : LocalGL4 u} {W : Submodule (Ew E u) (VLf u)} (hW : Module.finrank (Ew E u) W = 2) {ϖ : Ew E u}
    (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (hI : IsIntegralLocalMatrix₂ δ.val) (hd : Valued.v δ.val.det = WithZero.exp (-2 : ℤ)) :
    (∀ m ∈ UnitarySimilitudeShimura.lat u 4 δ, ∃ a ∈ W, ∃ b, MiddleDegreeVanishing.IsIntegralVector₄ b ∧ m = ϖ • b + a) ↔ IsFLat W 1 δ := by
  have h0 : ϖ ≠ 0 := unif_ne hϖ
  constructor
  · intro H
    obtain ⟨k, hk, Hk⟩ := adapted W
    rw [hW] at Hk
    obtain ⟨k1, k2⟩ := mem_integralGL_iff.1 hk
    let D : LocalGL4 u := Matrix.GeneralLinearGroup.mkOfDetNeZero
      (diagonal fun i : Fin 4 => if i.val < 2 then 1 else ϖ) (by
        rw [det_diagonal, Fin.prod_univ_four]; simp [h0])
    have hDdet : Valued.v D.val.det = WithZero.exp (-2 : ℤ) := by
      show Valued.v (diagonal fun i : Fin 4 => if i.val < 2 then 1 else ϖ).det = _
      rw [det_diagonal, Fin.prod_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [e3]
      norm_num
      rw [hϖ, ← WithZero.exp_add]; norm_num
    have hM : ∀ a ∈ W, MiddleDegreeVanishing.IsIntegralVector₄ a → ∀ b, MiddleDegreeVanishing.IsIntegralVector₄ b → ∀ c : Ew E u, Valued.v c < 1 →
        a + c • b ∈ UnitarySimilitudeShimura.lat u 4 (k * D) := fun a haW ha b hb c hc => by
      have hA := (isIntegralLocalVector_mulVec_and_integralLift k2 ha).1
      have hB := (isIntegralLocalVector_mulVec_and_integralLift k2 hb).1
      have hz := mem_Wd.1 ((Hk a).1 haW)
      set A := (k⁻¹).val *ᵥ a
      set B := (k⁻¹).val *ᵥ b
      have ht : (k⁻¹).val *ᵥ (a + c • b) = A + c • B := by rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      let x : VLf u := fun i => if i.val < 2 then (A + c • B) i else ϖ⁻¹ * (A + c • B) i
      have hvc : Valued.v (ϖ⁻¹ * c) ≤ 1 := by
        rw [map_mul, map_inv₀, hϖ]
        exact inv_mul_le_one_of_le₀ (lt_one_le hc) zero_le
      refine ⟨x, fun i => ?_, ?_⟩
      · by_cases hi : i.val < 2
        · simp only [x, if_pos hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine (Valuation.map_add_le _ (hA i) ?_)
          rw [map_mul]; exact mul_le_one' hc.le (hB i)
        · simp only [x, if_neg hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz i hi, zero_add]
          rw [← mul_assoc, map_mul]; exact mul_le_one' hvc (hB i)
      · have hD : D.val *ᵥ x = A + c • B := by
          funext i
          show ((diagonal fun i : Fin 4 => if i.val < 2 then 1 else ϖ) *ᵥ x) i = _
          rw [Matrix.mulVec_diagonal]
          by_cases hi : i.val < 2
          · simp only [x, if_pos hi, one_mul]
          · simp only [x, if_neg hi]; rw [mul_inv_cancel_left₀ h0]
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, hD, ← ht]
        simp [Matrix.mulVec_mulVec]
    have hϖ1 : Valued.v ϖ < 1 := by
      rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    have hdec : ∀ m ∈ UnitarySimilitudeShimura.lat u 4 δ, ∃ a ∈ W, MiddleDegreeVanishing.IsIntegralVector₄ a ∧ ∃ b, MiddleDegreeVanishing.IsIntegralVector₄ b ∧ m = a + ϖ • b := fun m hm => by
      obtain ⟨a, ha, b, hb, e⟩ := H m hm
      refine ⟨a, ha, ?_, b, hb, by rw [e, add_comm]⟩
      obtain ⟨z, hz, ez⟩ := hm
      have hmi := (isIntegralLocalVector_mulVec_and_integralLift hI hz).1
      rw [← ez] at hmi
      have : a = m - ϖ • b := by rw [e]; abel
      intro i
      rw [this, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine (Valuation.map_sub_le _ (hmi i) ?_)
      rw [map_mul]; exact mul_le_one' hϖ1.le (hb i)
    have hsub : UnitarySimilitudeShimura.lat u 4 δ ⊆ UnitarySimilitudeShimura.lat u 4 (k * D) := fun m hm => by
      obtain ⟨a, ha, hai, b, hb, e⟩ := hdec m hm
      rw [e]; exact hM a ha hai b hb ϖ hϖ1
    have hdet : Valued.v δ.val.det = Valued.v (k * D).val.det := by
      rw [hd, Units.val_mul, Matrix.det_mul, map_mul, v_det_K hk, one_mul, hDdet]
    have hlat : UnitarySimilitudeShimura.lat u 4 δ = UnitarySimilitudeShimura.lat u 4 (k * D) := by
      have := lat_mul_K (k * D) (K_of_sub hsub hdet)
      rwa [mul_inv_cancel_left] at this
    intro y
    constructor
    · intro hy
      obtain ⟨a, ha, hai, b, hb, e⟩ := hdec y hy
      exact ⟨a, ⟨(lat_one a).2 hai, ha⟩, b, (lat_one b).2 hb, ϖ, hϖ1, e⟩
    · rintro ⟨a, ⟨ha, haW⟩, b, hb, c, hc, rfl⟩
      rw [hlat]; exact hM a haW ((lat_one a).1 ha) b ((lat_one b).1 hb) c hc
  · intro H m hm
    obtain ⟨a, ⟨_, haW⟩, b, hb, c, hc, e⟩ := (H m).1 hm
    refine ⟨a, haW, (ϖ⁻¹ * c) • b, fun i => ?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, map_mul, map_inv₀, hϖ]
      exact mul_le_one' (inv_mul_le_one_of_le₀ (lt_one_le hc) zero_le) ((lat_one b).1 hb i)
    · rw [e, smul_smul, mul_inv_cancel_left₀ h0, add_comm]
end AdaptedLatticeKernels
end ModularityOverCMFields
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace ModularityOverCMFields
namespace AdaptedLatticeKernels
open MiddleDegreeVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob Ord KEq)
open _root_.UnitaryShimuraModels.AbS
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem v_inv_det (δ : LocalGL4 u) : Valued.v (δ⁻¹).val.det = (Valued.v δ.val.det)⁻¹ := by
  rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀]

theorem exists_val {l r : ℕ} (hl : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) {δ : LocalGL4 u} (hB : IsBoundedDenominator₂ l r δ) :
    ∃ a : ℕ, Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * (δ⁻¹).val.det) = WithZero.exp (-(a : ℤ)) := by
  have hl0 : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := UnitarySimilitudeShimura.CC.unif_ne hl
  set M := (l : DefiniteUnitaryGroup.Ew E u) ^ r • (δ⁻¹).val with hMd
  have hM : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ M := fun i j => by simpa [M] using hB.2 i j
  have e : (l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * (δ⁻¹).val.det = M.det := by
    rw [hMd, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm r 4]
  have hd0 : (δ⁻¹).val.det ≠ 0 := ((δ⁻¹).isUnit.map Matrix.detMonoidHom).ne_zero
  have hne : Valued.v M.det ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← e]; exact mul_ne_zero (pow_ne_zero _ hl0) hd0
  have hle : Valued.v M.det ≤ 1 := by
    have e2 : M.det = UnitarySimilitudeShimura.CC.co u (UnitarySimilitudeShimura.CC.integralLiftMatrix M).det := by
      conv_lhs => rw [← UnitarySimilitudeShimura.CC.co_integralLiftMatrix hM]
      exact (RingHom.map_det (UnitarySimilitudeShimura.CC.co u) (UnitarySimilitudeShimura.CC.integralLiftMatrix M)).symm
    rw [e2]; exact UnitarySimilitudeShimura.CC.int_co _
  rw [e]
  rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  refine ⟨(-(WithZero.log (Valued.v M.det))).toNat, ?_⟩
  conv_lhs => rw [← WithZero.exp_log hne]
  congr 1
  omega

variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {κ : Type} [Field κ] {g : ℕ}
  {L : SplitPlaceIdempotents₂ O W} {w : W} {t : ℕ}

theorem ker₁ {S : ReductionSystem₂ κ g L w u t} {p : S.P} {δ : LocalGL4 u} {r : ℕ} {φ : Hom (S.ob p).X (S.ob (S.act p δ)).X}
    (hφ : S.Red p δ r φ) (hz : ∀ y, S.s₁ (S.act p δ) y = 0 ↔ ∃ a ∈ S.W₂ (S.act p δ), IsIntegralVector₄ (y - a))
    (hW : S.W₂ (S.act p δ) = (S.W₂ p).comap δ.val.mulVecLin) (y : VLf u) :
    Hom.app φ _ (S.s₁ p y) = 0 ↔ (S.W₂ p).mkQ (L.l ^ r • y) ∈ (S.W₂ p).mkQ '' UnitarySimilitudeShimura.lat u 4 δ := by
  have e : Hom.app φ _ (S.s₁ p y) = S.s₁ (S.act p δ) (L.l ^ r • ((δ⁻¹).val *ᵥ y)) := by
    have := hφ.h₁ ((δ⁻¹).val *ᵥ y)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at this
    rw [this, map_nsmul]
  have e2 : (δ⁻¹).val *ᵥ (L.l ^ r • y) = L.l ^ r • ((δ⁻¹).val *ᵥ y) := Matrix.mulVec_smul _ _ _
  rw [e, hz, hW, ← ModularityOverCMFields.AdaptedLatticeKernels.quot_iff, e2]

theorem ker₂ {S : ReductionSystem₂ κ g L w u t} {p : S.P} {δ : LocalGL4 u} {r : ℕ} {φ : Hom (S.ob p).X (S.ob (S.act p δ)).X}
    (hφ : S.Red p δ r φ) (hz : ∀ y, S.s₂ (S.act p δ) y = 0 ↔ ∃ a ∈ conn (S.s₂ (S.act p δ)), IsIntegralVector₄ (y - a))
    (y : VLf u) : Hom.app φ _ (S.s₂ p y) = 0 ↔
      ∃ a ∈ conn (S.s₂ (S.act p δ)), IsIntegralVector₄ (δ.valᵀ *ᵥ (L.l ^ r • y) - a) := by
  have e : Hom.app φ _ (S.s₂ p y) = S.s₂ (S.act p δ) (L.l ^ r • (δ.valᵀ *ᵥ y)) := by
    have := hφ.h₂ (δ.valᵀ *ᵥ y)
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one, Matrix.one_mulVec] at this
    rw [this, map_nsmul]
  have e2 : δ.valᵀ *ᵥ (L.l ^ r • y) = L.l ^ r • (δ.valᵀ *ᵥ y) := Matrix.mulVec_smul _ _ _
  rw [e, hz, e2]
end AdaptedLatticeKernels
end ModularityOverCMFields
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob Ord KEq)
open _root_.UnitaryShimuraModels.AbS

theorem reductionSystemEq_of_heckeTypeLattices (hR : ReductionSystemSubspaces₂) (hP : IsogenyDeterminedByKernelPoints) (hF : FrobeniusAtPlaceRecognition) (hL : HeckeTypeLattices) : RSysEq := by
  intro O _ _ _ _ _ W _ L g κ _ _ E _ _ u w t S hl hdeg hnt p δ δ' r φ φ' hB hB' hφ hφ'
  have hw := hR O W L g κ E u w t S hl hdeg hnt
  have hl0 : (L.l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := UnitarySimilitudeShimura.CC.unif_ne hdeg.2
  constructor
  · intro hb hs
    obtain ⟨a, ha⟩ := ModularityOverCMFields.AdaptedLatticeKernels.exists_val hdeg.2 hB
    have ha' : Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * (δ'⁻¹).val.det) = WithZero.exp (-(a : ℤ)) := by
      rw [← ha, map_mul, map_mul, ModularityOverCMFields.AdaptedLatticeKernels.v_inv_det, ModularityOverCMFields.AdaptedLatticeKernels.v_inv_det, hs.2.2]
    refine hP O W L g κ hl w r t (S.ob p) (S.ob (S.act p δ)) (S.ob (S.act p δ')) (S.c p) (S.c _) (S.c _) φ φ' a hnt
      (S.rk p) (S.pol p) (S.pol _) (S.pol _) hφ.atPlace₃ hφ'.atPlace₃ hb (hφ.dg a ha).1 (hφ'.dg a ha').1 ?_
    rintro x (hx | hx)
    · obtain ⟨n, hn, -⟩ := id hx
      obtain ⟨y, -, rfl⟩ := (S.sp₁ p).surj n x hx hn
      rw [ModularityOverCMFields.AdaptedLatticeKernels.ker₁ hφ (hw (S.act p δ)).2.1 ((hw p).1 δ).2,
        ModularityOverCMFields.AdaptedLatticeKernels.ker₁ hφ' (hw (S.act p δ')).2.1 ((hw p).1 δ').2, hs.2.1]
    · obtain ⟨n, hn, -⟩ := id hx
      obtain ⟨y, -, rfl⟩ := (S.sp₂ p).surj n x hx hn
      rw [ModularityOverCMFields.AdaptedLatticeKernels.ker₂ hφ (hw (S.act p δ)).2.2.1, ModularityOverCMFields.AdaptedLatticeKernels.ker₂ hφ' (hw (S.act p δ')).2.2.1]
      exact ModularityOverCMFields.AdaptedLatticeKernels.dual_same ((hw p).1 δ).1 ((hw p).1 δ').1 hs.1 _
  · intro hO hT hr
    subst hr
    obtain ⟨-, hT2, -⟩ := hL E u L.l hdeg
    obtain ⟨-, hint, hv⟩ := hT2 2 (by norm_num) δ hT
    have hv' : Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (4 * 1) * (δ⁻¹).val.det) = WithZero.exp (-((2 : ℕ) : ℤ)) := hv
    have hTyp : L.IsHeckeTypeIsogeny w 2 (S.c p) (S.c (S.act p δ)) φ :=
      { toAtW := hφ.atPlace₃, dv := hφ.dv hint, dg := (hφ.dg 2 hv').1, dgc := (hφ.dg 2 hv').2 }
    obtain ⟨hW12, hfin⟩ := (hw p).2.2.2.2.1 hO
    have hdet : Valued.v δ.val.det = WithZero.exp (-2 : ℤ) := by
      simpa using UnitarySimilitudeShimura.CC.v_det_T (j := 2) (by norm_num) hT
    rw [(hF O W L g κ hl w t (S.ob p) (S.ob (S.act p δ)) (S.c p) (S.c _) hnt (S.rk p) (S.pol p) (S.pol _)).2.1 φ hTyp hO,
      ← ModularityOverCMFields.AdaptedLatticeKernels.flat_iff hfin hdeg.2 hint hdet, hW12]
    have h1 : ∀ y : VLf u, L.l ^ 1 • y = (L.l : DefiniteUnitaryGroup.Ew E u) • y := fun y => by
      rw [pow_one, Nat.cast_smul_eq_nsmul]
    have hz := (hw p).2.1
    have hk := fun y => ModularityOverCMFields.AdaptedLatticeKernels.ker₁ hφ (hw (S.act p δ)).2.1 ((hw p).1 δ).2 y
    constructor
    · intro H m hm
      have hy : (L.l : DefiniteUnitaryGroup.Ew E u) • ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • m) = m := smul_inv_smul₀ hl0 m
      have hk0 := (hk ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • m)).2 ⟨m, hm, by rw [h1, hy]⟩
      obtain ⟨a, ha, hi⟩ := (hz _).1 (H _ (And.intro hk0 ((S.sp₁ p).pr _)))
      refine ⟨(L.l : DefiniteUnitaryGroup.Ew E u) • a, (S.W₂ p).smul_mem _ ha, _, hi, ?_⟩
      rw [smul_sub, hy]; abel
    · rintro H x ⟨hx, hpr⟩
      obtain ⟨n, hn, -⟩ := id hpr
      obtain ⟨y, -, rfl⟩ := (S.sp₁ p).surj n x hpr hn
      obtain ⟨m, hm, e⟩ := (hk y).1 hx
      obtain ⟨a, ha, b, hb, rfl⟩ := H m hm
      rw [h1, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at e
      have e3 : a - ((L.l : DefiniteUnitaryGroup.Ew E u) • b + a - (L.l : DefiniteUnitaryGroup.Ew E u) • y) = (L.l : DefiniteUnitaryGroup.Ew E u) • (y - b) := by
        rw [smul_sub]; abel
      have e2 : y - b ∈ S.W₂ p := by
        have := (S.W₂ p).smul_mem ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹) ((S.W₂ p).sub_mem ha e)
        rwa [e3, inv_smul_smul₀ hl0] at this
      exact (hz y).2 ⟨y - b, e2, by rw [sub_sub_cancel]; exact hb⟩
end MiddleDegreeVanishing
end
end
