import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.DividedDifferences
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
namespace ArtinAllFields.EisensteinContinuation₃.IwasawaFiniteMaps
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Module
variable {p : ℕ} {A B R k : Type} [CommRing A] [CommRing B] [CommRing R] [Field k]

theorem finite_push {G H : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
    [IsCNL A] [PComplete p A] (φ : G →ₜ* H) (n : ℕ) (h : ∀ b : H, ∃ a, φ a = b ^ p ^ n) : (push A φ).toRingHom.Finite := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup H, ∀ b ∈ U, ∃ a, φ a = b := ⟨⟨_, IsFiniteZpModule.isOpen_range_pow H n⟩, by rintro _ ⟨b, rfl⟩; exact h b⟩
  have := Fintype.ofFinite (H ⧸ U.toSubgroup)
  have : IsLocalHom (push A φ).toRingHom := ⟨fun a => IsUnit.of_map (push A φ) a⟩
  have le : RingHom.ker (proj (A := A) U) ≤ (maximalIdeal _).map (push A φ).toRingHom := by
    rw [ker_proj]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := hU b hb
    simpa using Ideal.mem_map_of_mem (push A φ).toRingHom (I := maximalIdeal _) (x := of A a - 1) (by simp [Iwasawa.isUnit_iff])
  have key := PointAux.nakayama (push A φ).toRingHom (maximalIdeal _) (.of_isLocalRing _ _ (map_maximalIdeal_lt_top _).ne)
    (fun q : H ⧸ U.toSubgroup => of A q.out) fun b => ⟨fun q => algebraMap A _ ((proj U b).coeff q), le (by
      rw [RingHom.sub_mem_ker_iff]; ext; simp)⟩
  let _ := (push A φ).toRingHom.toAlgebra
  exact ⟨Submodule.fg_def.2 ⟨_, Set.finite_range fun q : H ⧸ U.toSubgroup => of A q.out,
    eq_top_iff.2 fun b _ => (Submodule.mem_span_range_iff_exists_fun _).2 (key b)⟩⟩

theorem isCont_finite [IsCNL A] [IsCNL B] {T X : Type} [TopologicalSpace T] [AddCommGroup X] [Module A X] [Module B X] {φ : B →+* A}
    [IsLocalHom φ] (fin : φ.Finite) {h : T → X} (e : ∀ b (x : X), φ b • x = b • x) : IsCont A h ↔ IsCont B h := by
  let _ := φ.toAlgebra
  have : Module.Finite B A := fin
  have : IsScalarTower B A X := .of_algebraMap_smul e
  refine ⟨fun ⟨N, fg, mem, ev⟩ => ?_, fun a => a.extend (IsCont.jacobson_le φ)⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal A) (J := (maximalIdeal B).map (algebraMap B A)) (by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨le, pr⟩ => (eq_maximalIdeal (P.isMaximal_of_isIntegral_of_isMaximal_under (R := B) ?_)).ge
    change (P.comap (algebraMap B A)).IsMaximal
    exact (maximalIdeal.isMaximal B).eq_of_le Ideal.IsPrime.ne_top' (Ideal.map_le_iff_le_comap.1 le) ▸ maximalIdeal.isMaximal B)
    (IsNoetherian.noetherian _)
  refine ⟨N.restrictScalars B, fg.restrictScalars, mem, fun n t => (ev (k * n) t).mono fun t' a => ?_⟩
  rw [ringJacobson_eq_maximalIdeal] at a ⊢
  rw [← Ideal.smul_restrictScalars, Submodule.restrictScalars_mem, Ideal.map_pow]
  exact Submodule.smul_mono_left (by rw [pow_mul]; exact Ideal.pow_right_mono hk n) a

open Matrix in
theorem pow_dvd_det {n r : ℕ} (f : k →+* R) {Q : Matrix (Fin n) (Fin n) R} {Q₀ : Matrix (Fin n) (Fin n) k} {t : R}
    (h : ∀ i j, t ∣ Q i j - f (Q₀ i j)) (hr : Q₀.rank + r = n) : t ^ r ∣ Q.det := by
  classical
  obtain ⟨L, L', D, l, l', e⟩ : ∃ (L L' : Matrix (Fin n) (Fin n) k) (D : _), L.det = 1 ∧ L'.det = 1 ∧ L * Q₀ * L' = diagonal D :=
    let ⟨L, L', D, e⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal Q₀; ⟨_, _, D, by simp, by simp, e⟩
  have rk := congrArg Matrix.rank e
  rw [rank_mul_eq_left_of_isUnit_det _ _ (by simp [l']), rank_mul_eq_right_of_isUnit_det _ _ (by simp [l]), Matrix.rank_diagonal,
    Fintype.card_subtype] at rk
  choose N hN using h
  have eQ : Q = f.mapMatrix Q₀ + t • Matrix.of N := Matrix.ext fun i j => eq_add_of_sub_eq' (hN i j)
  have (i j : Fin n) : (if D i = 0 then t else 1) ∣ (f.mapMatrix L * Q * f.mapMatrix L') i j := by
    rw [eQ, mul_add, add_mul, ← _root_.map_mul, ← _root_.map_mul, e, Matrix.mul_smul, Matrix.smul_mul]
    split_ifs with z <;> simp [diagonal_apply, z]
  choose M hM using this
  have d := det_mul_column (fun i => if D i = 0 then t else 1) (Matrix.of M)
  rw [← show f.mapMatrix L * Q * f.mapMatrix L' = Matrix.of fun i j => (if D i = 0 then t else 1) * Matrix.of M i j from Matrix.ext hM,
    det_mul, det_mul, ← f.map_det, ← f.map_det, l, l', f.map_one, one_mul, mul_one, ← Finset.prod_filter, Finset.prod_const] at d
  have := Finset.card_filter_add_card_filter_not (s := .univ) fun i => D i = 0
  rw [Finset.card_fin] at this
  exact (pow_dvd_pow t (by simp only [ne_eq] at rk; omega)).trans ⟨_, d⟩

theorem separates {U V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (v w : U → Dual k V)
    (sep : ∀ y, (∀ a, v a y = 0) → y = 0)
    (rel : ∀ (s : Finset U) (r : s → k), (∀ y, ∑ a, r a * w a y = 0) → ∀ y, ∑ a, r a * v a y = 0) (y) (h : ∀ a, w a y = 0) : y = 0 := by
  have ev (v : U → Dual k V) (r : U →₀ k) (y) : Finsupp.linearCombination k v r y = ∑ a : r.support, r a * v a y := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, ← Finset.sum_coe_sort]; rfl
  have le : LinearMap.ker (Finsupp.linearCombination k w) ≤ LinearMap.ker (Finsupp.linearCombination k v) := fun r hr =>
    LinearMap.ext fun y => (ev v r y).trans (rel _ _ (fun y => (ev w r y).symm.trans (LinearMap.congr_fun hr y)) y)
  have l := (Submodule.liftQ _ _ le ∘ₗ (Finsupp.linearCombination k w).quotKerEquivRange.symm.toLinearMap).finrank_range_le
  rw [LinearEquiv.range_comp, Submodule.range_liftQ, Finsupp.range_linearCombination k (v := v),
    Submodule.span_eq_top_of_ne_zero fun z hz => by simpa using mt (sep z) hz] at l
  refine (forall_dual_apply_eq_zero_iff k y).1 fun φ => ?_
  obtain ⟨r, rfl⟩ := (Submodule.eq_of_le_of_finrank_le le_top l).ge (show φ ∈ ⊤ from trivial)
  simp [ev, h]

open PowerSeries
variable [Fact p.Prime] [CharP k p] {E : ImagQuad p} {F : Fld E} {S : F.Lev}

omit [Fact p.Prime] in
theorem series_p : (p : k⟦X⟧) = 0 := by rw [← map_natCast PowerSeries.C, CharP.cast_eq_zero, map_zero]

theorem exists_arc [PComplete p A] (z : Pt A S.LevelClassGroup k) {η} (hη : η ∈ S.homs ℤ_[p]) : ∃ α : Pt A S.LevelClassGroup k⟦X⟧, (∀ x, constantCoeff (α x) = z x) ∧
    SelmerMatrixPencil.IsTw (fun g => PadicInt.toZMod (η g)) α fun x => (1 + PowerSeries.X) * CompatibilityTheory.PowerSeries.derivative k (α x) := by
  obtain ⟨χ, one, c⟩ : ∃ χ : Multiplicative ℤ_[p] →* k⟦X⟧, χ (.ofAdd 1) = 1 + PowerSeries.X ∧ ∀ a, constantCoeff (χ a) = 1 :=
    letI := (padicIntHom p k).toAlgebra
    ⟨⟨⟨fun a => binomialSeries k a.toAdd, by simp⟩, by simp⟩, by simpa using binomialSeries_nat (R := ℤ_[p]) (A := k) 1, by simp⟩
  have der (a : ℤ_[p]) : (1 + PowerSeries.X) * CompatibilityTheory.PowerSeries.derivative k (χ (.ofAdd a)) = ((PadicInt.toZMod a).val : k⟦X⟧) * χ (.ofAdd a) := by
    obtain ⟨r, e⟩ := SelmerMatrixPencil.exists_val a
    generalize (PadicInt.toZMod a).val = v at e ⊢
    rw [show a = v • 1 + p • r by simpa using e, ofAdd_add, ofAdd_nsmul, ofAdd_nsmul, map_mul, map_pow, map_pow, one]
    cases v <;> simp [series_p]; ring
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hη
  have m (a) : ((χ.comp f).toHomUnits a : k⟦X⟧) - 1 ∈ Ideal.span {PowerSeries.X} := by simp [Ideal.mem_span_singleton, X_dvd_iff, c]
  have sm : Pt.Small p (χ.comp f).toHomUnits := ⟨_, inferInstance, by simp [series_p], m⟩
  refine ⟨(z.map PowerSeries.C).twist (χ.comp f).toHomUnits, fun x => ?_, ⟨by simp [mul_add], fun _ _ => by simp; ring, by simp⟩,
    by simp [Pt.map_apply], fun g => ?_⟩
  · simpa [Ideal.mem_span_singleton, X_dvd_iff, Pt.map_apply, sub_eq_zero] using (z.map PowerSeries.C).twist_sub_mem m x
  · have : (z.map PowerSeries.C).twist (χ.comp f).toHomUnits (of A (S.toCl g)) = PowerSeries.C (z.chr (S.toCl g) : k) * χ (.ofAdd (η g)) := by
      rw [← Pt.coe_chr, Pt.chr_twist _ sm, hf]; rfl
    simp only [this, Derivation.leibniz, derivative_C, smul_eq_mul]
    linear_combination PowerSeries.C (z.chr (S.toCl g) : k) * der (η g)

omit [Fact p.Prime] in
theorem dvd_of_derivative {f : k⟦X⟧} (h : (1 + PowerSeries.X) * CompatibilityTheory.PowerSeries.derivative k f = 0) : PowerSeries.X ^ p ∣ f - PowerSeries.C (constantCoeff f) := by
  replace h := (mul_eq_zero.1 h).resolve_left fun e => by simpa using congrArg constantCoeff e
  refine X_pow_dvd_iff.2 fun m lt => ?_
  obtain _ | m := m
  · simp
  have ne : (m + 1 : k) ≠ 0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k p _).1 (Nat.not_dvd_of_pos_of_lt m.succ_pos lt)
  simpa [coeff_derivative, ne] using congrArg (coeff m) h

theorem dvd_derivative {f : k⟦X⟧} {n : ℕ} (h : PowerSeries.X ^ (n + 1) ∣ f) : PowerSeries.X ^ n ∣ CompatibilityTheory.PowerSeries.derivative k f :=
  X_pow_dvd_iff.2 fun m lt => by rw [coeff_derivative, X_pow_dvd_iff.1 h _ (by omega), zero_mul]

end ArtinAllFields.EisensteinContinuation₃.IwasawaFiniteMaps
