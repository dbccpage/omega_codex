import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwistedFrobenius
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LocalCharacters
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]

theorem exists_inv_mulVec_sub_smul_mem {V : P ka K} {t : K} (ht : B.IsUnif V t) {c : GL (Fin k) K} (hc : IsIntegralMatrixAtPlace V c) (hd : V.1.valuation c.val.det = V.1.valuation t)
    {w v : Fin k → K} (hw : ∀ i, w i ∈ V.1) (hv : ∀ i, v i ∈ V.1) {i} (hi : (c⁻¹.val *ᵥ w) i ∉ V.1) : ∃ o : K, ∀ j, (c⁻¹.val *ᵥ (v - o • w)) j ∈ V.1 := by
  have e1 : (c.val.updateCol i w).det = c.val.det * (c⁻¹.val *ᵥ w) i := by
    have : w = c.val *ᵥ (c⁻¹.val *ᵥ w) := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    conv_lhs => rw [this, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rfl
  rw [← V.1.valuation_le_one_iff, not_le] at hi
  have e2 : 1 ≤ V.1.valuation (c.val.updateCol i w).det := by
    have := ht.2 ((c⁻¹.val *ᵥ w) i)⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hi)
    rwa [map_inv₀, inv_le_iff_one_le_mul₀ (zero_lt_one.trans hi), ← hd, ← map_mul, ← e1] at this
  let d := GeneralLinearGroup.mkOfDetNeZero (c.val.updateCol i w) fun h => by simp [h] at e2
  have d1 : IsIntegralMatrixAtPlace V d := fun a b => by
    show c.val.updateCol i w a b ∈ _
    rw [updateCol_apply]; split_ifs; exacts [hw a, hc a b]
  have d2 := (mem_kx_iff_isIntegralAtPlace.1 (mem_kx_of_isIntegralAtPlace_of_det d1 (le_antisymm
    ((congrArg V.1.valuation (V.1.subtype.map_det fun a b => ⟨_, d1 a b⟩)).symm.trans_le (V.1.valuation_le_one _)) e2))).2
  obtain ⟨z, hz, rfl⟩ : ∃ z : Fin k → K, (∀ j, z j ∈ V.1) ∧ c.val.updateCol i w *ᵥ z = v :=
    ⟨d⁻¹.val *ᵥ v, fun j => sum_mem (t := Finset.univ) fun a _ => mul_mem (d2 j a) (hv a), by
      show d.val *ᵥ _ = _
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  refine ⟨z i, fun j => ?_⟩
  have : c.val.updateCol i w *ᵥ z - z i • w = c.val *ᵥ Function.update z i 0 := by
    funext a
    simp only [Pi.sub_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i), updateCol_self, mul_comm (z i), add_sub_cancel_right,
      update_self, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun b hb => by rw [updateCol_ne (Finset.ne_of_mem_erase hb), update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [this, mulVec_mulVec, Units.inv_mul, one_mulVec, update_apply]
  split_ifs; exacts [zero_mem _, hz j]

theorem mem_range_algebraMap_of_mem_all_places [Finite ka] (hF : B.IsFunField ka K) {a : K} (h : ∀ V : P ka K, a ∈ V.1) : a ∈ Set.range (algebraMap ka K) := by
  have m : ∀ a : K, (∀ V : P ka K, a ∈ V.1) → a ∈ B.LSp (0 : B.HDiv ka K) := fun a h =>
    Submodule.subset_span fun V t _ => by simpa [V.1.valuation_le_one_iff] using h V
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨1, m 1 fun _ => one_mem _⟩ (by simp)).1 (FunctionFieldLFunctionRoots.base_holds ka K hF).2.2.2.1 ⟨a, m a h⟩
  exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact congrArg Subtype.val hc⟩

theorem exists_constant_poly_map_dvd [Finite ka] (hF : B.IsFunField ka K) {Z : Type} [AddCommGroup Z] [Module K Z] (f : Module.End K Z) {z : Z} (hz : z ≠ 0) {p : K[X]} (p0 : p ≠ 0)
    (hp : aeval f p z = 0) (h : ∀ V : P ka K, ∃ (L : Submodule V.1 Z) (a : K), L.FG ∧ a ≠ 0 ∧ a • z ∈ L ∧ ∀ v ∈ L, f v ∈ L) :
    ∃ Q : ka[X], Q.natDegree ≠ 0 ∧ Q.map (algebraMap ka K) ∣ p := by
  let I : Ideal K[X] :=
    { carrier := {q | aeval f q z = 0}
      add_mem' := fun a b => by simp_all
      zero_mem' := by simp
      smul_mem' := fun a b h => by simp_all }
  obtain ⟨q, hq, hI⟩ : ∃ q : K[X], q.Monic ∧ ∀ r, aeval f r z = 0 ↔ q ∣ r := by
    have e : ∀ r, aeval f r z = 0 ↔ Submodule.IsPrincipal.generator I ∣ r := fun r => Submodule.IsPrincipal.mem_iff_generator_dvd I
    exact ⟨_, monic_normalize (ne_zero_of_dvd_ne_zero p0 ((e p).1 hp)), fun r => by rw [normalize_dvd_iff, e]⟩
  obtain ⟨Q, hQ⟩ : q ∈ lifts (algebraMap ka K) := (lifts_iff_coeff_lifts q).2 fun n => mem_range_algebraMap_of_mem_all_places hF fun V => by
    obtain ⟨L, a, h1, h2, h3, h4⟩ := h V
    have := Module.Finite.iff_fg.2 h1
    obtain ⟨R, r1, r2⟩ := LinearMap.exists_monic_and_aeval_eq_zero V.1 ((f.restrictScalars V.1).restrict h4)
    have : ∀ (R : V.1[X]) (v : L), (aeval ((f.restrictScalars V.1).restrict h4) R v : Z) = aeval f (R.map (algebraMap V.1 K)) v := fun R => by
      induction R using Polynomial.induction_on with
      | C a => intro v; simp; rfl
      | add a b ha hb => intro v; simp only [map_add, Polynomial.map_add, LinearMap.add_apply, Submodule.coe_add, ha, hb]
      | monomial n a ih =>
        intro v
        rw [pow_succ, ← mul_assoc, map_mul, Polynomial.map_mul, map_mul (aeval f), map_X, aeval_X, aeval_X, Module.End.mul_apply, ih]; rfl
    have := this R ⟨_, h3⟩
    rw [r2, map_smul] at this
    obtain ⟨q', e⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K r1 ((hI _).1 ((smul_eq_zero.1 this.symm).resolve_left h2))
    rw [hq.leadingCoeff, C_1, mul_one] at e
    rw [← e, coeff_map]; exact (q'.coeff n).2
  obtain rfl : Q.map (algebraMap ka K) = q := hQ
  refine ⟨Q, fun e => hz ?_, (hI p).1 hp⟩
  simpa using (hI 1).2 (by rw [hq.natDegree_eq_zero.1 (by rwa [natDegree_map])])

variable {X : Ce ka K}
theorem twist_comp_mulVec (u : G X k) (v : Fin k → X.L) : X.θ ∘ (u.val *ᵥ v) = (tg X u).val *ᵥ (X.θ ∘ v) :=
  funext fun i => RingHom.map_mulVec (X.θ : X.L →+* X.L) u.val v i

theorem nm_mulVec_eq_iterate (h : E0) (hX : X.IsValidConstantExtension) (δ : G X k) (v : Fin k → X.L) : (TwistedNorm₃ X δ).val *ᵥ v = (fun v => δ.val *ᵥ (X.θ ∘ v))^[X.n] v := by
  have : ∀ n, (nm (tg X) n δ).val *ᵥ ((X.θ ^ n : X.L ≃ₐ[K] X.L) ∘ v) = (fun v => δ.val *ᵥ (X.θ ∘ v))^[n] v := fun n => by
    induction n with
    | zero => simp [nm]; rfl
    | succ n ih => rw [iterate_succ_apply', ← ih, twist_comp_mulVec, mulVec_mulVec, ← Units.val_mul, (mul_map_nm_eq_and_nm_map_comm n δ).1, twistedNorm_succ, pow_succ']; rfl
  rw [← this, twistedFrobenius_pow_degree_eq_one h hX]; rfl

theorem stable_under_norm_mulVec (h : E0) (hX : X.IsValidConstantExtension) (δ : G X k) (S : P X.kb X.L → (Fin k → X.L) → Prop) (H : ∀ V v, S (pl X V) v → S V (δ.val *ᵥ (X.θ ∘ v))) (V v) (a : S V v) :
    S V ((TwistedNorm₃ X δ).val *ᵥ v) := by
  have : ∀ n V, S ((pl X)^[n] V) v → S V ((fun v => δ.val *ᵥ (X.θ ∘ v))^[n] v) := fun n => by
    induction n with
    | zero => exact fun _ => id
    | succ n ih => intro V a; rw [iterate_succ_apply']; exact H _ _ (ih _ a)
  rw [nm_mulVec_eq_iterate h hX]; exact this _ _ (by rwa [iterate_pl_degree_eq_self h hX])

theorem exists_dvd_charpoly_norm (h : E0) (hX : X.IsValidConstantExtension) (g : ExtendedMatrixFamily X k) (δ : G X k) (A Y : Submodule X.L (Fin k → X.L)) (hY : ∀ v ∈ Y, δ.val *ᵥ (X.θ ∘ v) ∈ Y) (hA : ¬ A ≤ Y)
    (H : ∀ V, ∀ v ∈ A, v ∈ ColumnLattice (pl X V) (g (pl X V)) → ∃ w ∈ A, w ∈ ColumnLattice V (g V) ∧ w - δ.val *ᵥ (X.θ ∘ v) ∈ Y) :
    ∃ Q : X.kb[X], Q.natDegree ≠ 0 ∧ Q.map (algebraMap X.kb X.L) ∣ (TwistedNorm₃ X δ).val.charpoly := by
  have := hX.1
  obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 hA
  have h1 := stable_under_norm_mulVec h hX δ (fun V v => ∃ w ∈ A, w ∈ ColumnLattice V (g V) ∧ w - v ∈ Y) fun V v ⟨w, a, b, c⟩ => by
    obtain ⟨u, a, b, d⟩ := H V w a b
    refine ⟨u, a, b, ?_⟩
    have := add_mem d (hY _ c)
    rwa [show X.θ ∘ (w - v) = X.θ ∘ w - X.θ ∘ v from funext fun i => map_sub _ _ _, mulVec_sub, sub_add_sub_cancel] at this
  have h2 : Y ≤ Y.comap (toLin' (TwistedNorm₃ X δ).val) := fun v hv => by
    show _ *ᵥ v ∈ Y
    rw [nm_mulVec_eq_iterate h hX]; exact Set.MapsTo.iterate (s := (Y : Set (Fin k → X.L))) (fun v hv => hY v hv) _ hv
  refine exists_constant_poly_map_dvd hX.2.2.1 (Y.mapQ Y _ h2) (z := Y.mkQ y) (by simpa using hy') (charpoly_monic _).ne_zero ?_ fun V => ?_
  · have : ∀ (p : X.L[X]) v, aeval (Y.mapQ Y _ h2) p (Y.mkQ v) = Y.mkQ (aeval (TwistedNorm₃ X δ).val p *ᵥ v) := fun p => by
      induction p using Polynomial.induction_on with
      | C a => intro v; simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
      | add a b ha hb => intro v; simp only [map_add, LinearMap.add_apply, add_mulVec, ha, hb]
      | monomial n a ih => intro v; rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval (TwistedNorm₃ X δ).val), aeval_X, aeval_X, ← mulVec_mulVec, ← ih]; rfl
    rw [this, aeval_self_charpoly, zero_mulVec, map_zero]
  · have := PadicSections.H.place_isDiscreteValuationRing₂ hX.2.2.1 V
    obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors V.1) ((g V)⁻¹.val *ᵥ y)
    refine ⟨(A.restrictScalars V.1 ⊓ ColumnLattice V (g V)).map (Y.mkQ.restrictScalars V.1), a.1, (columnLattice_fg.of_le inf_le_right).map _, by simp,
      ⟨a.1.1 • y, ⟨A.smul_mem _ hy, fun i => ?_⟩, rfl⟩, ?_⟩
    · obtain ⟨o, ho⟩ := ha i
      rw [mulVec_smul]; exact (show (o : X.L) = (a.1.1 • (g V)⁻¹.val *ᵥ y) i from ho) ▸ o.2
    · rintro _ ⟨v, ⟨a, b⟩, rfl⟩
      obtain ⟨w, a, b, c⟩ := h1 V v ⟨v, a, b, by simp⟩
      exact ⟨w, ⟨a, b⟩, (Submodule.Quotient.eq _).2 c⟩

theorem liftedWeights_three_of_traceFormula : E0 → BaseChangeBasicFacts → IC := by
  intro h _ ka K _ _ _ X Om _ _ k hX hk g δ c W Y hc hd hu hY y0 y1
  have h1 : ∀ V v, v ∈ ColumnLattice (pl X V) (g (pl X V)) → δ.val *ᵥ (X.θ ∘ v) ∈ ColumnLattice V (δ * tf X g V) := fun V v hv => mulVec_mem_columnLattice_mul_iff.2 fun i => by
    have := hv i
    rw [pl_eq_comap_theta₂ h hX] at this
    rw [tf, ← map_inv, ← twist_comp_mulVec]; exact this
  have h2 : ∀ V, ColumnLattice V (δ * tf X g V * (Pi.mulSingle W c : ExtendedMatrixFamily X k) V) ≤ ColumnLattice V (g V) := fun V => columnLattice_le_iff_isIntegralAtPlace.2 (by
    rw [← mul_assoc, ← mul_assoc]; exact hu V)
  have h3 : ∀ V ≠ W, ColumnLattice V (δ * tf X g V) ≤ ColumnLattice V (g V) := fun V e => by simpa [e] using h2 V
  have h4 : ColumnLattice W (δ * tf X g W * c) ≤ ColumnLattice W (g W) := by simpa using h2 W
  by_cases e : ∀ w ∈ Y, w ∈ ColumnLattice W (δ * tf X g W) → w ∈ ColumnLattice W (δ * tf X g W * c)
  · refine exists_dvd_charpoly_norm h hX g δ Y ⊥ (fun v hv => ?_) (by simpa) fun V v a b => ⟨_, hY v a, ?_, by simp⟩
    · obtain rfl : v = 0 := hv
      rw [show X.θ ∘ (0 : Fin k → X.L) = 0 from funext fun _ => map_zero _]; simp
    · by_cases e' : V = W
      · subst e'; exact h4 (e _ (hY v a) (h1 V v b))
      · exact h3 V e' (h1 V v b)
  · push Not at e
    obtain ⟨w, w1, w2, w3⟩ := e
    refine exists_dvd_charpoly_norm h hX g δ ⊤ Y hY (by simpa) fun V v a b => ?_
    by_cases e' : V = W
    · subst e'
      obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds _ _ hX.2.2.1 V
      have m : ∀ v, v ∈ ColumnLattice V (δ * tf X g V * c) ↔ ∀ i, (c⁻¹.val *ᵥ ((δ * tf X g V)⁻¹.val *ᵥ v)) i ∈ V.1 := fun v => by
        rw [mem_columnLattice_iff, _root_.mul_inv_rev, Units.val_mul, mulVec_mulVec]
      rw [m, not_forall] at w3
      obtain ⟨o, ho⟩ := exists_inv_mulVec_sub_smul_mem ht hc (hd t ht) w2 (h1 V v b) w3.choose_spec
      exact ⟨δ.val *ᵥ (X.θ ∘ v) - o • w, trivial, h4 ((m _).2 (by rwa [mulVec_sub, mulVec_smul])), by simpa using Y.smul_mem o w1⟩
    · exact ⟨_, trivial, h3 V e' (h1 V v b), by simp⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
