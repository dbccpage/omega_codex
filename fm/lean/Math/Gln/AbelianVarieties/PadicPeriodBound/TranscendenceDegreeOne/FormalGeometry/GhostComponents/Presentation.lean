import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ApproximationLemmas.NewtonIteration

open NumberField MvPolynomial
noncomputable section
namespace TranscendenceDegreeOne.E.GW
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Classical
section
variable {O R Y : Type} [CommRing O] [CommRing R] (κ : O →+* R) (y : Y → R) (w : ℕ)
def Presents₂ (F : MvPolynomial (Y ⊕ R) O) (f : R) : Prop := ∀ (Λ : Type) [CommRing Λ] (𝔪 : Ideal Λ) (χ : R →+* Λ) (o : R → Λ), 𝔪 ^ w = ⊥ →
  (∀ i, o i - χ i ∈ 𝔪) → eval₂Hom (χ.comp κ) (Sum.elim (χ ∘ y) o) F = χ f
def projectionDatum : Subring R where
  carrier := {f | ∃ F, Presents₂ κ y w F f}
  mul_mem' := fun ⟨F, a⟩ ⟨G, b⟩ => ⟨F * G, fun Λ _ m χ o h k => by rw [map_mul, map_mul, a Λ m χ o h k, b Λ m χ o h k]⟩
  add_mem' := fun ⟨F, a⟩ ⟨G, b⟩ => ⟨F + G, fun Λ _ m χ o h k => by rw [map_add, map_add, a Λ m χ o h k, b Λ m χ o h k]⟩
  neg_mem' := fun ⟨F, a⟩ => ⟨-F, fun Λ _ m χ o h k => by rw [map_neg, map_neg, a Λ m χ o h k]⟩
  one_mem' := ⟨1, fun _ _ _ _ _ _ _ => by simp⟩
  zero_mem' := ⟨0, fun _ _ _ _ _ _ _ => by simp⟩
theorem rootClosed_presentation : RootCl (projectionDatum κ y w) := fun θ Q c e u => by
  choose F hF using c
  obtain ⟨θ', e'⟩ := u.exists_left_inv
  let P : Polynomial (MvPolynomial ℕ ℤ) := ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (X i)
  have hP : P.map (aeval Q.coeff).toRingHom = Q := by
    conv_rhs => rw [Q.as_sum_range]
    simp [P, Polynomial.map_sum]
  obtain ⟨N, hN⟩ := eulerProductNewtonIdentity_holds w ℕ P
  refine ⟨aeval (Sum.elim F fun b => X (.inr (cond b θ θ'))) N, fun Λ _ m χ o h k => ?_⟩
  have r : (aeval (R := ℤ) fun i => χ (Q.coeff i)).toRingHom = χ.comp (aeval Q.coeff).toRingHom := ringHom_ext (by simp) (by simp)
  have := hN Λ m (fun i => χ (Q.coeff i)) (χ θ) (o θ) (o θ') (by
    rw [r, ← Polynomial.eval₂_map, hP, Polynomial.eval₂_hom, e, map_zero]; exact zero_mem _) (k θ) (by
    rw [r, ← Polynomial.eval₂_map, ← Polynomial.derivative_map, hP, Polynomial.eval₂_hom, ← map_one χ, ← e', map_mul, ← sub_mul]
    exact m.mul_mem_right _ (k _))
  rw [h, Ideal.mem_bot, sub_eq_zero] at this
  rw [← this, map_aeval, aeval_eq_eval₂Hom]
  refine eval₂Hom_congr (RingHom.ext_int _ _) (funext ?_) rfl
  rintro (i | b)
  · exact hF i Λ m χ o h k
  · cases b <;> simp
theorem presentation_eval_sub_mem_ideal_pow {f} (h : f ∈ projectionDatum κ y w) : ∃ (s : ℕ) (u : Fin s → R) (F : MvPolynomial (Y ⊕ Fin s) O),
    ∀ (Λ : Type) [CommRing Λ] (𝔪 : Ideal Λ) (χ : R →+* Λ) (o : Fin s → Λ), (∀ i, o i - χ (u i) ∈ 𝔪) → F.eval₂ (χ.comp κ) (Sum.elim (χ ∘ y) o) - χ f ∈ 𝔪 ^ w := by
  obtain ⟨F, h⟩ := h
  obtain ⟨s, φ, inj, G, rfl⟩ := exists_fin_rename F
  refine ⟨s, fun i => (φ i).elim y id, rename (fun i => (φ i).elim .inl fun _ => .inr i) G, fun Λ _ m χ o k => ?_⟩
  let π := Ideal.Quotient.mk (m ^ w)
  have := h _ (m.map π) (π.comp χ) (fun r => π (if e : ∃ i, φ i = .inr r then o e.choose else χ r)) (by rw [← Ideal.map_pow, Ideal.map_quotient_self]) fun r => by
    rw [RingHom.comp_apply, ← map_sub]
    refine Ideal.mem_map_of_mem _ ?_
    split_ifs with e
    · simpa [e.choose_spec] using k e.choose
    · simp
  rw [← Ideal.Quotient.eq, ← coe_eval₂Hom, map_eval₂Hom, eval₂Hom_rename]
  rw [eval₂Hom_rename] at this
  refine Eq.trans (eval₂Hom_congr rfl (funext fun i => ?_) rfl) this
  rcases e : φ i with a | r
  · simp [e, π]
  · have x : ∃ i, φ i = .inr r := ⟨i, e⟩
    simp [e, π, x, inj (x.choose_spec.trans e.symm)]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
theorem reg_ind' (h : Std Φ K l) (A : Subring (RegK Φ K)) (hc : ∀ c (k : c ∈ IntegersAwayFrom₂ K 1), ⟨cst Φ c, pol_le (cst_pol k)⟩ ∈ A)
    (hy : ∀ i, ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩ ∈ A) (hr : RootCl A) (f) : f ∈ A := by
  have hP : Pol Φ K ≤ A.map (RegK Φ K).subtype :=
    pol_ind (fun c k => (mem_map_sub ⟨_, pol_le (cst_pol k)⟩).2 (hc c k)) fun i => (mem_map_sub ⟨_, _⟩).2 (hy i)
  have b0 : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast h.fam.b_dvd.2.1
  have hb : cst Φ (Φ.b : ℂ)⁻¹ ∈ A.map (RegK Φ K).subtype := (mem_map_sub ⟨_, bi_mem⟩).2
    (hr.inv (u := Φ.b) (Subtype.ext (funext fun τ => mul_inv_cancel₀ b0)) (natCast_mem _ _))
  refine (mem_map_sub f).1 (reg_le hP ?_ ?_ hb f.2)
  · obtain ⟨k, C, B, w, -, e0, e1⟩ := a_root h
    rw [a_eq h.fam k]
    exact mul_mem (pow_mem hb k) ((mem_map_sub ⟨_, pow_mul_mem_regularRing k⟩).2 (hr.root pol_le hP (.of_mul_eq_one _ (bd_unit h)) e0 e1))
  · exact (mem_map_sub ⟨_, inv_mem_regularFunctions⟩).2 (hr.inv (bd_unit h) ((mem_map_sub _).1 (hP (bd_mem h))))
theorem mem_iff_exists_ringOfIntegers_coe_eq {c : ℂ} : c ∈ IntegersAwayFrom₂ K 1 ↔ ∃ x : 𝓞 K, ((x : K) : ℂ) = c := mem_localizedIntegers_one_iff.trans
  ⟨fun ⟨a, b⟩ => ⟨⟨⟨c, a⟩, (isIntegral_algHom_iff (algebraMap K ℂ).toIntAlgHom (algebraMap K ℂ).injective).1 b⟩, rfl⟩,
    fun ⟨x, e⟩ => e ▸ ⟨x.1.2, x.isIntegral_coe.map (algebraMap K ℂ).toIntAlgHom⟩⟩
variable (Φ K) in
def ev : MvPolynomial (Option (Fin n)) (𝓞 K) →+* BaseFunction Φ := RingHom.pi fun τ => eval₂Hom ((algebraMap K ℂ).comp (algebraMap _ K)) (·.elim (Φ.a τ) (Φ.y τ))
theorem ev_C (x) : ev Φ K (C x) = cst Φ ((x : K) : ℂ) := funext fun _ => by rw [ev, RingHom.pi_apply, eval₂Hom_C]; rfl
theorem ev_X (x) : ev Φ K (X x) = fun τ : Φ.T => x.elim (Φ.a τ) (Φ.y τ) := funext fun _ => by rw [ev, RingHom.pi_apply, eval₂Hom_X']
def IsGeneratedInDegree₂ (m : ℕ) (f : RegK Φ K) : Prop := ∃ P, P.totalDegree ≤ cc Φ * m ∧ bd Φ ^ m * f.1 = ev Φ K P
theorem regularDegree_eq_closure (m) : RegularFunctionsOfLinearDegree Φ K m = .closure {f | IsGeneratedInDegree₂ m f} := by simp only [RegularFunctionsOfLinearDegree, IsGeneratedInDegree₂, funext_iff]; rfl
theorem IsGeneratedInDegree₂.mem {m} {f : RegK Φ K} (h : IsGeneratedInDegree₂ m f) : f ∈ RegularFunctionsOfLinearDegree Φ K m := regularDegree_eq_closure m ▸ AddSubgroup.subset_closure h
theorem IsGeneratedInDegree₂.mul {m m'} {f f' : RegK Φ K} : IsGeneratedInDegree₂ m f → IsGeneratedInDegree₂ m' f' → IsGeneratedInDegree₂ (m + m') (f * f') := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P * Q, (totalDegree_mul _ _).trans (by rw [mul_add]; omega), by rw [map_mul, ← b, ← b', pow_add]; exact mul_mul_mul_comm _ _ _ _⟩
theorem mul_mem_regularDegree {m m'} {f f' : RegK Φ K} (a : f ∈ RegularFunctionsOfLinearDegree Φ K m) (b : f' ∈ RegularFunctionsOfLinearDegree Φ K m') : f * f' ∈ RegularFunctionsOfLinearDegree Φ K (m + m') := by
  rw [regularDegree_eq_closure] at a b
  induction a using AddSubgroup.closure_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | neg _ _ a => simpa using a
  | mem x a =>
    induction b using AddSubgroup.closure_induction with
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | neg _ _ a => simpa using a
    | mem y b => exact (IsGeneratedInDegree₂.mul a b).mem
theorem ex_bd (h : Std Φ K l) : ∃ D, D.totalDegree < cc Φ ∧ bd Φ = ev Φ K (Φ.b * D) := by
  obtain ⟨d, c⟩ := cc_spec h
  choose e he using fun μ => (mem_iff_exists_ringOfIntegers_coe_eq (K := K)).1 (mem_localizedIntegers_one_iff.2 ⟨mul_mem (pow_mem (natCast_mem K _) _) (h.le (mem_field_of_mem_localizedIntegers₂ (Φ.d.coeff μ).2)), (c μ).1⟩)
  refine ⟨rename some (∑ μ ∈ Φ.d.support, monomial μ (e μ)), ((totalDegree_rename_le _ _).trans (totalDegree_finsetSum_le fun μ m =>
    (totalDegree_monomial_le _ _).trans (le_totalDegree m))).trans_lt d, funext fun τ => ?_⟩
  rw [ev, RingHom.pi_apply, map_mul, map_natCast, eval₂Hom_rename, map_sum, bd, aeval_def, eval₂_eq', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [eval₂Hom_monomial, Finsupp.prod_pow, show (Φ.b : ℂ) ^ cc Φ = Φ.b * Φ.b ^ (cc Φ - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)], mul_assoc, ← mul_assoc _ (algebraMap _ _ _)]
  exact congrArg (fun x => (Φ.b : ℂ) * (x * _)) (he μ).symm
theorem generated_degree_one_of_totalDegree_le (h : Std Φ K l) {f : RegK Φ K} {P} (d : P.totalDegree ≤ 1) (e : f.1 = ev Φ K P) : IsGeneratedInDegree₂ 1 f := by
  obtain ⟨D, a, b⟩ := ex_bd h
  refine ⟨Φ.b * D * P, (totalDegree_mul _ _).trans ?_, by rw [map_mul, ← b, e, pow_one]⟩
  have := totalDegree_mul (C (Φ.b : 𝓞 K)) D
  rw [totalDegree_C, map_natCast] at this; omega
theorem filtration_regularDegree (h : Std Φ K l) : MumfordTateTateForms.AW.Fil (RegularFunctionsOfLinearDegree Φ K) :=
  ⟨monotone_nat_of_le_succ fun m f a => by simpa using mul_mem_regularDegree a (generated_degree_one_of_totalDegree_le h (f := 1) (P := 1) (by simp) (by simp)).mem,
    IsGeneratedInDegree₂.mem ⟨1, by simp, by simp⟩, fun _ _ _ a _ b => mul_mem_regularDegree a b⟩
def filtrationSubring {R : Type} [CommRing R] {d : ℕ → AddSubgroup R} (h : MumfordTateTateForms.AW.Fil d) : Subring R where
  carrier := {f | ∃ m, f ∈ d m}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, h.2.2 _ _ _ a _ b⟩
  add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, add_mem (h.1 (by omega) a) (h.1 (by omega) b)⟩
  neg_mem' := fun ⟨i, a⟩ => ⟨i, neg_mem a⟩
  one_mem' := ⟨0, h.2.1⟩
  zero_mem' := ⟨0, zero_mem _⟩
theorem mem_filtrationSubring_regularDegree (h : Std Φ K l) (f : RegK Φ K) : f ∈ filtrationSubring (filtration_regularDegree h) := by
  have b0 : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast h.fam.b_dvd.2.1
  refine (mem_map_sub f).1 (reg_le (pol_ind (fun c k => ?_) fun i => ?_) ?_ ?_ ?_ f.2)
  · obtain ⟨x, rfl⟩ := mem_iff_exists_ringOfIntegers_coe_eq.1 k
    exact (mem_map_sub ⟨_, pol_le (cst_pol k)⟩).2 ⟨1, (generated_degree_one_of_totalDegree_le h (P := C x) (by simp) (ev_C x).symm).mem⟩
  · exact (mem_map_sub ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩).2 ⟨1, (generated_degree_one_of_totalDegree_le h (P := X (some i)) (by simp) (by rw [ev_X]; rfl)).mem⟩
  · exact (mem_map_sub ⟨_, a_mem⟩).2 ⟨1, (generated_degree_one_of_totalDegree_le h (P := X none) (by simp) (by rw [ev_X]; rfl)).mem⟩
  · exact (mem_map_sub ⟨_, inv_mem_regularFunctions⟩).2 ⟨1, IsGeneratedInDegree₂.mem ⟨1, by simp, by rw [map_one, pow_one]; exact congrArg Subtype.val (bd_unit h)⟩⟩
  · obtain ⟨D, a, b⟩ := ex_bd h
    refine (mem_map_sub ⟨_, bi_mem⟩).2 ⟨1, IsGeneratedInDegree₂.mem ⟨D, by omega, ?_⟩⟩
    rw [b, map_mul, map_natCast, pow_one]
    funext τ
    show (Φ.b : ℂ) * _ * (Φ.b : ℂ)⁻¹ = _
    field_simp
end GW
open GW MumfordTateTateForms.LG
theorem regular_functions_from_approx_generators : RegularFunctionsFromApproxGenerators := fun K₀ n g l _ Φ K f a b _ => by
  have h : Std Φ K l := ⟨f, a, b⟩
  let κ : 𝓞 K →+* RegK Φ K := ((cst Φ).comp ((algebraMap K ℂ).comp (algebraMap _ K))).codRestrict _ fun x => pol_le (cst_pol (mem_iff_exists_ringOfIntegers_coe_eq.2 ⟨x, rfl⟩))
  refine ⟨filtration_regularDegree h, κ, fun i => ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩, fun _ _ => rfl, fun _ => rfl,
    fun x => IsGeneratedInDegree₂.mem ⟨C x, by simp, by rw [pow_zero, one_mul]; exact (ev_C x).symm⟩, fun r => ⟨mem_filtrationSubring_regularDegree h r, fun w =>
      presentation_eval_sub_mem_ideal_pow _ _ w (reg_ind' h (projectionDatum _ _ w) (fun c k => ?_) (fun i => ⟨X (.inl i), fun _ _ _ _ _ _ _ => eval₂Hom_X' _ _ _⟩) (rootClosed_presentation _ _ w) r)⟩⟩
  obtain ⟨x, rfl⟩ := mem_iff_exists_ringOfIntegers_coe_eq.1 k
  exact ⟨C x, fun _ _ _ _ _ _ _ => eval₂Hom_C _ _ _⟩

end TranscendenceDegreeOne.E
