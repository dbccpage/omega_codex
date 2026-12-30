import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.UnitaryAction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity.Sign
open Filter Topology Asymptotics
open Matrix Chevalley Cartan KatoIdentity
variable {ι n O K H : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [CommRing O] [Field K] [Algebra O K]
  [TopologicalSpace K] [IsTopologicalRing K] (L : Setting G O K) {χ : ι → ℂˣ}

structure IsFormula (C : Cartan ι) (Λ : ℂ → Module.End ℂ (Poly ι)) : Prop where
  mul (u p) {t : Poly ι} : Symm C t → Λ u (t * p) = t * Λ u p
  mem (S : Subalgebra ℂ (ℕ → ℂ)) (u) (f : ℕ → Poly ι →ₐ[ℂ] ℂ) : u ∈ S → (∀ p, (f · p) ∈ S) → ∀ p, (fun j => f j (Λ (u j) p)) ∈ S

include L in
theorem exists_formula : ∃ Λ, IsFormula C Λ ∧ ∀ {O K : Type} [CommRing O] [Field K] [Algebra O K] [TopologicalSpace K] [IsTopologicalRing K] (L : Setting G O K) (p),
    poincare C (L.q : ℂ)⁻¹ • (st L * (theta L p * st L)) = theta L (Λ (L.q : ℂ)⁻¹ p) * st L := by
  choose d e _ using theta_rel L
  have unique {i p r} (h : p - coact (C.s i) p = (1 - X (-Pi.single i 1)) * r) : d i p = r := mul_left_cancel₀ ((bernstein L).sub_ne i) ((e i p).symm.trans h)
  choose D val using fun i => (⟨⟨⟨d i, fun _ _ => unique (by simp [mul_add, ← e, add_sub_add_comm])⟩, fun _ _ => unique (by simp [← e, smul_sub])⟩, fun _ => rfl⟩ :
    ∃ D : Module.End ℂ (Poly ι), ∀ p, D p = d i p)
  have this (w : C.Weyl) : ∃ Λ, IsFormula C Λ ∧ ∀ {O K : Type} [CommRing O] [Field K] [Algebra O K] [TopologicalSpace K] [IsTopologicalRing K] (L : Setting G O K) (p),
      cell₃ L (linear w) * (theta L p * st L) = theta L (Λ (L.q : ℂ)⁻¹ p) * st L := by
    induction w using Weyl.pos_induction with
    | one => exact ⟨1, ⟨by simp, fun _ _ _ _ h => h⟩, by simp⟩
    | step w i pos ih =>
      obtain ⟨Λ, h, eq⟩ := ih
      refine ⟨fun u => -u • Λ u ∘ₗ (coact (C.s i)).toLinearMap + (1 - u) • Λ u ∘ₗ D i, ⟨fun u p t s => ?_, fun S u f m k p => ?_⟩, fun L p => ?_⟩
      · simp [val, @unique i (t * p) (t * d i p) (by rw [map_mul, s, ← mul_sub, e, mul_left_comm]), s _, h.mul _ _ s, mul_add]
      · exact Set.mem_of_eq_of_mem (funext (by simp)) (S.add_mem (S.mul_mem (S.neg_mem m) (h.mem S u f m k (coact (C.s i) p))) (S.mul_mem (S.sub_mem S.one_mem m) (h.mem S u f m k (D i p))))
      obtain ⟨r, a, b⟩ := theta_rel L i p
      rw [heckeBasis_linear_mul_simple L pos, mul_assoc, ← mul_assoc (ess L i), b]
      simp [add_mul, mul_add, mul_assoc, eq, val, unique a]
  choose Λ h eq using this
  refine ⟨fun u => ∑ w, (sign w : ℂ) • Λ w u, ⟨fun u p t s => by simp [(h _).mul _ _ s, Finset.mul_sum], fun S u f m k p =>
    Set.mem_of_eq_of_mem (funext (by simp)) (S.sum_mem (t := .univ) fun w _ => S.smul_mem ((h w).mem S u f m k p) (sign w))⟩, fun L p => ?_⟩
  nth_rw 1 [st]
  simp [poincare_ne C L.ne, Finset.sum_mul, eq]

def geometric : ℂˣ →* ℕ → ℂ := MonoidHom.pi fun j => (powMonoidHom j).comp (Units.coeHom ℂ)

def sums : Subalgebra ℂ (ℕ → ℂ) := Algebra.adjoin ℂ (MonoidHom.mrange geometric)

theorem pow_mem_sums (z : ℂˣ) (M) : (fun j : ℕ => z.1 ^ (1 + M * j)) ∈ sums :=
  Set.mem_of_eq_of_mem (funext (by simp [geometric, pow_add, pow_mul'])) (sums.smul_mem (Algebra.subset_adjoin (MonoidHom.mem_mrange.2 ⟨z ^ M, rfl⟩)) z)

theorem eq_zero_of_small {f} (m : f ∈ sums) (h : ∀ ε > (0 : ℝ), f =O[atTop] (ε ^ ·)) : f = 0 := by
  rw [sums, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq, MonoidHom.coe_mrange, Finsupp.mem_span_range_iff_exists_finsupp] at m
  obtain ⟨s, c, e⟩ : ∃ (s : Finset ℂˣ) (c : ℂˣ → ℂ), ∀ j, f j = ∑ z ∈ s, c z * z ^ j := m.elim fun c e => ⟨c.support, c, by simp [← e, Finsupp.sum, geometric]⟩
  clear m
  induction s using Finset.cons_induction generalizing f c with
  | empty => exact funext e
  | cons z s _ ih =>
    have := @ih (fun j => f (j + 1) - z * f j) (fun ε pos => .sub (((h ε pos).comp_tendsto (tendsto_add_atTop_nat 1)).trans
      ((isBigO_const_mul_self ε _ _).congr_left fun _ => (pow_succ' ..).symm)) ((h ε pos).const_mul_left _)) (fun y => c y * (y - z)) fun j => by
        rw [e, e, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_cons, sub_eq_zero.2 (by ring), zero_add]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e (j : ℕ) : f j = f 0 * z ^ j := Nat.rec (by simp) (fun j ih => by rw [sub_eq_zero.1 (congrFun this j), ih, Nat.succ_eq_add_one]; ring) j
    refine funext fun j => (e j).trans (mul_eq_zero_of_left (by_contra fun ne => ?_) _)
    have pos := norm_pos_iff.2 z.ne_zero
    refine (isLittleO_pow_pow_of_lt_left (half_pos pos).le (half_lt_self pos)).not_isBigO (by simp [atTop_neBot]) ?_
    simpa using ((isBigO_const_mul_left_iff ne).1 ((h _ (half_pos pos)).congr_left e)).norm_left

variable (C) in
theorem symm_coeff (p k) : Symm C ((∏ w : C.Weyl, (Polynomial.X - Polynomial.C (coact w p))).coeff k) := fun v =>
  (Polynomial.coeff_map (coact v).toRingHom k).symm.trans (congrArg (Polynomial.coeff · k) (by
    rw [Polynomial.map_prod]; exact Fintype.prod_equiv (.mulLeft v) _ _ (by simp [coact_mul])))

theorem exists_small {a : ℕ → Poly ι →ₗ[ℂ] ℂ} {M} (M0 : M ≠ 0) {Q : ℝ} (Q0 : 0 < Q) (exp : ∀ p, (a · p) ∈ sums)
    (symm : ∀ j p t, Symm C t → a j (t * p) = eval (χ ^ (1 + M * j)) t * a j p) (bound : ∀ μ, C.IsDominant μ → (a · (X μ)) =O[atTop] (Q ^ ·)) {ν} (d : C.IsDominant ν) :
    ∃ (s : Finset C.Weyl) (z : _ → ℂ), (∀ w ∈ s, ‖z w‖ ≤ 1) ∧ ∀ p, a 0 (p * ∏ w ∈ s, (X ν - algebraMap ℂ _ (z w))) = 0 := by
  classical
  obtain ⟨b, e⟩ : ∃ b : _ → Finset C.Weyl → _ → ℕ → ℂ, ∀ ν s p j, b ν s p j = a j (p * ∏ w ∈ s, (X ν - algebraMap ℂ _ ((char (w.co ν) χ).1 ^ (1 + M * j)))) := ⟨_, fun _ _ _ _ => rfl⟩
  have step {w s} (no : w ∉ s) (ν p j) : b ν (insert w s) p j = b ν s (X ν * p) j - (char (w.co ν) χ).1 ^ (1 + M * j) * b ν s p j := by
    rw [e, e, e, Finset.prod_insert no, ← smul_eq_mul _ (a j _), ← map_smul, ← map_sub, Algebra.smul_def]; exact congrArg _ (by ring)
  have all (ν p j) : b ν .univ p j = 0 := by
    let P := ∏ w : C.Weyl, (Polynomial.X - Polynomial.C (coact w (X ν)))
    calc _ = a j (p * P.eval₂ ((algebraMap ℂ _).comp (eval (χ ^ (1 + M * j))).toRingHom) (X ν)) := by
          rw [e, Polynomial.eval₂_finsetProd]; simp [-AddMonoidAlgebra.coe_algebraMap]
      _ = a j (p * P.eval (X ν)) := by
          simp only [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum, map_sum, mul_left_comm p, P, symm _ _ _ (symm_coeff C _ _), RingHom.comp_apply,
            ← Algebra.smul_def, mul_smul_comm, map_smul]; rfl
      _ = 0 := by rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ 1)] <;> simp
  have mem (s : Finset C.Weyl) : ∀ p, b ν s p ∈ sums := by
    induction s using Finset.induction with intro p
    | empty => exact Set.mem_of_eq_of_mem (funext (by simp [e])) (exp p)
    | insert w s no ih => exact Set.mem_of_eq_of_mem (funext (step no ν p)) (sums.sub_mem (ih _) (sums.mul_mem (pow_mem_sums _ M) (ih _)))
  have up {μ} (h : C.IsDominant μ) : C.IsDominant (ν + μ) := fun i => by rw [dotProduct_add]; exact add_nonneg (d i) (h i)
  obtain ⟨S, small⟩ : ∃ S : Finset C.Weyl, ∀ w, w ∈ S ↔ ‖(char (w.co ν) χ).1‖ ≤ 1 := ⟨.filter _ .univ, fun _ => Finset.mem_filter_univ _⟩
  replace bound : ∀ μ, C.IsDominant μ → b ν S (X μ) =O[atTop] (Q ^ ·) := by
    refine S.induction_on' (fun μ h => (bound μ h).congr_left (by simp [e])) fun {w s} m _ no ih μ h => ?_
    refine ((ih _ (up h)).sub ((isBigO_of_le _ fun j => ?_).trans (ih μ h))).congr_left fun j => (X_add ν μ ▸ step no ν (X μ) j).symm
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ((small w).1 m))
  have peel (s : Finset C.Weyl) : (∃ R > (0 : ℝ), ∀ μ, C.IsDominant μ → b ν (s ∪ S) (X μ) =O[atTop] (R ^ ·)) ∧
      ((∀ μ, C.IsDominant μ → b ν (s ∪ S) (X μ) = 0) → ∀ μ, C.IsDominant μ → b ν S (X μ) = 0) := by
    induction s using Finset.induction with
    | empty => rw [Finset.empty_union]; exact ⟨⟨Q, Q0, bound⟩, id⟩
    | insert w s _ ih =>
      rw [Finset.insert_union]
      by_cases no : w ∈ s ∪ S
      · rwa [Finset.insert_eq_of_mem no]
      obtain ⟨⟨R, pos, le⟩, ih⟩ := ih
      have big := one_lt_pow₀ (not_le.1 fun h => no (Finset.mem_union_right _ ((small w).2 h))) M0
      replace step (μ) := X_add ν μ ▸ step no ν (X μ)
      generalize char (w.co ν) χ = z at big step
      have size : (fun j : ℕ => z.1 ^ (1 + M * j)) =Θ[atTop] ((‖z.1‖ ^ M) ^ · : ℕ → ℝ) := .of_norm_left (by
        simpa only [pow_add, pow_mul, norm_mul, norm_pow, pow_one] using (isTheta_refl ((‖z.1‖ ^ M) ^ · : ℕ → ℝ) atTop).const_mul_left (norm_ne_zero_iff.2 z.ne_zero))
      generalize ‖z.1‖ ^ M = B at big size
      refine ⟨⟨B * R, by positivity, fun μ h => (((le _ (up h)).trans (isBigO_pow_pow_of_le_left pos.le (by nlinarith))).sub
        ((size.1.mul (le μ h)).congr_right fun _ => (mul_pow ..).symm)).congr_left (step μ · |>.symm)⟩, fun zero => ih fun μ h => eq_zero_of_small (mem _ _) fun ε p => ?_⟩
      have this (k : ℕ) : ∀ μ, C.IsDominant μ → b ν (s ∪ S) (X μ) =O[atTop] ((R / B ^ k) ^ ·) := by
        induction k with
        | zero => simpa
        | succ k ih => exact fun μ h => ((ih _ (up h)).mul size.inv.1).congr (fun j => by simp [sub_eq_zero.1 ((step μ j).symm.trans (congrFun (zero μ h) j)), field]) fun j => by ring
      obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt (R / ε) big
      exact (this k μ h).trans (isBigO_pow_pow_of_le_left (by positivity) ((div_le_comm₀ p (by positivity)).1 lt.le))
  have zero := (peel .univ).2 fun μ _ => by rw [Finset.union_eq_left.2 S.subset_univ]; exact funext (all ν _)
  refine ⟨S, _, fun w => (small w).1, fun p => poly_induction p (fun μ => ?_) (by simp +contextual [add_mul]) (by simp +contextual)⟩
  replace zero (μ h) := (e ..).symm.trans (congrFun (zero μ h) 0)
  simp only [mul_zero, add_zero, pow_one] at zero
  generalize ∏ w ∈ S, (X ν - algebraMap ℂ _ _) = r at zero
  obtain ⟨κ, p, q⟩ := exists_contracts C μ
  have this (s : Finset C.Weyl) : (∀ μ, Contracts C μ → b κ s (X μ * r) 0 = 0) ∧ (b κ s (X μ * r) 0 = 0 → a 0 (X μ * r) = 0) := by
    induction s using Finset.induction with
    | empty => simpa [e] using fun μ (h : Contracts C μ) => zero μ h.isDominant
    | insert w s no ih =>
      simp only [step no, ← mul_assoc, ← X_add]
      exact ⟨fun μ h => by simp [ih.1 μ h, ih.1 _ ((contracting C).add_mem p h)], by simpa [add_comm κ, ih.1 _ q] using ih.2⟩
  exact (this .univ).2 (all ..)

variable (C) in
theorem exists_generators : ∃ s : Finset (Poly ι), ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (f : Poly ι →ₗ[ℂ] V) (χ), (∀ p t, Symm C t → f (t * p) = eval χ t • f p) →
    ∀ p, f p ∈ Submodule.span ℂ (f '' s) := by
  let S : Subalgebra ℂ (Poly ι) := ⨅ w : C.Weyl, (coact w).equalizer (.id ℂ _)
  have mem {t} : t ∈ S ↔ Symm C t := Algebra.mem_iInf
  clear_value S
  have : Algebra.IsIntegral S (Poly ι) := ⟨fun p => by
    obtain ⟨P, e, -, monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap S (Poly ι)) _).2
      fun k => ⟨⟨_, mem.2 (symm_coeff C p k)⟩, rfl⟩) (Polynomial.monic_prod_X_sub_C ..)
    exact ⟨P, monic, by rw [← Polynomial.eval_map, e, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)⟩⟩
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ S (Poly ι)
  refine (Algebra.IsIntegral.finite (R := S) (A := Poly ι)).1.imp fun s e V _ _ f χ h p => ?_
  exact Submodule.span_induction (R := S) (s := (s : Set (Poly ι))) (p := fun p _ => f p ∈ Submodule.span ℂ (f '' s)) (fun _ m => Submodule.subset_span ⟨_, m, rfl⟩)
    (by simp) (fun _ _ _ _ p q => by simpa using add_mem p q)
    (fun t p _ m => Set.mem_of_eq_of_mem (h p t (mem.1 t.2)) (Submodule.smul_mem _ _ m)) (e.ge (Submodule.mem_top (x := p)))

end ArthurParameters.Change.KatoIdentity.Sign
