import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.MinimalPolynomial
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Roots

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
open Filter Spectral
open scoped Pointwise

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}

def IsAbove.ring (hv : IsAbove v ℓ) : Subring Qbar where
  carrier := {c | v c ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' ha hb := (hv.isNonarchimedean _ _).trans (max_le ha hb)
  mul_mem' {a b} ha hb := (v.map_mul a b).trans_le ((mul_le_of_le_one_left (v.nonneg b) ha).trans hb)

theorem Spectral.hasAllRoots {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (B : Subring K)
    (h : ∀ b : K, IsIntegral B b → b ∈ B) : HasAllRoots B where
  isIntegrallyClosed :=
    have : IsIntegrallyClosedIn B K :=
      isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {b} hb => ⟨⟨b, h b hb⟩, rfl⟩⟩
    .of_isIntegrallyClosedIn B K
  exists_root b n hn := by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b.1 hn
    exact ⟨⟨c, h c (.of_pow hn (hc ▸ isIntegral_algebraMap (x := b)))⟩, Subtype.ext hc⟩

instance instHasAllRootsSubtypeQbarMemSubringRing (hv : IsAbove v ℓ) : HasAllRoots hv.ring :=
  hasAllRoots _ fun _ => mem_unitBall_of_isIntegral hv.isNonarchimedean

instance instHasAllRootsSubtypeMemSubringIntegersOfIsAlgClosed [IsAlgClosed W] (x : Fin d → W) : HasAllRoots (integers v x) :=
  have : CharZero W := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  hasAllRoots _ fun b hb => isIntegral_trans (R := polynomials v x) (A := integralClosure (polynomials v x) W) b hb

theorem IsAbove.exists_btwn (hv : IsAbove v ℓ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ c, a < v c ∧ v c < b := by
  obtain ⟨a', ha', hb⟩ := exists_between hab
  have h0 := ha.trans_lt ha'
  have hℓ : (1 : ℝ) < ℓ := mod_cast hv.prime.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ℓ : ℝ) ((one_lt_div h0).2 hb)
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hℓ.not_gt (by simpa [h] using hn)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ℓ : Qbar)⁻¹ hn0
  have he : v c ^ n = ℓ := by rw [← map_pow, hc, map_inv₀, hv.apply_eq, inv_inv]
  have h1 : 1 < v c := lt_of_pow_lt_pow_left₀ n (v.nonneg _) (by rwa [he, one_pow])
  have h2 : v c < b / a' := lt_of_pow_lt_pow_left₀ n (div_pos (h0.trans hb) h0).le (by rwa [he])
  obtain ⟨m, hm, hm'⟩ := exists_mem_Ico_zpow h0 h1
  refine ⟨c ^ (m + 1), by rw [map_zpow₀]; exact ha'.trans hm', ?_⟩
  rw [map_zpow₀, zpow_add_one₀ (one_pos.trans h1).ne']
  exact (mul_le_mul_of_nonneg_right hm (v.nonneg _)).trans_lt ((lt_div_iff₀' h0).1 h2)

theorem Spectral.isNontrivial (hv : IsAbove v ℓ) : v.IsNontrivial :=
  (hv.exists_btwn le_rfl one_pos).imp fun _ h => ⟨v.pos_iff.1 h.1, h.2.ne⟩

theorem exists_bounded_preimage {ι κ : Type} [Fintype ι] [Fintype κ] (v : AbsoluteValue Qbar ℝ)
    (f : (ι → Qbar) →ₗ[Qbar] κ → Qbar) : ∃ c > 0, ∀ a ε, 0 ≤ ε → (∀ k, v (f a k) ≤ ε) →
      ∃ b, f b = f a ∧ ∀ i, v (b i) ≤ c * ε := by
  classical
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  obtain ⟨c, h0, hc⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i =>
    eventually_ge_atTop (∑ k, v (g (fun j => if k = j then 1 else 0) i)))).exists
  refine ⟨c, h0, fun a ε hε h => ⟨g (f a), ?_, fun i => ?_⟩⟩
  · subst hg
    exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict a))
  rw [g.pi_apply_eq_sum_univ, Finset.sum_apply]
  refine (v.sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hc i) hε))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h k) (v.nonneg _)

theorem mem_polynomials_iff (hv : IsAbove v ℓ) {x : Fin d → W} {b : W} : b ∈ polynomials v x ↔
    ∃ Q : MvPolynomial (Fin d) Qbar, (∀ α, v (Q.coeff α) ≤ 1) ∧ MvPolynomial.aeval x Q = b := by
  constructor
  · intro hb
    have : polynomials v x ≤ (MvPolynomial.aeval (R := hv.ring) x).toRingHom.range := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      exacts [⟨.C ⟨c, hc⟩, MvPolynomial.aeval_C _ _⟩, ⟨.X i, MvPolynomial.aeval_X _ _⟩]
    obtain ⟨Q, rfl⟩ := this hb
    exact ⟨MvPolynomial.map (algebraMap _ _) Q, fun α => by rw [MvPolynomial.coeff_map]; exact (Q.coeff α).2,
      MvPolynomial.aeval_map_algebraMap ..⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact MvPolynomial.eval₂_mem (fun α _ => Subring.subset_closure (.inl ⟨_, hQ α, rfl⟩))
      fun i => Subring.subset_closure (.inr ⟨i, rfl⟩)

theorem mem_regular_of_mem_integers {x : Fin d → W} {b : W} (hb : b ∈ integers v x) :
    b ∈ regular x := by
  obtain ⟨f, hf, h⟩ := hb
  have : polynomials v x ≤ (Algebra.adjoin Qbar (Set.range x)).toSubring :=
    Subring.closure_le.2 (Set.union_subset (Set.image_subset_iff.2 fun c _ => Subalgebra.algebraMap_mem _ c)
      Algebra.subset_adjoin)
  exact isIntegralElem_of_coeff _ hf h fun i => ⟨⟨_, this (f.coeff i).2⟩, rfl⟩

theorem Spectral.mem_integers_of_coeff (hv : IsAbove v ℓ) {x : Fin d → W} {b : W}
    {f : Polynomial (MvPolynomial (Fin d) Qbar)} (hf : f.Monic)
    (hb : f.eval₂ (MvPolynomial.aeval x).toRingHom b = 0) (h : ∀ i, gaussNorm v (f.coeff i) ≤ 1) :
    b ∈ integers v x :=
  isIntegralElem_of_coeff _ hf hb fun i =>
    ⟨⟨_, (mem_polynomials_iff hv).2 ⟨_, gaussNorm_le_iff.1 (h i), rfl⟩⟩, rfl⟩

theorem exists_smul_mem_integers (hv : IsAbove v ℓ) {x : Fin d → W} {b : W} (hb : b ∈ regular x) :
    ∃ c : Qbar, c ≠ 0 ∧ c • b ∈ integers v x := by
  obtain ⟨f, hf, h⟩ := mem_regular_iff_isIntegralElem.1 hb
  obtain ⟨M, h1, hM⟩ := ((eventually_ge_atTop 1).and ((eventually_all_finset (.range f.natDegree)).2
    fun i _ => eventually_ge_atTop (gaussNorm v (f.coeff i)))).exists
  have h0 := one_pos.trans_le h1
  obtain ⟨c, hc, hc'⟩ := hv.exists_btwn le_rfl (inv_pos.2 h0)
  refine ⟨c, v.pos_iff.1 hc, mem_integers_of_coeff hv ((Polynomial.monic_scaleRoots_iff (.C c)).2 hf)
    (by simpa [Algebra.smul_def] using Polynomial.scaleRoots_eval₂_eq_zero (s := .C c) _ h) fun i => ?_⟩
  rw [← gaussAbs_apply hv.isNonarchimedean, Polynomial.coeff_scaleRoots, map_mul, map_pow]
  obtain hi | rfl | hi := lt_trichotomy i f.natDegree
  · simp only [gaussAbs_apply, gaussNorm_C]
    exact (mul_le_mul (hM i (Finset.mem_range.2 hi)) ((pow_le_of_le_one hc.le
      (hc'.le.trans (inv_le_one_of_one_le₀ h1)) (by omega)).trans hc'.le) (by positivity) h0.le).trans
      mul_inv_le_one
  · rw [hf.coeff_natDegree, map_one]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]; simp

variable (C : Coordinates W d)

theorem algebraicIndependent : AlgebraicIndependent Qbar C.x := C.isTranscendenceBasis.1

theorem finiteDimensional [Algebra.EssFiniteType Qbar W] :
    FiniteDimensional (IntermediateField.adjoin Qbar (Set.range C.x)) W :=
  have := C.isAlgebraic
  have : Algebra.EssFiniteType (base C.x) W := .of_comp Qbar _ _
  Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem Spectral.derivation_eq_zero {M : Type} [AddCommGroup M] [Module Qbar M] [Module W M]
    [IsScalarTower Qbar W M] (E : Derivation Qbar W M) (h : ∀ i, E (C.x i) = 0) (b : W) : E b = 0 :=
  (Module.forall_dual_apply_eq_zero_iff W _).1 fun φ => by
    simpa [h] using C.derivation_apply (φ.compDer E) b

theorem exists_coordinates_extend (Ω : Type) [Field Ω] [Algebra Qbar Ω] [Algebra W Ω]
    [IsScalarTower Qbar W Ω] [Algebra.IsAlgebraic W Ω] : ∃ C' : Coordinates Ω d,
    C'.x = algebraMap W Ω ∘ C.x ∧ ∀ i b, C'.D i (algebraMap W Ω b) = algebraMap W Ω (C.D i b) := by
  obtain ⟨C', h⟩ := exists_coordinates (C.isTranscendenceBasis.algebraMap_comp (A := Ω))
  refine ⟨C', h, fun i b => sub_eq_zero.1 (derivation_eq_zero C
    ((C'.D i).compAlgebraMap W - (Algebra.linearMap W Ω).compDer (C.D i)) (fun j => ?_) b)⟩
  simpa [h, C.D_x, sub_eq_zero] using C'.D_x i j

theorem mem_regular_iff {b : W} : b ∈ regular C.x ↔ ∃ j, b ∈ degreeLE C.x j := by
  simp only [mem_degreeLE_iff, exists_and_left, iff_self_and]
  exact fun _ => ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
    (eventually_le C isNonarchimedean_degreeAbs b)).exists

theorem finiteDimensional_degreeLE [Algebra.EssFiniteType Qbar W] (j : ℕ) :
    FiniteDimensional Qbar (degreeLE C.x j) :=
  finiteDimensional_sections ((isLinearSystem C).pow j).finite (IntermediateField.fg_top _ _)

theorem exists_generators [Algebra.EssFiniteType Qbar W] : ∃ (n : ℕ) (g : Fin n → W),
    (∀ k, g k ∈ regular C.x) ∧ ∀ b ∈ regular C.x, ∃ Q : Fin n → MvPolynomial (Fin d) Qbar,
      b = ∑ k, MvPolynomial.aeval C.x (Q k) * g k := by
  let R := MvPolynomial (Fin d) Qbar
  let _ := (toBase C.x).toAlgebra
  let _ := (MvPolynomial.aeval (R := Qbar) C.x).toRingHom.toAlgebra
  have := isFractionRing C
  have := finiteDimensional C
  have : CharZero W := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  have : IsScalarTower R (base C.x) W := .of_algebraMap_eq' algebraMap_comp_toBase.symm
  have := IsIntegralClosure.finite R (base C.x) W (integralClosure R W)
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (Module.Finite.iff_fg (N := (integralClosure R W).toSubmodule) |>.1 this)
  refine ⟨n, g, fun k => mem_regular_iff_isIntegralElem.2 (hg.le (Submodule.subset_span ⟨k, rfl⟩)),
    fun b hb => ?_⟩
  exact ((Submodule.mem_span_range_iff_exists_fun R).1 (hg.ge (mem_regular_iff_isIntegralElem.1 hb))).imp
    fun _ => Eq.symm

theorem Spectral.gaussLE_of_mem_integers (hv : IsAbove v ℓ) {x : Fin d → W} {b : W}
    (hb : b ∈ integers v x) : GaussLE v x 1 b := fun w hw => by
  obtain ⟨f, hf, h⟩ := hb
  refine root_le hw.1 zero_le_one hf h fun i => ?_
  obtain ⟨Q, hQ, he⟩ := (mem_polynomials_iff hv).1 (f.coeff i).2
  change w (f.coeff i).1 ≤ _
  rw [← he, hw.2, one_pow]
  exact ciSup_le hQ

theorem exists_equation (hv : IsAbove v ℓ) {b : W} {q m : ℕ} (hb : b ∈ integers v C.x)
    (hm : b ^ q ∈ degreeLE C.x m) : ∃ f : Polynomial (MvPolynomial (Fin d) hv.ring), f.Monic ∧
      f.eval₂ (MvPolynomial.aeval C.x).toRingHom b = 0 ∧
      ∀ k, q * (f.coeff k).totalDegree ≤ m * (f.natDegree - k) := by
  obtain ⟨f, hf⟩ := exists_isMinimal C (mem_regular_of_mem_integers hb)
  have h1 := (hf.gaussLE_iff hv.isNonarchimedean zero_le_one).1 (gaussLE_of_mem_integers hv hb)
  simp only [one_pow, gaussNorm_le_iff] at h1
  obtain ⟨g, hg, hn, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := MvPolynomial.map (algebraMap hv.ring Qbar))
    ((Polynomial.lifts_iff_coeff_lifts f).2 fun i => exists_map_eq (O := hv.ring) (h1 i)) hf.monic
  refine ⟨g, hmon, ?_, fun k => ?_⟩
  · rw [← hf.eval₂, ← hg, Polynomial.eval₂_map]
    exact congrArg (g.eval₂ · b) (RingHom.ext fun Q => (MvPolynomial.aeval_map_algebraMap Qbar _ Q).symm)
  have hd : (g.coeff k).totalDegree = (f.coeff k).totalDegree := by
    rw [← hg, Polynomial.coeff_map, MvPolynomial.totalDegree, MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ (FaithfulSMul.algebraMap_injective hv.ring Qbar)]
  rw [hd, hn]
  by_cases hq : q = 0
  · simp [hq]
  by_cases h0 : f.coeff k = 0
  · simp [h0]
  obtain ⟨c, hc, he⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ^ q = 2 ^ m :=
    ⟨(2 ^ m) ^ (q⁻¹ : ℝ), by positivity, Real.rpow_inv_natCast_pow (by positivity) hq⟩
  have := (hf.le_iff isNonarchimedean_degreeAbs hc).1 (fun w hw =>
    le_of_pow_le_pow_left₀ hq hc (by rw [he, ← map_pow]; exact le_of_mem_degreeLE hm hw)) k
  rw [← pow_le_pow_iff_right₀ (one_lt_two (α := ℝ)), pow_mul', pow_mul, ← he, ← degreeAbs_of_ne_zero h0,
    pow_right_comm]
  gcongr

theorem exists_isGauss (hv : IsAbove v ℓ) : ∃ w, IsGauss v C.x w :=
  (exists_extends_aeval C (isNonarchimedean_gaussAbs hv.isNonarchimedean)).imp fun _ => (isGauss_iff _).2

theorem Spectral.nonneg_of_gaussLE (hv : IsAbove v ℓ) {b : W} {c : ℝ} (h : GaussLE v C.x c b) : 0 ≤ c :=
  (exists_isGauss C hv).elim fun w hw => (w.nonneg _).trans (h w hw)

theorem IsGauss.exists_extend {x : Fin d → W} {w : AbsoluteValue W ℝ} (hw : IsGauss v x w) (Ω : Type)
    [Field Ω] [Algebra Qbar Ω] [Algebra W Ω] [IsScalarTower Qbar W Ω] [Algebra.IsAlgebraic W Ω] :
    ∃ w', IsGauss v (algebraMap W Ω ∘ x) w' ∧ ∀ b, w' (algebraMap W Ω b) = w b :=
  (exists_extends hw.1 Ω).imp fun _ h =>
    ⟨⟨h.1, fun Q => by rw [MvPolynomial.aeval_algebraMap_apply, h.2, hw.2]⟩, h.2⟩

theorem exists_gaussLE (hv : IsAbove v ℓ) (b : W) : ∃ c, GaussLE v C.x c b :=
  (eventually_le C (isNonarchimedean_gaussAbs hv.isNonarchimedean) b).exists.imp
    fun _ h w hw => h w ((isGauss_iff _).1 hw)

theorem mem_integers_iff (hv : IsAbove v ℓ) {b : W} :
    b ∈ integers v C.x ↔ b ∈ regular C.x ∧ GaussLE v C.x 1 b := by
  refine ⟨fun h => ⟨mem_regular_of_mem_integers h, gaussLE_of_mem_integers hv h⟩, fun ⟨hb, h⟩ => ?_⟩
  obtain ⟨f, hf⟩ := exists_isMinimal C hb
  exact mem_integers_of_coeff hv hf.monic hf.eval₂
    (by simpa using (hf.gaussLE_iff hv.isNonarchimedean zero_le_one).1 h)

theorem Spectral.gaussLE_of_fibres (hv : IsNonarchimedean v) {b : W} {c : ℝ}
    {f : Polynomial (MvPolynomial (Fin d) Qbar)} (hf : IsMinimal C b f)
    (h : ∀ k, ∃ a, v (MvPolynomial.eval a (f.coeff k)) = gaussNorm v (f.coeff k) ∧
      ∀ z : Point W, (∀ i, C.x i ∈ z.ring ∧ z (C.x i) = a i) → v (z b) ≤ c) : GaussLE v C.x c b := by
  choose a ha h using h
  exact (hf.gaussLE_iff hv (hf.eval_coeff_le hv (h 0)).1).2 fun k =>
    (ha k).ge.trans ((hf.eval_coeff_le hv (h k)).2 k)

theorem gaussLE_iff (hv : IsAbove v ℓ) {b : W} (hb : b ∈ regular C.x) {c : ℝ} :
    GaussLE v C.x c b ↔ ∀ z : Point W, InPolydisc v C.x 1 z → v (z b) ≤ c := by
  obtain ⟨f, hf⟩ := exists_isMinimal C hb
  have hn := hv.isNonarchimedean
  refine ⟨fun h z hz => ?_, fun h => gaussLE_of_fibres C hn hf fun k => ?_⟩
  · have hc := nonneg_of_gaussLE C hv h
    have hx := fun i => (hz i).1
    refine root_le hn hc (φ := MvPolynomial.eval fun i => z (C.x i)) hf.monic ?_ fun k =>
      (eval_le_gaussNorm hn fun i => (hz i).2).trans ((hf.gaussLE_iff hn hc).1 h k)
    rw [← IsMinimal.value_eval₂ hx (mem_regular_iff_points.1 hb z hx), hf.eval₂, z.value_zero]
  · obtain ⟨a, ha, he, -⟩ := exists_eval_eq_gaussNorm hn (f.coeff k) 0
    exact ⟨a, he, fun z hz => h z fun i => ⟨(hz i).1, (hz i).2 ▸ ha i⟩⟩

theorem dominated_iff (hv : IsAbove v ℓ) {b : W} {j : ℕ} {c : ℝ} :
    Dominated v (insert 1 (Set.range C.x) ^ j) c b ↔ b ∈ degreeLE C.x j ∧ GaussLE v C.x c b := by
  have hn := hv.isNonarchimedean
  refine ⟨fun h => ?_, fun ⟨hb, h⟩ => ?_⟩
  · have hb : b ∈ degreeLE C.x j := h.mem_sections trivial
    refine ⟨hb, (gaussLE_iff C hv (mem_regular_of_mem_degreeLE hb)).2 fun z hz => ?_⟩
    simpa using ((dominated_pow_iff (isLinearSystem C)).1 h z 1
      ⟨Set.mem_insert _ _, by simpa using fun i => (hz i).1⟩ (by simpa using fun i => (hz i).2)).2
  · obtain ⟨f, hf⟩ := exists_isMinimal C (mem_regular_of_mem_degreeLE hb)
    have hc := nonneg_of_gaussLE C hv h
    exact hf.dominated hn hc (hf.degree_iff.1 fun _ => le_of_mem_degreeLE hb) ((hf.gaussLE_iff hn hc).1 h)

theorem Spectral.exists_finset_fibre [Algebra.EssFiniteType Qbar W] (a : Fin d → Qbar) :
    ∃ S : Finset (Point W), ∀ z : Point W, (∀ i, C.x i ∈ z.ring ∧ z (C.x i) = a i) →
      ∃ z' ∈ S, ∀ b ∈ regular C.x, b ∈ z'.ring ∧ z' b = z b := by
  obtain h | ⟨z₀, h₀⟩ := em' (∃ z : Point W, ∀ i, C.x i ∈ z.ring ∧ z (C.x i) = a i)
  · exact ⟨∅, fun z hz => (h ⟨z, hz⟩).elim⟩
  obtain ⟨S, hS⟩ := Point.exists_finset_of_values (isLinearSystem C).finite
    (IntermediateField.fg_top Qbar W) 1 z₀
  refine ⟨S, fun z hz => ?_⟩
  have h1 : z.InChart (insert 1 (Set.range C.x)) 1 := ⟨Set.mem_insert _ _, by simpa using fun i => (hz i).1⟩
  obtain ⟨z', hz', h⟩ := hS z h1 (by simp [hz, h₀])
  obtain ⟨h1', h⟩ := (h1.sameCentre_iff (isLinearSystem C)).1 h
  refine ⟨z', hz', fun b hb => ?_⟩
  have : b ∈ chart ⊤ (insert 1 (Set.range C.x)) 1 := (mem_chart_iff (isLinearSystem C).finite h1.1).2
    ⟨trivial, fun y hy => mem_regular_iff_points.1 hb y (by simpa using hy.2)⟩
  exact ⟨h1'.chart_le this, (h b this).symm⟩

theorem Spectral.x_mem_regular {x : Fin d → W} (i : Fin d) : x i ∈ regular x :=
  mem_regular_iff_points.2 fun _ h => h i

theorem exists_denominatorInv_points [Algebra.EssFiniteType Qbar W] (hv : IsAbove v ℓ) (j : ℕ)
    (Q : MvPolynomial (Fin d) Qbar) : ∃ S : Finset (Point W),
    (∀ z ∈ S, InPolydisc v C.x 1 z ∧ v (z (MvPolynomial.aeval C.x Q)) = ⨆ α, v (Q.coeff α)) ∧
      ∀ b ∈ degreeLE C.x j, ∀ c, (∀ z ∈ S, v (z b) ≤ c) → GaussLE v C.x c b := by
  classical
  have := finiteDimensional C
  obtain ⟨T, hT⟩ := exists_grid (σ := Fin d) hv.isNonarchimedean
    (j * Module.finrank (base C.x) W + Q.totalDegree)
  choose S hS using Spectral.exists_finset_fibre C
  refine ⟨(T.biUnion S).filter fun z => InPolydisc v C.x 1 z ∧ v (z (MvPolynomial.aeval C.x Q)) = gaussNorm v Q,
    fun z hz => (Finset.mem_filter.1 hz).2, fun b hb c h => ?_⟩
  have hr := mem_regular_of_mem_degreeLE hb
  obtain ⟨f, hf⟩ := exists_isMinimal C hr
  refine gaussLE_of_fibres C hv.isNonarchimedean hf fun k => ?_
  obtain ⟨a, haT, ha, he, hQ⟩ := hT (f.coeff k) Q (Nat.add_le_add_right
    ((hf.degree_iff.1 (fun _ => le_of_mem_degreeLE hb) k).trans (Nat.mul_le_mul_left _
      ((Nat.sub_le _ _).trans (hf.natDegree_eq.trans_le (minpoly.natDegree_le _))))) _)
  refine ⟨a, he, fun z hz => ?_⟩
  obtain ⟨z', hz', H⟩ := hS a z hz
  have hx (i) := H _ (x_mem_regular i)
  rw [← (H b hr).2]
  refine h z' (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨a, haT, hz'⟩, fun i => ⟨(hx i).1, ?_⟩, ?_⟩)
  · simpa only [(hx i).2, (hz i).2] using ha i
  · simpa only [z'.value_aeval fun i => (hx i).1, (hx _).2, (hz _).2] using hQ

theorem exists_near_ne_zero (hv : IsAbove v ℓ) {z : Point W} (hz : InPolydisc v C.x 1 z) {g : W}
    (hg : g ≠ 0) (B : Finset W) (hB : ∀ b ∈ B, b ∈ regular C.x) {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : Point W, InPolydisc v C.x 1 z' ∧ z' g ≠ 0 ∧ ∀ b ∈ B, v (z' b - z b) ≤ ε := by
  obtain ⟨z', hg', h⟩ := z.exists_near (isNontrivial hv) (B.finite_toSet.union (Set.finite_range C.x))
    (Set.finite_singleton g) (Set.union_subset (fun b hb => mem_regular_iff_points.1 (hB b hb) z fun i => (hz i).1)
      (Set.range_subset_iff.2 fun i => (hz i).1)) (lt_min hε one_pos)
  refine ⟨z', fun i => ?_, (hg' g rfl).2 hg, fun b hb => (h b (.inl hb)).2.le.trans (min_le_left _ _)⟩
  obtain ⟨h1, h2⟩ := h _ (.inr ⟨i, rfl⟩)
  exact ⟨h1, by simpa using (hv.isNonarchimedean _ _).trans (max_le (h2.le.trans (min_le_right _ _)) (hz i).2)⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
