import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.WeilRepresentationSmoothness
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
namespace LA
section bl
variable {β : Blocks n}
theorem exists_parabolic_mul_integral (β : Blocks n) (g : GL (Fin n) (Fv F v)) :
    ∃ l p, ∃ k ∈ IntegralGLSubgroup v (Fin n), β.HasLeviComponent l p ∧ g = p * k := by
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
  obtain ⟨l, hl⟩ := β.exists_hasLeviComponent (p := u * tμ n v μ) (fun a b h => by
    have hab : b < a := lt_of_not_ge fun e => absurd (β.mono e) (not_le.2 h)
    have := hu a b hab.le
    rw [Matrix.one_apply_ne hab.ne'] at this
    simp [tμ, diagonalGL_val, this])
  exact ⟨l, _, k, hk, hl, rfl⟩
theorem levi_mem_integralGL_of_mem {l : ∀ i, GL (β.B i) (Fv F v)} {p} (h : β.HasLeviComponent l p) (hp : p ∈ IntegralGLSubgroup v (Fin n)) (i) :
    l i ∈ IntegralGLSubgroup v (β.B i) := by
  rw [mem_integralGLSubgroup] at hp ⊢
  exact ⟨fun a b => h.2 i a b ▸ hp.1 _ _, fun a b => (h.inv.2 i a b) ▸ hp.2 _ _⟩
theorem levi_inv_mul_mem_integralGL {l l' : ∀ i, GL (β.B i) (Fv F v)} {p p' k k'} (h : β.HasLeviComponent l p) (h' : β.HasLeviComponent l' p')
    (hk : k ∈ IntegralGLSubgroup v (Fin n)) (hk' : k' ∈ IntegralGLSubgroup v (Fin n)) (e : p * k = p' * k') (i) :
    (l' i)⁻¹ * l i ∈ IntegralGLSubgroup v (β.B i) := by
  refine levi_mem_integralGL_of_mem (h'.inv.mul h) ?_ i
  have : p'⁻¹ * p = k' * k⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e]; simp
  rw [this]; exact mul_mem hk' (inv_mem hk)
theorem norm_det_levi_eq {l l' : ∀ i, GL (β.B i) (Fv F v)} {p p' k k'} (h : β.HasLeviComponent l p) (h' : β.HasLeviComponent l' p')
    (hk : k ∈ IntegralGLSubgroup v (Fin n)) (hk' : k' ∈ IntegralGLSubgroup v (Fin n)) (e : p * k = p' * k') (i) :
    ‖(l i).val.det‖ = ‖(l' i).val.det‖ := by
  have := norm_det_integralGLSubgroup (levi_inv_mul_mem_integralGL h h' hk hk' e i)
  have e2 : l i = l' i * ((l' i)⁻¹ * l i) := by simp
  rw [e2, Units.val_mul, det_mul, norm_mul, this, mul_one]
theorem exists_blockExponent (β : Blocks n) (g : GL (Fin n) (Fv F v)) : ∃ e : Fin β.r → ℤ, ∀ l p, ∀ k ∈ IntegralGLSubgroup v (Fin n),
    β.HasLeviComponent l p → g = p * k → ∀ i, ‖(l i).val.det‖ = qv v ^ e i := by
  obtain ⟨l, p, k, hk, h, rfl⟩ := exists_parabolic_mul_integral β g
  choose e he using fun i => exists_norm_zpow (l i).det_ne_zero
  exact ⟨e, fun l' p' k' hk' h' e' i => (norm_det_levi_eq h h' hk hk' e' i) ▸ he i⟩
def ee (β : Blocks n) (g : GL (Fin n) (Fv F v)) : Fin β.r → ℤ := (exists_blockExponent β g).choose
theorem norm_det_levi_eq_zpow_blockExponent {l : ∀ i, GL (β.B i) (Fv F v)} {p k} (h : β.HasLeviComponent l p) (hk : k ∈ IntegralGLSubgroup v (Fin n)) (i) :
    ‖(l i).val.det‖ = qv v ^ ee β (p * k) i := (exists_blockExponent β _).choose_spec l p k hk h rfl i
theorem q_inj {a b : ℤ} (h : qv v ^ a = qv v ^ b) : a = b :=
  zpow_right_injective₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' h
theorem ee_mul_of_mem_integralGL (g : GL (Fin n) (Fv F v)) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : ee β (g * k) = ee β g := by
  obtain ⟨l, p, k', hk', h, rfl⟩ := exists_parabolic_mul_integral β g
  ext i
  apply q_inj (v := v)
  rw [mul_assoc, ← norm_det_levi_eq_zpow_blockExponent h (mul_mem hk' hk), ← norm_det_levi_eq_zpow_blockExponent h hk']
theorem ee_eq_zero_of_mem_integralGL {k : GL (Fin n) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : ee β k = 0 := by
  ext i
  apply q_inj (v := v)
  have := norm_det_levi_eq_zpow_blockExponent (β := β) Blocks.HasLeviComponent.one hk i
  rw [one_mul] at this
  rw [← this]; simp
theorem ee_mul_eq_add_of_inQ {l : ∀ i, GL (β.B i) (Fv F v)} {p} (h : β.HasLeviComponent l p) (g) :
    ee β (p * g) = ee β p + ee β g := by
  obtain ⟨l', p', k', hk', h', rfl⟩ := exists_parabolic_mul_integral β g
  ext i
  apply q_inj (v := v)
  have := norm_det_levi_eq_zpow_blockExponent h (one_mem _) i
  rw [mul_one] at this
  rw [← mul_assoc, ← norm_det_levi_eq_zpow_blockExponent (h.mul h') hk', Pi.add_apply, zpow_add₀ (residueCard_ne_zero₄ v), ← this, ← norm_det_levi_eq_zpow_blockExponent h' hk']
  simp
theorem fSmooth_ee : FSmooth (ee β : GL (Fin n) (Fv F v) → _) :=
  smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, fun k hk => funext fun g => ee_mul_of_mem_integralGL g hk⟩
theorem finite_image_ee_of_isCompact {C : Set (GL (Fin n) (Fv F v))} (hC : IsCompact C) : (ee β '' C).Finite := by
  obtain ⟨T, -, hT⟩ := cover_cosets integralGLSubgroup_open hC
  refine ((T.finite_toSet).image (ee β)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨t, ht, h⟩ := hT g hg
  exact ⟨t, ht, by rw [← ee_mul_of_mem_integralGL t h]; simp⟩
def mono (v : Pl F) {r : ℕ} (e : Fin r → ℤ) (w : Fin r → ℂ) : ℂ := ∏ i, LocalFactorsTheory.powerPoint (qv v) w i ^ e i
theorem ofReal_residueCard_ne_zero : ((qv v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v
theorem qp_residueCard_ne_zero {r : ℕ} (w : Fin r → ℂ) (i) : LocalFactorsTheory.powerPoint (qv v) w i ≠ 0 := by
  simp [LocalFactorsTheory.powerPoint, residueCard_ne_zero₄ v]
theorem mono_laurent {r : ℕ} (e : Fin r → ℤ) : LocalFactorsTheory.Laurent (qv v) (mono v e) :=
  LocalFactorsTheory.Laurent.mono (one_lt_residueCard₇ v) e
theorem mono_add {r : ℕ} (e e' : Fin r → ℤ) (w) : mono v (e + e') w = mono v e w * mono v e' w := by
  simp [mono, zpow_add₀ (qp_residueCard_ne_zero w _), Finset.prod_mul_distrib]
@[simp] theorem mono_zero {r : ℕ} (w : Fin r → ℂ) : mono v 0 w = 1 := by simp [mono]
@[simp] theorem mono_zero' {r : ℕ} (e : Fin r → ℤ) : mono v e 0 = 1 := by simp [mono, LocalFactorsTheory.powerPoint]
theorem zpow_cpow (e : ℤ) (w : ℂ) : ((qv v ^ e : ℝ) : ℂ) ^ w = (((qv v : ℝ) : ℂ) ^ w) ^ e := by
  rw [← Real.rpow_intCast, ← Complex.cpow_mul_ofReal_nonneg (residueCard_pos₃ v).le, ← Complex.cpow_int_mul]
  norm_cast
theorem monomial_blockExponent_eq_prod {l : ∀ i, GL (β.B i) (Fv F v)} {p k} (h : β.HasLeviComponent l p) (hk : k ∈ IntegralGLSubgroup v (Fin n)) (w) :
    mono v (ee β (p * k)) w = ∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ w i :=
  Finset.prod_congr rfl fun i _ => by rw [norm_det_levi_eq_zpow_blockExponent h hk, zpow_cpow]; rfl
theorem monomial_blockExponent_parabolic_mul {l : ∀ i, GL (β.B i) (Fv F v)} {p} (h : β.HasLeviComponent l p) (g w) :
    mono v (ee β (p * g)) w = (∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ w i) * mono v (ee β g) w := by
  rw [ee_mul_eq_add_of_inQ h, mono_add, ← monomial_blockExponent_eq_prod h (one_mem _), mul_one]
theorem monomial_blockExponent_const (g : GL (Fin n) (Fv F v)) (s : ℂ) :
    mono v (ee β g) (fun _ => s) = ((‖g.val.det‖ : ℝ) : ℂ) ^ s := by
  obtain ⟨l, p, k, hk, h, rfl⟩ := exists_parabolic_mul_integral β g
  rw [monomial_blockExponent_eq_prod h hk, Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup hk, mul_one, h.det, norm_prod]
  induction (Finset.univ : Finset (Fin β.r)) using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
end bl
variable {𝔣 : Fam n v}
theorem smooth_function_smul {H X : Type} [Group H] [TopologicalSpace H] [ContinuousMul H] [AddCommGroup X]
    [Module ℂ X] {φ : H → ℂ} {ξ : H → X} (h : FSmooth φ) (h' : FSmooth ξ) :
    FSmooth fun g => φ g • ξ g := by
  refine smooth_of_eventually_rightTranslate_eq ?_
  filter_upwards [IsOpen.mem_nhds h (rightTranslate_one₃ φ), IsOpen.mem_nhds h' (rightTranslate_one₃ ξ)] with j a b
  ext g
  exact congrArg₂ (· • ·) (congrFun a g) (congrFun b g)
theorem smul_mem_Pi {z w z' : 𝔣.Z} {ξ} (hξ : ξ ∈ 𝔣.InducedFamilySpace z) {φ : GL (Fin n) (Fv F v) → ℂ} (hφ : FSmooth φ)
    (he : ∀ l p g, 𝔣.β.HasLeviComponent l p → φ (p * g) = (∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ w i) * φ g)
    (hz : z' = z + w) : (fun g => φ g • ξ g) ∈ 𝔣.InducedFamilySpace z' := by
  rw [Fam.mem_Pi] at hξ ⊢
  refine ⟨smooth_function_smul hφ hξ.1, fun l p g h => ?_⟩
  simp only [he l p g h, hξ.2 l p g h, map_smul, smul_smul, hz]
  congr 1
  rw [mul_right_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.cpow_add _ _ (by exact_mod_cast (norm_pos_iff.2 (l i).det_ne_zero).ne')]
  congr 1; simp; ring
theorem tw_mem_Pi {z z' : 𝔣.Z} {ξ} (hξ : ξ ∈ 𝔣.InducedFamilySpace z) (A) :
    (fun g => mono v (ee 𝔣.β (g * A)) (z' - z) • ξ g) ∈ 𝔣.InducedFamilySpace z' :=
  smul_mem_Pi hξ ((fSmooth_ee.rt A).comp fun e => mono v e (z' - z))
    (fun l p g h => by rw [mul_assoc, monomial_blockExponent_parabolic_mul h]) (by simp)
theorem flat_eq {ξ : 𝔣.Z → 𝔣.Fn} (h : 𝔣.Flat ξ) (z z' g) :
    ξ z' g = mono v (ee 𝔣.β g) (z' - z) • ξ z g := by
  obtain ⟨l, p, k, hk, hp, rfl⟩ := exists_parabolic_mul_integral 𝔣.β g
  have := (Fam.mem_Pi.1 (tw_mem_Pi (z' := z') (h.1 z) 1)).2 l p k hp
  simp only [mul_one] at this
  rw [this, (Fam.mem_Pi.1 (h.1 z')).2 l p k hp, ee_eq_zero_of_mem_integralGL hk, mono_zero, one_smul, h.2 z z' k hk]
theorem flat_ext {z₀ : 𝔣.Z} {ξ} (h : ξ ∈ 𝔣.InducedFamilySpace z₀) {A} (hA : A ∈ IntegralGLSubgroup v (Fin n)) :
    𝔣.Flat fun z g => mono v (ee 𝔣.β (g * A)) (z - z₀) • ξ g :=
  ⟨fun z => tw_mem_Pi h A, fun z z' k hk => by simp [ee_eq_zero_of_mem_integralGL (mul_mem hk hA)]⟩
theorem flat_line {ξ : 𝔣.Z → 𝔣.Fn} (h : 𝔣.Flat ξ) (z) (s : ℂ) (g) :
    ξ (fun i => z i + s) g = (‖g.val.det‖ : ℂ) ^ s • ξ z g := by
  rw [flat_eq h z, ← monomial_blockExponent_const (β := 𝔣.β)]
  congr 2; ext; simp
theorem flat_open {ξ : 𝔣.Z → 𝔣.Fn} (h : 𝔣.Flat ξ) : IsOpen {j | ∀ z, rt j (ξ z) = ξ z} := by
  have e : {j | ∀ z, rt j (ξ z) = ξ z} = ((⨅ z, stab (ξ z) : Subgroup _) : Set (GL (Fin n) (Fv F v))) := by
    ext j; simp [mem_stab]
  rw [e]
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  rw [← e]
  filter_upwards [IsOpen.mem_nhds (Fam.smooth_of_mem_inducedFamilySpace (h.1 0)) (rightTranslate_one₃ _), integralGLSubgroup_open.mem_nhds (one_mem _)]
    with j a b z
  ext g
  rw [rightTranslate_apply₂, flat_eq h 0, flat_eq h 0 z g, ee_mul_of_mem_integralGL g b, ← rightTranslate_apply₂ j (ξ 0), a]
open Classical in
theorem split_sum {r : ℕ} {X : Type} [AddCommGroup X] [Module ℂ X] (T : Finset (Fin r → ℤ))
    {d e : Fin r → ℤ} (hd : d ∈ T) (z : Fin r → ℂ) (x : X) : mono v (e + d) z • x =
    ∑ l : Fin T.card, mono v (T.equivFin.symm l).1 z •
      mono v e z • ((if d = (T.equivFin.symm l).1 then (1 : ℂ) else 0) • x) := by
  rw [Finset.sum_eq_single (T.equivFin ⟨d, hd⟩)]
  · simp [smul_smul, mono_add, mul_comm]
  · intro b _ hb
    rw [if_neg]; · simp
    intro e; apply hb; simp [e]
  · simp
theorem flat_tr {ξ : 𝔣.Z → 𝔣.Fn} (h : 𝔣.Flat ξ) (a) :
    ∃ (m : ℕ) (ρ : Fin m → 𝔣.Z → ℂ) (η : Fin m → 𝔣.Z → 𝔣.Fn),
      (∀ l, LocalFactorsTheory.Laurent (qv v) (ρ l) ∧ 𝔣.Flat (η l)) ∧ ∀ z, rt a (ξ z) = ∑ l, ρ l z • η l z := by
  classical
  have hf := finite_image_ee_of_isCompact (β := 𝔣.β) (integralGLSubgroup_compact.image (continuous_mul_const a))
  let T := hf.toFinset
  let d : GL (Fin n) (Fv F v) → Fin 𝔣.β.r → ℤ := fun g => ee 𝔣.β (g * a) - ee 𝔣.β g
  have dQ : ∀ l p g, 𝔣.β.HasLeviComponent l p → d (p * g) = d g := fun l p g hp => by
    simp only [d, mul_assoc, ee_mul_eq_add_of_inQ hp]; abel
  have dT : ∀ g, d g ∈ T := fun g => by
    obtain ⟨l, p, k, hk, hp, rfl⟩ := exists_parabolic_mul_integral 𝔣.β g
    rw [dQ l p k hp]
    simp only [d, ee_eq_zero_of_mem_integralGL hk, sub_zero, T, Set.Finite.mem_toFinset]
    exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  have ds : FSmooth d := by
    refine smooth_of_eventually_rightTranslate_eq ?_
    filter_upwards [IsOpen.mem_nhds (fSmooth_ee.rt a) (rightTranslate_one₃ _), IsOpen.mem_nhds fSmooth_ee (rightTranslate_one₃ _)]
      with j x y
    ext1 g
    exact congrArg₂ (· - ·) (congrFun x g) (congrFun y g)
  refine ⟨T.card, fun l => mono v (T.equivFin.symm l).1, fun l z g => mono v (ee 𝔣.β (g * 1)) (z - 0) •
    ((if d g = (T.equivFin.symm l).1 then (1 : ℂ) else 0) • rt a (ξ 0) g), fun l => ⟨mono_laurent _,
      flat_ext (smul_mem_Pi (w := 0) (𝔣.isRightInvariantSpace_inducedFamilySpace 0 a _ (h.1 0))
        (ds.comp fun e => if e = (T.equivFin.symm l).1 then (1 : ℂ) else 0)
        (fun l p g hp => by simp [dQ l p g hp]) (by simp)) (one_mem _)⟩, fun z => ?_⟩
  ext1 g
  simp only [Finset.sum_apply, Pi.smul_apply, mul_one, sub_zero]
  rw [← split_sum T (dT g), rightTranslate_apply₂, rightTranslate_apply₂, flat_eq h 0]
  simp [d]
end LA
end SymplecticTransfer
