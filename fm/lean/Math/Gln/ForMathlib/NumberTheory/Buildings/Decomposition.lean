import Gln.ForMathlib.NumberTheory.Buildings.Gauge

open Module Matrix

namespace Science.Buildings

section Abstract

variable {K V : Type*} [NormedField K] [IsUltrametricDist K] [AddCommGroup V] [Module K V]
  {ι : Type*} [Finite ι] {e : Basis ι K V} {x : UltraNorm K V}

theorem exists_monomial {ϖ : K} (hϖ : Generates ϖ) (hx : x.IsOrthogonal e) (g : V ≃ₗ[K] V) :
    ∃ (h₁ m h₂ : V ≃ₗ[K] V) (σ : Equiv.Perm ι) (c : ι → Kˣ), h₁ • x = x ∧ h₂ • x = x ∧
      (∀ j, m (e j) = (c j : K) • e (σ j)) ∧ g = h₁ * m * h₂ := by
  obtain ⟨f, hf, hf'⟩ := UltraNorm.exists_isOrthogonal_pair_of_formsBounded hϖ e hx.formsBounded
    (hx.smul g).formsBounded
  obtain ⟨h, σ, c, h₁, h₂⟩ := UltraNorm.exists_equiv_forall_smul_eq e f
  obtain ⟨h', σ', c', h₃, h₄⟩ := UltraNorm.exists_equiv_forall_smul_eq (e.map g) f
  have h₅ (i) : h (e i) = (c i : K) • f (σ i) := by
    simpa [Basis.unitsSMul_apply, Units.smul_def] using DFunLike.congr_fun h₁ i
  have h₆ (i) : h' (g (e i)) = (c' i : K) • f (σ' i) := by
    simpa [Basis.unitsSMul_apply, Units.smul_def] using DFunLike.congr_fun h₃ i
  refine ⟨h, h⁻¹ * h' * g, g⁻¹ * h'⁻¹ * g, σ⁻¹ * σ', fun j => c' j / c (σ⁻¹ (σ' j)), h₂ x hx hf, ?_,
    fun j => h.injective ?_, by group⟩
  · rw [mul_smul, mul_smul, inv_smul_eq_iff.2 (h₄ _ (hx.smul g) hf').symm, inv_smul_smul]
  · simp [h₅, h₆, smul_smul]

omit [IsUltrametricDist K] [Finite ι] in
private theorem isOrthogonal_smul_of_monomial (hx : x.IsOrthogonal e) {m : V ≃ₗ[K] V}
    {σ : Equiv.Perm ι} {c : ι → Kˣ} (hm : ∀ j, m (e j) = (c j : K) • e (σ j)) :
    (m • x).IsOrthogonal e := by
  have h : e.map m = (e.reindex σ.symm).unitsSMul c := by
    ext j
    simp [hm, Basis.unitsSMul_apply, Units.smul_def]
  have h' : (e.reindex σ.symm).reindex σ = e := by
    ext j
    simp
  exact h' ▸ ((UltraNorm.isOrthogonal_unitsSMul c).1 (h ▸ hx.smul m)).reindex σ

theorem exists_perm_of_eq (hx : x.IsOrthogonal e) {m m' h₁ h₂ : V ≃ₗ[K] V}
    (hm : (m • x).IsOrthogonal e) (hm' : (m' • x).IsOrthogonal e) (H₁ : h₁ • x = x)
    (H₂ : h₂ • x = x) (h : m = h₁ * m' * h₂) : ∃ (τ : Equiv.Perm ι) (d : ι → Kˣ), ∀ j,
      x (e j) = ‖(d j : K)‖ * x (e (τ j)) ∧ (m • x) (e j) = ‖(d j : K)‖ * (m' • x) (e (τ j)) := by
  obtain ⟨τ, d, H⟩ := UltraNorm.exists_perm_forall_eq e (e.map h₁)
  have h₃ : m • x = h₁ • m' • x := by rw [h, mul_smul, mul_smul, H₂]
  refine ⟨τ, d, fun j => ⟨?_, ?_⟩⟩
  · simpa [UltraNorm.smul_eq_iff.1 H₁] using H x hx (H₁ ▸ hx.smul h₁) j
  · have := H _ hm (h₃ ▸ hm'.smul h₁) j
    rw [this, h₃]
    simp

end Abstract

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [NormedField K]
  [IsUltrametricDist K] [Algebra R K] [IsFractionRing R K]
  [hR : Fact ((NormedField.valuation (K := K)).Integers R)] {n : ℕ}

private noncomputable def lin : GL (Fin n) K ≃* ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K _)

omit [IsUltrametricDist K] in
private theorem lin_basis (g : GL (Fin n) K) (i j : Fin n) :
    lin g (Pi.basisFun K (Fin n) j) i = g.1 i j := by
  change (g.1 *ᵥ _) i = _
  simp

private theorem lin_smul_eq_iff {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (g : GL (Fin n) K) :
    lin g • UltraNorm.ofBasis (Pi.basisFun K (Fin n)) w hw =
      UltraNorm.ofBasis (Pi.basisFun K (Fin n)) w hw ↔
      (∀ i j, ‖g.1 i j‖ * w i ≤ w j) ∧ ∀ i j, ‖g⁻¹.1 i j‖ * w i ≤ w j := by
  have hx := UltraNorm.isOrthogonal_ofBasis (Pi.basisFun K (Fin n)) w hw
  have key (g : GL (Fin n) K) (j) : UltraNorm.ofBasis (Pi.basisFun K (Fin n)) w hw
      (lin g (Pi.basisFun K (Fin n) j)) ≤ w j ↔ ∀ i, ‖g.1 i j‖ * w i ≤ w j := by
    simp only [hx.le_iff (hw j).le, UltraNorm.ofBasis_basis, Pi.basisFun_repr, lin_basis]
  constructor
  · refine fun h => ⟨fun i j => (key g j).1 ?_ i, fun i j => (key g⁻¹ j).1 ?_ i⟩
    · rw [UltraNorm.smul_eq_iff.1 h, UltraNorm.ofBasis_basis]
    · rw [map_inv, UltraNorm.smul_eq_iff.1 (inv_smul_eq_iff.2 h.symm), UltraNorm.ofBasis_basis]
  · refine fun h => hx.smul_eq_of_le (fun j => ?_) fun j => ?_ <;> rw [UltraNorm.ofBasis_basis]
    · exact (key g j).2 fun i => h.1 i j
    · have := (key g⁻¹ j).2 fun i => h.2 i j
      rwa [map_inv] at this

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem exists_map_eq {g : GL (Fin n) K} (h : ∀ i j, ‖g.1 i j‖ ≤ 1)
    (h' : ∀ i j, ‖g⁻¹.1 i j‖ ≤ 1) :
    ∃ k : GL (Fin n) R, GeneralLinearGroup.map (algebraMap R K) k = g := by
  choose A hA using fun i j => (norm_le_one_iff (R := R)).1 (h i j)
  choose B hB using fun i j => (norm_le_one_iff (R := R)).1 (h' i j)
  have hA' : (of A).map (algebraMap R K) = g.1 := Matrix.ext hA
  have hB' : (of B).map (algebraMap R K) = g⁻¹.1 := Matrix.ext hB
  have hAB : of A * of B = 1 := Matrix.map_injective hR.out.hom_inj <| by
    simp only [Matrix.map_mul, hA', hB', Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨⟨of A, of B, hAB, mul_eq_one_comm.1 hAB⟩, Units.ext hA'⟩

variable {π : R} (hπ : Irreducible π)

private noncomputable def mono (σ : Equiv.Perm (Fin n)) (a : Fin n → ℤ) : GL (Fin n) K :=
  GeneralLinearGroup.mkOfDetNeZero (σ.permMatrix K * diagonal fun i => algebraMap R K π ^ a i) <| by
    have := (generates_of_irreducible (K := K) hπ).ne_zero
    rw [det_mul, det_permutation, det_diagonal]
    exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])
      (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ this)

private theorem lin_mono (σ : Equiv.Perm (Fin n)) (a : Fin n → ℤ) (j : Fin n) :
    lin (mono (K := K) hπ σ a) (Pi.basisFun K (Fin n) j) =
      (Units.mk0 _ (generates_of_irreducible (K := K) hπ).ne_zero ^ a j : Kˣ).1 •
        Pi.basisFun K (Fin n) (σ⁻¹ j) := by
  ext i
  rw [lin_basis]
  simp [mono, Pi.single_apply, PEquiv.toMatrix_apply, Equiv.eq_symm_apply]

private theorem mono_smul_basis (x : UltraNorm K (Fin n → K)) (σ : Equiv.Perm (Fin n))
    (a : Fin n → ℤ) (i : Fin n) : ‖algebraMap R K π‖ ^ a (σ i) *
      (lin (mono (K := K) hπ σ a) • x) (Pi.basisFun K (Fin n) i) =
        x (Pi.basisFun K (Fin n) (σ i)) := by
  have := congrArg (lin (mono (K := K) hπ σ a) • x) (lin_mono (K := K) hπ σ a (σ i))
  rw [UltraNorm.smul_apply, LinearEquiv.symm_apply_apply, UltraNorm.map_smul] at this
  simpa using this.symm

private theorem exists_perm_of_map {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {g : GL (Fin n) K}
    {σ σ' : Equiv.Perm (Fin n)} {a a' : Fin n → ℤ} {k₁ k₂ k₁' k₂' : GL (Fin n) K}
    (h : g = k₁ * mono hπ σ a * k₂) (h' : g = k₁' * mono hπ σ' a' * k₂')
    (H : ∀ k ∈ [k₁, k₂, k₁', k₂'], lin k • UltraNorm.ofBasis (Pi.basisFun K (Fin n)) w hw =
      UltraNorm.ofBasis (Pi.basisFun K (Fin n)) w hw) :
    ∃ (τ : Equiv.Perm (Fin n)) (m : Fin n → ℤ), ∀ j,
      w j = ‖algebraMap R K π‖ ^ m j * w (τ j) ∧ ‖algebraMap R K π‖ ^ a' (σ' (τ j)) * w (σ j) =
        ‖algebraMap R K π‖ ^ (m j + a (σ j)) * w (σ' (τ j)) := by
  have hϖ := generates_of_irreducible (K := K) hπ
  have hx := UltraNorm.isOrthogonal_ofBasis (Pi.basisFun K (Fin n)) w hw
  simp only [List.forall_mem_cons] at H
  obtain ⟨τ, d, hd⟩ := exists_perm_of_eq hx (h₁ := (lin k₁)⁻¹ * lin k₁')
    (h₂ := lin k₂' * (lin k₂)⁻¹) (isOrthogonal_smul_of_monomial hx (lin_mono hπ σ a))
    (isOrthogonal_smul_of_monomial hx (lin_mono hπ σ' a'))
    (by rw [mul_smul, H.2.2.1, inv_smul_eq_iff, H.1])
    (by rw [mul_smul, inv_smul_eq_iff.2 H.2.1.symm, H.2.2.2.1])
    (by
      simp only [← map_inv, ← map_mul]
      congr 1
      rw [show mono hπ σ a = k₁⁻¹ * g * k₂⁻¹ by rw [h]; group, h']
      group)
  choose m hm using fun j => hϖ.exists_zpow _ (d j).ne_zero
  refine ⟨τ, m, fun j => ⟨by simpa only [UltraNorm.ofBasis_basis, hm] using (hd j).1, ?_⟩⟩
  have h₁ := mono_smul_basis hπ (UltraNorm.ofBasis (Pi.basisFun K (Fin n)) w hw) σ a j
  have h₂ := mono_smul_basis hπ (UltraNorm.ofBasis (Pi.basisFun K (Fin n)) w hw) σ' a' (τ j)
  rw [UltraNorm.ofBasis_basis] at h₁ h₂
  rw [← h₁, ← h₂, (hd j).2, hm, zpow_add₀ hϖ.pos.ne']
  ring

private noncomputable def weight (q : ℝ) (i : Fin n) : ℝ := q ^ (-(i : ℝ) / n)

private theorem weight_pos {q : ℝ} (hq : 0 < q) (i : Fin n) : 0 < weight q i :=
  Real.rpow_pos_of_pos hq _

private theorem zpow_mul_weight_le {q : ℝ} (hq : 0 < q) (hq' : q < 1) {m m' : ℤ} {i j : Fin n} :
    q ^ m * weight q i ≤ q ^ m' * weight q j ↔ m' * n - j ≤ m * n - i := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  rw [weight, weight, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add hq,
    ← Real.rpow_add hq, Real.rpow_le_rpow_left_iff_of_base_lt_one hq hq', add_div' _ _ _ hn.ne',
    add_div' _ _ _ hn.ne', div_le_div_iff_of_pos_right hn, ← sub_eq_add_neg, ← sub_eq_add_neg]
  norm_cast

private theorem eq_of_zpow_mul_weight {q : ℝ} (hq : 0 < q) (hq' : q < 1) {m m' : ℤ} {i j : Fin n}
    (h : q ^ m * weight q i = q ^ m' * weight q j) : m = m' ∧ i = j := by
  have h₁ := (zpow_mul_weight_le hq hq').1 h.le
  have h₂ := (zpow_mul_weight_le hq hq').1 h.ge
  have := i.2
  have := j.2
  obtain rfl : m = m' := by nlinarith
  exact ⟨rfl, Fin.ext (by omega)⟩

include hπ in
private theorem norm_mul_weight_le {c : K} {i j : Fin n} :
    ‖c‖ * weight ‖algebraMap R K π‖ i ≤ weight ‖algebraMap R K π‖ j ↔
      ‖c‖ ≤ 1 ∧ (j < i → ‖c‖ < 1) := by
  have hϖ := generates_of_irreducible (K := K) hπ
  rcases eq_or_ne c 0 with rfl | hc
  · simp [(weight_pos hϖ.pos j).le]
  obtain ⟨m, hm⟩ := hϖ.exists_zpow c hc
  have := zpow_mul_weight_le hϖ.pos hϖ.lt_one (m := m) (m' := 0) (i := i) (j := j)
  rw [zpow_zero, one_mul] at this
  rw [hm, this, zpow_le_one_iff_right_of_lt_one₀ hϖ.pos hϖ.lt_one,
    zpow_lt_one_iff_right_of_lt_one₀ hϖ.pos hϖ.lt_one, Fin.lt_def]
  have := i.2
  have := j.2
  refine ⟨fun h => ⟨by nlinarith, fun h' => by nlinarith⟩, fun h => ?_⟩
  rcases lt_or_ge (j : ℕ) i with h' | h'
  · nlinarith [h.2 h']
  · nlinarith [h.1]

omit [IsFractionRing R K] in
private theorem mem_iwahori_iff {k : GL (Fin n) R} :
    k ∈ iwahori R n ↔ ∀ i j, j < i → ‖algebraMap R K (k.1 i j)‖ < 1 := by
  refine forall₂_congr fun i j => imp_congr_right fun _ => ?_
  rw [map_apply, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    hR.out.isUnit_iff_valuation_eq_one]
  exact (hR.out.map_le_one _).lt_iff_ne.symm

private theorem lin_smul_weight_iff (g : GL (Fin n) K) :
    lin g • UltraNorm.ofBasis (Pi.basisFun K (Fin n)) _
      (weight_pos (generates_of_irreducible (K := K) hπ).pos) =
      UltraNorm.ofBasis (Pi.basisFun K (Fin n)) _
      (weight_pos (generates_of_irreducible (K := K) hπ).pos) ↔
    ∃ k ∈ iwahori R n, GeneralLinearGroup.map (algebraMap R K) k = g := by
  simp only [lin_smul_eq_iff, norm_mul_weight_le hπ]
  refine ⟨fun ⟨h, h'⟩ => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := exists_map_eq (R := R) (fun i j => (h i j).1) fun i j => (h' i j).1
    exact ⟨k, (mem_iwahori_iff (K := K)).2 fun i j => (h i j).2, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨fun i j => ⟨hR.out.map_le_one _, (mem_iwahori_iff (K := K)).1 hk i j⟩,
      fun i j => ⟨hR.out.map_le_one _, (mem_iwahori_iff (K := K)).1 (inv_mem hk) i j⟩⟩

include hπ in
theorem iwahori_bruhat_decomposition' (g : GL (Fin n) K) :
    ∃! w : Equiv.Perm (Fin n) × (Fin n → ℤ), ∃ k₁ ∈ iwahori R n, ∃ k₂ ∈ iwahori R n,
      g.1 = k₁.1.map (algebraMap R K) *
        (w.1.permMatrix K * Matrix.diagonal fun i => algebraMap R K π ^ w.2 i) *
        k₂.1.map (algebraMap R K) := by
  have hϖ := generates_of_irreducible (K := K) hπ
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨h₁, m, h₂, σ, c, H₁, H₂, hm, hg⟩ := exists_monomial hϖ
      (UltraNorm.isOrthogonal_ofBasis (Pi.basisFun K (Fin n)) _ (weight_pos hϖ.pos)) (lin g)
    obtain ⟨h₁, rfl⟩ := lin.surjective h₁
    obtain ⟨h₂, rfl⟩ := lin.surjective h₂
    obtain ⟨k₁, hk₁, rfl⟩ := (lin_smul_weight_iff hπ _).1 H₁
    choose a ha using fun j => hϖ.exists_zpow _ (c j).ne_zero
    obtain ⟨t, ht⟩ := lin.surjective ((lin (mono hπ σ⁻¹ a))⁻¹ * m)
    have hx := UltraNorm.isOrthogonal_ofBasis (Pi.basisFun K (Fin n)) _ (weight_pos (n := n) hϖ.pos)
    obtain ⟨k₂, hk₂, H⟩ := (lin_smul_weight_iff hπ (t * h₂)).1 <| by
      rw [map_mul, mul_smul, H₂, ht, mul_smul, inv_smul_eq_iff]
      refine (isOrthogonal_smul_of_monomial hx hm).ext
        (isOrthogonal_smul_of_monomial hx (lin_mono hπ _ a)) fun i => ?_
      obtain ⟨i, rfl⟩ := σ.surjective i
      refine mul_left_cancel₀ (zpow_pos hϖ.pos (a i)).ne' ?_
      have := mono_smul_basis hπ (UltraNorm.ofBasis (Pi.basisFun K (Fin n)) _
        (weight_pos hϖ.pos)) σ⁻¹ a (σ i)
      rw [show σ⁻¹ (σ i) = i by simp] at this
      rw [this, ← ha, ← UltraNorm.map_smul, ← hm, UltraNorm.smul_apply,
        LinearEquiv.symm_apply_apply]
    refine ⟨(σ⁻¹, a), k₁, hk₁, k₂, hk₂, congrArg Units.val
      (show g = GeneralLinearGroup.map _ k₁ * mono hπ σ⁻¹ a * GeneralLinearGroup.map _ k₂ from
        lin.injective ?_)⟩
    rw [hg, H, map_mul, map_mul, map_mul, ht]
    group
  · rintro ⟨σ, a⟩ ⟨σ', a'⟩ ⟨k₁, h₁, k₂, h₂, h⟩ ⟨k₁', h₁', k₂', h₂', h'⟩
    obtain ⟨τ, m, H⟩ := exists_perm_of_map hπ (weight_pos hϖ.pos) (g := g)
      (k₁ := GeneralLinearGroup.map _ k₁) (k₂ := GeneralLinearGroup.map _ k₂)
      (k₁' := GeneralLinearGroup.map _ k₁') (k₂' := GeneralLinearGroup.map _ k₂')
      (Units.ext h) (Units.ext h') (by
        simp only [List.forall_mem_cons, lin_smul_weight_iff hπ]
        exact ⟨⟨_, h₁, rfl⟩, ⟨_, h₂, rfl⟩, ⟨_, h₁', rfl⟩, ⟨_, h₂', rfl⟩, by simp⟩)
    have key (j) : a' (σ' j) = a (σ j) ∧ σ j = σ' j := by
      obtain ⟨h₃, h₄⟩ := eq_of_zpow_mul_weight hϖ.pos hϖ.lt_one (m := 0)
        (m' := m j) (i := j) (j := τ j) (by rw [zpow_zero, one_mul]; exact (H j).1)
      have := (H j).2
      rw [← h₃, ← h₄, zero_add] at this
      exact eq_of_zpow_mul_weight hϖ.pos hϖ.lt_one this
    obtain rfl : σ = σ' := Equiv.ext fun j => (key j).2
    exact Prod.ext rfl (funext fun j => by simpa using (key (σ⁻¹ j)).1.symm)

include hπ in
theorem cartan_decomposition' (g : GL (Fin n) K) :
    ∃! a : Fin n → ℤ, Antitone a ∧ ∃ k₁ k₂ : GL (Fin n) R,
      g.1 = k₁.1.map (algebraMap R K) * Matrix.diagonal (fun i => algebraMap R K π ^ a i) *
        k₂.1.map (algebraMap R K) := by
  have hϖ := generates_of_irreducible (K := K) hπ
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨⟨σ, a⟩, ⟨k₁, -, k₂, -, h⟩, -⟩ := iwahori_bruhat_decomposition' hπ g
    let τ := Tuple.sort (-a)
    let P : Equiv.Perm (Fin n) →* GL (Fin n) R := (Matrix.permMatrixHom (R := R)).toHomUnits
    have hP (ρ) : (P ρ).1.map (algebraMap R K) = (ρ⁻¹).permMatrix K := by
      change (ρ⁻¹.permMatrix R).map _ = _
      ext i j
      simp [PEquiv.toMatrix_apply]
    refine ⟨a ∘ τ, fun i j hij => neg_le_neg_iff.1 (Tuple.monotone_sort (-a) hij),
      k₁ * P σ⁻¹ * P τ, P τ⁻¹ * k₂, ?_⟩
    have : τ⁻¹.permMatrix K * diagonal (fun i => algebraMap R K π ^ (a ∘ τ) i) * τ.permMatrix K =
        diagonal fun i => algebraMap R K π ^ a i := by
      rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
      ext i j
      simp [diagonal_apply]
    simp only [h, Units.val_mul, Matrix.map_mul, hP, inv_inv, ← this, mul_assoc]
  · rintro a a' ⟨ha, k₁, k₂, h⟩ ⟨ha', k₁', k₂', h'⟩
    have H (k : GL (Fin n) R) := (lin_smul_eq_iff (w := 1) (fun _ => one_pos)
      (GeneralLinearGroup.map (algebraMap R K) k)).2
      ⟨fun i j => (mul_one _).trans_le (hR.out.map_le_one _),
        fun i j => (mul_one _).trans_le (hR.out.map_le_one _)⟩
    obtain ⟨τ, m, H⟩ := exists_perm_of_map hπ (w := 1) (fun _ => one_pos) (g := g)
      (σ := 1) (σ' := 1) (a := a) (a' := a')
      (k₁ := GeneralLinearGroup.map _ k₁) (k₂ := GeneralLinearGroup.map _ k₂)
      (k₁' := GeneralLinearGroup.map _ k₁') (k₂' := GeneralLinearGroup.map _ k₂')
      (Units.ext (by simpa [mono] using h)) (Units.ext (by simpa [mono] using h')) (by simp [H])
    have key : a' ∘ τ = a := funext fun j => by
      have := H j
      simp only [Pi.one_apply, mul_one, Equiv.Perm.one_apply] at this
      rw [zpow_add₀ hϖ.pos.ne', ← this.1, one_mul] at this
      exact zpow_right_injective₀ hϖ.pos hϖ.lt_one.ne this.2
    exact key ▸ Tuple.unique_antitone (τ := 1) (key ▸ ha) ha'

end Science.Buildings
