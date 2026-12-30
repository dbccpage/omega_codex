import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements

open scoped TensorProduct Matrix
open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem exists_open_fin {ι : Type} [Finite ι] (Q : ι → Γ p → Prop)
    (h : ∀ i, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, Q i g) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ i, Q i g := by
  choose U h1 h2 using h
  exact ⟨⨅ i, U i, by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite h1,
    fun g hg i => h2 i g (Subgroup.mem_iInf.1 hg i)⟩
theorem exists_open_and {Q Q' : Γ p → Prop}
    (h : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, Q g)
    (h' : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, Q' g) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, Q g ∧ Q' g := by
  obtain ⟨U, a, b⟩ := h
  obtain ⟨U', a', b'⟩ := h'
  exact ⟨U ⊓ U', a.inter a', fun g hg => ⟨b g hg.1, b' g hg.2⟩⟩
theorem smoothM {T : Type} (σ : Γ p → T → T) (X : Matrix (Fin n) (Fin n) T)
    (h : ∀ i j, Smooth σ (X i j)) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, X.map (σ g) = X := by
  obtain ⟨U, a, b⟩ := exists_open_fin (fun x : Fin n × Fin n => fun g => σ g (X x.1 x.2) = X x.1 x.2)
    fun x => h x.1 x.2
  exact ⟨U, a, fun g hg => Matrix.ext fun i j => b g hg (i, j)⟩
variable (E) in
theorem exists_open_subgroup_fix_embeddings : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, ∀ (σ : Sg E) a, g (σ a) = σ a :=
  exists_open_fin (fun (σ : Sg E) g => ∀ a, g (σ a) = σ a) fun σ => by
    have : FiniteDimensional ℚ_[p] σ.fieldRange := σ.toLinearMap.finiteDimensional_range
    exact ⟨σ.fieldRange.fixingSubgroup, σ.fieldRange.fixingSubgroup_isOpen, fun g hg a =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ ⟨a, rfl⟩⟩
theorem σ_zpow (g : Γ p) (a : ℤ) :
    (mσ A g).B ((primeUnitBmaxPlus p A ^ a : _ˣ) : BmaxPlusWithCoefficients p A) = (primeUnitBmaxPlus p A ^ a : _ˣ) := by
  have : Units.map (mσ A g).B.toMonoidHom (primeUnitBmaxPlus p A) = primeUnitBmaxPlus p A := Units.ext (map_natCast (mσ A g).B p)
  conv_rhs => rw [← this, ← map_zpow]
  rfl
theorem exists_open_subgroup_sub_mem_scaledAmaxLattice (hM : T.AmaxCoefficientProperties p A) (y : BmaxPlusWithCoefficients p A) (a : ℤ) : ∃ U : Subgroup (Γ p),
    IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, (mσ A g).B y - y ∈ FB p A a := by
  obtain ⟨b, z, rfl⟩ := exists_mem_FB y
  obtain ⟨U, h1, h2⟩ := hM.cont z (a - b).toNat
  refine ⟨U, h1, fun g hg => ?_⟩
  rw [map_mul, σ_zpow, Mor.B_alg, ← mul_sub, ← map_sub]
  exact FB_le_FB_of_le (by omega) ((pU_zpow_mul_mem_FB_add_iff _ b _).2 ((algebraMap_mem_FB_iff_pow_dvd hM _ _).2 (h2 g hg)))
def cyclotomicCharacterUnits₃ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (g : Γ p) : Aˣ :=
  Units.map (algebraMap ℤ_[p] A).toMonoidHom (cyclotomicCharacter (Qp p) p g.toRingEquiv)
theorem σ_t (hc : T.CoordA p A) (hM : T.AmaxCoefficientProperties p A) (g : Γ p) :
    (mσ A g).B (tB p A) = rB p A (aR p A (cyclotomicCharacterUnits₃ A g)) * tB p A := by
  rw [hM.t_σ, ← hc.alg]; rfl
theorem associated_gD_xiD (hc : T.CoordA p A) (hM : T.AmaxCoefficientProperties p A) (hD : T.DeRhamRingEmbedding p A) (g : Γ p) :
    Associated (gD A g (xiD p A)) (xiD p A) := by
  refine (hD.iota_t.symm.map (gD A g)).trans (Associated.trans ?_ hD.iota_t)
  rw [← hD.iota_σ, σ_t hc hM, ← ιH_eq hD, map_mul]
  exact associated_unit_mul_left _ _ ((((cyclotomicCharacterUnits₃ A g).isUnit.map _).map _).map _)
theorem exists_GL_mul_map_gD_Del_eq (hc : T.CoordA p A) (hM : T.AmaxCoefficientProperties p A) (hD : T.DeRhamRingEmbedding p A) (hC : T.Cmp p) (g : Γ p)
    (hg : ∀ (σ : Sg E) a, g (σ a) = σ a) :
    ∃ V : GL (Fin n) (BdRPlusWithCoefficients p A), V.val * (Del lam o).map (gD A g) = Del lam o := by
  obtain ⟨v, hv⟩ := associated_gD_xiD hc hM hD g
  have he := (hC.idem E).1.map (xD o)
  have one : ∀ (a b : (BdRPlusWithCoefficients p A)ˣ) l, a * b = 1 → (∑ σ, xD o (eS E σ) * a.val ^ lam σ l) *
      ∑ σ, xD o (eS E σ) * b.val ^ lam σ l = 1 := fun a b l h => by
    refine (idem_mul he _ _).trans ?_
    simp only [← mul_pow, ← Units.val_mul, h, Units.val_one, one_pow, mul_one]
    exact he.complete
  refine ⟨⟨Matrix.diagonal fun l => ∑ σ, xD o (eS E σ) * v.val ^ lam σ l,
    Matrix.diagonal fun l => ∑ σ, xD o (eS E σ) * v⁻¹.val ^ lam σ l, ?_, ?_⟩, ?_⟩
  · simp [Matrix.diagonal_mul_diagonal, one v v⁻¹ _ (by simp)]
  · simp [Matrix.diagonal_mul_diagonal, one v⁻¹ v _ (by simp)]
  · rw [Del, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
    congr 1; funext l
    simp only [map_sum, map_mul, map_pow, ← xD_gD_comm, hC.fix E g _ (hg _)]
    refine (idem_mul he _ _).trans (Finset.sum_congr rfl fun σ _ => ?_)
    rw [← mul_pow, mul_comm v.val, hv]; rfl

namespace Dat
variable (δ : Dat lam o)
theorem galois_matrix_unique₂ (hc : T.CoordA p A) (hM : T.AmaxCoefficientProperties p A) (g : Γ p) {r r' : Matrix (Fin n) (Fin n) A}
    (h : r.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B =
      r'.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B) : r = r' := by
  apply Matrix.map_injective (f := (rB p A).comp (aR p A)) (hM.inj.comp hc.inj)
  have e := congrArg (·.map (mσ A g).B) δ.PQ
  simp only [Matrix.map_mul, map_smul_one, map_pow, σ_t hc hM,
    Matrix.map_one _ (map_zero _) (map_one _)] at e
  exact right_cancel (pow_mem (mul_mem (((cyclotomicCharacterUnits₃ A g).isUnit.map _).map _).mem_nonZeroDivisors
    hM.t_nzd) _) e h

theorem gal_ex (hc : T.CoordA p A) (hM : T.AmaxCoefficientProperties p A) (hD : T.DeRhamRingEmbedding p A) (hF : T.FundamentalExactSequence p A) (hC : T.Cmp p)
    (hγ : ∀ i j, Smooth (fun g => gD A g) (δ.γ.val i j)) (s : ℕ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, (δ.γ.val.map (gD A g) = δ.γ.val ∧
      ∀ (σ : Sg E) a, g (σ a) = σ a) ∧ ∃ r : Matrix (Fin n) (Fin n) A,
      (∀ i j, (p : A) ^ s ∣ (r - 1) i j) ∧
      r.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P := by
  obtain ⟨c, hcc⟩ := coef_near hM δ.c
  obtain ⟨c1, hc1⟩ := coef_near hM 1
  choose b hb using fun x : Fin n × Fin n => exists_mem_FB (δ.P x.1 x.2)
  obtain ⟨b0, hb0⟩ := (Set.finite_range b).bddBelow
  obtain ⟨U, h0, hU⟩ := exists_open_and (exists_open_and (smoothM _ _ hγ) (exists_open_subgroup_fix_embeddings E))
    (exists_open_and (smoothM _ _ δ.sm) (exists_open_and (exists_open_subgroup_sub_mem_scaledAmaxLattice hM (tB p A) (0 + s + c1 : ℕ))
      (exists_open_fin (fun (x : Fin n × Fin n) g => _ ∈ FB p A (s + c - b0))
        fun x => exists_open_subgroup_sub_mem_scaledAmaxLattice hM (δ.Q x.1 x.2) _)))
  refine ⟨U, h0, fun g hg => ⟨(hU g hg).1, ?_⟩⟩
  obtain ⟨⟨g1, g2⟩, g3, g4, g5⟩ := hU g hg
  obtain ⟨V, hV⟩ := exists_GL_mul_map_gD_Del_eq (lam := lam) (o := o) hc hM hD hC g g2
  obtain ⟨u, hu⟩ := (hD.iota_t.symm.map (gD A g)).symm.trans (associated_gD_xiD hc hM hD g) |>.symm
  have g1' : δ.γ⁻¹.val.map (gD A g) = δ.γ⁻¹.val := by
    have : δ.γ⁻¹.val.map (gD A g) * δ.γ.val = 1 := by
      conv_lhs => rw [← g1, ← Matrix.map_mul, Units.inv_mul]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    exact (Units.inv_eq_of_mul_eq_one_left this).symm
  obtain ⟨k, hk⟩ := exists_p_pow_smul_eq_t_pow_smul_matrix hF δ.c (δ.P * δ.Q.map (mσ A g).B) (by
      have := congrArg (·.map (mσ A g).B) (δ.mul_map_frobenius_eq_p_pow_smul hM)
      simp only [Matrix.map_mul, g3, map_smul_one, map_pow, map_natCast, Matrix.map_map] at this
      rw [Matrix.map_mul, δ.phi, Matrix.mul_assoc, ← Matrix.mul_smul, ← this, Matrix.map_map]
      congr 3; funext y; exact (σB_φB g y).symm)
    (u.val ^ δ.c • (δ.M.val * V.val * δ.M⁻¹.val.map (gD A g))) (by
      have := congrArg (·.map (gD A g)) (δ.mul_map_deRham_eq_t_pow_smul_for_lattice hD)
      simp only [Matrix.map_mul, g1', map_smul_one, map_pow, Matrix.map_map] at this
      rw [smul_smul, ← mul_pow, hu, ← Matrix.mul_smul, ← ιH_eq hD, ← this, Matrix.map_mul, δ.lat' hD,
        Matrix.map_map]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc δ.M.val V.val, hV]
      congr 2; funext y; simpa only [ιH_eq, Function.comp_apply] using hD.iota_σ g y)
  obtain ⟨a, ha⟩ := hk k le_rfl
  choose a' ha' using fun i j => hcc k s 
      ((a - (p : A) ^ k • (1 : Matrix (Fin n) (Fin n) A)) i j) (by
    have h1 : (δ.P * (δ.Q.map (mσ A g).B - δ.Q)) i j ∈ FB p A (s + c) := by
      rw [Matrix.mul_apply]
      exact sum_mem fun l _ => FB_le_FB_of_le (by have := hb0 ⟨(i, l), rfl⟩; omega)
        (mul_mem_scaledAmaxLattice (hb (i, l)) (g5 (l, j)))
    have h2 := (pU_zpow_mul_mem_FB_add_iff _ k _).2 h1
    rw [zpow_natCast, Units.val_pow_eq_pow_val, unit_p_val_bmaxPlus, ← smul_eq_mul, ← Matrix.smul_apply,
      Matrix.mul_sub, smul_sub, ha, δ.PQ] at h2
    refine FB_le_FB_of_le (b := k + (s + c)) (by push_cast; omega) ?_
    convert h2 using 1
    by_cases e : i = j <;> simp [e, mul_sub, mul_comm])
  obtain ⟨x, hx⟩ := hc1 0 s (cyclotomicCharacterUnits₃ A g - 1) (by
    rw [σ_t hc hM] at g4
    convert g4 using 1
    simp only [map_sub, map_one]; ring)
  have e1 : a = (p : A) ^ k • (1 + (p : A) ^ s • Matrix.of a') := by
    rw [smul_add, smul_smul, ← pow_add, ← sub_eq_iff_eq_add']
    exact Matrix.ext ha'
  refine ⟨(cyclotomicCharacterUnits₃ A g)⁻¹.val ^ δ.c • (1 + (p : A) ^ s • Matrix.of a'), fun i j => ?_, ?_⟩
  · have h3 : (p : A) ^ s ∣ (cyclotomicCharacterUnits₃ A g)⁻¹.val ^ δ.c - 1 := by
      refine Dvd.dvd.trans ⟨-(cyclotomicCharacterUnits₃ A g)⁻¹.val * x, ?_⟩ (sub_one_dvd_pow_sub_one _ _)
      rw [zero_add] at hx
      linear_combination (cyclotomicCharacterUnits₃ A g).inv_mul - (cyclotomicCharacterUnits₃ A g)⁻¹.val * hx
    obtain ⟨y, hy⟩ := h3
    refine ⟨y * (1 : Matrix (Fin n) (Fin n) A) i j + (cyclotomicCharacterUnits₃ A g)⁻¹.val ^ δ.c * a' i j, ?_⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.of_apply]
    linear_combination (1 : Matrix (Fin n) (Fin n) A) i j * hy
  · have e2 := congrArg (·.map (mσ A g).B) (δ.datumQ_mul_datumP_eq_t_pow_smul_one hM)
    simp only [Matrix.map_mul, map_smul_one, map_pow, σ_t hc hM,
      Matrix.map_one _ (map_zero _) (map_one _)] at e2
    have e3 := congrArg (· * δ.P.map (mσ A g).B) ha
    rw [e1, map_smul_one] at e3
    simp only [Matrix.smul_mul, Matrix.mul_assoc, e2, Matrix.mul_smul, Matrix.mul_one, map_pow,
      map_natCast] at e3
    rw [smul_comm (tB p A ^ δ.c), mul_pow, mul_comm, ← smul_smul] at e3
    have e4 := smul_cancel (pow_mem hM.t_nzd _) (smul_cancel (isUnit_p_bmaxPlus.pow k).mem_nonZeroDivisors e3)
    rw [map_smul_one, Matrix.smul_mul, ← e4, smul_smul, map_pow, ← mul_pow, RingHom.comp_apply,
      ← map_mul, ← map_mul]
    simp

theorem gal (hA : Coef p A) (hc : T.CoordA p A) (hM : T.AmaxCoefficientProperties p A) (hD : T.DeRhamRingEmbedding p A) (hF : T.FundamentalExactSequence p A)
    (hC : T.Cmp p) (hγ : ∀ i j, Smooth (fun g => gD A g) (δ.γ.val i j)) : ∃ H ρ, GalOn δ H ρ := by
  classical
  obtain ⟨H, h0, hH⟩ := δ.gal_ex hc hM hD hF hC hγ 1
  have : ∀ g, ∃ r : GL (Fin n) A, g ∈ H → (∀ i j, (p : A) ∣ (r.val - 1) i j) ∧
      r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P := fun g => by
    by_cases hg : g ∈ H
    · obtain ⟨r, h1, h2⟩ := (hH g hg).2
      obtain ⟨a, ha⟩ := mem_span_singleton'.1 (det_add_sub (span {(p : A)}) 1 (r - 1)
        fun i j => mem_span_singleton.2 (by simpa using h1 i j))
      obtain ⟨r', rfl⟩ : IsUnit r := (Matrix.isUnit_iff_isUnit_det _).2 (by
        have := isUnit_one_add_p hA a
        rwa [mul_comm, ha, add_sub_cancel, Matrix.det_one, add_sub_cancel] at this)
      exact ⟨r', fun _ => ⟨by simpa using h1, h2⟩⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose ρ hρ using this
  refine ⟨H, ρ, h0, fun a ha b hb => Units.ext (δ.galois_matrix_unique₂ hc hM (a * b) ?_), fun g hg => (hρ g hg).1,
    fun k => ?_, fun g hg => (hρ g hg).2, fun g hg => (hH g hg).1.1, fun g hg => (hH g hg).1.2⟩
  · rw [(hρ _ (mul_mem ha hb)).2, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]
    conv_lhs => rw [← (hρ a ha).2, ← (hρ b hb).2, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
    congr 3
    · funext y; simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]
    · funext y; exact (σB_mul a b y).symm
  · obtain ⟨U, u0, hU⟩ := δ.gal_ex hc hM hD hF hC hγ k
    refine ⟨U, u0, fun g hg hg' => ?_⟩
    obtain ⟨r, h1, h2⟩ := (hU g hg).2
    rwa [δ.galois_matrix_unique₂ hc hM g ((hρ g hg').2.trans h2.symm)]

theorem map_xD_Del_eq_Del_comp {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') :
    (Del lam o).map (xD x) = Del lam (x.comp o) := by
  rw [Del, Matrix.diagonal_map (map_zero _), Del]
  simp only [map_sum, map_mul, map_pow, xD_xD_eq_comp, xD_xiD]

def map (hN : T.Nat p) (hA : Coef p A) {A' : Type} [CommRing A'] [Algebra ℤ_[p] A']
    (hA' : Coef p A') (x : A →ₐ[ℤ_[p]] A') : Dat lam (x.comp o) where
  P := δ.P.map (mx x).B
  Q := δ.Q.map (mx x).B
  c := δ.c
  PQ := by rw [← Matrix.map_mul, δ.PQ, map_smul_one, map_pow, coeffMap_period_t,
    Matrix.map_one _ (map_zero _) (map_one _)]
  A0 := Matrix.GeneralLinearGroup.map (mx x).B δ.A0
  phi := by
    refine Eq.trans ?_ (Matrix.map_mul (L := δ.P) (M := δ.A0.val) (f := (mx x).B))
    rw [← δ.phi, Matrix.map_map, Matrix.map_map]
    congr 1; funext y; exact (coeffMap_frobenius_comm x y).symm
  sm i j := (δ.sm i j).imp fun H h => ⟨h.1, fun g hg => (coeffMap_galois_comm x g _).symm.trans
    (congrArg (mx x).B (h.2 g hg))⟩
  γ := Matrix.GeneralLinearGroup.map (xD x) δ.γ
  M := Matrix.GeneralLinearGroup.map (xD x) δ.M
  lat := by
    have := congrArg (·.map (xD x)) δ.lat
    simp only [Matrix.map_mul, map_xD_Del_eq_Del_comp, Matrix.map_map] at this
    refine Eq.trans ?_ this
    rw [Matrix.map_map]
    congr 2; funext y; exact hN.iota_x A A' x hA hA' y
end Dat

theorem GalOn.over {δ : Dat lam o} {H ρ} (h : GalOn δ H ρ) {A' : Type} [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') {o' : OE E →ₐ[ℤ_[p]] A'} {δ' : Dat lam o'} (e : Over x δ δ') :
    GalOn δ' H fun g => Matrix.GeneralLinearGroup.map x.toRingHom (ρ g) := by
  have k : ∀ g (s : A) i j, s ∣ ((ρ g).val - 1) i j →
      x s ∣ ((Matrix.GeneralLinearGroup.map x.toRingHom (ρ g)).val - 1) i j := fun g s i j hs => by
    convert map_dvd x hs using 1
    by_cases e : i = j <;> simp [e]
  refine ⟨h.op, fun a ha b hb => by rw [h.hom a ha b hb, map_mul], fun g hg i j => by
    simpa using k g _ i j (h.one g hg i j), fun m => (h.cont m).imp fun U hU => ⟨hU.1,
      fun g a b i j => by simpa using k g _ i j (hU.2 g a b i j)⟩, fun g hg => ?_, fun g hg => ?_, h.fixE⟩
  · rw [e.1]
    conv_rhs => rw [← h.inv g hg, Matrix.map_mul]
    congr 1
    · ext i j; simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mx]
    · ext i j; exact (coeffMap_galois_comm x g _).symm
  · rw [e.2.2]
    conv_rhs => rw [← h.fixγ g hg]
    ext i j; exact (xD_gD_comm x g _).symm

theorem l5 (hc : T.Coord p) (hM : T.Max p) (hD : T.DRs p) (hF : T.FundamentalExactSequenceAllCoeffs p) (hN : T.Nat p) (hC : T.Cmp p) :
    T.L5 p := fun A _ _ _ _ _ _ _ δ hA =>
  ⟨δ.near hA (hM A hA) (hD A hA) (hF A hA) hC, δ.uq (hc A hA) (hM A hA) (hD A hA) (hF A hA),
    δ.gal hA (hc A hA) (hM A hA) (hD A hA) (hF A hA) hC, fun _ _ _ x _ hA' e => by
      subst e
      exact ⟨δ.map hN hA hA' x, ⟨rfl, rfl, rfl⟩, fun _ _ h => h.over x ⟨rfl, rfl, rfl⟩⟩⟩
end
end PadicHodge
