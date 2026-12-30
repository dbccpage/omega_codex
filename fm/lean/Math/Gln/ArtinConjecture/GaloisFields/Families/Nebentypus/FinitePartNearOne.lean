import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.AlgebraicFiniteFactorisation
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightNebentypus
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.NebentypusWeightPart

variable {B : Base} {D : Datum B}

theorem chi_cont (χ : Arith D) (v : D.P) :
    Continuous fun y : (v.1.adicCompletionIntegers D.F)ˣ => (χ.χ v y : Ql B.p) := by
  haveI := finite_Emb (D := D) v.1
  letI := Fintype.ofFinite (Emb (D := D) v.1)
  have key : ∀ y : (v.1.adicCompletionIntegers D.F)ˣ, (χ.χ v y : Ql B.p) =
      (χ.μ (QuotientGroup.mk (atv v y)) : Ql B.p) *
        ∏ τ : Emb (D := D) v.1, τ.1 ((y : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) ^ (χ.m τ.res) := by
    intro y
    rw [χ.eq v y, finprod_eq_prod_of_fintype, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ τ : Emb (D := D) v.1,
        τ.1 ((y : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) ^ (-(χ.m τ.res : ℤ)) *
          τ.1 ((y : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) ^ (χ.m τ.res) = 1 := by
      intro τ
      have hne : τ.1 ((y : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) ≠ 0 := by
        rw [map_ne_zero]
        intro h0
        have := unit_v y
        rw [h0, map_zero] at this
        exact zero_ne_one this
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hne)]
    rw [Finset.prod_congr rfl (fun τ _ => h1 τ), Finset.prod_const_one, mul_one]
  have hc : Continuous fun y : (v.1.adicCompletionIntegers D.F)ˣ => (QuotientGroup.mk (atv v y) : WeightGroup D) := by
    unfold atv
    exact QuotientGroup.continuous_mk.comp (continuous_mulSingle (A := fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ) v)
  have hy : Continuous fun y : (v.1.adicCompletionIntegers D.F)ˣ =>
      ((y : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) :=
    continuous_subtype_val.comp Units.continuous_val
  simp only [key]
  exact (χ.cμ.comp hc).mul (continuous_finsetProd _ fun τ _ => (τ.2.comp hy).pow _)

theorem chi_near (χ : Arith D) (v : D.P) : ∃ k : ℕ, ∀ y : (v.1.adicCompletionIntegers D.F)ˣ,
    Valued.v (((y : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) - 1) ≤ WithZero.exp (-(k : ℤ)) →
      χ.χ v y = 1 := by
  obtain ⟨M, hM, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 (χ.fχ v)
  have hroot : ∀ y, (χ.χ v y : Ql B.p) ^ M = 1 := fun y => by
    have := congrArg (fun g : (v.1.adicCompletionIntegers D.F)ˣ →* (Ql B.p)ˣ => ((g y : (Ql B.p)ˣ) : Ql B.p)) hpow
    simpa using this
  have hSfin : ({z : Ql B.p | z ^ M = 1} \ {1}).Finite := by
    refine Set.Finite.subset ((Polynomial.X ^ M - Polynomial.C (1 : Ql B.p)).roots.toFinset.finite_toSet) ?_
    intro z hz
    have h1 : z ^ M = 1 := hz.1
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hM (1 : Ql B.p))]
    simp [h1]
  have hV : (fun y : (v.1.adicCompletionIntegers D.F)ˣ => (χ.χ v y : Ql B.p)) ⁻¹'
      ({z : Ql B.p | z ^ M = 1} \ {1})ᶜ ∈ 𝓝 1 :=
    (hSfin.isClosed.preimage (chi_cont χ v)).isOpen_compl.mem_nhds (by simp)
  obtain ⟨k, hk⟩ := units_nhds hV
  refine ⟨k, fun y hy => Units.ext ?_⟩
  have h := hk y hy
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_and,
    not_not] at h
  exact h (hroot y)

theorem psi_bound (χ : Arith D) {w : RamanujanSelberg.Pl D.K} (h : ∃ v : D.P, PlaceLiesAbove w v.1) : ∃ m : ℕ,
    ∀ (x : (w.adicCompletionIntegers D.K)ˣ) (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) → χ.χ h.choose y = 1 := by
  obtain ⟨k, hk⟩ := chi_near χ h.choose
  obtain ⟨_, _, hc3⟩ := ArtinGalois.Fam.locNorm_holds B D h.choose.1 w h.choose.2 h.choose_spec
  obtain ⟨m, hm⟩ := hc3 k
  exact ⟨m, fun x y h1 h2 => hk y (hm x y h1 h2)⟩

set_option maxHeartbeats 800000 in
theorem Psi_mul (χ : Arith D) {w : RamanujanSelberg.Pl D.K} (h : ∃ v : D.P, PlaceLiesAbove w v.1) {cc : ℕ} (hc : 1 ≤ cc)
    {g g' : GL (Fin D.N) (w.adicCompletion D.K)}
    (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (hgi : g⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc)
    (hg' : g' ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (hg'i : g'⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc)
    (hgg : g * g' ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (hggi : (g * g')⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (m : ℕ) (hm : m ≤ cc)
    (hmU : ∀ (x : (w.adicCompletionIntegers D.K)ˣ) (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) → χ.χ h.choose y = 1) :
    Psi χ h (g * g') = Psi χ h g * Psi χ h g' := by
  obtain ⟨hE, hex, _⟩ := ArtinGalois.Fam.locNorm_holds B D h.choose.1 w h.choose.2 h.choose_spec
  have hLN := ArtinGalois.Fam.locNorm_holds
  have ha1 := entry_val_one hc hgg hggi
  have hb1 := entry_val_one hc hg hgi
  have hc1 := entry_val_one hc hg' hg'i
  have hb0 := ne_zero_of_v hb1
  have hc0 := ne_zero_of_v hc1
  have hz1 : Valued.v ((g * g').val (iN D) (iN D) * (g.val (iN D) (iN D) * g'.val (iN D) (iN D))⁻¹) = 1 := by
    rw [Valuation.map_mul, map_inv₀, Valuation.map_mul, ha1, hb1, hc1]; simp
  obtain ⟨z, hzv⟩ : ∃ z : (w.adicCompletionIntegers D.K)ˣ, ((z : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) =
      (g * g').val (iN D) (iN D) * (g.val (iN D) (iN D) * g'.val (iN D) (iN D))⁻¹ := ⟨toUnit _ hz1, rfl⟩
  have hz : Valued.v (((z : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(cc : ℤ)) := by
    rw [hzv, arith1 hb0 hc0, Valuation.map_mul, map_inv₀, Valuation.map_mul, hb1, hc1]
    simpa using entry_mul hg hg'
  obtain ⟨yz, hyz⟩ := hex z
  have hN := isNorm_mul (isNorm_mul hyz (eps_spec hLN h hc hg hgi)) (eps_spec hLN h hc hg' hg'i)
  have hzbc : ((z : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) * g.val (iN D) (iN D) *
      g'.val (iN D) (iN D) = (g * g').val (iN D) (iN D) := by
    rw [hzv]; exact arith2 hb0 hc0
  rw [hzbc] at hN
  have huniq := isNorm_unique hE hN (eps_spec hLN h hc hgg hggi)
  have hyeq : yE h (g * g') = yz * yE h g * yE h g' := by
    apply Units.ext; apply Subtype.ext
    rw [← huniq]; push_cast; rfl
  have hU := hmU z yz (hz.trans (by rw [WithZero.exp_le_exp]; omega)) hyz
  unfold Psi
  rw [hyeq, map_mul, map_mul, hU, one_mul, Units.val_mul]

theorem one_J (w : RamanujanSelberg.Pl D.K) (k a : ℕ) : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ BlockCongruenceSubgroup D w k a := by
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, fun i j hij => ?_⟩
  · rw [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
  · rw [inv_one, Units.val_one, Matrix.one_apply]; split_ifs <;> simp
  · have hne' : i ≠ j := by rintro rfl; split_ifs at hij <;> omega
    simp [Matrix.one_apply_ne hne']

theorem Psi_one (χ : Arith D) {w : RamanujanSelberg.Pl D.K} (h : ∃ v : D.P, PlaceLiesAbove w v.1) : Psi χ h 1 = 1 := by
  obtain ⟨hE, _, _⟩ := ArtinGalois.Fam.locNorm_holds B D h.choose.1 w h.choose.2 h.choose_spec
  have he := eps_spec ArtinGalois.Fam.locNorm_holds h (le_refl 1) (one_J w _ _) (by rw [inv_one]; exact one_J w _ _)
  rw [Units.val_one, Matrix.one_apply_eq] at he
  have h1 : IsNorm (D := D) (1 : w.adicCompletion D.K) (1 : h.choose.1.adicCompletion D.F) := fun τ => by simp
  have hy : yE h (1 : GL (Fin D.N) (w.adicCompletion D.K)) = 1 :=
    Units.ext (Subtype.ext (isNorm_unique hE he h1))
  unfold Psi
  rw [hy, map_one, Units.val_one]

theorem Psi_near (χ : Arith D) {w : RamanujanSelberg.Pl D.K} (h : ∃ v : D.P, PlaceLiesAbove w v.1) {cc : ℕ} (hc : 1 ≤ cc)
    {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (hgi : g⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc)
    (m : ℕ) (hmU : ∀ (x : (w.adicCompletionIntegers D.K)ˣ) (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) → χ.χ h.choose y = 1)
    (hv : Valued.v (g.val (iN D) (iN D) - 1) ≤ WithZero.exp (-(m : ℤ))) : Psi χ h g = 1 := by
  have he := eps_spec ArtinGalois.Fam.locNorm_holds h hc hg hgi
  have := hmU (toUnit _ (entry_val_one hc hg hgi)) (yE h g) hv he
  unfold Psi
  rw [this, Units.val_one]

end ArtinGaloisProofs.LowestWeightNebentypus
