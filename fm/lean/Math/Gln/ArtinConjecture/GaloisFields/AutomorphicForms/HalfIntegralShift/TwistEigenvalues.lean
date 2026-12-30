import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.TwistedForm
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix ArtinGalois.ZCoh InfinitePlace.Completion
open ArtinGalois.Fam.F8B_hk2 (uF uC IsUnitaryHeckeCharacter₆ toG)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
variable (L : NumberFieldOddRank)

theorem localIdele_finite_component (w w' : RamanujanSelberg.Pl L.K) (x : (w.adicCompletion L.K)ˣ) :
    ((uF w x : (RamanujanSelberg.Ad L.K)ˣ) : RamanujanSelberg.Ad L.K).2 w' = if h : w' = w then h.symm ▸ (x : w.adicCompletion L.K) else 1 := by
  show (ArtinGaloisProofs.HeckeCharacterOfForm.uF w x : RamanujanSelberg.Ad L.K).2 w' = _
  rw [ArtinGaloisProofs.HeckeCharacterOfForm.uF, RamanujanSelberg.finitePlaceEmbedding, ← ArtinGaloisProofs.HeckeCharacterOfForm.uu, ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val]
  show 1 + RestrictedProduct.single (fun u : RamanujanSelberg.Pl L.K => u.adicCompletionIntegers L.K) w _ w' = _
  by_cases h : w' = w
  · subst h; rw [RestrictedProduct.single_eq_same, dif_pos rfl]; simp
  · rw [RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm h), dif_neg h, add_zero]

theorem localIdele_infinite_eq_one (w : RamanujanSelberg.Pl L.K) (x : (w.adicCompletion L.K)ˣ) : ((uF w x : (RamanujanSelberg.Ad L.K)ˣ) : RamanujanSelberg.Ad L.K).1 = 1 := by
  show (ArtinGaloisProofs.HeckeCharacterOfForm.uF w x : RamanujanSelberg.Ad L.K).1 = 1
  rw [ArtinGaloisProofs.HeckeCharacterOfForm.uF, RamanujanSelberg.finitePlaceEmbedding, ← ArtinGaloisProofs.HeckeCharacterOfForm.uu, ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val]
  exact add_zero _

theorem det_loc (w : RamanujanSelberg.Pl L.K) (j : ℕ) (hj : j ≤ L.N) {ϖ : (w.adicCompletion L.K)ˣ} {t : FiniteAdelicGL₁₂ L}
    (ht : IsLoc L w j ϖ t) : finiteIdeleInclusion (GeneralLinearGroup.det t) = uF w ϖ ^ j := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  refine Prod.ext ?_ (RestrictedProduct.ext _ _ fun w' => ?_)
  · show (1 : InfiniteAdeleRing L.K) = ((uF w ϖ : (RamanujanSelberg.Ad L.K)ˣ) : RamanujanSelberg.Ad L.K).1 ^ j
    rw [localIdele_infinite_eq_one, one_pow]
  · refine (ArtinGaloisProofs.NormDetTwistShift.det_at L t w').trans ?_
    show _ = ((uF w ϖ : (RamanujanSelberg.Ad L.K)ˣ) : RamanujanSelberg.Ad L.K).2 w' ^ j
    rw [localIdele_finite_component, show comp L t w' = Matrix.diagonal fun a : Fin L.N =>
        (if h : w' = w ∧ a.val < j then h.1 ▸ (ϖ : w.adicCompletion L.K) else 1) from
      Matrix.ext fun a b => by rw [ht, Matrix.diagonal_apply], Matrix.det_diagonal]
    by_cases h : w' = w
    · subst h
      rw [dif_pos rfl]
      refine Eq.trans (Finset.prod_congr rfl (g := fun a : Fin L.N => if a.val < j then (ϖ : w'.adicCompletion L.K) else 1) fun a _ => ?_) ?_
      · by_cases h : a.val < j
        · rw [dif_pos ⟨rfl, h⟩, if_pos h]
        · rw [dif_neg (fun h' => h h'.2), if_neg h]
      · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Fin.card_filter_val_lt]
        congr 1
        omega
    · rw [dif_neg h, one_pow, Finset.prod_eq_one (fun a _ => by rw [dif_neg (fun h' => h h'.1)])]

variable {L} [IsTotallyComplex L.K] {ℓ : ℕ} {k : InfinitePlace L.K → ℤ} {ρ : (RamanujanSelberg.Ad L.K)ˣ →* Circle}

theorem rho_unit (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a) {w : RamanujanSelberg.Pl L.K} (hw : (ℓ : 𝓞 L.K) ∉ w.asIdeal)
    (u : (w.adicCompletionIntegers L.K)ˣ) :
    ρ (uF w (Units.map (w.adicCompletionIntegers L.K).subtype.toMonoidHom u)) = 1 := by
  set x := Units.map (w.adicCompletionIntegers L.K).subtype.toMonoidHom u
  have hx : Valued.v (x : w.adicCompletion L.K) = 1 :=
    (ArtinGaloisProofs.FamilyCount.integers_isUnit_iff (x := LocalCorrespondence.lf w)).1 (u.isUnit)
  rw [hρ _ (mem_G0.2 fun v => ?_), infinityTypeCharacter_val]
  · refine Finset.prod_eq_one fun w' _ => ?_
    rw [show eu w' (uF w x) = 1 from Units.ext ?_, map_one, _root_.one_zpow]
    show ringEquivComplexOfIsComplex (cx w') (((uF w x : (RamanujanSelberg.Ad L.K)ˣ) : RamanujanSelberg.Ad L.K).1 w') = 1
    rw [localIdele_infinite_eq_one]; exact map_one _
  · by_cases h : v = w
    · subst h
      have e : fv v (uF v x) = x := Units.ext (by
        show ((uF v x : (RamanujanSelberg.Ad L.K)ˣ) : RamanujanSelberg.Ad L.K).2 v = _
        rw [localIdele_finite_component, dif_pos rfl])
      rw [e]
      refine ⟨hx, ?_⟩
      rw [lℓ_one hw]
      exact le_trans (Valued.v.map_sub _ _) (by simp [hx])
    · have e : fv v (uF w x) = 1 := Units.ext (by
        show ((uF w x : (RamanujanSelberg.Ad L.K)ˣ) : RamanujanSelberg.Ad L.K).2 v = _
        rw [localIdele_finite_component, dif_neg h]; rfl)
      rw [e]; exact one_mem _

theorem satake_characterTwist (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a) (hk : IsUnitaryHeckeCharacter₆ ρ) {w : RamanujanSelberg.Pl L.K} (hw : (ℓ : 𝓞 L.K) ∉ w.asIdeal)
    {n : ℕ} {φ : RamanujanSelberg.G L.K n → ℂ} {a : Multiset ℂ} (h : RamanujanSelberg.Sat w φ a) {ϖ : (w.adicCompletion L.K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) :
    RamanujanSelberg.Sat w (twr ρ φ) (a.map fun x => (ρ (uF w ϖ) : ℂ) * x) := by
  rw [characterTwist_eq_twist hk]
  exact ArtinGaloisProofs.e_tw.sat_twist _ h (ArtinGaloisProofs.FamilyCount.satake_characterForm₂ ρ (rho_unit hρ hw) hϖ)

theorem spherical_characterTwist (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a) (hk : IsUnitaryHeckeCharacter₆ ρ) (hℓ : ℓ ≠ 0) {n : ℕ} {φ : RamanujanSelberg.G L.K n → ℂ}
    (h : ArtinGalois.Aut.Sph φ) : ArtinGalois.Aut.Sph (twr ρ φ) := by
  have hf := (above_finite (K := L.K) hℓ).compl_mem_cofinite
  filter_upwards [h, hf] with w ⟨a, ha⟩ hw
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif w
  exact ⟨_, satake_characterTwist hρ hk hw ha hϖ⟩

theorem ev_shift_half_characterTwist (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a) {w : RamanujanSelberg.Pl L.K} (hw : (ℓ : 𝓞 L.K) ∉ w.asIdeal) (x : ℝ)
    (a : Multiset ℂ) {ϖ₀ : (w.adicCompletion L.K)ˣ} (h₀ : RamanujanSelberg.Unif w ϖ₀) (j : ℕ) (hj : j ≤ L.N)
    {ϖ : (w.adicCompletion L.K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {t : FiniteAdelicGL₁₂ L} (ht : IsLoc L w j ϖ t) :
    ev L w j (shift L w (x + 1 / 2) (a.map fun z => (ρ (uF w ϖ₀) : ℂ) * z)) =
      (ed (sqrtNormTwistCharacter ρ) t : ℂ) * ev L w j (shift L w x a) := by
  have hq := ArtinGaloisProofs.NormDetTwistShift.q_pos L w
  have he : (ed (sqrtNormTwistCharacter ρ) t : ℂ) = ((ρ (uF w ϖ₀) : ℂ) * ((Real.sqrt (RamanujanSelberg.q w))⁻¹ : ℝ)) ^ j := by
    show (sqrtNormTwistCharacter ρ (GeneralLinearGroup.det t) : ℂ) = _
    rw [sqrtNormTwistCharacter_val, det_loc L w j hj ht, map_pow, mul_pow, Circle.coe_pow,
      ArtinGaloisProofs.FamilyCount.unif_indep ρ (rho_unit hρ hw) hϖ h₀]
    congr 1
    have := ArtinGaloisProofs.NormDetTwistShift.detCharacter_of_isLoc L 1 w j hj hϖ ht
    rw [ArtinGaloisProofs.NormDetTwistShift.detNormPowerCharacter_val, zpow_one, zpow_one, Complex.ofReal_inj] at this
    rw [this, ← Complex.ofReal_pow]
    congr 1
    rw [inv_pow, inv_pow, Real.sqrt_inv]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hq.le j) (pow_nonneg (Real.sqrt_nonneg _) j), ← mul_pow,
      Real.mul_self_sqrt hq.le]
  rw [he, ev, ev, shift, shift, Multiset.map_map]
  have e : a.map ((fun z => z * ((RamanujanSelberg.q w ^ (-(x + 1 / 2)) : ℝ) : ℂ)) ∘ fun z => (ρ (uF w ϖ₀) : ℂ) * z) =
      (a.map (· * ((RamanujanSelberg.q w ^ (-x) : ℝ) : ℂ))).map (((ρ (uF w ϖ₀) : ℂ) * ((Real.sqrt (RamanujanSelberg.q w))⁻¹ : ℝ)) • ·) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp, smul_eq_mul]
    rw [show -(x + 1 / 2) = -x + -(1 / 2) by ring, Real.rpow_add hq, Real.rpow_neg hq.le (1 / 2), ← Real.sqrt_eq_rpow]
    push_cast
    ring
  rw [e, ← Multiset.pow_smul_esymm, smul_eq_mul]
  ring

theorem regAlg_characterTwist (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a) (hk : IsUnitaryHeckeCharacter₆ ρ) (hodd : ∀ w, Odd (k w)) {f : RamanujanSelberg.Form L.K} {m : ℤ}
    (h : RegAlgX L f ((m : ℝ) + 1 / 2)) :
    RegAlgX L ⟨f.n, f.pos, twr ρ f.φ, isCuspForm_characterTwist hk f.cusp⟩ ((m + 1 : ℤ) : ℝ) := fun τ => by
  obtain ⟨l, h1, h2, h3⟩ := h τ
  set e : ℤ := if τ = (InfinitePlace.mk τ).embedding then k (InfinitePlace.mk τ) else -k (InfinitePlace.mk τ) with he
  obtain ⟨r, hr⟩ : Odd e := by
    rw [he]; split_ifs
    · exact hodd _
    · exact (hodd _).neg
  refine ⟨l.map (· + (e : ℂ) / 2), infinitesimalCharacter_characterTwist hρ h1, h2.map (add_left_injective _), fun z hz => ?_⟩
  obtain ⟨z₀, hz₀, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨m', hm'⟩ := h3 z₀ hz₀
  refine ⟨m' + r + 1, ?_⟩
  rw [hr]
  push_cast at hm' ⊢
  linear_combination hm'

end ArtinGaloisProofs.HalfIntegralShiftReduction
