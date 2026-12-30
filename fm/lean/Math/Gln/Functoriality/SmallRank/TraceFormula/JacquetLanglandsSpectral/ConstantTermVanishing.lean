import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeIntegralRelation
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
section
open scoped Classical
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.ConstantTermVanishing₂
section orbit
variable {P G : Type} [AddGroup G] [AddAction G P]
theorem tsum_orbits (hfree : ∀ (g : G) (p : P), g +ᵥ p = p → g = 0) (T : P → ℂ)
    (hT : ∀ p, ∃ s : Finset G, (∀ g ∉ s, T (g +ᵥ p) = 0) ∧ ∑ g ∈ s, T (g +ᵥ p) = 0) : ∑' p, T p = 0 := by
  by_cases hs : Summable T
  swap
  · exact tsum_eq_zero_of_not_summable hs
  let Q := AddAction.orbitRel.Quotient G P
  let f : Q × G → P := fun z => z.2 +ᵥ z.1.out
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨q, g⟩ ⟨q', g'⟩ e
      have e' : g +ᵥ q.out = g' +ᵥ q'.out := e
      have hq : q = q' := by
        have h1 : (AddAction.orbitRel G P).r q.out q'.out := by
          refine AddAction.orbitRel_apply.2 ⟨-g + g', ?_⟩
          show (-g + g') +ᵥ q'.out = q.out
          rw [add_vadd, ← e', neg_vadd_vadd]
        have := Quotient.sound (s := AddAction.orbitRel G P) h1
        simpa using this
      subst hq
      have : g = g' := by
        have h2 : (-g' + g) +ᵥ q.out = q.out := by rw [add_vadd, e', neg_vadd_vadd]
        have := hfree _ _ h2
        exact (neg_add_eq_zero.1 this).symm
      rw [this]
    · intro p
      have h1 : (AddAction.orbitRel G P).r (Quotient.mk (AddAction.orbitRel G P) p).out p :=
        Quotient.mk_out (s := AddAction.orbitRel G P) p
      obtain ⟨g, hg⟩ := AddAction.orbitRel_apply.1 h1
      refine ⟨(Quotient.mk (AddAction.orbitRel G P) p, -g), ?_⟩
      show -g +ᵥ (Quotient.mk (AddAction.orbitRel G P) p).out = p
      have hg' : g +ᵥ p = (Quotient.mk (AddAction.orbitRel G P) p).out := hg
      rw [← hg', neg_vadd_vadd]
  let e := Equiv.ofBijective f hf
  rw [← e.tsum_eq T]
  have hs' : Summable fun z => T (e z) := e.summable_iff.2 hs
  rw [hs'.tsum_prod' fun q => hs'.prod_factor q]
  refine (tsum_congr fun q => ?_).trans tsum_zero
  obtain ⟨s, h0, h1⟩ := hT q.out
  show ∑' c : G, T (c +ᵥ q.out) = 0
  rw [tsum_eq_sum (s := s) fun g hg => h0 g hg]
  exact h1
end orbit
section alg
variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J]
abbrev TA' (W : Type) := AddMonoidAlgebra ℂ (W → ℝ)
def eA (ρ : W → ℝ) : TA' W := AddMonoidAlgebra.of ℂ (W → ℝ) (.ofAdd ρ)
theorem eA_map_add (ρ ρ' : W → ℝ) : eA (ρ + ρ') = eA ρ * eA ρ' := by
  simp only [eA, ofAdd_add, map_mul]
theorem eA_map_zero : eA (0 : W → ℝ) = 1 := by simp [eA, AddMonoidAlgebra.one_def]
theorem eA_pow_eq_nsmul (ρ : W → ℝ) (k : ℕ) : eA ρ ^ k = eA (k • ρ) := by
  simp only [eA, ← map_pow, ofAdd_nsmul]
def sA (w : W) : Multiplicative ℝ →* TA' W :=
  (AddMonoidAlgebra.of ℂ (W → ℝ)).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.single (fun _ => ℝ) w))
theorem sA_apply (w : W) (c : ℝ) : sA w (.ofAdd c) = eA (Pi.single w c) := rfl
theorem prod_eA_single (t : Finset W) (c : W → ℝ) : ∏ w ∈ t, eA (Pi.single w (c w)) = eA (∑ w ∈ t, Pi.single w (c w)) := by
  simp only [eA, ← map_prod, ofAdd_sum]
def LA (B : W → ℝ → ℂ) : TA' W →ₗ[ℂ] ℂ where
  toFun x := Finsupp.linearCombination ℂ (fun ρ : W → ℝ => ∏ w, B w (ρ w)) x.coeff
  map_add' x y := by rw [AddMonoidAlgebra.coeff_add, map_add]
  map_smul' c x := by rw [AddMonoidAlgebra.coeff_smul, map_smul]; rfl
theorem LA_eA_eq_prod (B : W → ℝ → ℂ) (ρ : W → ℝ) : LA B (eA ρ) = ∏ w, B w (ρ w) := by
  show Finsupp.linearCombination ℂ (fun ρ : W → ℝ => ∏ w, B w (ρ w)) (eA ρ).coeff = _
  simp [eA, AddMonoidAlgebra.of_apply, Finsupp.linearCombination_single]
theorem LA_eA_mul_prod_sA (B : W → ℝ → ℂ) (c r : W → ℝ) :
    LA B (eA c * ∏ w, (sA w (.ofAdd (r w)) + sA w (.ofAdd (-r w)))) =
      ∏ w, (B w (c w - r w) + B w (c w + r w)) := by
  have e : ∏ w, (B w (c w - r w) + B w (c w + r w)) = ∏ w, (B w (c w + r w) + B w (c w - r w)) :=
    prod_congr rfl fun _ _ => add_comm _ _
  rw [e, Finset.prod_add, Finset.prod_add, Finset.mul_sum, map_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [sA_apply]
  have h1 := prod_eA_single t r
  have h2 : ∏ w ∈ univ \ t, eA (Pi.single w (-r w)) = eA (∑ w ∈ univ \ t, Pi.single w (-r w)) :=
    prod_eA_single _ fun w => -r w
  rw [h1, h2, ← eA_map_add, ← eA_map_add, LA_eA_eq_prod, ← Finset.prod_sdiff (subset_univ t), mul_comm]
  have hv : ∀ w, (c + (∑ w ∈ t, (Pi.single w (r w) : W → ℝ) + ∑ w ∈ univ \ t, (Pi.single w (-r w) : W → ℝ))) w =
      c w + if w ∈ t then r w else -r w := fun w => by
    simp only [Pi.add_apply, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq', mem_sdiff, mem_univ, true_and]
    by_cases h : w ∈ t <;> simp [h]
  congr 1
  · exact prod_congr rfl fun w hw => by rw [hv, if_pos hw]
  · exact prod_congr rfl fun w hw => by rw [hv, if_neg (mem_sdiff.1 hw).2, sub_eq_add_neg]
theorem alg_id (l : W → ℝ) (a : J → ℂ) (n : J → ℕ) (r : J → W → ℝ)
    (H : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (σ : W → Multiplicative ℝ →* R),
      ∑ j, a j • ((∏ w, σ w (.ofAdd (l w / 2)) + ∏ w, σ w (.ofAdd (-(l w / 2)))) ^ n j *
        ∏ w, (σ w (.ofAdd (r j w)) + σ w (.ofAdd (-r j w)))) = 0) (B : W → ℝ → ℂ) :
    ∑ j, a j * ∑ k ∈ range (n j + 1), ((n j).choose k : ℂ) *
      ∏ w, (B w ((2 * k - n j) * l w / 2 - r j w) + B w ((2 * k - n j) * l w / 2 + r j w)) = 0 := by
  have h2 := congrArg (LA B) (H (TA' W) sA)
  rw [map_zero, map_sum] at h2
  rw [← h2]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  have hX : ∀ c : W → ℝ, ∏ w, sA w (.ofAdd (c w)) = eA c := fun c => by
    simp only [sA_apply]
    rw [prod_eA_single, Finset.univ_sum_single]
  have hc : ∀ (m : ℕ) (z : TA' W), (m : TA' W) * z = (m : ℂ) • z := fun m z => by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [hX (fun w => l w / 2), hX (fun w => -(l w / 2)), add_pow, Finset.sum_mul, map_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n j := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [eA_pow_eq_nsmul, eA_pow_eq_nsmul, ← eA_map_add, mul_comm (eA _), mul_assoc, hc, map_smul, smul_eq_mul, LA_eA_mul_prod_sA]
  congr 1
  refine prod_congr rfl fun w _ => ?_
  have e : (k • (fun w => l w / 2) + (n j - k) • (fun w => -(l w / 2)) : W → ℝ) w = (2 * k - n j) * l w / 2 := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk']
    ring
  rw [e]
end alg
section term
variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J]
def dm (m : ℤ × ℤ) : Fin 2 → ℤ := ![m.1, m.2]
theorem injective_dm : Function.Injective dm := fun m m' e => by
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  simp only [dm, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext h0 h1
def term (l : W → ℝ) (a : J → ℂ) (n : J → ℕ) (r : J → W → ℝ) (S : (Fin 2 → ℤ) → ℂ) (μ₀ : Fin 2 → ℤ) (h : ℕ)
    (s₀ r₀ : W → ℝ) (B : W → ℝ × ℝ → ℂ) (m : ℤ × ℤ) : ℂ :=
  ∑ j, a j * ((∑ k ∈ range (n j + 1), ((n j).choose k : ℂ) *
      S (μ₀ + (h : ℤ) • dm (m.1 - k, m.2 - ((n j : ℤ) - k)))) *
    ∏ w, (B w (s₀ w + (m.1 + m.2 - n j) * l w, r₀ w + (m.1 - m.2) * l w / 2 - r j w) +
      B w (s₀ w + (m.1 + m.2 - n j) * l w, r₀ w + (m.1 - m.2) * l w / 2 + r j w)))
theorem orbit_id (l : W → ℝ) (a : J → ℂ) (n : J → ℕ) (r : J → W → ℝ)
    (H : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (σ : W → Multiplicative ℝ →* R),
      ∑ j, a j • ((∏ w, σ w (.ofAdd (l w / 2)) + ∏ w, σ w (.ofAdd (-(l w / 2)))) ^ n j *
        ∏ w, (σ w (.ofAdd (r j w)) + σ w (.ofAdd (-r j w)))) = 0)
    (S : (Fin 2 → ℤ) → ℂ) (hS : (Function.support S).Finite) (μ₀ : Fin 2 → ℤ) (h : ℕ) (hh : 0 < h)
    (s₀ r₀ : W → ℝ) (B : W → ℝ × ℝ → ℂ) :
    ∃ s : Finset (ℤ × ℤ), (∀ m ∉ s, term l a n r S μ₀ h s₀ r₀ B m = 0) ∧ ∑ m ∈ s, term l a n r S μ₀ h s₀ r₀ B m = 0 := by
  have hinj : Function.Injective fun m : ℤ × ℤ => μ₀ + (h : ℤ) • dm m := fun m m' e => by
    refine injective_dm (smul_right_injective _ (show (h : ℤ) ≠ 0 by exact_mod_cast hh.ne') (add_left_cancel e))
  let Z : Finset (ℤ × ℤ) := (hS.preimage hinj.injOn).toFinset
  have hZ : ∀ m, m ∉ Z → S (μ₀ + (h : ℤ) • dm m) = 0 := fun m hm => by
    simpa [Z] using hm
  let sh : J → ℕ → ℤ × ℤ := fun j k => ((k : ℤ), (n j : ℤ) - k)
  let s : Finset (ℤ × ℤ) := univ.biUnion fun j => (range (n j + 1)).biUnion fun k => Z.image (· + sh j k)
  have hout : ∀ m, m ∉ s → ∀ j, ∀ k ∈ range (n j + 1), S (μ₀ + (h : ℤ) • dm (m.1 - k, m.2 - ((n j : ℤ) - k))) = 0 :=
    fun m hm j k hk => hZ _ fun hz => hm (mem_biUnion.2 ⟨j, mem_univ _, mem_biUnion.2 ⟨k, hk, mem_image.2
      ⟨_, hz, Prod.ext (by simp [sh]) (by simp [sh])⟩⟩⟩)
  refine ⟨s, fun m hm => ?_, ?_⟩
  · refine sum_eq_zero fun j _ => ?_
    rw [sum_eq_zero fun k hk => by rw [hout m hm j k hk, mul_zero]]
    simp
  let P : J → ℕ → ℤ × ℤ → ℂ := fun j k m' => ∏ w,
    (B w (s₀ w + (m'.1 + m'.2) * l w, r₀ w + (m'.1 - m'.2) * l w / 2 + ((2 * k - n j) * l w / 2 - r j w)) +
      B w (s₀ w + (m'.1 + m'.2) * l w, r₀ w + (m'.1 - m'.2) * l w / 2 + ((2 * k - n j) * l w / 2 + r j w)))
  have hterm : ∀ m, term l a n r S μ₀ h s₀ r₀ B m = ∑ j, ∑ k ∈ range (n j + 1), a j * ((n j).choose k : ℂ) *
      S (μ₀ + (h : ℤ) • dm (m - sh j k)) * P j k (m - sh j k) := fun m => by
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n j := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have e : ∏ w, (B w (s₀ w + (m.1 + m.2 - n j) * l w, r₀ w + (m.1 - m.2) * l w / 2 - r j w) +
        B w (s₀ w + (m.1 + m.2 - n j) * l w, r₀ w + (m.1 - m.2) * l w / 2 + r j w)) = P j k (m - sh j k) := by
      refine prod_congr rfl fun w _ => ?_
      have e1 : s₀ w + (m.1 + m.2 - n j) * l w = s₀ w + (((m - sh j k).1 : ℝ) + (m - sh j k).2) * l w := by
        simp only [sh, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
      have e2 : r₀ w + (m.1 - m.2) * l w / 2 - r j w = r₀ w + (((m - sh j k).1 : ℝ) - (m - sh j k).2) * l w / 2 +
          ((2 * k - n j) * l w / 2 - r j w) := by
        simp only [sh, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
      have e3 : r₀ w + (m.1 - m.2) * l w / 2 + r j w = r₀ w + (((m - sh j k).1 : ℝ) - (m - sh j k).2) * l w / 2 +
          ((2 * k - n j) * l w / 2 + r j w) := by
        simp only [sh, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
      rw [e1, e2, e3]
    rw [e]
    have e' : (m.1 - (k : ℤ), m.2 - ((n j : ℤ) - k)) = m - sh j k := rfl
    rw [e']
    ring
  simp only [hterm]
  have hin : ∀ j, ∀ k ∈ range (n j + 1), ∑ m ∈ s, a j * ((n j).choose k : ℂ) * S (μ₀ + (h : ℤ) • dm (m - sh j k)) *
      P j k (m - sh j k) = ∑ m' ∈ Z, a j * ((n j).choose k : ℂ) * S (μ₀ + (h : ℤ) • dm m') * P j k m' := fun j k hk => by
    have hsub : Z.image (· + sh j k) ⊆ s := fun x hx => mem_biUnion.2 ⟨j, mem_univ _, mem_biUnion.2 ⟨k, hk, hx⟩⟩
    rw [← sum_subset hsub, sum_image fun x _ y _ e => add_right_cancel e]
    · exact sum_congr rfl fun x _ => by rw [add_sub_cancel_right]
    · intro x _ hx
      have : x - sh j k ∉ Z := fun hz => hx (mem_image.2 ⟨_, hz, sub_add_cancel _ _⟩)
      rw [hZ _ this]; simp
  have e1 : ∑ m ∈ s, ∑ j, ∑ k ∈ range (n j + 1), a j * ((n j).choose k : ℂ) * S (μ₀ + (h : ℤ) • dm (m - sh j k)) *
      P j k (m - sh j k) = ∑ j, ∑ k ∈ range (n j + 1), ∑ m' ∈ Z, a j * ((n j).choose k : ℂ) *
      S (μ₀ + (h : ℤ) • dm m') * P j k m' := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k hk => hin j k hk
  have e2 : ∑ j, ∑ k ∈ range (n j + 1), ∑ m' ∈ Z, a j * ((n j).choose k : ℂ) * S (μ₀ + (h : ℤ) • dm m') * P j k m' =
      ∑ m' ∈ Z, S (μ₀ + (h : ℤ) • dm m') * ∑ j, a j * ∑ k ∈ range (n j + 1), ((n j).choose k : ℂ) * P j k m' := by
    rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
    refine sum_congr rfl fun m' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [e1, e2]
  refine sum_eq_zero fun m' _ => ?_
  have := alg_id l a n r H fun w ρ => B w (s₀ w + (m'.1 + m'.2) * l w, r₀ w + (m'.1 - m'.2) * l w / 2 + ρ)
  rw [show (∑ j, a j * ∑ k ∈ range (n j + 1), ((n j).choose k : ℂ) * P j k m') = 0 from this, mul_zero]
end term
end QuaternionJacquetLanglands.ConstantTermVanishing₂
end
end
section
open MeasureTheory Filter Matrix Topology
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.S3
open SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

abbrev pw (v : Pl F) (a : ℤ) : Fv F v := (unif v ^ a : (Fv F v)ˣ).val
instance scGL : SecondCountableTopology (GLv (Fin 2) v) := (SimpleTraceFormula.gl_borel (v := v) (n := 2)).toSecondCountableTopology
theorem uniformizerPow_ne_zero₂ (a : ℤ) : pw v a ≠ 0 := (unif v ^ a).ne_zero
theorem norm_uniformizerPow₂ (a : ℤ) : ‖pw v a‖ = qv v ^ (-a) := norm_unif_zpow v a
theorem uniformizerPow_add₄ (a b : ℤ) : pw v (a + b) = pw v a * pw v b := by rw [pw, pw, pw, _root_.zpow_add, Units.val_mul]
theorem uniformizerPow_zero₄ : pw v 0 = 1 := by simp [pw]
theorem t_val (m : Fin 2 → ℤ) : (tμ 2 v m).val = !![pw v (m 0), 0; 0, pw v (m 1)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tμ, diagonalGL_val]
theorem nv_val_eq_upperUnipotent (y : Fv F v) : (nv v y).val = !![1, y; 0, 1] := rfl
theorem localUnipotent_add (a b : Fv F v) : nv v (a + b) = nv v a * nv v b := Units.ext (by
  rw [Units.val_mul, nv_val_eq_upperUnipotent, nv_val_eq_upperUnipotent, nv_val_eq_upperUnipotent]; ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm])
theorem localUnipotent_zero : nv v (0 : Fv F v) = 1 := Units.ext (by
  rw [nv_val_eq_upperUnipotent]; ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem localUnipotent_neg (a : Fv F v) : nv v (-a) = (nv v a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← localUnipotent_add, neg_add_cancel, localUnipotent_zero])
theorem unipotent_torus_unipotent_val (y y' : Fv F v) (d : Fin 2 → ℤ) : (nv v (-y) * tμ 2 v d * nv v y').val =
    !![pw v (d 0), pw v (d 0) * y' - y * pw v (d 1); 0, pw v (d 1)] := by
  rw [Units.val_mul, Units.val_mul, nv_val_eq_upperUnipotent, nv_val_eq_upperUnipotent, t_val, mul_fin_two, mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, head_cons, head_fin_const]; ring_nf)
theorem torus_nv_inv_mul_torus_nv (m m' : Fin 2 → ℤ) (y y' : Fv F v) :
    (tμ 2 v m * nv v y)⁻¹ * (tμ 2 v m' * nv v y') = nv v (-y) * tμ 2 v (m' - m) * nv v y' := by
  rw [localUnipotent_neg, sub_eq_add_neg, add_comm, tμ_add, tμ_neg]; group
theorem one_lt_q : 1 < qv v := one_lt_residueCard₇ v
theorem zpow_q_le_one {a : ℤ} : qv v ^ (-a) ≤ 1 ↔ 0 ≤ a := by
  rw [zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)]; omega
theorem unipotent_torus_unipotent_mem_iff (y y' : Fv F v) (d : Fin 2 → ℤ) :
    nv v (-y) * tμ 2 v d * nv v y' ∈ IntegralGLSubgroup v (Fin 2) ↔ d = 0 ∧ ‖y' - y‖ ≤ 1 := by
  rw [mem_integralGL_iff_norm_det, unipotent_torus_unipotent_val]
  constructor
  · rintro ⟨h, hd⟩
    have h0 := h 0 0; have h1 := h 1 1
    simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one, cons_val_one,
      head_cons, head_fin_const] at h0 h1
    rw [norm_uniformizerPow₂, zpow_q_le_one] at h0 h1
    rw [det_fin_two_of, mul_zero, sub_zero, norm_mul, norm_uniformizerPow₂, norm_uniformizerPow₂, ← zpow_add₀ (residueCard_ne_zero₄ v),
      zpow_eq_one_iff_right₀ (residueCard_pos₃ v).le (one_lt_residueCard₇ v).ne'] at hd
    have e : d = 0 := funext fun i => by fin_cases i <;> simp <;> omega
    refine ⟨e, ?_⟩
    have := h 0 1
    simpa [e, uniformizerPow_zero₄] using this
  · rintro ⟨rfl, h⟩
    refine ⟨fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [uniformizerPow_zero₄, h]
    · simp [uniformizerPow_zero₄, det_fin_two_of]
theorem inv_torus_unipotent_mul_mem_iff (m m' : Fin 2 → ℤ) (y y' : Fv F v) :
    (tμ 2 v m * nv v y)⁻¹ * (tμ 2 v m' * nv v y') ∈ IntegralGLSubgroup v (Fin 2) ↔ m = m' ∧ ‖y' - y‖ ≤ 1 := by
  rw [torus_nv_inv_mul_torus_nv, unipotent_torus_unipotent_mem_iff, sub_eq_zero, eq_comm]
theorem iw2 (g : GLv (Fin 2) v) : ∃ m y, ∃ k ∈ IntegralGLSubgroup v (Fin 2), g = tμ 2 v m * nv v y * k := by
  obtain ⟨u, m, k, hk, hu, rfl⟩ := iwasawa_GL g
  refine ⟨m, u.val 0 1 * pw v (m 1) * pw v (-m 0), k, hk, ?_⟩
  congr 1
  have u0 := hu 0 0 le_rfl; have u1 := hu 1 1 le_rfl; have u2 := hu 1 0 (by decide)
  rw [one_apply_eq] at u0 u1; rw [one_apply_ne (by decide)] at u2
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, t_val, nv_val_eq_upperUnipotent, eta_fin_two u.val, u0, u1, u2, mul_fin_two, mul_fin_two]
  have e : pw v (m 0) * pw v (-m 0) = 1 := by rw [← uniformizerPow_add₄, add_neg_cancel, uniformizerPow_zero₄]
  have e2 : pw v (m 0) * (u.val 0 1 * pw v (m 1) * pw v (-m 0)) = u.val 0 1 * pw v (m 1) := by
    linear_combination (u.val 0 1 * pw v (m 1)) * e
  simp only [one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  rw [show (!![1, u.val 0 1; 0, 1] : Matrix (Fin 2) (Fin 2) (Fv F v)) 0 1 = u.val 0 1 from rfl, e2]
theorem torus_mul_unipotent_val (m : Fin 2 → ℤ) (y : Fv F v) :
    (tμ 2 v m * nv v y).val = !![pw v (m 0), pw v (m 0) * y; 0, pw v (m 1)] := by
  have := unipotent_torus_unipotent_val (v := v) 0 y m
  rwa [neg_zero, localUnipotent_zero, one_mul, zero_mul, sub_zero] at this
theorem torus_mul_unipotent_inv (m : Fin 2 → ℤ) (y : Fv F v) : (tμ 2 v m * nv v y)⁻¹ = nv v (-y) * tμ 2 v (-m) * nv v 0 := by
  rw [localUnipotent_zero, mul_one, _root_.mul_inv_rev, localUnipotent_neg, tμ_neg]
theorem torus_nv_inv_diagonal_entry (m : Fin 2 → ℤ) (y : Fv F v) (i : Fin 2) : ((tμ 2 v m * nv v y)⁻¹).val i i = pw v (-m i) := by
  rw [torus_mul_unipotent_inv, unipotent_torus_unipotent_val]; fin_cases i <;> simp
theorem torus_nv_diagonal_entry (m : Fin 2 → ℤ) (y : Fv F v) (i : Fin 2) : (tμ 2 v m * nv v y).val i i = pw v (m i) := by
  rw [torus_mul_unipotent_val]; fin_cases i <;> simp
theorem continuous_nv : Continuous (nv v : Fv F v → GLv (Fin 2) v) := by
  refine Units.continuous_iff.2 ⟨continuous_pi fun i => continuous_pi fun j => ?_,
    continuous_pi fun i => continuous_pi fun j => ?_⟩
  · change Continuous fun y : Fv F v => (!![1, y; 0, 1] : Matrix (Fin 2) (Fin 2) (Fv F v)) i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · change Continuous fun y : Fv F v => (!![1, -y; 0, 1] : Matrix (Fin 2) (Fin 2) (Fv F v)) i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
theorem continuous_torus_mul_unipotent (m : Fin 2 → ℤ) : Continuous fun y : Fv F v => tμ 2 v m * nv v y :=
  continuous_const.mul continuous_nv
theorem exists_entries_inv_entries_bound_of_isCompact {C : Set (GLv (Fin 2) v)} (hC : IsCompact C) :
    ∃ R, ∀ g ∈ C, ∀ i j, ‖g.val i j‖ ≤ R ∧ ‖(g⁻¹).val i j‖ ≤ R := by
  let f : GLv (Fin 2) v → ℝ := fun g => ∑ i, ∑ j, (‖g.val i j‖ + ‖(g⁻¹).val i j‖)
  have c1 : ∀ i j, Continuous fun g : GLv (Fin 2) v => g.val i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (Fv F v))))
  have c2 : ∀ i j, Continuous fun g : GLv (Fin 2) v => (g⁻¹).val i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp (Units.continuous_coe_inv (M := Matrix (Fin 2) (Fin 2) (Fv F v))))
  have fc : Continuous f := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (c1 i j).norm.add (c2 i j).norm
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn fc.continuousOn
  refine ⟨R, fun g hg i j => ?_⟩
  have h1 : ‖g.val i j‖ + ‖(g⁻¹).val i j‖ ≤ f g :=
    (Finset.single_le_sum (f := fun j => ‖g.val i j‖ + ‖(g⁻¹).val i j‖) (fun j _ => by positivity)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, (‖g.val i j‖ + ‖(g⁻¹).val i j‖))
        (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i))
  have h2 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hR g hg))
  exact ⟨by linarith [norm_nonneg ((g⁻¹).val i j)], by linarith [norm_nonneg (g.val i j)]⟩
theorem fin_m {X : Type} [Zero X] {φ : GLv (Fin 2) v → X} (hc : HasCompactSupport φ) :
    ∃ M : Finset (Fin 2 → ℤ), ∀ m ∉ M, ∀ y, φ (tμ 2 v m * nv v y) = 0 := by
  obtain ⟨R, hR⟩ := exists_entries_inv_entries_bound_of_isCompact hc
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R (one_lt_residueCard₇ v)
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N, fun m hm y => ?_⟩
  by_contra h0
  have hs := hR _ (subset_tsupport _ h0)
  refine hm (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
  have a := (hs i i).1; have b := (hs i i).2
  rw [torus_nv_diagonal_entry, norm_uniformizerPow₂] at a; rw [torus_nv_inv_diagonal_entry, norm_uniformizerPow₂, neg_neg] at b
  have a' : qv v ^ (-m i) < qv v ^ (N : ℤ) := by rw [zpow_natCast]; linarith
  have b' : qv v ^ (m i) < qv v ^ (N : ℤ) := by rw [zpow_natCast]; linarith
  rw [zpow_lt_zpow_iff_right₀ (one_lt_residueCard₇ v)] at a' b'
  constructor <;> omega
theorem cs_y {X : Type} [Zero X] {φ : GLv (Fin 2) v → X} (hc : HasCompactSupport φ) (m : Fin 2 → ℤ) :
    HasCompactSupport fun y => φ (tμ 2 v m * nv v y) := by
  obtain ⟨R, hR⟩ := exists_entries_inv_entries_bound_of_isCompact hc
  refine HasCompactSupport.intro (isCompact_closedBall 0 (R * qv v ^ m 0)) fun y hy => ?_
  by_contra h0
  have a := (hR _ (subset_tsupport _ h0) 0 1).1
  rw [torus_mul_unipotent_val] at a
  simp only [of_apply, cons_val', cons_val_one, head_cons, cons_val_zero, empty_val', cons_val_fin_one,
    head_fin_const, norm_mul, norm_uniformizerPow₂] at a
  refine hy (mem_closedBall_zero_iff.2 ?_)
  have q := zpow_pos (residueCard_pos₃ v) (m 0)
  rw [_root_.zpow_neg, inv_mul_le_iff₀ q] at a
  linarith [mul_comm R (qv v ^ m 0)]
theorem int_y {φ : GLv (Fin 2) v → ℂ} (hc : HasCompactSupport φ) (h : Continuous φ) (m : Fin 2 → ℤ) :
    Integrable (fun y => φ (tμ 2 v m * nv v y)) (localFieldHaar v) :=
  (h.comp (continuous_torus_mul_unipotent m)).integrable_of_hasCompactSupport (cs_y hc m)
end QuaternionJacquetLanglands.S3
end
end
section
open MeasureTheory Filter Matrix Topology
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.S3
open SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem vol_ball' (c : Fv F v) : localFieldHaar v {y | ‖y - c‖ ≤ 1} = 1 := by
  have := measure_preimage_add (localFieldHaar v) (-c) {y : Fv F v | ‖y‖ ≤ 1}
  rw [localVolume_unitBall] at this
  rw [show {y : Fv F v | ‖y - c‖ ≤ 1} = (fun h => -c + h) ⁻¹' {y | ‖y‖ ≤ 1} by
    ext y; simp [neg_add_eq_sub], this]
theorem vol_ball (c : Fv F v) : (localFieldHaar v).real {y | ‖y - c‖ ≤ 1} = 1 := by
  rw [Measure.real, vol_ball']; rfl
theorem meas_ball' (c : Fv F v) : MeasurableSet {y : Fv F v | ‖y - c‖ ≤ 1} :=
  (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
theorem mem_coset {m m' : Fin 2 → ℤ} {y y' : Fv F v} {k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) :
    (tμ 2 v m * nv v y)⁻¹ * (tμ 2 v m' * nv v y' * k) ∈ IntegralGLSubgroup v (Fin 2) ↔ m = m' ∧ ‖y' - y‖ ≤ 1 := by
  rw [← inv_torus_unipotent_mul_mem_iff, ← mul_assoc]
  exact ⟨fun h => by simpa using mul_mem h (inv_mem hk), fun h => mul_mem h hk⟩
theorem integral_eq_sum_integral_iwasawa (μ : Measure (GLv (Fin 2) v)) [μ.IsHaarMeasure] (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1)
    {φ : GLv (Fin 2) v → ℂ} (hK : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin 2), φ (g * k) = φ g) (hc : HasCompactSupport φ)
    (M : Finset (Fin 2 → ℤ)) (hM : ∀ m ∉ M, ∀ y, φ (tμ 2 v m * nv v y) = 0) :
    ∫ g, φ g ∂μ = ∑ m ∈ M, ∫ y, φ (tμ 2 v m * nv v y) ∂localFieldHaar v := by
  classical
  obtain ⟨T, hT⟩ := HeckeIntegralRelation.int_fin integralGLSubgroup_open μ h1 hK hc
  have e1 : ∫ g, φ g ∂μ = ∑ t ∈ T, φ t := by simpa using hT ℂ (fun _ => 1) (fun _ _ _ => rfl)
  have e2 : ∀ g, φ g = ∑ t ∈ T, φ t * (if g⁻¹ * t ∈ IntegralGLSubgroup v (Fin 2) then 1 else 0) := fun g => by
    have := hT ℂ (fun h => if g⁻¹ * h ∈ IntegralGLSubgroup v (Fin 2) then (1 : ℂ) else 0) fun h k hk => by
      simp only [← mul_assoc]
      exact if_congr ⟨fun h' => by simpa [mul_assoc] using mul_mem h' (inv_mem hk), fun h' => mul_mem h' hk⟩ rfl rfl
    simp only [smul_eq_mul] at this
    rw [← this]
    have hS : MeasurableSet {h | g⁻¹ * h ∈ IntegralGLSubgroup v (Fin 2)} :=
      integralGLSubgroup_open.measurableSet.preimage (continuous_const.mul continuous_id).measurable
    rw [integral_congr_ae (g := {h | g⁻¹ * h ∈ IntegralGLSubgroup v (Fin 2)}.indicator fun _ => φ g) (ae_of_all _ fun h => by
      by_cases e : g⁻¹ * h ∈ IntegralGLSubgroup v (Fin 2)
      · simp only [if_pos e, mul_one, Set.indicator_of_mem (show h ∈ {h | g⁻¹ * h ∈ IntegralGLSubgroup v (Fin 2)} from e)]
        rw [← hK g _ e, mul_inv_cancel_left]
      · simp only [if_neg e, mul_zero, Set.indicator_of_notMem (show h ∉ {h | g⁻¹ * h ∈ IntegralGLSubgroup v (Fin 2)} from e)]),
      integral_indicator_const _ hS, Measure.real,
      show {h | g⁻¹ * h ∈ IntegralGLSubgroup v (Fin 2)} = (fun h => g⁻¹ * h) ⁻¹' (IntegralGLSubgroup v (Fin 2) : Set _) from rfl,
      measure_preimage_mul, h1]
    simp
  choose mt yt kt hkt ht using fun t : GLv (Fin 2) v => iw2 t
  have e3 : ∀ m y, φ (tμ 2 v m * nv v y) = ∑ t ∈ T, φ t *
      (if m = mt t then {y | ‖y - yt t‖ ≤ 1}.indicator (fun _ => (1 : ℂ)) y else 0) := fun m y => by
    rw [e2]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    have key : (tμ 2 v m * nv v y)⁻¹ * t ∈ IntegralGLSubgroup v (Fin 2) ↔ m = mt t ∧ ‖yt t - y‖ ≤ 1 := by
      have := mem_coset (m := m) (y := y) (m' := mt t) (y' := yt t) (hkt t)
      rwa [← ht t] at this
    by_cases e : m = mt t
    · by_cases e' : ‖yt t - y‖ ≤ 1
      · rw [if_pos (key.2 ⟨e, e'⟩), if_pos e, Set.indicator_of_mem (by rwa [Set.mem_setOf_eq, norm_sub_rev])]
      · rw [if_neg fun h => e' (key.1 h).2, if_pos e, Set.indicator_of_notMem (by rwa [Set.mem_setOf_eq, norm_sub_rev])]
    · rw [if_neg fun h => e (key.1 h).1, if_neg e]
  have e4 : ∀ m, ∫ y, φ (tμ 2 v m * nv v y) ∂localFieldHaar v = ∑ t ∈ T, φ t * (if m = mt t then 1 else 0) := fun m => by
    simp_rw [e3 m]
    rw [integral_finset_sum _ fun t _ => ?_]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [integral_const_mul]
      by_cases e : m = mt t
      · simp only [if_pos e, integral_indicator_const _ (meas_ball' _), vol_ball, one_smul]
      · simp [e]
    · refine Integrable.const_mul ?_ _
      by_cases e : m = mt t
      · simp only [if_pos e]
        exact (integrable_indicator_iff (meas_ball' _)).2 (integrableOn_const (by rw [vol_ball']; simp))
      · simp [e]
  simp_rw [e4]
  rw [Finset.sum_comm, e1]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq']
  split_ifs with h
  · simp
  · have := hM _ h (yt t)
    rw [← hK _ _ (hkt t), ← ht t] at this
    simp [this]
end QuaternionJacquetLanglands.S3
end
end
section
open scoped Classical
open MeasureTheory Filter Matrix Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
noncomputable section
namespace QuaternionJacquetLanglands.SatakeParameterBound₂
open SymplecticTransfer S3
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

abbrev e10 : Fin 2 → ℤ := ![1, 0]
abbrev e01 : Fin 2 → ℤ := ![0, 1]
abbrev e11 : Fin 2 → ℤ := ![1, 1]
abbrev tt (v : Pl F) : GLv (Fin 2) v := tμ 2 v e10
abbrev centralUniformizerMatrix (v : Pl F) : GLv (Fin 2) v := tμ 2 v e11
def localWeylElement (v : Pl F) : GLv (Fin 2) v := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩
theorem weylElement_val : (localWeylElement v).val = !![0, 1; 1, 0] := rfl
theorem sw_inv_val_eq_antidiagonal : ((localWeylElement v)⁻¹).val = !![0, 1; 1, 0] := rfl
theorem weylElement_mem_integralGL2 : localWeylElement v ∈ IntegralGLSubgroup v (Fin 2) := mem_integralGL_iff_norm_det.2 ⟨fun i j => by
  rw [weylElement_val]; fin_cases i <;> fin_cases j <;> simp, by simp [weylElement_val, det_fin_two_of]⟩
theorem sw_conj_tt : localWeylElement v * tt v * (localWeylElement v)⁻¹ = tμ 2 v e01 := Units.ext (by
  rw [Units.val_mul, Units.val_mul, weylElement_val, sw_inv_val_eq_antidiagonal, t_val, t_val, mul_fin_two, mul_fin_two]
  simp)
theorem localUnipotent_mem_integralGL2 {y : Fv F v} (h : ‖y‖ ≤ 1) : nv v y ∈ IntegralGLSubgroup v (Fin 2) := mem_integralGL_iff_norm_det.2 ⟨fun i j => by
  rw [nv_val_eq_upperUnipotent]; fin_cases i <;> fin_cases j <;> simp [h], by simp [nv_val_eq_upperUnipotent, det_fin_two_of]⟩
theorem biInv_dcf {G : Type} [Group G] (U : Subgroup G) (t : G) : BiInv U (doubleCosetIndicator₄ U t) := fun k hk x => by
  constructor <;> refine if_congr ⟨fun ⟨a, ha, b, hb, e⟩ => ?_, fun ⟨a, ha, b, hb, e⟩ => ?_⟩ rfl rfl
  · exact ⟨k⁻¹ * a, U.mul_mem (U.inv_mem hk) ha, b, hb, by rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e]; simp⟩
  · exact ⟨k * a, U.mul_mem hk ha, b, hb, by rw [e]; simp [mul_assoc]⟩
  · exact ⟨a, ha, b * k⁻¹, U.mul_mem hb (U.inv_mem hk), by rw [← mul_assoc, ← e]; simp⟩
  · exact ⟨a, ha, b * k, U.mul_mem hb hk, by rw [e]; simp [mul_assoc]⟩
theorem sp_dcf_integral (t : GLv (Fin 2) v) : IsSphericalTestFunction v (doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) t) := by
  refine ⟨⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, ?_⟩, biInv_dcf _ t⟩
  · have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ IntegralGLSubgroup v (Fin 2) :=
      (continuous_const_mul x⁻¹).continuousAt.eventually_mem (integralGLSubgroup_open.mem_nhds (by simp))
    filter_upwards [this] with y hy
    rw [← (biInv_dcf _ t _ hy x).2]; simp
  · refine HasCompactSupport.intro ((integralGLSubgroup_compact.prod integralGLSubgroup_compact).image
      (f := fun p : GLv (Fin 2) v × GLv (Fin 2) v => p.1 * t * p.2)
      ((continuous_fst.mul continuous_const).mul continuous_snd)) fun x hx =>
        if_neg fun ⟨a, ha, b, hb, e⟩ => hx ⟨(a, b), ⟨ha, hb⟩, e.symm⟩
theorem tt_val : (tt v).val = !![S3.pw v 1, 0; 0, 1] := by rw [t_val]; simp only [cons_val_zero, cons_val_one, uniformizerPow_zero₄]
theorem tt_int : IsIntegralMatrix₃ v (tt v).val := fun i j => by
  have h1 : ‖S3.pw v (1 : ℤ)‖ ≤ 1 := by rw [norm_uniformizerPow₂]; exact zpow_q_le_one.2 (by norm_num)
  rw [tt_val]; fin_cases i <;> fin_cases j
  exacts [h1, by simp, by simp, by simp]
theorem tt_det : ‖(tt v).val.det‖ = (qv v)⁻¹ := by
  rw [tt_val, det_fin_two_of, mul_zero, sub_zero, mul_one, norm_uniformizerPow₂, _root_.zpow_neg_one]
theorem integral_and_norm_det_of_mem_doubleCoset {g a b : GLv (Fin 2) v} (ha : a ∈ IntegralGLSubgroup v (Fin 2)) (hb : b ∈ IntegralGLSubgroup v (Fin 2)) (e : g = a * tt v * b) :
    IsIntegralMatrix₃ v g.val ∧ ‖g.val.det‖ = (qv v)⁻¹ := by
  obtain ⟨a1, a2⟩ := mem_integralGL_iff_norm_det.1 ha
  obtain ⟨b1, b2⟩ := mem_integralGL_iff_norm_det.1 hb
  subst e
  refine ⟨by rw [Units.val_mul, Units.val_mul]; exact (a1.mul tt_int).mul b1, ?_⟩
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, a2, b2, tt_det, one_mul, mul_one]
theorem torus_unipotent_mem_hecke_doubleCoset_iff (m : Fin 2 → ℤ) (y : Fv F v) :
    (∃ a ∈ IntegralGLSubgroup v (Fin 2), ∃ b ∈ IntegralGLSubgroup v (Fin 2), tμ 2 v m * nv v y = a * tt v * b) ↔
      (m = e10 ∧ ‖y‖ ≤ qv v) ∨ (m = e01 ∧ ‖y‖ ≤ 1) := by
  have q0 := residueCard_pos₃ v
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    obtain ⟨hi, hd⟩ := integral_and_norm_det_of_mem_doubleCoset ha hb e
    rw [torus_mul_unipotent_val] at hi hd
    have h0 := hi 0 0; have h1 := hi 1 1; have h2 := hi 0 1
    simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one, cons_val_one,
      head_cons, head_fin_const] at h0 h1 h2
    rw [norm_uniformizerPow₂, zpow_q_le_one] at h0 h1
    rw [det_fin_two_of, mul_zero, sub_zero, norm_mul, norm_uniformizerPow₂, norm_uniformizerPow₂, ← zpow_add₀ (residueCard_ne_zero₄ v),
      ← _root_.zpow_neg_one, zpow_right_inj₀ q0 (one_lt_residueCard₇ v).ne'] at hd
    rw [norm_mul, norm_uniformizerPow₂] at h2
    have c : (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
    rcases c with ⟨c0, c1⟩ | ⟨c0, c1⟩
    · left
      refine ⟨funext fun i => by fin_cases i <;> simp [c0, c1], ?_⟩
      rw [c0, _root_.zpow_neg_one, inv_mul_le_iff₀ q0, mul_one] at h2
      exact h2
    · right
      refine ⟨funext fun i => by fin_cases i <;> simp [c0, c1], ?_⟩
      rw [c0] at h2
      simpa using h2
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · refine ⟨nv v (S3.pw v 1 * y), localUnipotent_mem_integralGL2 ?_, 1, one_mem _, ?_⟩
      · rw [norm_mul, norm_uniformizerPow₂, _root_.zpow_neg_one, inv_mul_le_iff₀ (residueCard_pos₃ v), mul_one]; exact h
      · refine Units.ext ?_
        rw [mul_one, torus_mul_unipotent_val, Units.val_mul, nv_val_eq_upperUnipotent, tt_val, mul_fin_two]
        simp only [cons_val_zero, cons_val_one, uniformizerPow_zero₄]
        congr 1; simp [mul_comm]
    · exact ⟨localWeylElement v, weylElement_mem_integralGL2, (localWeylElement v)⁻¹ * nv v y, mul_mem (inv_mem weylElement_mem_integralGL2) (localUnipotent_mem_integralGL2 h), by rw [← sw_conj_tt]; group⟩
theorem centralUniformizer_val : (centralUniformizerMatrix v).val = S3.pw v 1 • (1 : Matrix (Fin 2) (Fin 2) (Fv F v)) := by
  rw [t_val]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem centralUniformizer_comm (a : GLv (Fin 2) v) : a * centralUniformizerMatrix v = centralUniformizerMatrix v * a := Units.ext (by
  rw [Units.val_mul, Units.val_mul, centralUniformizer_val, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
theorem torus_unipotent_mem_central_doubleCoset_iff (m : Fin 2 → ℤ) (y : Fv F v) :
    (∃ a ∈ IntegralGLSubgroup v (Fin 2), ∃ b ∈ IntegralGLSubgroup v (Fin 2), tμ 2 v m * nv v y = a * centralUniformizerMatrix v * b) ↔ m = e11 ∧ ‖y‖ ≤ 1 := by
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    have := (inv_torus_unipotent_mul_mem_iff (v := v) e11 m 0 y).1 (by
      rw [e, localUnipotent_zero, mul_one, centralUniformizer_comm, mul_assoc, inv_mul_cancel_left]; exact mul_mem ha hb)
    simpa [eq_comm] using this
  · rintro ⟨rfl, h⟩
    exact ⟨1, one_mem _, nv v y, localUnipotent_mem_integralGL2 h, by simp⟩
theorem ib (k : ℤ) : ∫ y, (if ‖y‖ ≤ qv v ^ k then (1 : ℂ) else 0) ∂localFieldHaar v = (qv v ^ k : ℝ) := by
  have ms : MeasurableSet {y : Fv F v | ‖y‖ ≤ qv v ^ k} := (isClosed_le continuous_norm continuous_const).measurableSet
  have e : (fun y : Fv F v => if ‖y‖ ≤ qv v ^ k then (1 : ℂ) else 0) =
      {y : Fv F v | ‖y‖ ≤ qv v ^ k}.indicator fun _ => (1 : ℂ) := by
    ext y; simp [Set.indicator_apply]
  rw [e, integral_indicator_const _ ms, Measure.real, localVolume_ball,
    ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) k).le]
  simp
theorem e10_ne_e01 : e10 ≠ e01 := fun h => by simpa using congrFun h 0
theorem x_T (m : Fin 2 → ℤ) (y : Fv F v) : doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (tt v) (tμ 2 v m * nv v y) =
    (if m = e10 ∧ ‖y‖ ≤ qv v then 1 else 0) + (if m = e01 ∧ ‖y‖ ≤ 1 then 1 else 0) := by
  have := torus_unipotent_mem_hecke_doubleCoset_iff m y
  unfold doubleCosetIndicator₄
  by_cases h1 : m = e10 ∧ ‖y‖ ≤ qv v
  · have h2 : ¬ (m = e01 ∧ ‖y‖ ≤ 1) := fun h => e10_ne_e01 (h1.1.symm.trans h.1)
    rw [if_pos (this.2 (.inl h1)), if_pos h1, if_neg h2, add_zero]
  · by_cases h2 : m = e01 ∧ ‖y‖ ≤ 1
    · rw [if_pos (this.2 (.inr h2)), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (fun h => (this.1 h).elim h1 h2), if_neg h1, if_neg h2, add_zero]
theorem x_Z (m : Fin 2 → ℤ) (y : Fv F v) : doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (centralUniformizerMatrix v) (tμ 2 v m * nv v y) =
    if m = e11 ∧ ‖y‖ ≤ 1 then 1 else 0 := by
  unfold doubleCosetIndicator₄
  exact if_congr (torus_unipotent_mem_central_doubleCoset_iff m y) rfl rfl
theorem int_T (m : Fin 2 → ℤ) : ∫ y, doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (tt v) (tμ 2 v m * nv v y) ∂localFieldHaar v =
    (if m = e10 then (qv v : ℂ) else 0) + if m = e01 then 1 else 0 := by
  simp only [x_T]
  by_cases h1 : m = e10
  · have := ib (v := v) 1
    simp only [zpow_one] at this
    simp [h1, e10_ne_e01, this]
  · by_cases h2 : m = e01
    · have := ib (v := v) 0
      simp only [zpow_zero] at this
      subst h2
      simp only [e10_ne_e01.symm, false_and, if_false, zero_add, true_and, if_true, this, Complex.ofReal_one]
    · simp [h1, h2]
theorem int_Z (m : Fin 2 → ℤ) : ∫ y, doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (centralUniformizerMatrix v) (tμ 2 v m * nv v y) ∂localFieldHaar v =
    if m = e11 then 1 else 0 := by
  simp only [x_Z]
  by_cases h1 : m = e11
  · have := ib (v := v) 0
    simp only [zpow_zero] at this
    subst h1
    simp only [true_and, if_true, this, Complex.ofReal_one]
  · simp [h1]
theorem localSatakeTransform_eq_integral (x : GLv (Fin 2) v → ℂ) (m : Fin 2 → ℤ) : LocalSatakeTransform v x m =
    (qv v : ℂ) ^ (-((m 0 : ℂ) - m 1) / 2) * ∫ y, x (tμ 2 v m * nv v y) ∂localFieldHaar v := rfl
theorem c_neg : (qv v : ℂ) ^ (-(((e10 0 : ℤ) : ℂ) - ((e10 1 : ℤ) : ℂ)) / 2) * (qv v : ℂ) = (√(qv v) : ℝ) := by
  have q0 := residueCard_pos₃ v
  have e : (-(((e10 0 : ℤ) : ℂ) - ((e10 1 : ℤ) : ℂ)) / 2) = ((-(1 / 2) : ℝ) : ℂ) := by simp; ring
  rw [e, ← Complex.ofReal_cpow q0.le, ← Complex.ofReal_mul, Real.rpow_neg q0.le, ← Real.sqrt_eq_rpow]
  congr 1
  have := Real.mul_self_sqrt q0.le
  have s0 := Real.sqrt_pos.2 q0
  field_simp
  nlinarith
theorem c_pos : (qv v : ℂ) ^ (-(((e01 0 : ℤ) : ℂ) - ((e01 1 : ℤ) : ℂ)) / 2) = (√(qv v) : ℝ) := by
  have q0 := residueCard_pos₃ v
  have e : (-(((e01 0 : ℤ) : ℂ) - ((e01 1 : ℤ) : ℂ)) / 2) = (((1 / 2) : ℝ) : ℂ) := by simp
  rw [e, ← Complex.ofReal_cpow q0.le, ← Real.sqrt_eq_rpow]
theorem satake_dcf_tt (m : Fin 2 → ℤ) : LocalSatakeTransform v (doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (tt v)) m =
    (if m = e10 then ((√(qv v) : ℝ) : ℂ) else 0) + if m = e01 then ((√(qv v) : ℝ) : ℂ) else 0 := by
  rw [localSatakeTransform_eq_integral, int_T]
  by_cases h1 : m = e10
  · subst h1
    simp only [if_true, if_neg e10_ne_e01, add_zero]
    exact c_neg (v := v)
  · by_cases h2 : m = e01
    · subst h2
      simp only [if_true, if_neg e10_ne_e01.symm, zero_add, mul_one]
      exact c_pos (v := v)
    · simp [h1, h2]
theorem satake_dcf_zz (m : Fin 2 → ℤ) : LocalSatakeTransform v (doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (centralUniformizerMatrix v)) m = if m = e11 then 1 else 0 := by
  rw [localSatakeTransform_eq_integral, int_Z]
  by_cases h1 : m = e11
  · subst h1
    simp
  · simp [h1]
theorem sum_T (α : Fin 2 → ℂ) : ∑ᶠ m, LocalSatakeTransform v (doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (tt v)) m * ∏ i, α i ^ m i =
    (√(qv v) : ℝ) * (α 0 + α 1) := by
  rw [finsum_eq_sum_of_support_subset (s := {e10, e01}) _ fun m hm => by
    by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact hm (by show LocalSatakeTransform v _ m * _ = 0; rw [satake_dcf_tt]; simp [h.1, h.2])]
  rw [Finset.sum_pair e10_ne_e01, satake_dcf_tt, satake_dcf_tt]
  simp [e10_ne_e01, e10_ne_e01.symm, Fin.prod_univ_two]
  ring
theorem sum_Z (α : Fin 2 → ℂ) : ∑ᶠ m, LocalSatakeTransform v (doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (centralUniformizerMatrix v)) m * ∏ i, α i ^ m i = α 0 * α 1 := by
  rw [finsum_eq_sum_of_support_subset (s := {e11}) _ fun m hm => by
    by_contra h
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h
    exact hm (by show LocalSatakeTransform v _ m * _ = 0; rw [satake_dcf_zz]; simp [h])]
  rw [Finset.sum_singleton, satake_dcf_zz]
  simp [Fin.prod_univ_two]
theorem vol_T (μ : Measure (GLv (Fin 2) v)) [μ.IsHaarMeasure] (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1) :
    ∫ g, doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (tt v) g ∂μ = (qv v : ℂ) + 1 := by
  have hs := sp_dcf_integral (tt v)
  rw [integral_eq_sum_integral_iwasawa μ h1 (fun g k hk => (hs.2 k hk g).2) hs.1.2 {e10, e01} fun m hm y => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [x_T]; simp [hm.1, hm.2]]
  rw [Finset.sum_pair e10_ne_e01, int_T, int_T]
  simp [e10_ne_e01, e10_ne_e01.symm]
theorem vol_Z (μ : Measure (GLv (Fin 2) v)) [μ.IsHaarMeasure] (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1) :
    ∫ g, doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (centralUniformizerMatrix v) g ∂μ = 1 := by
  have hs := sp_dcf_integral (centralUniformizerMatrix v)
  rw [integral_eq_sum_integral_iwasawa μ h1 (fun g k hk => (hs.2 k hk g).2) hs.1.2 {e11} fun m hm y => by
    simp only [Finset.mem_singleton] at hm
    rw [x_Z]; simp [hm]]
  rw [Finset.sum_singleton, int_Z]
  simp
end QuaternionJacquetLanglands.SatakeParameterBound₂
end
end
section
open scoped Classical ComplexConjugate
open MeasureTheory Filter Matrix Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
noncomputable section
namespace QuaternionJacquetLanglands.SatakeParameterBound₂
open SymplecticTransfer S3
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem fin_lem {a b : ℂ} {q : ℝ} (hq : 1 < q) (h1 : ‖a * b‖ = 1) (h2 : conj (a + b) * (a * b) = a + b)
    (h3 : ‖a + b‖ * √q < q + 1) : ‖a‖ ^ 2 < q ∧ ‖b‖ ^ 2 < q := by
  set r := ‖a‖ with hr
  set t := ‖b‖ with ht
  have rt : r * t = 1 := by rw [hr, ht, ← norm_mul, h1]
  have r0 : 0 ≤ r := norm_nonneg _
  have t0 : 0 ≤ t := norm_nonneg _
  have rp : 0 < r := lt_of_le_of_ne r0 fun h => by rw [← h] at rt; simp at rt
  have tp : 0 < t := lt_of_le_of_ne t0 fun h => by rw [← h] at rt; simp at rt
  by_cases h : r = 1
  · have : t = 1 := by rw [h, one_mul] at rt; exact rt
    rw [h, this]; constructor <;> simpa using hq
  have ca : conj a * a = (r : ℂ) ^ 2 := Complex.conj_mul' a
  have cb : conj b * b = (t : ℂ) ^ 2 := Complex.conj_mul' b
  have rtc : (r : ℂ) * t = 1 := by exact_mod_cast rt
  have e : ((r : ℂ) ^ 2 - 1) * b = (1 - (t : ℂ) ^ 2) * a := by
    rw [map_add] at h2
    linear_combination h2 - b * ca - a * cb
  have rc : ((r : ℂ) ^ 2 - 1) ≠ 0 := fun h' => h (by
    have : r ^ 2 = 1 := by
      have : ((r ^ 2 : ℝ) : ℂ) = 1 := by push_cast; linear_combination h'
      exact_mod_cast this
    nlinarith)
  have ab : a = (r : ℂ) ^ 2 * b := by
    have : ((r : ℂ) ^ 2 - 1) * (a - (r : ℂ) ^ 2 * b) = 0 := by
      linear_combination (-(r : ℂ) ^ 2) * e + a * ((r : ℂ) * t + 1) * rtc
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' rc
    · linear_combination h'
  have n : ‖a + b‖ = r + t := by
    have : a + b = ((r ^ 2 + 1 : ℝ) : ℂ) * b := by rw [ab]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← ht]
    nlinarith
  rw [n] at h3
  set s := √q with hs
  have s2 : s * s = q := Real.mul_self_sqrt (by linarith)
  have s1 : 1 < s := by
    rw [hs]; exact Real.lt_sqrt_of_sq_lt (by simpa using hq)
  have pos : 0 < (s - r) * (s - t) := by nlinarith
  have : r < s ∧ t < s := by
    rcases mul_pos_iff.1 pos with ⟨x, y⟩ | ⟨x, y⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso; nlinarith
  constructor <;> nlinarith [this.1, this.2]
section rep
variable (ρ : Rp (GLv (Fin 2) v))
theorem pm (a b : GLv (Fin 2) v) (y : ρ.Y) : ρ.π (a * b) y = ρ.π a (ρ.π b y) := by simp [map_mul]
theorem pi1 (a : GLv (Fin 2) v) (y : ρ.Y) : ρ.π a⁻¹ (ρ.π a y) = y := by
  rw [← pm, inv_mul_cancel, map_one]; rfl
def LocalVectorStabilizer (y : ρ.Y) : Subgroup (GLv (Fin 2) v) where
  carrier := {g | ρ.π g y = y}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [pm, hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    exact pi1 ρ a y
variable {ρ}
theorem tt_pow_eq_torus (n : ℕ) : (tt v) ^ n = tμ 2 v ![(n : ℤ), 0] := by
  induction n with
  | zero => 
    refine Units.ext ?_
    rw [t_val]; simp [uniformizerPow_zero₄, one_fin_two]
  | succ n ih =>
    rw [pow_succ, ih, ← tμ_add]
    congr 1
    ext i; fin_cases i <;> simp
theorem nT (n : ℤ) (y : Fv F v) : tμ 2 v ![n, 0] * nv v y = nv v (S3.pw v n * y) * tμ 2 v ![n, 0] := Units.ext (by
  rw [torus_mul_unipotent_val, Units.val_mul, nv_val_eq_upperUnipotent, t_val, mul_fin_two]
  simp only [cons_val_zero, cons_val_one, uniformizerPow_zero₄]
  congr 1; simp [mul_comm])
theorem weyl_conj_unipotent_val (x : Fv F v) : (localWeylElement v * nv v x * (localWeylElement v)⁻¹).val = !![1, 0; x, 1] := by
  rw [Units.val_mul, Units.val_mul, weylElement_val, sw_inv_val_eq_antidiagonal, nv_val_eq_upperUnipotent, mul_fin_two, mul_fin_two]
  simp
theorem sl_mat {k : Type} [Field k] {a b c d : k} (hc : c ≠ 0) (hd : a * d - b * c = 1) :
    !![a, b; c, d] = !![1, (a - 1) / c; 0, 1] * !![1, 0; c, 1] * !![1, (d - 1) / c; 0, 1] := by
  have p1 : (a - 1) / c * c = a - 1 := div_mul_cancel₀ _ hc
  have r1 : (d - 1) / c * c = d - 1 := div_mul_cancel₀ _ hc
  generalize (a - 1) / c = p at *
  generalize (d - 1) / c = r at *
  rw [mul_fin_two, mul_fin_two]
  simp only [one_mul, mul_one, mul_zero, add_zero, zero_add]
  ext i j; fin_cases i <;> fin_cases j
  · show a = 1 + p * c
    linear_combination -p1
  · show b = (1 + p * c) * r + p
    refine mul_right_cancel₀ hc ?_
    linear_combination -hd - a * r1 - (r * c + 1) * p1
  · rfl
  · show d = c * r + 1
    linear_combination -r1
theorem sl_dec {g : GLv (Fin 2) v} (hd : g.val.det = 1) (hc : g.val 1 0 ≠ 0) :
    g = nv v ((g.val 0 0 - 1) / g.val 1 0) * (localWeylElement v * nv v (g.val 1 0) * (localWeylElement v)⁻¹) * nv v ((g.val 1 1 - 1) / g.val 1 0) := by
  refine Units.ext ?_
  rw [det_fin_two] at hd
  rw [Units.val_mul, Units.val_mul, weyl_conj_unipotent_val, nv_val_eq_upperUnipotent, nv_val_eq_upperUnipotent, ← sl_mat hc hd]
  exact eta_fin_two g.val
theorem fixed {y : ρ.Y} (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y) {A : ℂ} (hz : ρ.π (tt v) y = A • y)
    {h : GLv (Fin 2) v} (hd : h.val.det = 1) : ρ.π h y = y := by
  have ev : ∀ n : ℕ, ρ.π ((tt v) ^ n) y = A ^ n • y := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pm, hz, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have hn : ∀ x, nv v x ∈ LocalVectorStabilizer ρ y := fun x => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (one_lt_residueCard₇ v)
    have hk : ‖S3.pw v n * x‖ ≤ 1 := by
      rw [norm_mul, norm_uniformizerPow₂, _root_.zpow_neg, zpow_natCast, inv_mul_le_iff₀ (pow_pos (residueCard_pos₃ v) n), mul_one]
      exact hn.le
    have e : nv v x = ((tt v) ^ n)⁻¹ * nv v (S3.pw v n * x) * (tt v) ^ n := by
      rw [tt_pow_eq_torus, mul_assoc, ← nT, inv_mul_cancel_left]
    show ρ.π _ y = y
    rw [e, pm, pm, ev, map_smul, map_smul, hy _ (localUnipotent_mem_integralGL2 hk), ← map_smul, ← ev, pi1]
  have hs : localWeylElement v ∈ LocalVectorStabilizer ρ y := hy _ weylElement_mem_integralGL2
  have hl : ∀ x, localWeylElement v * nv v x * (localWeylElement v)⁻¹ ∈ LocalVectorStabilizer ρ y := fun x => mul_mem (mul_mem hs (hn x)) (inv_mem hs)
  have key : ∀ g : GLv (Fin 2) v, g.val.det = 1 → g.val 1 0 ≠ 0 → g ∈ LocalVectorStabilizer ρ y := fun g d c => by
    rw [sl_dec d c]; exact mul_mem (mul_mem (hn _) (hl _)) (hn _)
  show h ∈ LocalVectorStabilizer ρ y
  by_cases hc : h.val 1 0 = 0
  · have h0 : h.val 0 0 ≠ 0 := fun e => by
      rw [det_fin_two, e, hc] at hd; simp at hd
    have := key (localWeylElement v * nv v 1 * (localWeylElement v)⁻¹ * h) (by
      rw [Units.val_mul, det_mul, hd, weyl_conj_unipotent_val, det_fin_two_of]; simp) (by
      rw [Units.val_mul, weyl_conj_unipotent_val, mul_apply, Fin.sum_univ_two]; simp [hc, h0])
    rw [show h = (localWeylElement v * nv v 1 * (localWeylElement v)⁻¹)⁻¹ * (localWeylElement v * nv v 1 * (localWeylElement v)⁻¹ * h) by rw [inv_mul_cancel_left]]
    exact mul_mem (inv_mem (hl 1)) this
  · exact key h hd hc
def Act (μ : Measure (GLv (Fin 2) v)) (ρ : Rp (GLv (Fin 2) v)) (α : Fin 2 → ℂ) (y : ρ.Y) : Prop :=
  ∀ x, IsSphericalTestFunction v x → ∀ l : ρ.Y →ₗ[ℂ] ℂ, ∫ g, x g * l (ρ.π g y) ∂μ = (∑ᶠ m, LocalSatakeTransform v x m * ∏ i, α i ^ m i) * l y
theorem act_T {μ : Measure (GLv (Fin 2) v)} [μ.IsHaarMeasure] (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1) {α : Fin 2 → ℂ} {y : ρ.Y}
    (A : Act μ ρ α y) (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y) (l : ρ.Y →ₗ[ℂ] ℂ)
    (hl : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ∀ w, l (ρ.π k w) = l w) :
    ((qv v : ℂ) + 1) * l (ρ.π (tt v) y) = (√(qv v) : ℝ) * (α 0 + α 1) * l y := by
  have := A _ (sp_dcf_integral (tt v)) l
  rw [sum_T] at this
  have e : (fun g => doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (tt v) g * l (ρ.π g y)) =
      fun g => doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (tt v) g * l (ρ.π (tt v) y) := funext fun g => by
    by_cases h : ∃ a ∈ IntegralGLSubgroup v (Fin 2), ∃ b ∈ IntegralGLSubgroup v (Fin 2), g = a * tt v * b
    · obtain ⟨a, ha, b, hb, rfl⟩ := h
      rw [pm, pm, hy b hb, hl a ha]
    · simp [doubleCosetIndicator₄, h]
  rw [e, integral_mul_const, vol_T μ h1] at this
  exact this
theorem act_Z {μ : Measure (GLv (Fin 2) v)} [μ.IsHaarMeasure] (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1) {α : Fin 2 → ℂ} {y : ρ.Y}
    (A : Act μ ρ α y) (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y) : ρ.π (centralUniformizerMatrix v) y = (α 0 * α 1) • y := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_)
  have := A _ (sp_dcf_integral (centralUniformizerMatrix v)) l
  rw [sum_Z] at this
  have e : (fun g => doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (centralUniformizerMatrix v) g * l (ρ.π g y)) =
      fun g => doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (centralUniformizerMatrix v) g * l (ρ.π (centralUniformizerMatrix v) y) := funext fun g => by
    by_cases h : ∃ a ∈ IntegralGLSubgroup v (Fin 2), ∃ b ∈ IntegralGLSubgroup v (Fin 2), g = a * centralUniformizerMatrix v * b
    · obtain ⟨a, ha, b, hb, rfl⟩ := h
      rw [centralUniformizer_comm, mul_assoc, pm, pm, hy b hb, hy a ha]
    · simp [doubleCosetIndicator₄, h]
  rw [e, integral_mul_const, vol_Z μ h1, one_mul] at this
  rw [map_sub, this, map_smul, smul_eq_mul, sub_self]
section ip
variable (ip : ρ.Y →ₗ⋆[ℂ] ρ.Y →ₗ[ℂ] ℂ)
theorem invariant_form_apply_right (hi : ∀ g x y, ip (ρ.π g x) (ρ.π g y) = ip x y) (a : GLv (Fin 2) v) (x w : ρ.Y) :
    ip x (ρ.π a w) = ip (ρ.π a⁻¹ x) w := by
  rw [← hi a⁻¹ x, pi1]
theorem tt_inv : (tt v)⁻¹ = (centralUniformizerMatrix v)⁻¹ * tμ 2 v e01 := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [mul_assoc, ← tμ_add, show e01 + e10 = e11 by ext i; fin_cases i <;> simp, inv_mul_cancel]
theorem satakeParameter_norm_bound {μ : Measure (GLv (Fin 2) v)} [μ.IsHaarMeasure] (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1) {α : Fin 2 → ℂ} {y : ρ.Y}
    (A : Act μ ρ α y) (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y) (y0 : y ≠ 0)
    (hp : ∀ x, x ≠ 0 → 0 < (ip x x).re) (hs : ∀ x y, ip y x = conj (ip x y))
    (hi : ∀ g x y, ip (ρ.π g x) (ρ.π g y) = ip x y)
    (hno : ¬ ∀ h : GLv (Fin 2) v, h.val.det = 1 → ρ.π h y = y) :
    ‖α 0 * α 1‖ = 1 ∧ ∀ i, ‖α i‖ ^ 2 < qv v := by
  have hc := act_Z h1 A hy
  set c := α 0 * α 1 with hcd
  set N := ip y y with hN
  have Nr : conj N = N := (hs y y).symm
  have N0 : N ≠ 0 := fun e => by have := hp y y0; rw [← hN, e] at this; simp at this
  have cc : conj c * c = 1 := by
    have := hi (centralUniformizerMatrix v) y y
    rw [hc] at this
    simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at this
    have e : (conj c * c - 1) * N = 0 := by linear_combination this
    rcases mul_eq_zero.1 e with e | e
    · linear_combination e
    · exact absurd e N0
  have cn : ‖c‖ = 1 := by
    rw [Complex.conj_mul'] at cc
    have : ‖c‖ ^ 2 = 1 := by exact_mod_cast cc
    nlinarith [norm_nonneg c]
  set z := ρ.π (tt v) y with hz
  set H := ip y z with hH
  have eq1 : ((qv v : ℂ) + 1) * H = (√(qv v) : ℝ) * (α 0 + α 1) * N :=
    act_T h1 A hy (ip y) fun k hk w => by rw [invariant_form_apply_right ip hi, hy _ (inv_mem hk)]
  have eq2 : conj H = conj c * H := by
    rw [← hs y z]
    have e1 : ip z y = ip y (ρ.π (tt v)⁻¹ y) := by rw [invariant_form_apply_right ip hi, inv_inv]
    have e2 : ρ.π (tt v)⁻¹ y = ρ.π (centralUniformizerMatrix v)⁻¹ (ρ.π (localWeylElement v) z) := by
      rw [tt_inv, ← sw_conj_tt, hz]
      conv_rhs => rw [← hy _ (inv_mem weylElement_mem_integralGL2)]
      simp only [map_mul, Module.End.mul_apply]
    rw [e1, e2, invariant_form_apply_right ip hi, inv_inv, hc, invariant_form_apply_right ip hi]
    simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [hy _ (inv_mem weylElement_mem_integralGL2)]
  set a := H / N with ha
  have hHa : H = a * N := by rw [ha]; field_simp
  have hzz : ip z z = N := hi _ y y
  have conjH : conj H = conj a * N := by rw [hHa, map_mul, Nr]
  have lt1 : ‖a‖ < 1 := by
    by_cases hw : z - a • y = 0
    · have hz' : ρ.π (tt v) y = a • y := sub_eq_zero.1 hw
      exact absurd (fun h hd => fixed hy hz' hd) hno
    · have e : ip (z - a • y) (z - a • y) = N * (1 - conj a * a) := by
        simp only [map_sub, LinearMap.sub_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [hzz, ← hN, ← hH, hs y z, ← hH, conjH, hHa]
        ring
      have := hp _ hw
      obtain ⟨n, hn⟩ : ∃ n : ℝ, N = n := ⟨N.re, (Complex.conj_eq_iff_re.1 Nr).symm⟩
      have np : 0 < n := by have := hp y y0; rwa [← hN, hn, Complex.ofReal_re] at this
      rw [e, Complex.conj_mul', hn, show (n : ℂ) * (1 - (‖a‖ : ℂ) ^ 2) = ((n * (1 - ‖a‖ ^ 2) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re] at this
      have := (pos_iff_pos_of_mul_pos this).1 np
      nlinarith [norm_nonneg a]
  set s := α 0 + α 1 with hsd
  have q0 := residueCard_pos₃ v
  have hq : (((√(qv v) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 q0).ne'
  have sa : ((√(qv v) : ℝ) : ℂ) * s = ((qv v : ℂ) + 1) * a := by
    refine mul_right_cancel₀ N0 ?_
    rw [mul_assoc ((qv v : ℂ) + 1), ← hHa]
    exact eq1.symm
  have hn : ‖s‖ * √(qv v) < qv v + 1 := by
    have := congrArg norm sa
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    have e : ‖(qv v : ℂ) + 1‖ = qv v + 1 := by
      rw [show (qv v : ℂ) + 1 = ((qv v + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [e] at this
    nlinarith
  have hs2 : conj s * c = s := by
    have ca : conj a = conj c * a := by
      have : (conj a - conj c * a) * N = 0 := by rw [sub_mul, ← conjH, eq2, hHa]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h N0
    have cs := congrArg conj sa
    simp only [map_mul, Complex.conj_ofReal, map_add, map_one] at cs
    refine mul_left_cancel₀ hq ?_
    rw [← mul_assoc, cs, sa, ca]
    linear_combination ((qv v : ℂ) + 1) * a * cc
  have := fin_lem (one_lt_residueCard₇ v) (by rw [← hcd, cn]) (by rw [← hcd, ← hsd]; exact hs2) hn
  exact ⟨cn, fun i => by fin_cases i; exacts [this.1, this.2]⟩
end ip
end rep
end QuaternionJacquetLanglands.SatakeParameterBound₂
end
end
section
open scoped Classical
open MeasureTheory Filter Matrix Topology
open SimpleTraceFormula (cv BiInv)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (tμ IntegralGLSubgroup qv unif)
open QuaternionJacquetLanglands.S3 (nv_val_eq_upperUnipotent localUnipotent_add localUnipotent_zero localUnipotent_neg continuous_nv iw2)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.ConstantTermVanishing₂
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
abbrev hv (v : Pl F) : Measure (Fv F v) := SymplecticTransfer.normalizedAddHaar _ {y | ‖y‖ ≤ 1}
instance : BorelSpace (Fv F v) := ⟨rfl⟩
theorem hv_isAddHaarMeasure_and_unitBall : (hv v).IsAddHaarMeasure ∧ hv v {y | ‖y‖ ≤ 1} = 1 :=
  SymplecticTransfer.normalizedAddHaar_spec (SymplecticTransfer.isCompact_int v) subset_rfl
    ⟨0, by rw [(SymplecticTransfer.isOpen_int v).interior_eq]; simp⟩
instance : (hv v).IsAddHaarMeasure := hv_isAddHaarMeasure_and_unitBall.1
theorem integral_unit_mul_hv (l : (Fv F v)ˣ) (hl : ‖l.val‖ = 1) (g : Fv F v → ℂ) : ∫ z, g (l.val * z) ∂hv v = ∫ z, g z ∂hv v := by
  let e : Fv F v ≃+ Fv F v :=
    { toFun := fun z => l.val * z
      invFun := fun z => l⁻¹.val * z
      left_inv := fun z => Units.inv_mul_cancel_left l z
      right_inv := fun z => Units.mul_inv_cancel_left l z
      map_add' := mul_add _ }
  have ec : Continuous e := continuous_const.mul continuous_id
  have es : Continuous e.symm := continuous_const.mul continuous_id
  let h : Fv F v ≃ₜ Fv F v := ⟨e.toEquiv, ec, es⟩
  haveI := e.isAddHaarMeasure_map (hv v) ec es
  have hm : (hv v).map e = hv v := by
    have hB : MeasurableSet {y : Fv F v | ‖y‖ ≤ 1} := (SymplecticTransfer.isOpen_int v).measurableSet
    refine SymplecticTransfer.addHaar_unique _ _ (B := {y | ‖y‖ ≤ 1}) ?_ ?_ ?_
    · rw [Measure.map_apply ec.measurable hB]
      congr 1
      ext z
      show ‖l.val * z‖ ≤ 1 ↔ ‖z‖ ≤ 1
      rw [norm_mul, hl, one_mul]
    · rw [hv_isAddHaarMeasure_and_unitBall.2]; exact one_ne_zero
    · rw [hv_isAddHaarMeasure_and_unitBall.2]; exact ENNReal.one_ne_top
  have := h.measurableEmbedding.integral_map (μ := hv v) g
  rw [show ((hv v).map h) = hv v from hm] at this
  exact this.symm
abbrev dv (t : Fin 2 → (Fv F v)ˣ) : GLv (Fin 2) v := SymplecticTransfer.dg t
theorem localDiagonal_val₂ (t : Fin 2 → (Fv F v)ˣ) : (dv t).val = !![(t 0).val, 0; 0, (t 1).val] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dv, SymplecticTransfer.dg]
theorem localDiagonal_mul₂ (t t' : Fin 2 → (Fv F v)ˣ) : dv t * dv t' = dv (t * t') := Units.ext (by
  rw [Units.val_mul, localDiagonal_val₂, localDiagonal_val₂, localDiagonal_val₂, mul_fin_two]; simp)
theorem nv_mul_dv (c : Fv F v) (t : Fin 2 → (Fv F v)ˣ) :
    nv v c * dv t = dv t * nv v (c * (t 1).val * (t 0)⁻¹.val) := Units.ext (by
  rw [Units.val_mul, Units.val_mul, nv_val_eq_upperUnipotent, nv_val_eq_upperUnipotent, localDiagonal_val₂, mul_fin_two, mul_fin_two]
  have : (t 0).val * (c * (t 1).val * ((t 0).val)⁻¹) = c * (t 1).val := by
    have := (t 0).ne_zero
    field_simp
  simp [this])
theorem dv_mul_nv (c : Fv F v) (t : Fin 2 → (Fv F v)ˣ) :
    dv t * nv v c = nv v (c * (t 0).val * (t 1)⁻¹.val) * dv t := by
  rw [nv_mul_dv]
  congr 2
  have e0 : (t 0).val * (t 0)⁻¹.val = 1 := Units.mul_inv _
  have e1 : (t 1).val * (t 1)⁻¹.val = 1 := Units.mul_inv _
  calc c = c * ((t 0).val * (t 0)⁻¹.val) * ((t 1).val * (t 1)⁻¹.val) := by rw [e0, e1]; ring
    _ = _ := by ring
theorem localDiagonal_mem_integralGL2 (t : Fin 2 → (Fv F v)ˣ) (h : ∀ i, ‖(t i).val‖ = 1) : dv t ∈ IntegralGLSubgroup v (Fin 2) := by
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [localDiagonal_val₂]; fin_cases i <;> fin_cases j <;> simp [h]
  · have : ((dv t)⁻¹ : GLv (Fin 2) v) = dv t⁻¹ := inv_eq_of_mul_eq_one_right (by
      rw [localDiagonal_mul₂, mul_inv_cancel]; exact Units.ext (by rw [localDiagonal_val₂]; ext i j; fin_cases i <;> fin_cases j <;> simp))
    rw [this, localDiagonal_val₂]
    fin_cases i <;> fin_cases j <;> simp [h]
theorem localDiagonal_inv (t : Fin 2 → (Fv F v)ˣ) : (dv t)⁻¹ = dv t⁻¹ := inv_eq_of_mul_eq_one_right (by
  rw [localDiagonal_mul₂, mul_inv_cancel]; exact Units.ext (by rw [localDiagonal_val₂]; ext i j; fin_cases i <;> fin_cases j <;> simp))
theorem vw (α' : (Fv F v)ˣ) (h : ℕ) (hα : ‖α'.val‖ = (qv v ^ h)⁻¹) (G : GLv (Fin 2) v) :
    ∃ μ₀ : Fin 2 → ℤ, ∀ Y, BiInv (IntegralGLSubgroup v (Fin 2)) Y → ∀ m : ℤ × ℤ,
      ∫ z, Y (G * dv (fun i => α' ^ dm m i) * nv v z) ∂hv v = ∫ z, Y (tμ 2 v (μ₀ + (h : ℤ) • dm m) * nv v z) ∂hv v := by
  obtain ⟨mm, y, k, hk, e⟩ := iw2 G⁻¹
  have hG : G = k⁻¹ * (nv v (-y) * dv fun i => unif v ^ (-mm i)) := by
    have e1 : G = (tμ 2 v mm * nv v y * k)⁻¹ := by rw [← e, inv_inv]
    have e2 : (tμ 2 v mm)⁻¹ = dv fun i => unif v ^ (-mm i) := by
      have : tμ 2 v mm = dv fun i => unif v ^ mm i := rfl
      rw [this, localDiagonal_inv]
      congr 1
      ext i
      simp
    rw [e1, _root_.mul_inv_rev, _root_.mul_inv_rev, e2, localUnipotent_neg]
  let ω : (Fv F v)ˣ := α' * unif v ^ (-(h : ℤ))
  have hω : ‖ω.val‖ = 1 := by
    have q0 := SymplecticTransfer.residueCard_ne_zero₄ v
    rw [Units.val_mul, norm_mul, hα, SymplecticTransfer.norm_unif_zpow, neg_neg, zpow_natCast]
    field_simp
  have hα' : α' = unif v ^ (h : ℤ) * ω := by simp [ω]
  refine ⟨-mm, fun Y hY m => ?_⟩
  let T : Fin 2 → (Fv F v)ˣ := fun i => unif v ^ (-mm i) * α' ^ dm m i
  let u : Fin 2 → (Fv F v)ˣ := fun i => ω ^ dm m i
  have hu : ∀ i, ‖(u i).val‖ = 1 := fun i => by
    simp only [u, Units.val_zpow_eq_zpow_val, norm_zpow, hω, _root_.one_zpow]
  let μ₁ : Fin 2 → ℤ := -mm + (h : ℤ) • dm m
  have hT : dv T = tμ 2 v μ₁ * dv u := by
    have : tμ 2 v μ₁ = dv fun i => unif v ^ μ₁ i := rfl
    rw [this, localDiagonal_mul₂]
    congr 1
    ext i
    simp only [T, u, μ₁, Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [hα', mul_zpow, _root_.zpow_add, _root_.zpow_mul]
    simp only [mul_assoc]
  let c := -y * (T 1).val * (T 0)⁻¹.val
  have e1 : ∀ z, Y (G * dv (fun i => α' ^ dm m i) * nv v z) = Y (dv T * nv v (c + z)) := fun z => by
    have a1 : (dv fun i => unif v ^ (-mm i)) * dv (fun i => α' ^ dm m i) = dv T := localDiagonal_mul₂ _ _
    have a3 : nv v (-y) * dv T = dv T * nv v c := nv_mul_dv (-y) T
    have a2 : G * dv (fun i => α' ^ dm m i) * nv v z = k⁻¹ * (dv T * nv v (c + z)) := by
      rw [hG, localUnipotent_add, mul_assoc k⁻¹, mul_assoc (nv v (-y)), a1, a3]
      simp only [mul_assoc]
    rw [a2, (hY _ (inv_mem hk) _).1]
  let l : (Fv F v)ˣ := u 0 * (u 1)⁻¹
  have hl : ‖l.val‖ = 1 := by
    simp only [l, Units.val_mul, norm_mul, hu 0, Units.val_inv_eq_inv_val, norm_inv, hu 1]; simp
  have e2 : ∀ z, Y (dv T * nv v z) = Y (tμ 2 v μ₁ * nv v (l.val * z)) := fun z => by
    have a4 : dv T * nv v z = tμ 2 v μ₁ * nv v (l.val * z) * dv u := by
      have : l.val * z = z * (u 0).val * (u 1)⁻¹.val := by simp only [l, Units.val_mul]; ring
      rw [hT, mul_assoc, dv_mul_nv, this, ← mul_assoc]
    rw [a4, (hY _ (localDiagonal_mem_integralGL2 u hu) _).2]
  calc ∫ z, Y (G * dv (fun i => α' ^ dm m i) * nv v z) ∂hv v = ∫ z, Y (dv T * nv v (c + z)) ∂hv v :=
        integral_congr_ae (Eventually.of_forall e1)
    _ = ∫ z, Y (dv T * nv v z) ∂hv v := integral_add_left_eq_self (fun w => Y (dv T * nv v w)) c
    _ = ∫ z, Y (tμ 2 v μ₁ * nv v (l.val * z)) ∂hv v := integral_congr_ae (Eventually.of_forall e2)
    _ = _ := integral_unit_mul_hv l hl fun w => Y (tμ 2 v μ₁ * nv v w)
section sat
variable {μ : Measure (GLv (Fin 2) v)} {h : ℕ} {x y : GLv (Fin 2) v → ℂ}
def auxiliaryTransform (c : Fin 2 → ℤ) : Module.End ℂ ((Fin 2 → ℤ) → ℂ) := LinearMap.funLeft ℂ ℂ fun m => m - c
theorem latticeShift_apply (c : Fin 2 → ℤ) (S : (Fin 2 → ℤ) → ℂ) (m : Fin 2 → ℤ) : auxiliaryTransform c S m = S (m - c) := rfl
theorem latticeShift_mul (c c' : Fin 2 → ℤ) : auxiliaryTransform c * auxiliaryTransform c' = auxiliaryTransform (c + c') :=
  LinearMap.ext fun S => funext fun m => by
    show S (m - c - c') = S (m - (c + c'))
    rw [sub_sub]
theorem latticeShift_zero : auxiliaryTransform 0 = 1 := LinearMap.ext fun S => funext fun m => by
  show S (m - 0) = S m
  rw [sub_zero]
theorem latticeShift_pow (c : Fin 2 → ℤ) (k : ℕ) : auxiliaryTransform c ^ k = auxiliaryTransform (k • c) := by
  induction k with
  | zero => simp [latticeShift_zero]
  | succ k ih => rw [pow_succ, ih, latticeShift_mul, succ_nsmul]
theorem commute_shf (c c' : Fin 2 → ℤ) : Commute (auxiliaryTransform c) (auxiliaryTransform c') := by
  show auxiliaryTransform c * auxiliaryTransform c' = auxiliaryTransform c' * auxiliaryTransform c
  rw [latticeShift_mul, latticeShift_mul, add_comm]
theorem localSatakeTransform_convolution_powerSum (hS : SatakeTransformFacts) (hμ : μ.IsHaarMeasure) (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1) (hh : 0 < h) (hx : HasPowerSumSatakeTransform v h x)
    {Y : GLv (Fin 2) v → ℂ} (hY : IsSphericalTestFunction v Y) :
    LocalSatakeTransform v (cv μ Y x) = (auxiliaryTransform ![(h : ℤ), 0] + auxiliaryTransform ![0, (h : ℤ)]) (LocalSatakeTransform v Y) := by
  funext m
  have hab : (![(h : ℤ), 0] : Fin 2 → ℤ) ≠ ![0, (h : ℤ)] := fun e => by
    have := congrFun e 0
    simp at this
    omega
  rw [(((hS F v μ hμ h1).2 x hx.1).2.1 Y hY).2 m]
  have hsub : (Function.support fun m' => LocalSatakeTransform v Y m' * LocalSatakeTransform v x (m - m')) ⊆
      (({m - ![(h : ℤ), 0], m - ![0, (h : ℤ)]} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := fun m' hm' => by
    simp only [Function.mem_support, hx.2] at hm'
    by_cases e1 : m - m' = ![(h : ℤ), 0]
    · simp [← e1]
    · by_cases e2 : m - m' = ![0, (h : ℤ)]
      · simp [← e2]
      · simp [e1, e2] at hm'
  have hne : m - ![(h : ℤ), 0] ≠ m - ![0, (h : ℤ)] := fun e => hab (sub_right_injective e)
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_pair hne, hx.2, hx.2]
  simp [latticeShift_apply, hab, hab.symm]
theorem localSatakeTransform_iteratedConvolution (hS : SatakeTransformFacts) (hμ : μ.IsHaarMeasure) (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1) (hh : 0 < h) (hx : HasPowerSumSatakeTransform v h x)
    (hy : IsSphericalTestFunction v y) (n : ℕ) : IsSphericalTestFunction v (iteratedConvolution₂ v μ y x n) ∧
      LocalSatakeTransform v (iteratedConvolution₂ v μ y x n) = ((auxiliaryTransform ![(h : ℤ), 0] + auxiliaryTransform ![0, (h : ℤ)]) ^ n) (LocalSatakeTransform v y) := by
  induction n with
  | zero => exact ⟨hy, by simp [iteratedConvolution₂]⟩
  | succ n ih =>
    have e : iteratedConvolution₂ v μ y x (n + 1) = cv μ (iteratedConvolution₂ v μ y x n) x := Function.iterate_succ_apply' _ _ _
    rw [e]
    refine ⟨(((hS F v μ hμ h1).2 x hx.1).2.1 _ ih.1).1, ?_⟩
    rw [localSatakeTransform_convolution_powerSum hS hμ h1 hh hx ih.1, ih.2, pow_succ', Module.End.mul_apply]
theorem localSatakeTransform_iterated_eq_sum_choose (hS : SatakeTransformFacts) (hμ : μ.IsHaarMeasure) (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1) (hh : 0 < h) (hx : HasPowerSumSatakeTransform v h x)
    (hy : IsSphericalTestFunction v y) (n : ℕ) (μ₀ : Fin 2 → ℤ) (m : ℤ × ℤ) :
    LocalSatakeTransform v (iteratedConvolution₂ v μ y x n) (μ₀ + (h : ℤ) • dm m) = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
      LocalSatakeTransform v y (μ₀ + (h : ℤ) • dm (m.1 - k, m.2 - ((n : ℤ) - k))) := by
  rw [(localSatakeTransform_iteratedConvolution hS hμ h1 hh hx hy n).2, (commute_shf _ _).add_pow, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [latticeShift_pow, latticeShift_pow, latticeShift_mul, Module.End.mul_apply, Module.End.natCast_apply, latticeShift_apply, Pi.smul_apply,
    nsmul_eq_mul]
  congr 2
  funext i
  fin_cases i <;> simp [dm, Nat.cast_sub hk', Matrix.vecHead, Matrix.vecTail] <;> ring
end sat
end QuaternionJacquetLanglands.ConstantTermVanishing₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.S3
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding ext GG
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem localSatakeTransform_eq_mul_integral (x : GLv (Fin 2) v → ℂ) (m : Fin 2 → ℤ) : LocalSatakeTransform v x m =
    (qv v : ℂ) ^ (-((m 0 : ℂ) - m 1) / 2) * ∫ y, x (tμ 2 v m * nv v y) ∂localFieldHaar v := rfl
theorem satake_eq_zero_of_vanishing {x : GLv (Fin 2) v → ℂ} {m : Fin 2 → ℤ} (h : ∀ y, x (tμ 2 v m * nv v y) = 0) : LocalSatakeTransform v x m = 0 := by
  simp [localSatakeTransform_eq_mul_integral, h]
theorem modulus_neg_half_eq_cpow (m : Fin 2 → ℤ) : ((δnh v m : ℝ) : ℂ) = (qv v : ℂ) ^ (-((m 0 : ℂ) - m 1) / 2) := by
  rw [δnh, Fin.prod_univ_two, ← Real.rpow_add (residueCard_pos₃ v), Complex.ofReal_cpow (residueCard_pos₃ v).le]
  congr 1; simp; ring
theorem localUnipotent_unitriangular (a : Fv F v) : UniT (nv v a) := fun i j h => by
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | simp [nv_val_eq_upperUnipotent]
theorem sph_t {y : Fin 2 → ℂ} (m : Fin 2 → ℤ) : iwasawaSphericalFunction y (tμ 2 v m) = δnh v m * ∏ i, y i ^ m i := by
  have := isPhi_iwasawaSphericalFunction (v := v) y 1 m 1 (one_mem _) UniT.one
  simpa using this
theorem sph_n {y : Fin 2 → ℂ} (a : Fv F v) : iwasawaSphericalFunction y (nv v a) = 1 := by
  have := isPhi_iwasawaSphericalFunction (v := v) y (nv v a) 0 1 (one_mem _) (localUnipotent_unitriangular a)
  have e : tμ 2 v 0 = 1 := by simp
  simpa [e, δnh] using this
theorem up_t (m : Fin 2 → ℤ) : Up (tμ 2 v m) := fun a b h => by
  simp [tμ, diagonalGL_val, diagonal_apply_ne _ h.ne']
theorem sphericalVector_torus_unipotent {y : Fin 2 → ℂ} (h0 : ∀ i, y i ≠ 0) (m : Fin 2 → ℤ) (a : Fv F v) :
    iwasawaSphericalFunction y (tμ 2 v m * nv v a) = δnh v m * ∏ i, y i ^ m i := by
  rw [iwasawaSphericalFunction_upper_mul h0 (up_t m), sph_t, sph_n, mul_one]
theorem sph_int (μ : Measure (GLv (Fin 2) v)) [μ.IsHaarMeasure] (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1)
    {x : GLv (Fin 2) v → ℂ} (hx : IsSphericalTestFunction v x) {y : Fin 2 → ℂ} (h0 : ∀ i, y i ≠ 0) :
    ∫ g, x g * iwasawaSphericalFunction y g ∂μ = ∑ᶠ m, LocalSatakeTransform v x m * ∏ i, y i ^ m i := by
  have hc : HasCompactSupport x := hx.1.2
  obtain ⟨M, hM⟩ := fin_m hc
  rw [integral_eq_sum_integral_iwasawa μ h1 (φ := fun g => x g * iwasawaSphericalFunction y g) (fun g k hk => by
      simp only [(hx.2 k hk g).2, (isPhi_iwasawaSphericalFunction y).right k hk]) hc.mul_right M
      (fun m hm a => by simp only [hM m hm a, zero_mul]),
    finsum_eq_sum_of_support_subset (s := M) _ (fun m hm => by
      by_contra h
      exact hm (by simp [satake_eq_zero_of_vanishing (hM m h)]))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [sphericalVector_torus_unipotent h0]
  rw [integral_mul_const, localSatakeTransform_eq_mul_integral, ← modulus_neg_half_eq_cpow]
  ring
theorem sph_eig (μ : Measure (GLv (Fin 2) v)) [μ.IsHaarMeasure] {x : GLv (Fin 2) v → ℂ} (hx : IsSphericalTestFunction v x)
    {y : Fin 2 → ℂ} (h0 : ∀ i, y i ≠ 0) (w : GLv (Fin 2) v) :
    ∫ g, x g * iwasawaSphericalFunction y (w * g) ∂μ = (∫ g, x g * iwasawaSphericalFunction y g ∂μ) * iwasawaSphericalFunction y w := by
  obtain ⟨u, ν, k, hk, hu, rfl⟩ := iwasawa_GL w
  have up : Up (u * tμ 2 v ν) := fun a b l => by
    have l : b < a := l
    simp [tμ, diagonalGL_val, mul_diagonal, hu a b l.le, one_apply_ne l.ne']
  rw [← integral_mul_left_eq_self _ k⁻¹, (isPhi_iwasawaSphericalFunction y).right k hk, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [(hx.2 _ (inv_mem hk) g).1, mul_inv_cancel_left, mul_assoc u, mul_assoc (tμ 2 v ν)]
  rw [← mul_assoc u, iwasawaSphericalFunction_upper_mul h0 up]
  ring
theorem act (μ : Measure (GLv (Fin 2) v)) [μ.IsHaarMeasure] (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1)
    {ρ : Rp (GLv (Fin 2) v)} {α : Fin 2 → ℂ} (h : HeckeM ρ α) {y : ρ.Y}
    (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y) {x : GLv (Fin 2) v → ℂ} (hx : IsSphericalTestFunction v x) (l : ρ.Y →ₗ[ℂ] ℂ) :
    ∫ g, x g * l (ρ.π g y) ∂μ = (∑ᶠ m, LocalSatakeTransform v x m * ∏ i, α i ^ m i) * l y := by
  have ha := RankinSelbergTheory.hecke_ne h
  obtain ⟨-, z, ⟨A, a1, a2, S, s1, s2⟩, e⟩ := h
  obtain rfl : α = fun a => (qv v : ℂ) ^ (-z a) := funext e
  let D : AD a2.rep (IntegralGLSubgroup v (Fin 2)) fun _ => 1 := ⟨fun f => by
    simpa [Subtype.ext_iff, FSmooth] using AutomorphicComparison.smooth_of_mem_parabolicInducedSpace f.1 (a1 f.2), integralGLSubgroup_compact, chr_one _⟩
  obtain ⟨f, hf, rfl⟩ : y ∈ A.map S := s1 ▸ Submodule.mem_top
  have fx : ∀ x : A, ∀ k ∈ IntegralGLSubgroup v (Fin 2), rt k (av D x).1 = (av D x).1 := fun x k hk => by
    simpa [Subtype.ext_iff] using smul_action_average D hk x
  obtain ⟨f', e1, e2⟩ : ∃ f' : A, S f' = S f ∧ ∀ k ∈ IntegralGLSubgroup v (Fin 2), rt k f'.1 = f'.1 :=
    ⟨av D ⟨f, hf⟩, map_average_eq_of_forall D (S ∘ₗ A.subtype) fun k hk => by simpa [s2 k f hf] using hy k hk, fx _⟩
  rw [← e1]
  obtain ⟨T, hT⟩ := HeckeIntegralRelation.int_fin integralGLSubgroup_open μ h1 (fun g k hk => (hx.2 k hk g).2) hx.1.2
  have rk : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin 2), rt (g * k) f'.1 = rt g f'.1 := fun g k hk => funext fun w => by
    have := congrFun (e2 k hk) (w * g)
    simpa [rt, mul_assoc] using this
  have a : ∫ g, x g * l (ρ.π g (S f')) ∂μ = ∑ t ∈ T, x t * l (S (rt t f'.1)) := by
    have := hT ℂ (fun g => l (S (rt g f'.1))) fun g k hk => by rw [rk g k hk]
    simp only [smul_eq_mul] at this
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun g => by simp only [s2 g _ f'.2])
  have b : ∑ t ∈ T, x t • rt t f'.1 = (∑ᶠ m, LocalSatakeTransform v x m * ∏ i, (fun a => (qv v : ℂ) ^ (-z a)) i ^ m i) • f'.1 := by
    funext w
    have := hT ℂ (fun g => iwasawaSphericalFunction (fun a => (qv v : ℂ) ^ (-z a)) (w * g)) fun g k hk => by
      rw [← mul_assoc, (isPhi_iwasawaSphericalFunction _).right k hk]
    simp only [smul_eq_mul] at this
    rw [sph_eig μ hx ha w, sph_int μ h1 hx ha] at this
    rw [Finset.sum_apply, Pi.smul_apply, RankinSelbergTheory.ind_fix (a1 f'.2) e2 w, smul_smul, this, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.smul_apply, rt, RankinSelbergTheory.ind_fix (a1 f'.2) e2 (w * t), smul_smul]
  rw [a, show ∑ t ∈ T, x t * l (S (rt t f'.1)) = l (S (∑ t ∈ T, x t • rt t f'.1)) by
    simp only [map_sum, map_smul, smul_eq_mul], b, map_smul, map_smul, smul_eq_mul]
end QuaternionJacquetLanglands.S3
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv cv opR)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.S3
open SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

section fubini
variable {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [LocallyCompactSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
theorem fubini_integral_integral_mul_translate {A B : E → ℂ} (cA : Continuous A) (cB : Continuous B) (sA : HasCompactSupport A)
    (sB : HasCompactSupport B) (c : E) :
    Integrable (fun z => ∫ u, A u * B (-u * c + z) ∂ν) ν ∧
    ∫ z, ∫ u, A u * B (-u * c + z) ∂ν ∂ν = (∫ u, A u ∂ν) * ∫ z, B z ∂ν := by
  let G : E × E → ℂ := fun p => A p.2 * B (-p.2 * c + p.1)
  have cG : Continuous G := (cA.comp continuous_snd).mul
    (cB.comp (((continuous_snd.neg).mul continuous_const).add continuous_fst))
  have sG : HasCompactSupport G := by
    refine HasCompactSupport.intro (K := (fun p : E × E => (p.1 + p.2 * c, p.2)) ''
      (tsupport B ×ˢ tsupport A)) ((sB.isCompact.prod sA.isCompact).image (by fun_prop)) fun p hp => ?_
    by_contra h0
    have a : A p.2 ≠ 0 := left_ne_zero_of_mul h0
    have b : B (-p.2 * c + p.1) ≠ 0 := right_ne_zero_of_mul h0
    exact hp ⟨(-p.2 * c + p.1, p.2), ⟨subset_tsupport _ b, subset_tsupport _ a⟩, by ext <;> simp⟩
  have iG : Integrable G (ν.prod ν) := cG.integrable_of_hasCompactSupport sG
  refine ⟨iG.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun z u => A u * B (-u * c + z)) iG]
  simp only [integral_const_mul, integral_add_left_eq_self (fun z => B z) (-_ * c)]
  rw [integral_mul_const]
end fubini
theorem unipotent_mul_torus₂ (b : Fv F v) (d : Fin 2 → ℤ) :
    nv v b * tμ 2 v d = tμ 2 v d * nv v (b * pw v (d 1) * pw v (-d 0)) := by
  refine Units.ext ?_
  have h := unipotent_torus_unipotent_val (v := v) (-b) 0 d
  rw [neg_neg, localUnipotent_zero, mul_one] at h
  have e : pw v (d 0) * pw v (-d 0) = 1 := by rw [← uniformizerPow_add₄, add_neg_cancel, uniformizerPow_zero₄]
  have e2 : pw v (d 0) * (b * pw v (d 1) * pw v (-d 0)) = b * pw v (d 1) := by
    linear_combination (b * pw v (d 1)) * e
  rw [h, torus_mul_unipotent_val, e2]
  simp
theorem conv_arg (m m' : Fin 2 → ℤ) (u z : Fv F v) :
    (tμ 2 v m' * nv v u)⁻¹ * (tμ 2 v m * nv v z) = tμ 2 v (m - m') *
      nv v (-u * (pw v ((m - m') 1) * pw v (-(m - m') 0)) + z) := by
  rw [torus_nv_inv_mul_torus_nv, unipotent_mul_torus₂, localUnipotent_add, mul_assoc (-u), mul_assoc]
theorem biInvariant_convolution_spherical (μ : Measure (GLv (Fin 2) v)) [μ.IsHaarMeasure] {y x : GLv (Fin 2) v → ℂ} (hy : IsSphericalTestFunction v y) (hx : IsSphericalTestFunction v x) :
    BiInv (IntegralGLSubgroup v (Fin 2)) (cv μ y x) := fun k hk g => by
  constructor
  · show ∫ h, y h * x (h⁻¹ * (k * g)) ∂μ = ∫ h, y h * x (h⁻¹ * g) ∂μ
    rw [← integral_mul_left_eq_self (fun h => y h * x (h⁻¹ * (k * g))) k]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only [(hy.2 k hk h).1, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · show ∫ h, y h * x (h⁻¹ * (g * k)) ∂μ = ∫ h, y h * x (h⁻¹ * g) ∂μ
    simp only [← mul_assoc, (hx.2 k hk _).2]
theorem sp_convolution (hO : SimpleTraceFormula.SmoothOperatorCalculus) (μ : Measure (GLv (Fin 2) v)) [μ.IsHaarMeasure] {y x : GLv (Fin 2) v → ℂ}
    (hy : IsSphericalTestFunction v y) (hx : IsSphericalTestFunction v x) : IsSphericalTestFunction v (cv μ y x) := by
  haveI : SimpleTraceFormula.LG (GLv (Fin 2) v) := SimpleTraceFormula.gl_borel
  haveI : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := SimpleTraceFormula.isTwoSidedHaarMeasure_generalLinear μ
  have := (hO (GLv (Fin 2) v) μ SimpleTraceFormula.lGrp_GLv).2 (AutomorphicRepresentationsGL.triv _) (fun ξ => by
    have e : {h : GLv (Fin 2) v | (AutomorphicRepresentationsGL.triv (GLv (Fin 2) v)).π h ξ = ξ} = Set.univ := by
      ext h; simp [AutomorphicRepresentationsGL.triv]; rfl
    exact e ▸ isOpen_univ)
  exact ⟨(this.2.2.1 y x 1 hy.1 hx.1).2.1, biInvariant_convolution_spherical μ hy hx⟩
theorem satake_convolution (μ : Measure (GLv (Fin 2) v)) [μ.IsHaarMeasure] (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1)
    {y x : GLv (Fin 2) v → ℂ} (hy : IsSphericalTestFunction v y) (hx : IsSphericalTestFunction v x) (m : Fin 2 → ℤ) :
    LocalSatakeTransform v (cv μ y x) m = ∑ᶠ m', LocalSatakeTransform v y m' * LocalSatakeTransform v x (m - m') := by
  obtain ⟨M, hM⟩ := fin_m hy.1.2
  have cy := hy.1.1.continuous; have cx := hx.1.1.continuous
  have hc1 := hy.1.2; have hc2 := hx.1.2
  let c : (Fin 2 → ℤ) → Fv F v := fun m' => pw v ((m - m') 1) * pw v (-(m - m') 0)
  have e1 : ∀ z, cv μ y x (tμ 2 v m * nv v z) = ∑ m' ∈ M, ∫ u, y (tμ 2 v m' * nv v u) *
      x (tμ 2 v (m - m') * nv v (-u * c m' + z)) ∂localFieldHaar v := fun z => by
    show ∫ h, y h * x (h⁻¹ * (tμ 2 v m * nv v z)) ∂μ = _
    rw [integral_eq_sum_integral_iwasawa μ h1 (φ := fun h => y h * x (h⁻¹ * (tμ 2 v m * nv v z))) ?_ hc1.mul_right M ?_]
    · simp only [conv_arg, c]
    · intro g k hk
      simp only [(hy.2 k hk g).2, _root_.mul_inv_rev, mul_assoc, (hx.2 _ (inv_mem hk) _).1]
    · intro m' hm u
      simp only [hM m' hm u, zero_mul]
  have F : ∀ m', Integrable (fun z => ∫ u, y (tμ 2 v m' * nv v u) *
      x (tμ 2 v (m - m') * nv v (-u * c m' + z)) ∂localFieldHaar v) (localFieldHaar v) ∧
      ∫ z, ∫ u, y (tμ 2 v m' * nv v u) * x (tμ 2 v (m - m') * nv v (-u * c m' + z)) ∂localFieldHaar v ∂localFieldHaar v =
        (∫ u, y (tμ 2 v m' * nv v u) ∂localFieldHaar v) * ∫ z, x (tμ 2 v (m - m') * nv v z) ∂localFieldHaar v := fun m' =>
    fubini_integral_integral_mul_translate (localFieldHaar v) (A := fun u => y (tμ 2 v m' * nv v u)) (B := fun w => x (tμ 2 v (m - m') * nv v w))
      (cy.comp (continuous_torus_mul_unipotent m')) (cx.comp (continuous_torus_mul_unipotent (m - m'))) (cs_y hc1 m') (cs_y hc2 (m - m')) (c m')
  have e2 : ∫ z, cv μ y x (tμ 2 v m * nv v z) ∂localFieldHaar v = ∑ m' ∈ M, (∫ u, y (tμ 2 v m' * nv v u) ∂localFieldHaar v) *
      ∫ z, x (tμ 2 v (m - m') * nv v z) ∂localFieldHaar v := by
    simp only [e1]
    rw [integral_finsetSum _ fun m' _ => (F m').1]
    exact Finset.sum_congr rfl fun m' _ => (F m').2
  rw [localSatakeTransform_eq_mul_integral, e2, finsum_eq_sum_of_support_subset (s := M) _ (fun m' hm => by
      by_contra h
      exact hm (by simp [satake_eq_zero_of_vanishing (hM m' h)])), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [localSatakeTransform_eq_mul_integral, localSatakeTransform_eq_mul_integral]
  have e : (qv v : ℂ) ^ (-((m 0 : ℂ) - m 1) / 2) = (qv v : ℂ) ^ (-((m' 0 : ℂ) - m' 1) / 2) *
      (qv v : ℂ) ^ (-(((m - m') 0 : ℤ) - ((m - m') 1 : ℤ) : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v))]
    congr 1; simp; ring
  rw [e]; ring
end QuaternionJacquetLanglands.S3
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv cv opR doubleCosetIndicator₄)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.S3
open SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

def LocalDoubleCoset (v : Pl F) (t : GLv (Fin 2) v) : Set (GLv (Fin 2) v) :=
  {x | ∃ a ∈ IntegralGLSubgroup v (Fin 2), ∃ b ∈ IntegralGLSubgroup v (Fin 2), x = a * t * b}
theorem doubleCosetFunction_eq_indicator (t x : GLv (Fin 2) v) : doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) t x = (LocalDoubleCoset v t).indicator (fun _ => (1 : ℂ)) x := by
  by_cases h : x ∈ LocalDoubleCoset v t
  · rw [Set.indicator_of_mem h]; exact if_pos h
  · rw [Set.indicator_of_notMem h]; exact if_neg h
theorem mul_mem_localDoubleCoset_iff_left {t x k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : k * x ∈ LocalDoubleCoset v t ↔ x ∈ LocalDoubleCoset v t :=
  ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨k⁻¹ * a, mul_mem (inv_mem hk) ha, b, hb, by
      rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e, inv_mul_cancel_left]⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨k * a, mul_mem hk ha, b, hb, by rw [e]; simp only [mul_assoc]⟩⟩
theorem mul_mem_localDoubleCoset_iff_right {t x k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : x * k ∈ LocalDoubleCoset v t ↔ x ∈ LocalDoubleCoset v t :=
  ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k⁻¹, mul_mem hb (inv_mem hk), by
      rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k, mul_mem hb hk, by rw [e]; simp only [mul_assoc]⟩⟩
theorem dcf_integral_sp (t : GLv (Fin 2) v) : IsSphericalTestFunction v (doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) t) := by
  have ii : ∀ {x x' : GLv (Fin 2) v}, (x ∈ LocalDoubleCoset v t ↔ x' ∈ LocalDoubleCoset v t) →
      doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) t x = doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) t x' := fun {x x'} h => by
    rw [doubleCosetFunction_eq_indicator, doubleCosetFunction_eq_indicator]
    by_cases e : x' ∈ LocalDoubleCoset v t
    · rw [Set.indicator_of_mem e, Set.indicator_of_mem (h.2 e)]
    · rw [Set.indicator_of_notMem e, Set.indicator_of_notMem (fun a => e (h.1 a))]
  have bi : BiInv (IntegralGLSubgroup v (Fin 2)) (doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) t) := fun k hk x => ⟨ii (mul_mem_localDoubleCoset_iff_left hk), ii (mul_mem_localDoubleCoset_iff_right hk)⟩
  refine ⟨⟨HeckeIntegralRelation.lc_of_K integralGLSubgroup_open fun g k hk => (bi k hk g).2, ?_⟩, bi⟩
  have c : IsCompact (LocalDoubleCoset v t) := by
    have := ((integralGLSubgroup_compact (v := v) (ι := Fin 2)).prod (integralGLSubgroup_compact (v := v) (ι := Fin 2))).image
      (f := fun p : GLv (Fin 2) v × GLv (Fin 2) v => p.1 * t * p.2)
      ((continuous_fst.mul continuous_const).mul continuous_snd)
    convert this using 1
    ext x
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  exact HasCompactSupport.intro c fun x hx => by rw [doubleCosetFunction_eq_indicator, Set.indicator_of_notMem hx]
theorem satake_smul₂ (c : ℂ) (x : GLv (Fin 2) v → ℂ) (m : Fin 2 → ℤ) : LocalSatakeTransform v (c • x) m = c * LocalSatakeTransform v x m := by
  simp only [localSatakeTransform_eq_mul_integral, Pi.smul_apply, smul_eq_mul, integral_const_mul]; ring
theorem satake_sub {a b : GLv (Fin 2) v → ℂ} (ha : IsSphericalTestFunction v a) (hb : IsSphericalTestFunction v b) (m : Fin 2 → ℤ) :
    LocalSatakeTransform v (a - b) m = LocalSatakeTransform v a m - LocalSatakeTransform v b m := by
  simp only [localSatakeTransform_eq_mul_integral, Pi.sub_apply]
  rw [integral_sub (int_y ha.1.2 ha.1.1.continuous m) (int_y hb.1.2 hb.1.1.continuous m)]; ring
theorem spherical_smul₂ (c : ℂ) {a : GLv (Fin 2) v → ℂ} (ha : IsSphericalTestFunction v a) : IsSphericalTestFunction v (c • a) :=
  ⟨⟨ha.1.1.comp (c • ·), ha.1.2.smul_left⟩, fun k hk x => by
    simp only [Pi.smul_apply, (ha.2 k hk x).1, (ha.2 k hk x).2, and_self]⟩
theorem spherical_sub {a b : GLv (Fin 2) v → ℂ} (ha : IsSphericalTestFunction v a) (hb : IsSphericalTestFunction v b) : IsSphericalTestFunction v (a - b) :=
  ⟨⟨ha.1.1.sub hb.1.1, ha.1.2.sub hb.1.2⟩, fun k hk x => by
    simp only [Pi.sub_apply, (ha.2 k hk x).1, (ha.2 k hk x).2, (hb.2 k hk x).1, (hb.2 k hk x).2, and_self]⟩
theorem unipotent_mem_integralGL2_of_norm_le {y : Fv F v} (h : ‖y‖ ≤ 1) : nv v y ∈ IntegralGLSubgroup v (Fin 2) := by
  have := (unipotent_torus_unipotent_mem_iff (v := v) 0 y 0).2 ⟨rfl, by simpa using h⟩
  simpa [localUnipotent_zero] using this
theorem localSatakeTransform_of_ball_indicator {x : GLv (Fin 2) v → ℂ} {m : Fin 2 → ℤ} {k : ℤ}
    (h : ∀ y, x (tμ 2 v m * nv v y) = {y : Fv F v | ‖y‖ ≤ qv v ^ k}.indicator (fun _ => (1 : ℂ)) y) :
    LocalSatakeTransform v x m = (qv v : ℂ) ^ (-((m 0 : ℂ) - m 1) / 2) * ((qv v ^ k : ℝ) : ℂ) := by
  simp only [localSatakeTransform_eq_mul_integral, h]
  rw [integral_indicator_const _ (meas_ball _), Measure.real, localVolume_ball,
    ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) k).le]
  simp
theorem central {c : Fin 2 → ℤ} (h : c 0 = c 1) (a : GLv (Fin 2) v) : a * tμ 2 v c = tμ 2 v c * a := by
  have e : (tμ 2 v c).val = pw v (c 0) • (1 : Matrix (Fin 2) (Fin 2) (Fv F v)) := by
    rw [t_val, ← h]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, e, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
theorem mem_central_localDoubleCoset_iff {c m : Fin 2 → ℤ} (h : c 0 = c 1) (y : Fv F v) :
    tμ 2 v m * nv v y ∈ LocalDoubleCoset v (tμ 2 v c) ↔ m = c ∧ ‖y‖ ≤ 1 := by
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    have := (inv_torus_unipotent_mul_mem_iff (v := v) c m 0 y).1 (by
      rw [localUnipotent_zero, mul_one, e, central h a, mul_assoc, inv_mul_cancel_left]
      exact mul_mem ha hb)
    exact ⟨this.1.symm, by simpa using this.2⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨1, one_mem _, nv v y, unipotent_mem_integralGL2_of_norm_le hy, by simp⟩
theorem localSatakeTransform_central_indicator {c : Fin 2 → ℤ} (h : c 0 = c 1) (m : Fin 2 → ℤ) :
    LocalSatakeTransform v (doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (tμ 2 v c)) m = if m = c then 1 else 0 := by
  by_cases e : m = c
  · subst e
    rw [if_pos rfl, localSatakeTransform_of_ball_indicator (k := 0) fun y => ?_]
    · simp [h]
    · rw [doubleCosetFunction_eq_indicator]
      simp only [Set.indicator, mem_central_localDoubleCoset_iff h, true_and, zpow_zero, Set.mem_ofPred_eq]
  · rw [if_neg e]
    exact satake_eq_zero_of_vanishing fun y => by
      rw [doubleCosetFunction_eq_indicator, Set.indicator_of_notMem fun hy => e ((mem_central_localDoubleCoset_iff h y).1 hy).1]
end QuaternionJacquetLanglands.S3
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv cv opR doubleCosetIndicator₄)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.S3
open SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

abbrev t1 (v : Pl F) : GLv (Fin 2) v := tμ 2 v ![1, 0]
theorem intM_and_norm_det_of_mem_DC {g : GLv (Fin 2) v} (h : g ∈ LocalDoubleCoset v (t1 v)) : IsIntegralMatrix₃ v g.val ∧ ‖g.val.det‖ = (qv v)⁻¹ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  have p1 : ‖pw v 1‖ ≤ 1 := by rw [norm_uniformizerPow₂]; exact zpow_q_le_one.2 (by norm_num)
  have p0 : ‖pw v 0‖ ≤ 1 := by rw [norm_uniformizerPow₂]; exact zpow_q_le_one.2 le_rfl
  have it : IsIntegralMatrix₃ v (t1 v).val := fun i j => by
    rw [t_val]
    fin_cases i <;> fin_cases j
    · exact p1
    · simp
    · simp
    · exact p0
  refine ⟨by rw [Units.val_mul, Units.val_mul]; exact ((mem_integralGLSubgroup.1 ha).1.mul it).mul (mem_integralGLSubgroup.1 hb).1, ?_⟩
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, norm_det_K ha, norm_det_K hb, norm_det_tμ]
  simp [Fin.sum_univ_two]
theorem mem_T {m : Fin 2 → ℤ} {y : Fv F v} (h : tμ 2 v m * nv v y ∈ LocalDoubleCoset v (t1 v)) :
    (m = ![1, 0] ∧ ‖y‖ ≤ qv v ^ (1 : ℤ)) ∨ (m = ![0, 1] ∧ ‖y‖ ≤ qv v ^ (0 : ℤ)) := by
  obtain ⟨hi, hd⟩ := intM_and_norm_det_of_mem_DC h
  rw [torus_mul_unipotent_val] at hi hd
  have h0 := hi 0 0; have h1 := hi 1 1; have h2 := hi 0 1
  simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one, cons_val_one,
    head_cons, head_fin_const, norm_mul, norm_uniformizerPow₂] at h0 h1 h2
  rw [zpow_q_le_one] at h0 h1
  rw [det_fin_two_of, mul_zero, sub_zero, norm_mul, norm_uniformizerPow₂, norm_uniformizerPow₂, ← zpow_add₀ (residueCard_ne_zero₄ v),
    ← _root_.zpow_neg_one, zpow_right_inj₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne'] at hd
  have q := zpow_pos (residueCard_pos₃ v) (m 0)
  rw [_root_.zpow_neg, inv_mul_le_iff₀ q, mul_one] at h2
  have e0 : m 0 = 1 ∨ m 0 = 0 := by omega
  rcases e0 with e | e
  · left
    refine ⟨funext fun i => ?_, by rwa [e] at h2⟩
    fin_cases i <;> simp <;> omega
  · right
    refine ⟨funext fun i => ?_, by rwa [e] at h2⟩
    fin_cases i <;> simp <;> omega
theorem torus_one_zero_mem_localDoubleCoset {y : Fv F v} (h : ‖y‖ ≤ qv v ^ (1 : ℤ)) : tμ 2 v ![1, 0] * nv v y ∈ LocalDoubleCoset v (t1 v) := by
  have c := unipotent_mul_torus₂ (pw v 1 * y) (![1, 0] : Fin 2 → ℤ)
  have e : pw v 1 * pw v (-1) = 1 := by rw [← uniformizerPow_add₄, add_neg_cancel, uniformizerPow_zero₄]
  have e2 : pw v 1 * y * pw v ((![1, 0] : Fin 2 → ℤ) 1) * pw v (-(![1, 0] : Fin 2 → ℤ) 0) = y := by
    simp only [cons_val_one, head_cons, cons_val_zero, uniformizerPow_zero₄]
    linear_combination y * e
  rw [e2] at c
  refine ⟨nv v (pw v 1 * y), unipotent_mem_integralGL2_of_norm_le ?_, 1, one_mem _, by rw [mul_one, c]⟩
  rw [norm_mul, norm_uniformizerPow₂, _root_.zpow_neg, inv_mul_le_iff₀ (zpow_pos (residueCard_pos₃ v) 1), mul_one]
  exact h
theorem torus_zero_one_mem_localDoubleCoset {y : Fv F v} (h : ‖y‖ ≤ qv v ^ (0 : ℤ)) : tμ 2 v ![0, 1] * nv v y ∈ LocalDoubleCoset v (t1 v) := by
  have c := tμ_perm (v := v) (Equiv.swap (0 : Fin 2) 1) ![1, 0]
  have e : (![1, 0] : Fin 2 → ℤ) ∘ Equiv.swap (0 : Fin 2) 1 = ![0, 1] := funext fun i => by
    fin_cases i <;> simp
  rw [e] at c
  refine ⟨_, inv_mem (permGL_mem (Equiv.swap (0 : Fin 2) 1)), permGL _ (Equiv.swap (0 : Fin 2) 1) * nv v y,
    mul_mem (permGL_mem _) (unipotent_mem_integralGL2_of_norm_le (by simpa using h)), ?_⟩
  rw [← c]; simp only [mul_assoc]
theorem vec_one_zero_ne_vec_zero_one : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := fun h => by simpa using congrFun h 0
def X1 (v : Pl F) : GLv (Fin 2) v → ℂ := ((qv v : ℂ) ^ (-(1 / 2) : ℂ)) • doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (t1 v)
theorem spherical_normalizedHeckeFunction : IsSphericalTestFunction v (X1 v) := spherical_smul₂ _ (dcf_integral_sp _)
theorem localSatakeTransform_normalizedHeckeFunction (m : Fin 2 → ℤ) : LocalSatakeTransform v (X1 v) m = (if m = ![1, 0] then 1 else 0) + if m = ![0, 1] then 1 else 0 := by
  have qc : (qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v)
  rw [X1, satake_smul₂]
  by_cases a : m = ![1, 0]
  · subst a
    have : ∀ y : Fv F v, doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (t1 v) (tμ 2 v ![1, 0] * nv v y) =
        {y : Fv F v | ‖y‖ ≤ qv v ^ (1 : ℤ)}.indicator (fun _ => (1 : ℂ)) y := fun y => by
      rw [doubleCosetFunction_eq_indicator]
      by_cases e : ‖y‖ ≤ qv v ^ (1 : ℤ)
      · rw [Set.indicator_of_mem (torus_one_zero_mem_localDoubleCoset e), Set.indicator_of_mem (show y ∈ {y : Fv F v | ‖y‖ ≤ qv v ^ (1 : ℤ)} from e)]
      · rw [Set.indicator_of_notMem (show y ∉ {y : Fv F v | ‖y‖ ≤ qv v ^ (1 : ℤ)} from e), Set.indicator_of_notMem fun h => ?_]
        rcases mem_T h with h | h
        · exact e h.2
        · exact vec_one_zero_ne_vec_zero_one h.1
    rw [localSatakeTransform_of_ball_indicator this, if_pos rfl, if_neg vec_one_zero_ne_vec_zero_one, add_zero]
    simp only [cons_val_zero, cons_val_one, head_cons, Int.cast_one, Int.cast_zero, sub_zero, zpow_one]
    nth_rw 3 [← Complex.cpow_one (qv v : ℂ)]
    rw [← Complex.cpow_add _ _ qc, ← Complex.cpow_add _ _ qc]
    norm_num
  · by_cases b : m = ![0, 1]
    · subst b
      have : ∀ y : Fv F v, doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (t1 v) (tμ 2 v ![0, 1] * nv v y) =
          {y : Fv F v | ‖y‖ ≤ qv v ^ (0 : ℤ)}.indicator (fun _ => (1 : ℂ)) y := fun y => by
        rw [doubleCosetFunction_eq_indicator]
        by_cases e : ‖y‖ ≤ qv v ^ (0 : ℤ)
        · rw [Set.indicator_of_mem (torus_zero_one_mem_localDoubleCoset e), Set.indicator_of_mem (show y ∈ {y : Fv F v | ‖y‖ ≤ qv v ^ (0 : ℤ)} from e)]
        · rw [Set.indicator_of_notMem (show y ∉ {y : Fv F v | ‖y‖ ≤ qv v ^ (0 : ℤ)} from e), Set.indicator_of_notMem fun h => ?_]
          rcases mem_T h with h | h
          · exact vec_one_zero_ne_vec_zero_one h.1.symm
          · exact e h.2
      rw [localSatakeTransform_of_ball_indicator this, if_neg a, if_pos rfl, zero_add]
      simp only [cons_val_zero, cons_val_one, head_cons, Int.cast_one, Int.cast_zero, zero_sub, zpow_zero,
        Complex.ofReal_one, mul_one]
      rw [← Complex.cpow_add _ _ qc]
      norm_num
    · rw [if_neg a, if_neg b, add_zero, satake_eq_zero_of_vanishing fun y => ?_, mul_zero]
      rw [doubleCosetFunction_eq_indicator, Set.indicator_of_notMem fun h => ?_]
      rcases mem_T h with h | h
      · exact a h.1
      · exact b h.1
end QuaternionJacquetLanglands.S3
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv cv opR doubleCosetIndicator₄)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.S3
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

def P (n : ℕ) (m : Fin 2 → ℤ) : ℂ := (if m = ![(n : ℤ), 0] then 1 else 0) + if m = ![0, (n : ℤ)] then 1 else 0
def SatakePreimageFamily (μ : Measure (GLv (Fin 2) v)) : ℕ → GLv (Fin 2) v → ℂ
  | 0 => (2 : ℂ) • doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (tμ 2 v ![0, 0])
  | 1 => X1 v
  | n + 2 => cv μ (X1 v) (SatakePreimageFamily μ (n + 1)) - cv μ (doubleCosetIndicator₄ (IntegralGLSubgroup v (Fin 2)) (tμ 2 v ![1, 1])) (SatakePreimageFamily μ n)
theorem fs1 (a : Fin 2 → ℤ) (f : (Fin 2 → ℤ) → ℂ) : ∑ᶠ m', (if m' = a then (1 : ℂ) else 0) * f m' = f a := by
  rw [finsum_eq_single _ a fun x hx => by simp [hx]]; simp
theorem fs2 {a b : Fin 2 → ℤ} (h : a ≠ b) (f : (Fin 2 → ℤ) → ℂ) :
    ∑ᶠ m', ((if m' = a then (1 : ℂ) else 0) + if m' = b then 1 else 0) * f m' = f a + f b := by
  rw [finsum_eq_sum_of_support_subset (s := {a, b}) _ (fun x hx => by
    by_contra c
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at c
    exact hx (by simp [c.1, c.2])), Finset.sum_pair h]
  simp [h, h.symm]
theorem sub_vec (m : Fin 2 → ℤ) (a b c d : ℤ) :
    (if m - ![a, b] = ![c, d] then (1 : ℂ) else 0) = if m = ![a + c, b + d] then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  rw [sub_eq_iff_eq_add']
  have : (![a, b] : Fin 2 → ℤ) + ![c, d] = ![a + c, b + d] := funext fun i => by fin_cases i <;> simp
  rw [this]
theorem satakePreimageFamily_spec (hO : SimpleTraceFormula.SmoothOperatorCalculus) (μ : Measure (GLv (Fin 2) v)) [μ.IsHaarMeasure] (h1 : μ (IntegralGLSubgroup v (Fin 2)) = 1) (n : ℕ) :
    IsSphericalTestFunction v (SatakePreimageFamily μ n) ∧ ∀ m, LocalSatakeTransform v (SatakePreimageFamily μ n) m = P n m := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨spherical_smul₂ _ (dcf_integral_sp _), fun m => ?_⟩
    rw [SatakePreimageFamily, satake_smul₂, localSatakeTransform_central_indicator rfl, P]
    simp only [Nat.cast_zero]
    split_ifs <;> norm_num
  | one => exact ⟨spherical_normalizedHeckeFunction, fun m => by rw [SatakePreimageFamily, localSatakeTransform_normalizedHeckeFunction, P]; simp⟩
  | more n i0 i1 =>
    have a := sp_convolution hO μ spherical_normalizedHeckeFunction i1.1
    have b := sp_convolution hO μ (dcf_integral_sp (tμ 2 v ![1, 1])) i0.1
    refine ⟨spherical_sub a b, fun m => ?_⟩
    rw [SatakePreimageFamily, satake_sub a b, satake_convolution μ h1 spherical_normalizedHeckeFunction i1.1, satake_convolution μ h1 (dcf_integral_sp _) i0.1]
    simp only [localSatakeTransform_normalizedHeckeFunction, localSatakeTransform_central_indicator (c := ![1, 1]) rfl, i1.2, i0.2]
    rw [fs2 vec_one_zero_ne_vec_zero_one fun m' => P (n + 1) (m - m'), fs1 _ fun m' => P n (m - m')]
    simp only [P, sub_vec]
    have e : ∀ a b c d : ℤ, a = c → b = d → (if m = ![a, b] then (1 : ℂ) else 0) = if m = ![c, d] then 1 else 0 := by
      rintro a b c d rfl rfl; rfl
    push_cast
    rw [e (1 + (n + 1)) 0 (n + 2) 0 (by ring) rfl, e 1 (0 + (n + 1)) 1 (n + 1) rfl (by ring),
      e (0 + (n + 1)) 1 (n + 1) 1 (by ring) rfl, e 0 (1 + (n + 1)) 0 (n + 2) rfl (by ring),
      e (1 + n) 1 (n + 1) 1 (by ring) rfl, e 1 (1 + n) 1 (n + 1) rfl (by ring)]
    ring
theorem satakeTransformFacts_of_smoothOperatorCalculus (hO : SimpleTraceFormula.SmoothOperatorCalculus) : SatakeTransformFacts := by
  intro F _ _ v μ hμ h1
  refine ⟨fun h _ => ⟨SatakePreimageFamily μ h, (satakePreimageFamily_spec hO μ h1 h).1, (satakePreimageFamily_spec hO μ h1 h).2⟩, fun x hx =>
    ⟨?_, fun y hy => ⟨sp_convolution hO μ hy hx, satake_convolution μ h1 hy hx⟩, fun ρ α hg hH y hy => ?_⟩⟩
  · obtain ⟨M, hM⟩ := fin_m hx.1.2
    exact M.finite_toSet.subset fun m hm => by_contra fun h => hm (satake_eq_zero_of_vanishing (hM m h))
  · haveI : SimpleTraceFormula.LG (GLv (Fin 2) v) := SimpleTraceFormula.gl_borel
    haveI : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := SimpleTraceFormula.isTwoSidedHaarMeasure_generalLinear μ
    have op := ((hO (GLv (Fin 2) v) μ SimpleTraceFormula.lGrp_GLv).2 ρ hg.1).1 x hx.1
    refine dual_ext fun l => ?_
    rw [op l y, act μ h1 hH hy hx l, map_smul, smul_eq_mul]
end QuaternionJacquetLanglands.S3
end
end
