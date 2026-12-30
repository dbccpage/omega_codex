import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.HaarProbability
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.SupNormBound
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.BernsteinCauchyInequalities
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.PowerSumFiltration
noncomputable section
namespace ArtinSoluble.X.Fr
open ArtinGalois.AW Places ComplexConjugate Complex Filter MeasureTheory
namespace Coef

def tr {n sp} (b : Bool) (m : ℕ) (g : grp n sp) : ℂ := if b then conj (g.1.1 ^ m).trace else (g.1.1 ^ m).trace

theorem curve (n : ℕ) : ∃ ε > (0 : ℝ), ∀ (sp : Prop) (y : Bool → ℕ → ℂ), (∀ b m, 0 < m → m ≤ n → ‖y b m‖ < ε) → (¬ sp → ∀ b c m, y b m = y c m) →
    ∃ γ : Bool → ℕ → ℂ → ℂ, (∀ b m, γ b m ∈ ExponentialType m) ∧ (∀ b m, 0 < m → m ≤ n → γ b m 1 = y b m) ∧ ∀ t : ℝ, ∃ g : grp n sp, ∀ b m, tr b m g = γ b m (t * I) := by
  obtain ⟨ε, ε0, H⟩ := torus _ n rfl
  refine ⟨ε, ε0, fun sp y hy sy => ?_⟩
  obtain ⟨θ, z, le, s, e⟩ : ∃ θ : Fin (2 * n + 1) → ℂ, ∑ j, θ j = 0 ∧ (∀ j, |(θ j).re| ≤ 1) ∧ (¬ sp → ∀ j, θ (-j) = -θ j) ∧
      ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ n → ∑ j, exp (m * θ j) = y (m < 0) m.natAbs := by
    obtain ⟨θ, z, le, s, e⟩ := H (fun m => y (m < 0) m.natAbs) fun m h => hy _ _ (by omega)
    exact ⟨θ, z, le, fun h => s fun m => by rw [Int.natAbs_neg]; apply sy h, e⟩
  let γ (m : ℤ) : ℂ → ℂ := ∑ j, fun z => exp (m * (θ j).im * I) * exp ((m * (θ j).re : ℝ) * z)
  have v (m z) : γ m z = ∑ j, exp (m * ((θ j).re * z + (θ j).im * I)) := by
    simp only [γ, Finset.sum_apply, ← exp_add]; congr! 2; push_cast; ring
  refine ⟨fun b m => γ (if b then -m else m), fun b m => sum_mem fun j _ => exp_mem ((le_abs_self _).trans ?_) _, fun b m m0 l => ?_, fun t => ?_⟩
  · grw [abs_mul, le]; cases b <;> simp
  · simp only [v, mul_one, re_add_im]
    rw [e _ (by grind) (by grind)]; congr 1 <;> grind
  obtain ⟨g, k⟩ := exists_diag (sp := sp) (fun j => (θ j).re * t + (θ j).im)
    (by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← re_sum, ← im_sum, z]; simp) fun h j => by simp [s h, add_comm]
  refine ⟨g, fun b m => ?_⟩
  cases b <;> simp [tr, k, v, Matrix.diagonal_pow, ← exp_nat_mul, ← exp_conj, add_mul, mul_assoc, mul_add, add_comm]

variable {B : Base}

theorem x_eq (W : TowerWithFamilies B) (i) (p : B.P) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ g, W.x i p g = (u * tr p.1.2.1 (deg p) (g (pl p)) - mu p) / √(deg p) := by
  by_cases h : B.split (pl p)
  · cases e : p.1.2.1
    · exact ⟨(W.ζ i (pl p) : ℂ) ^ deg p, by simp [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime, tr, h, e, smul_pow, Circle.norm_coe]⟩
    · exact ⟨conj (W.ζ i (pl p) : ℂ) ^ deg p, by simp [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime, tr, h, e, smul_pow, Circle.norm_coe]⟩
  · exact ⟨1, by simp [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime, tr, h, mt p.2 h]⟩

theorem sqrt_ne (p : B.P) : (√(deg p) : ℂ) ≠ 0 := by simp [deg]

theorem coef_le (ax : B.toPlaces.HasBoundedNormMultiplicity) (n : ℕ) : ∃ O : ℕ, ∀ W : TowerWithFamilies B, W.n = n → ∀ i, ∀ l ≠ 0, ∀ (F : (B.P →₀ ℕ) →₀ ℂ) (M : ℝ),
    (∀ μ ∈ F.support, (∀ p ∈ μ.support, deg p ≤ n) ∧ len μ ≤ l) → (∀ g, ‖ev F (W.x i · g)‖ ≤ M) → ∀ μ, ‖F μ‖ ≤ M * l ^ O := by
  classical
  obtain ⟨ε, ε0, H⟩ := curve n
  obtain ⟨R, R0, hR⟩ := ((eventually_ge_atTop 0).and ((Real.tendsto_exp_atTop.const_div_atTop (√n + 1)).eventually_lt_const ε0)).exists
  obtain ⟨O, hO⟩ := pow_unbounded_of_one_lt (‖exp 1‖ * ‖exp R‖) one_lt_two
  refine ⟨O, ?_⟩
  rintro W rfl i l l0 F M hF hM
  choose u u1 hx using x_eq W i
  have hD (μ m) := Nat.le_log_of_pow_le one_lt_two ((le_len ax μ).trans (hF μ m).2)
  have aff (p) {f} (h : f ∈ ExponentialType (deg p)) : (fun z => (u p * f z - mu p) / √(deg p)) ∈ ExponentialType (deg p) := by
    simp only [div_eq_inv_mul]; exact (ExponentialType _).smul_mem (√(deg p) : ℂ)⁻¹ (sub_mem ((ExponentialType _).smul_mem (u p) h) (const_mem _ (mu p)))
  have small (a : B.P → ℂ) (h : ∀ p, deg p ≤ W.n → ‖a p‖ < ε) : ‖ev F fun p => (u p * a p - mu p) / √(deg p)‖ ≤ M * ‖exp 1‖ ^ Nat.log 2 l := by
    choose γ ty one g hg using fun v => H (B.split v) (fun b m => a ⟨(v, b && B.split v, m.toPNat'), by simp⟩)
      (fun b m m0 l => h _ ((PNat.toPNat'_coe m0).trans_le l)) fun h _ _ _ => by simp [h]
    refine le_of_eq_of_le (congrArg _ ?_) (bernstein hD (fun p => aff p (ty (pl p) p.1.2.1 _)) (fun t => by simpa only [hx, hg] using hM (g · t)) (z := 1) zero_le_one)
    refine Finset.sum_congr rfl fun μ m => congrArg _ (Finsupp.prod_congr fun p k => ?_)
    have : γ (pl p) p.1.2.1 (deg p) 1 = a p := (one _ _ _ p.1.2.2.pos ((hF μ m).1 p k)).trans
      (congrArg a (Subtype.ext (Prod.ext rfl (Prod.ext (Bool.and_eq_left_iff_imp.2 fun h => decide_eq_true (p.2 h)) (PNat.coe_toPNat' _)))))
    simp only [this]
  refine cauchy fun a => ?_
  have big := bernstein hD (fun p => aff p (exp_mem (a := 1) (Nat.one_le_cast.2 p.1.2.2.pos) ((√(deg p) * a p + mu p) / u p / exp R))) (fun t => small _ fun p l => by
    refine lt_of_le_of_lt ?_ hR
    simp [u1]; gcongr
    exact norm_add_le_of_le (by simpa [abs_of_nonneg, Circle.norm_coe]) (by unfold mu; split_ifs <;> simp)) (z := R) R0
  have u0 (p) : u p ≠ 0 := norm_ne_zero_iff.1 (by simp [u1])
  simp only [ofReal_one, one_mul, div_mul_cancel₀ _ (exp_ne_zero _), mul_div_cancel₀ _ (u0 _), add_sub_cancel_right, mul_div_cancel_left₀ _ (sqrt_ne _)] at big
  have M0 := (norm_nonneg _).trans (hM 1)
  grw [big, mul_assoc, ← mul_pow, hO.le, pow_right_comm]
  gcongr; exact mod_cast Nat.pow_log_le_self 2 l0

variable (W : TowerWithFamilies B) (i : W.Fam)

def mn (μ : B.P →₀ ℕ) (g : W.K) : ℂ := mono (W.x i · g) μ

def Good : Set (B.P →₀ ℕ) := {μ | ∀ p ∈ μ.support, pl p ∉ W.S ∧ deg p ≤ W.n}

theorem reduce (ax : B.toPlaces.HasBoundedNormMultiplicity) (l : ℝ) : W.LenK i l ≤ .span ℂ (mn W i '' {μ ∈ Good W | len μ ≤ ⌊l⌋₊}) := by
  classical
  let R (l : ℕ) := Submodule.span ℂ (mn W i '' {μ ∈ Good W | len μ ≤ l})
  have mono : Monotone R := fun a b h => Submodule.span_mono (Set.image_mono fun _ k => ⟨k.1, k.2.trans h⟩)
  have one : 1 ∈ R 1 := Submodule.subset_span ⟨0, ⟨by simp [Good], le_rfl⟩, rfl⟩
  have mul {a b f g} (h : f ∈ R a) (k : g ∈ R b) : f * g ∈ R (a * b) := by
    refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul h k))
    rintro _ ⟨_, ⟨μ, h, rfl⟩, _, ⟨ν, k, rfl⟩, rfl⟩
    exact ⟨μ + ν, ⟨fun p m => (Finset.mem_union.1 (Finsupp.support_add m)).elim (h.1 p) (k.1 p), (len_add ..).trans_le (Nat.mul_le_mul h.2 k.2)⟩,
      funext fun g => Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _⟩
  have q0 (v) : 0 < B.q v := two_pos.trans_le (ax.1 v)
  have iff (p : B.P) : W.x i p ∈ R (nm p) ↔ (fun g : W.K => tr p.1.2.1 (deg p) (g (pl p))) ∈ R (nm p) := by
    obtain ⟨u, u1, e⟩ := x_eq W i p
    rw [show W.x i p = (√(deg p) : ℂ)⁻¹ • (u • (fun g : W.K => tr p.1.2.1 (deg p) (g (pl p))) - mu p • 1) by ext; simp [e, div_eq_inv_mul],
      Submodule.smul_mem_iff _ (inv_ne_zero (sqrt_ne p)), Submodule.sub_mem_iff_left _ ((R (nm p)).smul_mem _ (mono (Nat.pow_pos (q0 _)) one)),
      Submodule.smul_mem_iff _ (norm_ne_zero_iff.1 (by simp [u1]))]
  have key (v) (hv : v ∉ W.S) (b m) (m0 : 0 < m) : (fun g : W.K => tr b m (g v)) ∈ R (B.q v ^ m) := by
    have low (b m) (m0 : 0 < m) (l : m ≤ W.n) : (fun g : W.K => tr b m (g v)) ∈ R (B.q v ^ m) := by
      have x (p : B.P) (h : pl p ∉ W.S ∧ deg p ≤ W.n) := (iff p).1
        (Submodule.subset_span ⟨.single p 1, ⟨fun q k => Finset.mem_singleton.1 (Finsupp.support_single_subset k) ▸ h, by simp [len]⟩, by ext; simp [mn, Places.mono]⟩)
      by_cases h : B.split v
      · exact x ⟨(v, b, ⟨m, m0⟩), fun _ => h⟩ ⟨hv, l⟩
      · simp only [tr, real_tr h, ite_self]; exact x ⟨(v, false, ⟨m, m0⟩), nofun⟩ ⟨hv, l⟩
    choose t inv det e using fun g : W.K => exists_eig (g v)
    let T (b : Bool) (j) (g : W.K) := if b then conj (t g j) else t g j
    replace e (b m) : (fun g : W.K => tr b m (g v)) = ∑ j, T b j ^ m := by ext; cases b <;> simp [tr, e, T]
    simp only [e] at low ⊢
    exact newton (fun m => R (B.q v ^ m)) (fun _ _ h => mono (Nat.pow_le_pow_right (q0 v) h)) one (fun h k => mono (pow_add ..).ge (mul h k)) (T b) (T !b)
      (fun j => by ext; cases b <;> simp [T, inv, mul_comm (conj _)]) (by ext; cases b <;> simp [T, det, ← map_prod]) (low _) (low _) m m0
  refine Submodule.span_le.2 ?_
  rintro _ ⟨μ, off, le, rfl⟩
  let S : Submonoid ((W.K → ℂ) × ℕ) := ⟨⟨{x | x.1 ∈ R x.2}, mul⟩, one⟩
  have : (mn W i μ, len μ) ∈ S := by
    convert S.prod_mem fun p m => S.pow_mem (x := (W.x i p, nm p)) ((iff p).2 (key _ (off p m) _ _ p.1.2.2.pos)) (μ p)
    all_goals simp [funext_iff, Prod.fst_prod, Prod.snd_prod, mn, Places.mono, len, Finsupp.prod]
  exact mono (Nat.le_floor le) this

theorem exists_coef (ax : B.toPlaces.HasBoundedNormMultiplicity) (n : ℕ) : ∃ O : ℕ, ∀ W : TowerWithFamilies B, W.n = n → ∀ i, ∃ s : (W.K → ℂ) →ₗ[ℂ] (B.P →₀ ℕ) →₀ ℂ, ∀ l, 1 ≤ l → ∀ f ∈ W.LenK i l,
    (∀ μ ∈ (s f).support, (∀ p ∈ μ.support, pl p ∉ W.S) ∧ (len μ : ℝ) ≤ l) ∧ f = (s f).sum (fun μ c => c • mn W i μ) ∧
    ∀ M, (∀ g, ‖f g‖ ≤ M) → (s f).sum (fun _ c => ‖c‖) ≤ M * l ^ O := by
  obtain ⟨O, H⟩ := coef_le ax n
  obtain ⟨O', cnt⟩ := count ax
  refine ⟨O + O', ?_⟩
  rintro W rfl i
  let L := Finsupp.linearCombination ℂ (mn W i)
  have e (F g) : L F g = ev F (W.x i · g) := Finset.sum_apply ..
  obtain ⟨s, hs⟩ := (L.domRestrict (Finsupp.supported ℂ ℂ (Good W))).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun F (z : L F = 0) => by
    ext μ
    simpa using H W rfl i (F.1.support.sup len + 1) (by simp) F 0 (fun μ m => ⟨fun p k => (F.2 m p k).2, Nat.le_succ_of_le (Finset.le_sup m)⟩) (by simp [← e, z]) μ
  refine ⟨Submodule.subtype _ ∘ₗ s, fun l l1 f h => ?_⟩
  obtain ⟨F, m, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 (reduce W i ax l h)
  rw [show (Submodule.subtype _ ∘ₗ s) (L F) = F from congrArg Subtype.val (LinearMap.congr_fun hs ⟨F, fun _ k => (m k).1⟩)]
  have l0 := zero_le_one.trans l1
  refine ⟨fun μ k => ⟨fun p j => ((m k).1 p j).1, (Nat.le_floor_iff l0).1 (m k).2⟩, rfl, fun M hM => ?_⟩
  have M0 := (norm_nonneg _).trans (hM 1)
  refine (Finset.sum_le_card_nsmul _ _ _ fun μ _ => H W rfl i _ (Nat.floor_pos.2 l1).ne' F M (fun μ k => ⟨fun p j => ((m k).1 p j).2, (m k).2⟩)
    (fun g => e F g ▸ hM g) μ).trans ?_
  grw [nsmul_eq_mul', cnt _ F.support fun μ k => (m k).2, Nat.cast_pow, mul_assoc, ← pow_add, Nat.floor_le l0]

open Classical in
variable (B) in
def univ (n : ℕ) : TowerWithFamilies B :=
  { n, S := ∅, hμ := fun v => if h : ∃ μ : Measure (grp n (B.split v)), IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant then h.choose else 0
    DD := 0, Fam := B.V → Circle, T := 0, ζ := id, Ω := fun _ => Unit, mΩ := ⊤, μΩ := 0, Bern := ⊤, Mem := fun _ => Unit, fin := inferInstance
    ev := 1, mass := 0, ω := 0, Γ := 0, good := ⊤, L := 0 }

theorem coef (ax : ArtinGalois.PW.PlAx) : ArtinGalois.SliceCentralCharacter.Coef := fun k _ _ _ _ _ _ _ _ T gc _ n => by
  have haar {B : Base} (v) : IsProbabilityMeasure ((univ B n).hμ v) ∧ ((univ B n).hμ v).IsMulLeftInvariant := by
    have h := ArtinGaloisProofs.CompactGroupHaarGrading.haar_exists n (B.split v)
    rw [show (univ B n).hμ v = h.choose from dif_pos h]; exact h.choose_spec
  obtain ⟨K, sup⟩ := ArtinGaloisProofs.CompactGroupHaarGrading.sup_gen (univ (ArtinGalois.PW.base T) n) (ax k) (fun v => (haar v).1) fun v => (haar v).2
  obtain ⟨O, H⟩ := exists_coef (B := ArtinGalois.PW.base T) (ax k) n
  refine ⟨(O + 1 : ℕ), K, fun Tw _ i => (H (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) rfl i).imp fun s H l l1 f m => ?_⟩
  obtain ⟨a, b, c⟩ := H l l1 f m
  refine ⟨a, b, (c (K * l * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).integralLpNorm 2 f) (sup (ArtinGalois.PW.zeta Tw i) l l1 f (Submodule.span_mono ?_ m))).trans_eq (by rw [Real.rpow_natCast]; ring)⟩
  exact fun _ ⟨μ, _, h⟩ => ⟨μ, fun _ _ => Finset.notMem_empty _, h⟩

end Coef

theorem coefficientBounds_holds : ArtinGalois.BaseChangeLemmaOfInputs.CoefficientsOfWeylIntegration := fun _ _ h _ => Coef.coef h

end ArtinSoluble.X.Fr
