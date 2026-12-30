import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

theorem valuation_eq_of_isUniformizer₂ {V : P ka K} {t s : K} (ht : B.IsUnif V t) (hs : B.IsUnif V s) : V.1.valuation t = V.1.valuation s :=
  le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)

theorem exists_weak_approximation_valuation_le_zpow (hF : B.IsFunField ka K) (S : Finset (P ka K)) (a t : P ka K → K) (n : P ka K → ℤ)
    (ht : ∀ V, B.IsUnif V (t V)) : ∃ x : K, ∀ V ∈ S, V.1.valuation (x - a V) ≤ V.1.valuation (t V) ^ n V := by
  obtain ⟨N, hN⟩ := (S.image n).bddAbove
  obtain ⟨x, hx⟩ := WeakApproximationPlaces.approx hF S a t N fun V _ => ht V
  exact ⟨x, fun V hV => (hx V hV).trans ((PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff (ht V) _ _).2 (hN (Finset.mem_coe.2 (Finset.mem_image_of_mem n hV))))⟩

theorem valuation_mul_le_zpow_add_iff {V : P ka K} {t f : K} (ht : B.IsUnif V t) {e : ℤ} (hf : V.1.valuation f = V.1.valuation t ^ e) (a : K) (n : ℤ) :
    V.1.valuation (f * a) ≤ V.1.valuation t ^ (e + n) ↔ V.1.valuation a ≤ V.1.valuation t ^ n := by
  have h0 := B.Voc_unif_ne_zero V ht
  rw [map_mul, hf, zpow_add₀ h0, mul_le_mul_iff_right₀ (zero_lt_iff.2 (zpow_ne_zero _ h0))]

theorem smul_mem_adeleSpace_iff {f : K} {E : B.HDiv ka K} (hE : B.IsDivOf ka K f E) (D : B.HDiv ka K) (a : P ka K → K) :
    f • a ∈ PadicSections.K.RrA D ↔ a ∈ PadicSections.K.RrA (D + E) := by
  refine forall₃_congr fun V t ht => ?_
  rw [← valuation_mul_le_zpow_add_iff ht (hE V t ht) (a V), Finsupp.add_apply, show E V + -(D V + E V) = -(D V) by ring]
  rfl

theorem mul_mem_riemannRochSpace_iff {f : K} {E : B.HDiv ka K} (hE : B.IsDivOf ka K f E) (D : B.HDiv ka K) (a : K) :
    f * a ∈ B.LSp D ↔ a ∈ B.LSp (D + E) :=
  ⟨fun h => Submodule.subset_span ((smul_mem_adeleSpace_iff hE D fun _ => a).1 (PadicSections.K.inL_of_mem_LSp h)),
    fun h => Submodule.subset_span ((smul_mem_adeleSpace_iff hE D fun _ => a).2 (PadicSections.K.inL_of_mem_LSp h))⟩

theorem weilDifferential_smul (hF : B.IsFunField ka K) {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om)
    {f : K} (hf : f ≠ 0) {E : B.HDiv ka K} (hE : B.IsDivOf ka K f E) :
    FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen (K0 + E) (om.comp ((LinearMap.lsmul K (P ka K → K) f).restrictScalars ka)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hW
  refine ⟨h1, ?_, h3, h4, fun b => h5 (f * b), fun D => ?_, fun D ξ hξ => ?_, fun D => ?_⟩
  · have := PrincipalDivisorDegreeZero₃.deg_zero hF f E hf hE
    unfold B.HDiv.deg at *
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), h2, this, add_zero]
  · rw [← sub_le_iff_le_add, ← h6]
    constructor
    · intro h a ha
      have := h (f⁻¹ • a) (by rw [← sub_add_cancel D E, ← smul_mem_adeleSpace_iff hE, smul_inv_smul₀ hf]; exact ha)
      change om (f • f⁻¹ • a) = 0 at this
      rwa [smul_inv_smul₀ hf] at this
    · intro h a ha
      exact h (f • a) (by rw [smul_mem_adeleSpace_iff hE, sub_add_cancel]; exact ha)
  · rw [h7 D ξ hξ, add_sub_right_comm]
    constructor
    · intro h a ha
      change om (f • a • ξ) = 0
      rw [smul_smul]; exact h _ ((mul_mem_riemannRochSpace_iff hE _ _).2 ha)
    · intro h a ha
      have := h (f⁻¹ * a) (by rw [← mul_mem_riemannRochSpace_iff hE, mul_inv_cancel_left₀ hf]; exact ha)
      change om (f • (f⁻¹ * a) • ξ) = 0 at this
      rwa [smul_smul, mul_inv_cancel_left₀ hf] at this
  · rw [← h8 D, add_sub_right_comm]
    let e : K ≃ₗ[ka] K := (LinearEquiv.smulOfNeZero K K f hf).restrictScalars ka
    have : B.LSp (K0 - D) = (B.LSp (K0 - D + E)).map e.toLinearMap := by
      ext a
      constructor
      · intro ha
        exact ⟨f⁻¹ * a, by rw [SetLike.mem_coe, ← mul_mem_riemannRochSpace_iff hE, mul_inv_cancel_left₀ hf]; exact ha, mul_inv_cancel_left₀ hf a⟩
      · rintro ⟨b, hb, rfl⟩
        exact (mul_mem_riemannRochSpace_iff hE _ _).2 hb
    rw [this, LinearEquiv.finrank_map_eq]

theorem exists_weil_differential_divisor_eq_zero_on (hF : B.IsFunField ka K) {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om)
    (S : Finset (P ka K)) : ∃ K1 om', FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K1 om' ∧ ∀ z ∈ S, K1 z = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
  · exact ⟨K0, om, hW, by simp⟩
  choose t ht using hW.2.2.1
  obtain ⟨f, hf⟩ := exists_weak_approximation_valuation_le_zpow hF S (fun V => t V ^ (-K0 V)) t (fun V => -K0 V + 1) ht
  have hv : ∀ V ∈ S, V.1.valuation f = V.1.valuation (t V) ^ (-K0 V) := fun V hV => by
    rw [← map_zpow₀]
    refine Valuation.map_eq_of_sub_lt _ ((hf V hV).trans_lt ?_)
    rw [map_zpow₀, ← not_le, PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff (ht V)]
    omega
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero z0 (ht z0)) ((hv z0 hz0).symm.trans (map_zero _))
  obtain ⟨E, hE⟩ := hW.2.2.2.1 f hf0
  refine ⟨_, _, weilDifferential_smul hF hW hf0 hE, fun z hz => ?_⟩
  have := (PrincipalDivisorDegreeZero₃.valuation_unif_zpow_eq_zpow_iff (ht z) _ _).1 ((hE z _ (ht z)).symm.trans (hv z hz))
  rw [Finsupp.add_apply, this, add_neg_cancel]

theorem exists_mem_Kx_of_valuation_sub_one_lt (V : P ka K) (X : Matrix (Fin k) (Fin k) K) (h : ∀ i j, V.1.valuation ((X - 1) i j) < 1) :
    ∃ u ∈ Kx k V, u.val = X := by
  let Y : Matrix (Fin k) (Fin k) V.1 := fun i j => ⟨(X - 1) i j, (V.1.valuation_le_one_iff _).1 (h i j).le⟩
  have hY : (IsLocalRing.residue V.1).mapMatrix Y = 0 := by
    ext i j
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((V.1.valuation_lt_one_iff _).2 (h i j))
  have hu : IsUnit (Y + 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, map_add, hY, map_one]
    simp
  refine ⟨_, ⟨hu.unit, rfl⟩, ?_⟩
  change V.1.subtype.mapMatrix (Y + 1) = X
  rw [map_add, map_one]
  exact eq_sub_iff_add_eq.1 rfl

theorem exists_rational_mul_congruent_at_finset (hF : B.IsFunField ka K) (hU : ∀ V : P ka K, ∃ t, B.IsUnif V t) (S : Finset (P ka K)) (g : Fam ka K k) (m : ℕ) :
    ∃ γ : GL (Fin k) K, ∀ z ∈ S, Cong z m (γ * g z) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
  · exact ⟨1, by simp⟩
  choose t ht using hU
  have hb : ∀ V : P ka K, ∃ n : ℤ, ∀ i j, V.1.valuation ((g V).val i j) ≤ V.1.valuation (t V) ^ n := fun V => by
    have : ∀ p : Fin k × Fin k, ∃ n : ℤ, V.1.valuation ((g V).val p.1 p.2) ≤ V.1.valuation (t V) ^ n := fun p => by
      by_cases h : (g V).val p.1 p.2 = 0
      · exact ⟨0, by simp [h]⟩
      · obtain ⟨n, hn⟩ := IdeleDivisorExistence.ord_ex hF V _ h
        exact ⟨n, (hn _ (ht V)).le⟩
    choose n hn using this
    obtain ⟨N, hN⟩ := (Set.finite_range n).bddBelow
    exact ⟨N, fun i j => (hn (i, j)).trans ((PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff (ht V) _ _).2 (hN ⟨_, rfl⟩))⟩
  choose n hn using hb
  choose M hM using fun i j : Fin k => exists_weak_approximation_valuation_le_zpow hF S (fun V => (g V)⁻¹.val i j) t (fun V => m + 1 - n V) ht
  have key : ∀ V ∈ S, ∀ i j, V.1.valuation ((Matrix.of M * (g V).val - 1) i j) ≤ V.1.valuation (t V) ^ (m + 1 : ℤ) := fun V hV i j => by
    rw [← Units.inv_mul (g V), ← sub_mul, Matrix.mul_apply, ← sub_add_cancel (m + 1 : ℤ) (n V), zpow_add₀ (B.Voc_unif_ne_zero V (ht V))]
    exact Valuation.map_sum_le _ fun l _ => by rw [map_mul]; exact mul_le_mul' (hM i l V hV) (hn V l j)
  have hK : ∀ V ∈ S, ∃ u ∈ Kx k V, u.val = Matrix.of M * (g V).val := fun V hV => exists_mem_Kx_of_valuation_sub_one_lt V _ fun i j =>
    (key V hV i j).trans_lt (by rw [← zpow_zero (V.1.valuation (t V)), ← not_le, PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff (ht V)]; omega)
  obtain ⟨u0, -, h0⟩ := hK z0 hz0
  refine ⟨u0 * (g z0)⁻¹, fun z hz => ?_⟩
  obtain ⟨u, hu, h⟩ := hK z hz
  have e : u0 * (g z0)⁻¹ * g z = u := Units.ext (by rw [Units.val_mul, Units.val_mul, h0, h, Units.mul_inv_cancel_right])
  rw [e]
  refine ⟨hu, fun s hs i j => ?_⟩
  rw [h, valuation_eq_of_isUniformizer₂ hs (ht z)]
  exact (key z hz i j).trans ((PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff (ht z) _ _).2 (by omega))

theorem cuspFormsGLn_auxiliary_holds : G1 := by
  rintro ka K Om _ _ _ _ gen K0 om ψ k ⟨_, hF, hc, -, hW, hψ⟩
  refine ⟨fun V t ht => ?_, fun S => ⟨exists_weil_differential_divisor_eq_zero_on hF hW S, exists_rational_mul_congruent_at_finset hF hW.2.2.1 S⟩⟩
  have hcard := ResidueFieldCardPowDegree.card_res hF V
  have h0 := (hW.2.2.2.2.2.1 K0).2 le_rfl
  have t0 : (t : K) ≠ 0 := t.ne_zero
  refine ⟨hcard, ⟨fun x => ψ (om (Pi.single V (x / (t : K) ^ K0 V))), by simp, fun x y => by
    rw [add_div, Pi.single_add, map_add, ψ.map_add_eq_mul]⟩, ⟨?_, ht.1, fun x hx => ?_, hc, fun x hx => ?_, ?_⟩, fun _ => rfl⟩
  · exact Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero _ Nat.card_pos.ne'))
  · obtain ⟨n, hn⟩ := IdeleDivisorExistence.ord_ex hF V x hx
    exact ⟨n, hn _ ht⟩
  · change ψ (om _) = 1
    rw [h0 _ fun W s hs => ?_, ψ.map_zero_eq_one]
    by_cases h : W = V
    · subst h
      rw [Pi.single_eq_same, valuation_eq_of_isUniformizer₂ hs ht, map_div₀, map_zpow₀, zpow_neg, div_eq_mul_inv]
      exact mul_le_of_le_one_left' ((W.1.valuation_le_one_iff _).2 hx)
    · simp [Pi.single_eq_of_ne h]
  · have h1 := (hW.2.2.2.2.2.1 (K0 + Finsupp.single V 1)).not.2 fun h => by
      have := h V
      simp at this
    push Not at h1
    obtain ⟨a, ha, hom⟩ := h1
    obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hψ
    have hb := (PadicSections.K.RrA _).smul_mem (c / om a) ha
    have hob : om ((c / om a) • a) = c := by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hom]
    generalize (c / om a) • a = b at hb hob
    have h2 : om (b - Pi.single V (b V)) = 0 := h0 _ fun W s hs => by
      by_cases h : W = V
      · subst h; simp
      · have := hb W s hs
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero] at this
        rwa [Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero]
    rw [map_sub, sub_eq_zero, hob] at h2
    refine ⟨(t : K) ^ (K0 V + 1) * b V, ?_, ?_⟩
    · have := hb V t ht
      rw [Finsupp.add_apply, Finsupp.single_eq_same, ← valuation_mul_le_zpow_add_iff ht (map_zpow₀ _ _ (K0 V + 1)), add_neg_cancel, zpow_zero] at this
      exact (V.1.valuation_le_one_iff _).1 this
    · change ψ (om _) ≠ 1
      have : (t : K) ^ (K0 V + 1) * b V / t / (t : K) ^ K0 V = b V := by
        have := zpow_ne_zero (K0 V) t0
        rw [zpow_add_one₀ t0]; field_simp
      rw [this, ← h2]; exact hc

end PadicSections.G.FunctionFieldLanglands.B2
