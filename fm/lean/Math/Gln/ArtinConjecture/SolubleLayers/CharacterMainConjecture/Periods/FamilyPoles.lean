import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.FamilyExponential
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.BoundedHolomorphicFunctions
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂.HolExp
open Filter Topology PadicPeriodWeights
open PadicHodge (Qp Γ Ainf BdRPlus BdR σA σD aD)
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} {π : Γ p → σ → ℤ_[p]}
  {η : Chars p σ → Chars p σ}

theorem exists_beta (ho : IsOpen (H : Set (Γ p))) {l : Γ p → Qp p} (h : IsHom H l) (s : Γ p) (k m : ℕ) :
    ∃ r, ∀ᶠ g in 𝓝 1, al (l g - lε g * wtHom l s) + p ^ m * (σD (s * g) (ai r) - σD s (ai r)) ∈ Fil p (k + 1 : ℕ) := by
  have one : IsChar H (1 : Γ p → (Qp p)ˣ) := ⟨fun _ _ _ _ => (mul_one 1).symm, continuousOn_const⟩
  obtain ⟨U, c⟩ := exists_cocycle_germ ho one (h := l) ⟨fun a x b y => (h.1 a x b y).trans (congrArg (l a + ·) (one_mul (l b)).symm),
    fun φ => (IsModuleTopology.continuous_of_linearMap φ).comp_continuousOn h.2⟩ s
  obtain ⟨x, -, u, u0, per, e⟩ := c.h1 fun g _ => (leadingTerm_zero_al _).mem
  obtain ⟨a, ha⟩ := (isPer_one.mod (k + 1 : ℕ)).ratio ho one (tt_zero (p := p) ▸ leadingTerm_tt_one 0) one_ne_zero (by omega) (per.mod _)
  have e : ∀ᶠ g in 𝓝 1, al (l g) - al (lε g * a) - dd 1 s g u ∈ Fil p (k + 1 : ℕ) :=
    e.mono fun g e => mem_of_eq (fil_smul (lε g) ha) (by rw [map_mul]; linear_combination e)
  rw [(res_al_iff_hasWeight.1 ⟨u, e.mono fun g e => fil_le e (by omega)⟩).wtHom_eq]
  obtain ⟨y, (hy : PadicHodge.W.dD p y = _)⟩ := mem_Bplus.2 (fil_σ s⁻¹ u0)
  obtain ⟨b, r, d, hd⟩ := PadicHodge.G.dens_D y (k + 1) m
  have f := fil_σ s (fil_dvd.2 ⟨d, sub_eq_of_eq_add' hd⟩)
  simp only [map_sub, map_mul, map_pow, map_natCast, hy, dD_fD_eq_al, galois_al, σD_inv, ← ai_eq_dD_aD] at f
  refine ⟨-r, ?_⟩
  filter_upwards [e, eventually_twistedCoboundary_smul s (s b)] with g e z
  refine mem_of_eq (add_mem e (dd_mem_filtration (χ := 1) (s := s) (g := g) f)) ?_
  have z := z 1 1
  simp only [twistedCoboundary_one, map_sub, map_mul, map_pow, map_natCast, map_neg, map_one, galois_deRham_conj, PadicHodge.W.sD_mul] at z ⊢
  linear_combination z

theorem exists_theta (s : Γ p) : ∃ F : QpbarTensorAinf p →ₗ[Qp p] ℂ_[p], (∀ X, HasLeadingTerm₂ 0 (cp s (tensorAinfToDeRham₂ X)) (F X)) ∧ F 1 = 1 ∧ ∀ r, ‖F (1 ⊗ₜ r)‖ ≤ 1 := by
  have t : ∀ a r, HasLeadingTerm₂ 0 (cp s (tensorAinfToDeRham₂ (a ⊗ₜ r))) (toPadicComplex₂ a * PadicHodge.θ p (σA s r)) := fun a r => by
    rw [toBE_tmul_eq_tmul_ai, component_tmul, galois_ainf_image]; exact (Ld_zero_ai_theta _).smul a
  have : ∀ X : QpbarTensorAinf p, cp s (tensorAinfToDeRham₂ X) ∈ Fil p 0 := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add _ _ a b => rw [map_add, map_add]; exact add_mem a b
    | tmul a r => exact (t a r).mem
  choose F h using this
  refine ⟨⟨⟨F, fun a b => (h _).unique (by rw [map_add, map_add]; exact (h a).add (h b))⟩, fun a X => (h _).unique ?_⟩, h,
    ((h _).unique (t 1 1)).trans (by simp), fun r => show ‖F _‖ ≤ 1 from ?_⟩
  · rw [map_smul, component_smul, Algebra.smul_def]; exact (h X).smul a
  · rw [(h _).unique (t 1 r), map_one, one_mul]; exact (PadicHodge.mem_padicComplexInt_iff_norm_le_one₃ _).1 (Subtype.prop _)

def Weak (X : Chars p σ → QpbarTensorAinf p) : Prop := ∀ F : QpbarTensorAinf p →ₗ[Qp p] ℂ_[p], (∃ C, ∀ r, ‖F (1 ⊗ₜ r)‖ ≤ C) → (fun ξ => F (X ξ)) ∈ bd p σ

theorem bd_part {A : Type} [CommRing A] [Algebra (Qp p) A] [Algebra ℤ_[p] A] {ℓ : Chars p σ → σ → Qp p} (h : ∀ i, (fun ξ => toPadicComplex₂ (ℓ ξ i)) ∈ bd p σ)
    (r : σ → A) (F : A →ₗ[Qp p] ℂ_[p]) (N) : (fun ξ => F (part p N (∑ i, ℓ ξ i • r i))) ∈ bd p σ := by
  suffices ∀ (n : ℕ) c, (fun ξ => F ((∑ i, ℓ ξ i • r i) ^ n * c)) ∈ bd p σ by
    simp only [part, map_sum]
    exact bd_sum fun n => by simpa only [mul_smul_comm, smul_mul_assoc] using this n (co p n • (p : A) ^ n)
  intro n
  induction n with
  | zero => exact fun c => by simpa using bd_const _
  | succ n ih =>
    simp only [pow_succ, mul_assoc, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, Algebra.smul_def (A := ℂ_[p])]
    exact fun c => bd_sum fun i => bd_mul (h i) (ih _)

theorem tendsto_part {u y : Qp p} (h : ‖u - 1‖ < (p : ℝ)⁻¹) (e : padicLogarithm u = p * p * y) : Tendsto (part p · y) atTop (𝓝 u) :=
  (L.HasLog.hasSum_exp_padicLog h).tendsto_sum_nat.congr fun N => Finset.sum_congr rfl fun n _ => by
    have := congrArg (algebraMap ℤ_[p] (Qp p)) (co_spec p n)
    simp only [map_mul, map_pow, map_natCast] at this
    change padicLogarithm u ^ n / _ = _
    rw [e, div_eq_iff (Nat.cast_ne_zero.2 n.factorial_ne_zero), Algebra.smul_def, mul_pow, mul_pow]
    linear_combination -(y ^ n * p ^ n) * this

set_option maxHeartbeats 600000 in
theorem exists_periods (ho : IsOpen (H : Set (Γ p))) (hπ : IsHom H π) (h : Inner η) (s : Γ p) (k : ℕ) :
    ∃ (X : Chars p σ → QpbarTensorAinf p) (Ω : Chars p σ → ℂ_[p]), Weak X ∧ ((∀ ξ, Ω ξ ≠ 0) ∧ (fun ξ => (Ω ξ)⁻¹) ∈ bd p σ) ∧ (∀ ξ, HasLeadingTerm₂ 0 (cp s (tensorAinfToDeRham₂ (X ξ))) (Ω ξ)) ∧
      ∀ᶠ g in 𝓝 1, ∀ ξ, wt (along π (η ξ)) s = 0 →
        al (along π (η ξ) g : Qp p) * cp (s * g) (tensorAinfToDeRham₂ (X ξ)) - cp s (tensorAinfToDeRham₂ (X ξ)) ∈ Fil p (k + 1 : ℕ) := by
  classical
  obtain ⟨m, sm⟩ := eventually_atTop.1 h.small
  obtain ⟨L, hL⟩ : ∃ L : Chars p σ → σ → Qp p, ∀ ξ i, padicLogarithm (η ξ (.ofAdd (Pi.single i 1)) : Qp p) = L ξ i := ⟨_, fun _ _ => rfl⟩
  choose r hr using fun i => exists_beta ho (l := fun g => algebraMap ℚ_[p] _ (π g i)) ⟨fun a x b y => by simp [hπ.1 a x b y],
    ((continuous_algebraMap ℚ_[p] (Qp p)).comp (continuous_apply (A := fun _ : σ => ℤ_[p]) i).subtype_val).comp_continuousOn hπ.2⟩ s k (m + 2)
  choose X hX using fun ξ => exists_spec (ℓ := fun i => (p : Qp p) ^ m * L ξ i) (fun i => by
    rw [← hL, ← Nat.cast_pow, ← plog_pow (Log.norm_char _ _), norm_padicLogarithm ((sm m le_rfl _ _).trans_eq Disc.norm_p.symm)]
    exact ((sm m le_rfl _ _).trans (ArtinSoluble.L.Pow.inv_p_lt p)).le) r
  have w : Weak X := fun F ⟨C, l⟩ => by
    refine bd_geom (fun N => ?_) fun ξ => (hX ξ).le F C l
    simp only [TensorProduct.tmul_eq_smul_one_tmul (_ * L _ _)]
    exact bd_part (fun i => by simp only [map_mul, ← hL]; exact bd_mul (bd_const _) (h.log _)) _ F N
  obtain ⟨F, ld, f1, fb⟩ := exists_theta s
  refine ⟨X, _, w, bd_inv (w F ⟨1, fb⟩) fun ξ => by simpa only [part_one, f1, pow_one, mul_one] using (hX ξ).le F 1 fb 1, fun ξ => ld _, ?_⟩
  have t := (hπ.2.continuousAt (ho.mem_nhds H.one_mem)).tendsto
  rw [show π 1 = 0 by simpa using hπ.1 1 H.one_mem 1 H.one_mem] at t
  filter_upwards [eventually_all.2 hr, Metric.tendsto_nhds.1 t ((p : ℝ) ^ (-(m + 2 : ℕ) : ℤ)) (zpow_pos (mod_cast hp.out.pos) _)] with g b d ξ z
  rw [dist_zero_right] at d
  choose v hv using fun i => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 ((norm_le_pi_norm _ i).trans d.le))
  have e : ∀ i, algebraMap ℚ_[p] (Qp p) (π g i) = p ^ (m + 2) * algebraMap ℤ_[p] _ (v i) := fun i => by
    change algebraMap ℤ_[p] _ (π g i) = _
    rw [hv, map_mul, map_pow, map_natCast]
  refine (hX ξ).mul s _ v _ _ (tendsto_part ?_ ?_) ?_
  · rw [along, show π g = p ^ (m + 2) • v from funext fun i => by simp [hv], ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
    exact sm _ (by omega) _ _
  · rw [along, padicLog_char_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [e, hL, Algebra.smul_def]; ring
  · rw [← fil_smul_iff (a := (p : Qp p) ^ 2) (by simp [hp.out.ne_zero])]
    refine mem_of_eq ((Fil p _).sum_mem (t := .univ) fun i _ => fil_smul (L ξ i) (b i)) (sub_eq_zero.1 ?_)
    rw [← map_zero (al (p := p)), ← mul_zero (lε g), ← z, wt_along ho hπ]
    simp only [Finset.mul_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e, hL, toBE_tmul_eq_tmul_ai, component_tmul, Algebra.smul_def, map_mul, map_sub, map_pow, map_natCast]; ring

theorem exists_section' (k : ℕ) : ∃ S : BdRScalarExtension p →ₗ[Qp p] BdRScalarExtension p, (∀ Z, S Z ∈ ee p ∧ ∀ t, cp t (S Z) - cp t Z ∈ Fil p 0) ∧ ∀ g, ∃ δ : BdRScalarExtension p →ₗ[Qp p] Qp p,
    (∀ H χ Z c, IsBeCoboundary H χ (S Z) c → g ∈ H → c g = χ g * δ Z) ∧
    ∀ q, ∀ e ∈ spn (Bplus p), ∀ x ∈ Fil p (-k), ∃ C, ∀ r, ‖δ (ga q (e * (1 ⊗ₜ x * tensorAinfToDeRham₂ (1 ⊗ₜ r))))‖ ≤ C := by
  obtain ⟨S, s1, s2, s3, s4⟩ := exists_section (p := p) k
  obtain ⟨T, hT⟩ : ∃ T : BdRScalarExtension p →ₗ[Qp p] BdRScalarExtension p, ∀ a x, T (a ⊗ₜ x) = a ⊗ₜ S x := ⟨S.baseChange _, fun _ _ => rfl⟩
  have t : ∀ Z, T Z ∈ ee p ∧ ∀ t, cp t (T Z) - cp t Z ∈ Fil p 0 := fun Z => by
    obtain ⟨n, a, x, rfl⟩ := TensorProduct.exists_sum_tmul_eq Z
    simp only [map_sum, hT, component_tmul, ← Finset.sum_sub_distrib, ← mul_sub, ← map_sub]
    exact ⟨sum_mem fun i _ => tmul_mem _ (s1 _), fun t => sum_mem fun i _ => fil_smul _ (fil_σ _ (s2 _))⟩
  refine ⟨T, t, fun g => ?_⟩
  obtain ⟨d, d1, d2⟩ := s4 g
  obtain ⟨δ, hδ⟩ : ∃ δ : BdRScalarExtension p →ₗ[Qp p] Qp p, ∀ a x, δ (a ⊗ₜ x) = a * algebraMap _ _ (d x) :=
    ⟨((Algebra.linearMap ℚ_[p] (Qp p)).restrictScalars ℤ_[p] ∘ₗ d).liftBaseChange _, fun _ _ => rfl⟩
  refine ⟨δ, fun H χ Z c e m => (al (p := p)).injective ?_, fun q e m x f => ?_⟩
  · have a : cp g (T Z) = cp 1 (T (ga g Z)) + al (δ Z) := by
      obtain ⟨n, a, x, rfl⟩ := TensorProduct.exists_sum_tmul_eq Z
      simp only [map_sum, galoisAction_tmul, hT, hδ, component_tmul, d1, σD_one, mul_add, map_mul, Finset.sum_add_distrib]; rfl
    have b : cp 1 (T (cob χ g Z)) = 0 := by
      obtain ⟨n, a, x, h, z⟩ := mem_spn_iff_exists_sum_tmul.1 ((mem_plus (x := cob χ g Z)).2 fun s =>
        mem_of_eq (sub_mem (add_mem (leadingTerm_zero_al (c g)).mem ((t Z).2 s)) (fil_smul (χ g : Qp p) ((t Z).2 (s * g))))
          (by rw [component_coboundary, ← e.eq g m s]; ring))
      simp only [z, map_sum, hT, s3 _ (mem_Bplus.1 (h _)), TensorProduct.tmul_zero, map_zero, Finset.sum_const_zero]
    rw [cob_apply, map_sub, map_sub, map_smul, component_smul] at b
    rw [← e.eq g m 1, one_mul, a, map_mul]; linear_combination b
  · obtain ⟨n, a, b, h, rfl⟩ := mem_spn_iff_exists_sum_tmul.1 m
    choose C l using fun i => d2 _ (fil_σ q (fil_le (fil_mul (mem_Bplus.1 (h i)) f) (zero_add _).ge))
    refine ⟨∑ i, ‖a i‖ * C i, fun r => ?_⟩
    simp only [Finset.sum_mul, map_sum, toBE_tmul_eq_tmul_ai, Algebra.TensorProduct.tmul_mul_tmul, galoisAction_tmul, hδ, mul_one]
    refine norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le le_rfl ?_
    rw [norm_algebraMap', ← mul_assoc, map_mul (σD q), galois_ainf_image]; exact l i _

omit [Fintype σ] in
theorem char_along (hπ : IsHom H π) (ξ : Chars p σ) : IsChar H (along π ξ) :=
  ⟨fun a x b y => by simp [along, hπ.1 a x b y], (Units.continuous_val.comp ((map_continuous ξ).comp continuous_ofAdd)).comp_continuousOn hπ.2⟩

theorem char_mul {μ} (h : IsChar H χ) (k : IsChar H μ) : IsChar H (χ * μ) :=
  ⟨fun a x b y => by simp only [Pi.mul_apply, h.1 a x b y, k.1 a x b y]; exact mul_mul_mul_comm .., h.2.mul k.2⟩

set_option maxHeartbeats 600000 in
theorem exists_poles (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ) (hπ : IsHom H π) (h : Inner η) (s : Γ p) (k : ℕ) :
    ∃ f : Γ p → Chars p σ → ℂ_[p], (∀ g, f g ∈ bd p σ) ∧ ∀ ξ, wt (χ * along π (η ξ)) s = k + 1 →
      ∃ b c Ω, Pole H (χ * along π (η ξ)) s (-(k + 1 : ℕ)) b c Ω ∧ ∀ g ∈ H, toPadicComplex₂ (c g) / Ω = f g ξ := by
  by_cases ex : ∃ θ, wt (χ * along π θ) s = k + 1
  swap; exact ⟨0, fun _ => zero_mem _, fun ξ w => (ex ⟨_, w⟩).elim⟩
  obtain ⟨θ, w₀⟩ := ex
  have ch := fun ξ => char_mul hχ (char_along hπ ξ)
  obtain ⟨x, Ω₀, per, ld, ne⟩ := exists_period (s := s) (n := -(k + 1 : ℕ)) ho (ch θ) (by rw [w₀]; push_cast; ring)
  obtain ⟨x, rfl⟩ : ∃ y, σD s y = x := ⟨_, σD_inv s x⟩
  have xf : x ∈ Fil p (-(k + 1 : ℕ)) := by simpa only [← PadicHodge.W.sD_mul, inv_mul_cancel, σD_one] using fil_σ s⁻¹ ld.mem
  obtain ⟨X, Ω, weak, ⟨nz, inv⟩, ld', per'⟩ := exists_periods ho hπ (h.mul θ⁻¹) s k
  obtain ⟨U, o, hU⟩ := ClassFieldsTheory.LA.ex_open ((ClassFieldsTheory.LA.ev_open ho).and (Eventually.and per per'))
  obtain ⟨ι, _, q, e, -, e0, I⟩ := exists_induce (H := H) o (fun g m => (hU g m).1) s
  obtain ⟨S, hS, d⟩ := exists_section' (p := p) (k + 1)
  choose δ d1 d2 using d
  obtain ⟨Z, hZ⟩ : ∃ Z : Chars p σ → BdRScalarExtension p, ∀ ξ, Z ξ = ∑ i, ((χ * along π (η ξ)) (q i) : Qp p) • ga (q i) (e * (1 ⊗ₜ x * tensorAinfToDeRham₂ (X ξ))) := ⟨_, fun _ => rfl⟩
  have v : ∀ g, (fun ξ => toPadicComplex₂ ((χ * along π (η ξ)) g : Qp p)) ∈ bd p σ := fun g => by
    simp only [Pi.mul_apply, Units.val_mul, map_mul]; exact bd_mul (bd_const _) (h.mem _)
  refine ⟨fun g ξ => toPadicComplex₂ (((χ * along π (η ξ)) g : Qp p) * δ g (Z ξ)) / (Ω₀ * Ω ξ), fun g => ?_, fun ξ w => ?_⟩
  · simp only [div_eq_mul_inv, mul_inv, hZ, map_sum, map_smul, smul_eq_mul, map_mul toPadicComplex₂]
    exact bd_mul (bd_mul (v g) (bd_sum fun i => bd_mul (v _) (weak (Algebra.linearMap _ ℂ_[p] ∘ₗ δ g ∘ₗ (ga (q i)).toLinearMap ∘ₗ
      LinearMap.mulLeft _ e ∘ₗ LinearMap.mulLeft _ (1 ⊗ₜ x) ∘ₗ tensorAinfToDeRham₂.toLinearMap)
      ((d2 g (q i) e (mem_plus.2 e0) x xf).imp fun C l r => (norm_toCp_eq _).trans_le (l r))))) (bd_mul (bd_const _) inv)
  obtain ⟨z0, z1⟩ := I _ (ch (η ξ)) (fun _ => 1 ⊗ₜ x * tensorAinfToDeRham₂ (X ξ)) _ (hZ ξ)
  have l := ld.mul (ld' ξ)
  rw [add_zero] at l
  have sp : χ * along π (η ξ) = χ * along π θ * along π (θ⁻¹ * η ξ) := by
    rw [mul_assoc]; exact congrArg (χ * along π ·) (mul_inv_cancel_left θ _).symm
  rw [sp, wt_mul ho (ch θ) (char_along hπ _), w₀, add_eq_left] at w
  obtain ⟨c, P⟩ := Pole.of_polar (ch (η ξ)) z0 (fun g m => by
    obtain ⟨u, mu, -, -, -, e⟩ := z1 g m
    obtain ⟨-, a, b⟩ := hU u mu
    refine mem_of_eq (fil_le (fil_mul ld.mem (b ξ w)) (by omega)) ?_
    rw [twistedCoboundary_apply, galois_deRham_conj, sub_eq_zero] at a
    rw [e, sp, Pi.mul_apply, Units.val_mul, map_mul, map_mul, component_tmul, map_one, PadicHodge.W.sD_mul, ← a]; ring)
    (by omega) l (mul_ne_zero ne (nz ξ)) (hS _).1 (hS _).2
  exact ⟨_, c, _, P, fun g m => by rw [d1 g _ _ _ _ P.ex m]⟩

end ArtinSoluble.P.DeRhamPeriods₂.HolExp
