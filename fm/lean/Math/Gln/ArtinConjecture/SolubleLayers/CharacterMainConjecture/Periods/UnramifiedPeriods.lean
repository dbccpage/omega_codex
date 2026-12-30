import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.Hilbert90Averages
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.Vitali
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.FamilyPoles
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.LocalInvariant
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂.HolExp.UnramifiedPeriods₂
open Filter Topology PadicPeriodWeights
open PadicHodge (Qp Γ Ainf σA σD OE IntegersTensorAinf algClosureTensorMap coeffTensorMap)
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] {H : Subgroup (Γ p)} {χ ν : Γ p → (Qp p)ˣ} {π : Γ p → σ → ℤ_[p]}

local instance finQuot (n : ℕ) : Fintype (H ⧸ (PadicHodge.V.FiniteFieldFixingSubgroup p n).subgroupOf H) := .ofFinite _

variable (H ν) in
def approx : ℕ → QpbarTensorAinf p := Hilbert90Averages.seq (fun n => (PadicHodge.V.FiniteFieldFixingSubgroup p n).subgroupOf H) (fun g => (algClosureTensorMap (p := p) (σA g.1)).toRingHom)
  (fun n => 1 ⊗ₜ (PadicHodge.V.ex_tr H n).choose) fun g => algebraMap _ _ (ν g).1

theorem bd_approx (n) (F : QpbarTensorAinf p →ₗ[Qp p] ℂ_[p]) : (fun ξ => F (approx H (along π ξ) n)) ∈ bd p σ := by
  induction n generalizing F with
  | zero => exact bd_const (F 1)
  | succ n ih =>
    simp only [approx, Hilbert90Averages.seq, map_sum, ← Algebra.smul_def, map_smul]
    simp only [Algebra.smul_def]
    exact bd_sum fun q => bd_mul (bd_value _) (ih (F ∘ₗ (algClosureTensorMap (σA q.out.1)).toLinearMap ∘ₗ LinearMap.mulLeft _ (1 ⊗ₜ (PadicHodge.V.ex_tr H n).choose)))

set_option maxHeartbeats 600000 in
theorem exists_lim' {R : Type} [CommRing R] [Algebra ℤ_[p] R] (f : R →ₐ[ℤ_[p]] Qp p) (f1 : ∀ a, ‖f a‖ ≤ 1) {a : R} (a1 : ‖f a‖ < 1)
    (cpl : IsAdicComplete (.span {algebraMap _ (R ⊗[ℤ_[p]] Ainf p) a}) (R ⊗[ℤ_[p]] Ainf p)) (μ : H → R) (e : ∀ g, f (μ g) = ν g)
    (hom : ∀ g h, μ (g * h) = μ g * μ h) (cont : ∀ k : ℕ, ∃ n, ∀ z : H, z.1 ∈ PadicHodge.V.FiniteFieldFixingSubgroup p n → a ^ k ∣ μ z - 1) (one : ∀ g, a ∣ μ g - 1) :
    ∃ X : QpbarTensorAinf p, (∀ g ∈ H, (ν g).1 • algClosureTensorMap (σA g) X = X) ∧ ∀ (F : QpbarTensorAinf p →ₗ[Qp p] ℂ_[p]) C, (∀ r, ‖F (1 ⊗ₜ r)‖ ≤ C) →
      (∀ n, ‖F (approx H ν n)‖ ≤ C) ∧ Tendsto (F <| approx H ν ·) atTop (𝓝 (F X)) ∧ (0 < C → ‖F 1 - F X‖ < C) := by
  obtain ⟨j, hj⟩ : ∃ j : R ⊗[ℤ_[p]] Ainf p →+* QpbarTensorAinf p, ∀ a r, j (a ⊗ₜ r) = f a ⊗ₜ r :=
    ⟨(Algebra.TensorProduct.map f (.id ℤ_[p] (Ainf p))).toRingHom, fun _ _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : H → R ⊗[ℤ_[p]] Ainf p →+* R ⊗[ℤ_[p]] Ainf p, ∀ g a r, s g (a ⊗ₜ r) = a ⊗ₜ σA g.1 r :=
    ⟨fun g => (coeffTensorMap R (σA g.1)).toRingHom, fun _ _ _ => rfl⟩
  have sa (g) (a : R) : s g (algebraMap _ _ a) = algebraMap _ _ a := (hs g a 1).trans (by rw [map_one]; rfl)
  have ja (a : R) : j (algebraMap _ _ a) = algebraMap _ _ (f a) := hj a 1
  have js (g x) : j (s g x) = algClosureTensorMap (σA g.1) (j x) := by
    obtain ⟨n, a, x, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
    simp only [map_sum, hs, hj]; rfl
  obtain ⟨X, per, near, lim⟩ := Hilbert90Averages.exists_lim (Z := fun n => (PadicHodge.V.FiniteFieldFixingSubgroup p n).subgroupOf H) (σ := s) (x := fun n => 1 ⊗ₜ (PadicHodge.V.ex_tr H n).choose)
    (ν := fun g => algebraMap _ _ (μ g)) (fun _ _ l _ m => PadicHodge.V.Zf_antitone l m)
    (fun g h x => by
      obtain ⟨n, a, x, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
      simp only [map_sum, hs, Subgroup.coe_mul, PadicHodge.σA_mul])
    (fun g h => by rw [hom, map_mul]) (fun _ _ => sa ..) (fun n z m => by rw [hs, (PadicHodge.V.ex_tr H n).choose_spec.1 z m])
    (fun n => by simp only [hs]; rw [← TensorProduct.tmul_sum, (PadicHodge.V.ex_tr H n).choose_spec.2]; rfl) _ cpl (sa · a)
    (fun k => (cont k).imp fun n h z m => by simpa only [map_pow, map_sub, map_one] using map_dvd (algebraMap R (R ⊗[ℤ_[p]] Ainf p)) (h z m))
    fun g => by simpa only [map_sub, map_one] using map_dvd (algebraMap R (R ⊗[ℤ_[p]] Ainf p)) (one g)
  generalize hy : Hilbert90Averages.seq (fun n => (PadicHodge.V.FiniteFieldFixingSubgroup p n).subgroupOf H) s _ _ = y at lim
  have ap (n) : approx H ν n = j (y n) := by
    subst hy; unfold approx
    induction n with
    | zero => exact j.map_one.symm
    | succ n ih => simp only [Hilbert90Averages.seq, map_sum, map_mul j, js, ja, e, hj, map_one, ih]; rfl
  refine ⟨j X, fun g m => ?_, fun F C l => ?_⟩
  · conv_rhs => rw [← per ⟨g, m⟩, map_mul, ja, e, js, ← Algebra.smul_def]
  have le (x) : ‖F (j x)‖ ≤ C := by
    obtain ⟨n, a, x, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
    simp only [map_sum, hj]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (l 0)) fun i _ => ?_
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (f1 _)).trans (l _)
  have dv {b : R} {x y} (h : algebraMap _ _ b ∣ x - y) : ‖F (j x) - F (j y)‖ ≤ ‖f b‖ * C := by
    obtain ⟨w, h⟩ := h
    rw [← map_sub, ← map_sub, h, map_mul, ja, ← Algebra.smul_def, map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (le w) (norm_nonneg _)
  simp only [ap]
  refine ⟨fun _ => le _, Metric.tendsto_nhds.2 fun ε ε0 => ?_, fun c => ?_⟩
  · obtain ⟨k, h⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) a1).mul_const C).eventually_lt_const ((zero_mul C).trans_lt ε0)).exists
    refine (lim k).mono fun m d => ?_
    rw [← map_pow] at d
    rw [dist_eq_norm]; exact (dv d).trans_lt (by rwa [map_pow, norm_pow])
  · rw [← j.map_one]; exact (dv near).trans_lt (mul_lt_of_lt_one_left c a1)

theorem exists_lim (ho : IsOpen (H : Set (Γ p))) (h : IsChar H ν) (ur : ∀ g ∈ H, PadicHodge.Deg g 0 0 → ν g = 1) (one : ∀ g, ‖(ν g).1 - 1‖ < 1) :
    ∃ X : QpbarTensorAinf p, (∀ g ∈ H, (ν g).1 • algClosureTensorMap (σA g) X = X) ∧ ∀ (F : QpbarTensorAinf p →ₗ[Qp p] ℂ_[p]) C, (∀ r, ‖F (1 ⊗ₜ r)‖ ≤ C) →
      (∀ n, ‖F (approx H ν n)‖ ≤ C) ∧ Tendsto (F <| approx H ν ·) atTop (𝓝 (F X)) ∧ (0 < C → ‖F 1 - F X‖ < C) := by
  obtain ⟨E, _, hE⟩ := (continuousOnInFiniteExtension_char ho h).field
  obtain ⟨a, u⟩ := PadicHodge.O.ex_u (E := E)
  refine exists_lim' (OE E).val (·.2.2) (a := a) u.2.2.1 (PadicHodge.O.isAdicComplete_TO_span_of_dvd_p (PadicHodge.O.u_dvd_p u) u.2.2.1)
    (fun g => ⟨ν g, hE g g.2, (L.Pow.norm_of_sub_one (one g)).le⟩) (fun _ => rfl) (fun g k => Subtype.ext (congrArg Units.val (h.1 _ g.2 _ k.2)))
    (fun k => ?_) fun g => (PadicHodge.O.u_dvd u _).2 (one g)
  obtain ⟨n, l⟩ := PadicHodge.V.exists_Zf_inter_subset_of_isOpen ho (h.2.isOpen_inter_preimage ho (Metric.isOpen_ball (x := 1) (ε := ‖(p : ℂ_[p])‖ ^ k)))
    fun g m d => ⟨m, by simpa [ur g m d] using pow_pos PadicHodge.norm_p_padicComplex_pos k⟩
  exact ⟨n, fun z m => (pow_dvd_pow_of_dvd (PadicHodge.O.u_dvd_p u) k).trans ((PadicHodge.p_pow_dvd_integers_iff_norm_le E k _).2 (mem_ball_iff_norm.1 (l z z.2 m).2).le)⟩

theorem exists_periods (ho : IsOpen (H : Set (Γ p))) (hπ : IsHom H π) (ur : ∀ g ∈ H, PadicHodge.Deg g 0 0 → π g = 0) (s : Γ p) :
    ∃ (X : Chars p σ → QpbarTensorAinf p) (Ω : Chars p σ → ℂ_[p]), Weak X ∧ ((∀ ξ, Ω ξ ≠ 0) ∧ (fun ξ => (Ω ξ)⁻¹) ∈ bd p σ) ∧ (∀ ξ, HasLeadingTerm₂ 0 (cp s (tensorAinfToDeRham₂ (X ξ))) (Ω ξ)) ∧
      ∀ g ∈ H, ∀ ξ, al (along π ξ g : Qp p) * cp (s * g) (tensorAinfToDeRham₂ (X ξ)) = cp s (tensorAinfToDeRham₂ (X ξ)) := by
  choose X per k using fun ξ => exists_lim ho (char_along hπ ξ) (fun g m d => by simp [along, ur g m d]) fun g => TatePairingIwasawaCycle.near ξ _
  have w : Weak X := fun F ⟨C, l⟩ => bd_vitali (fun n => bd_approx n F) (fun n ξ => (k ξ F C l).1 n) fun ξ => (k ξ F C l).2.1
  obtain ⟨F, ld, f1, fb⟩ := exists_theta s
  refine ⟨X, _, w, bd_inv_of_lt (w F ⟨1, fb⟩) fun ξ => f1 ▸ (k ξ F 1 fb).2.2 one_pos, fun _ => ld _, fun g m ξ => ?_⟩
  conv_rhs => rw [← per ξ g m, map_smul, component_smul]
  obtain ⟨n, a, x, e⟩ := TensorProduct.exists_sum_tmul_eq (X ξ)
  simp only [e, map_sum, algClosureTensorMap, Algebra.TensorProduct.map_tmul, toBE_tmul_eq_tmul_ai, component_tmul, galois_ainf_image, PadicHodge.σA_mul, AlgHom.id_apply]

set_option maxHeartbeats 600000 in
theorem exists_poles (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ) (hπ : IsHom H π) (ur : ∀ g ∈ H, PadicHodge.Deg g 0 0 → π g = 0) {s : Γ p} {k : ℕ}
    (w : wt χ s = k + 1) : ∃ f : Γ p → Chars p σ → ℂ_[p], (∀ g, f g ∈ bd p σ) ∧
      ∀ ξ, ∃ b c Ω, Pole H (χ * along π ξ) s (-(k + 1 : ℕ)) b c Ω ∧ ∀ g ∈ H, toPadicComplex₂ (c g) / Ω = f g ξ := by
  have ch := fun ξ => char_mul hχ (char_along hπ ξ)
  obtain ⟨x, Ω₀, per, ld, ne⟩ := exists_period (s := s) (n := -(k + 1 : ℕ)) ho hχ (by rw [w]; push_cast; ring)
  obtain ⟨x, rfl⟩ : ∃ y, σD s y = x := ⟨_, σD_inv s x⟩
  have xf : x ∈ Fil p (-(k + 1 : ℕ)) := by simpa only [← PadicHodge.W.sD_mul, inv_mul_cancel, σD_one] using fil_σ s⁻¹ ld.mem
  obtain ⟨X, Ω, weak, ⟨nz, inv⟩, ld', per'⟩ := exists_periods ho hπ ur s
  obtain ⟨U, o, hU⟩ := ClassFieldsTheory.LA.ex_open ((ClassFieldsTheory.LA.ev_open ho).and per)
  obtain ⟨ι, _, q, e, -, e0, I⟩ := exists_induce (H := H) o (fun g m => (hU g m).1) s
  obtain ⟨S, hS, d⟩ := exists_section' (p := p) (k + 1)
  choose δ d1 d2 using d
  obtain ⟨Z, hZ⟩ : ∃ Z : Chars p σ → BdRScalarExtension p, ∀ ξ, Z ξ = ∑ i, ((χ * along π ξ) (q i) : Qp p) • ga (q i) (e * (1 ⊗ₜ x * tensorAinfToDeRham₂ (X ξ))) := ⟨_, fun _ => rfl⟩
  have v : ∀ g, (fun ξ => toPadicComplex₂ ((χ * along π ξ) g : Qp p)) ∈ bd p σ := fun g => by
    simp only [Pi.mul_apply, Units.val_mul, map_mul]; exact bd_mul (bd_const _) (bd_value _)
  refine ⟨fun g ξ => toPadicComplex₂ (((χ * along π ξ) g : Qp p) * δ g (Z ξ)) / (Ω₀ * Ω ξ), fun g => ?_, fun ξ => ?_⟩
  · simp only [div_eq_mul_inv, mul_inv, hZ, map_sum, map_smul, smul_eq_mul, map_mul toPadicComplex₂]
    exact bd_mul (bd_mul (v g) (bd_sum fun i => bd_mul (v _) (weak (Algebra.linearMap _ ℂ_[p] ∘ₗ δ g ∘ₗ (ga (q i)).toLinearMap ∘ₗ
      LinearMap.mulLeft _ e ∘ₗ LinearMap.mulLeft _ (1 ⊗ₜ x) ∘ₗ tensorAinfToDeRham₂.toLinearMap)
      ((d2 g (q i) e (mem_plus.2 e0) x xf).imp fun C l r => (norm_toCp_eq _).trans_le (l r))))) (bd_mul (bd_const _) inv)
  obtain ⟨z0, z1⟩ := I _ (ch ξ) (fun _ => 1 ⊗ₜ x * tensorAinfToDeRham₂ (X ξ)) _ (hZ ξ)
  have l := ld.mul (ld' ξ)
  rw [add_zero] at l
  obtain ⟨c, P⟩ := Pole.of_polar (ch ξ) z0 (fun g m => by
    obtain ⟨u, mu, -, -, -, e⟩ := z1 g m
    obtain ⟨b, a⟩ := hU u mu
    refine mem_of_eq (zero_mem _) ?_
    rw [twistedCoboundary_apply, galois_deRham_conj, sub_eq_zero] at a
    rw [e, Pi.mul_apply, Units.val_mul, map_mul, map_mul, component_tmul, map_one, PadicHodge.W.sD_mul, ← a, ← per' u b]; ring)
    (by omega) l (mul_ne_zero ne (nz ξ)) (hS _).1 (hS _).2
  exact ⟨_, c, _, P, fun g m => by rw [d1 g _ _ _ _ P.ex m]⟩

end ArtinSoluble.P.DeRhamPeriods₂.HolExp.UnramifiedPeriods₂
