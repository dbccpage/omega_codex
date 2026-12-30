import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.PairingOnSymbols
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.BlochKato
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.PrimitiveElement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Coordinate
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Conjugation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Rational
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Main
noncomputable section
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}
open PadicHodge.G

theorem tilt_ne_zero {v} {I} (hv : L.IsBase I v) (b) : tilt L.D v b ≠ 0 := fun z => by
  have h : ‖L.D.T v 0 b‖ = 0 := by rw [← untilt_tilt]; exact (fl1.zero _).2 z
  rw [norm_addChar, Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)] at h
  have h0 := ((Ser.norm_T_le (D := L.D) 0 0).trans_eq L.rad_zero).antisymm (norm_nonneg _)
  obtain rfl : v = 0 := L.D.inj (funext fun i => AddChar.ext _ _ fun b => by
    obtain rfl | n := eq_or_ne b 0
    · simp
    have k {x} (h : ‖L.D.T x 0 1‖ = 0) : L.D.T x 0 b = 0 := by rw [← norm_eq_zero, norm_addChar, h, Real.zero_rpow (by simpa)]
    rw [Fin.fin_one_eq_zero i, k h.1, k h0])
  exact one_ne_zero (hv.zeros.inj (by simp))

theorem polar_alg {R : Type} [CommRing R] {u u' χ c N N' P P' d d' r r' P₁ r₁ h : R} (hc : IsUnit c) (hu : χ * u' = c * u) (e : u * N * P = u * d)
    (e' : u' * N' * P' = u' * d') (hP : u * P' = u * P₁) (hr : u * r' = u * r₁) (H : c * r₁ * P - r * P₁ = P * P₁ * h) :
    d * d' ∣ χ * (u' * N' * r') * d - u * N * r * d' := by
  have e₁ : u * N' * P₁ = u * d' := hc.mul_left_cancel (by linear_combination χ * e' - (N' * P' - d') * hu - c * N' * hP)
  exact ⟨u * h, by linear_combination N' * r' * d * hu + c * N' * d * hr + u * N * N' * H + (d' * h - c * N' * r₁) * e + (N * r + N * P * h) * e₁⟩

set_option maxHeartbeats 400000 in
theorem one_place (odd : p ≠ 2) (hL : L.IsStd U) (two : 2 ≤ Module.finrank ℚ_[p] K) {v} (hv : L.IsBase (fun _ => emb K s) v) (z : P.Roots p)
    {u} (hu : InTeichmullerDigitSummand U.f u) (u0 : th u ≠ 0) {χ : K →*₀ ℂ_[p]} {k} (hχ : HasIntegerWeights χ k) (hk : 1 ≤ k (emb K s)) {ψ : Γ p → Qp p} (ψ0 : ∀ g, ψ g ≠ 0)
    (H : ∀ g ∈ K.fixingSubgroup, ∃ (a : K) (c : (Qp p)ˣ), ‖a‖ = 1 ∧ (∀ b, σF (s * g * s⁻¹) (tilt L.D v b) = tilt L.D (a • v) b) ∧ χ a = (c : Qp p) ∧
      ψ g • tiltEndomorphismMap (σF (s * g * s⁻¹)) u = (c : Qp p) • u ∧ (g ∈ comm K → a = 1 ∧ c = 1 ∧ ψ g = 1)) :
    ∃ h, IsExp K z ψ s (k (emb K s)) h ∧
      ∀ g ∈ comm K, M.pair (fun a => kc (s * g * s⁻¹) (tm (tilt L.D v (a.e 0))) u) (L.F z (fun _ => emb K s) v χ k) = th u * h g := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hk)
  obtain ⟨Z, hZ⟩ := exists_coord hL two hv
  have mem {a : K} (h : ‖a‖ ≤ 1) : s a ∈ OE (K.map s.toAlgHom) := ⟨⟨a, a.2, rfl⟩, (norm_gal _ _).trans_le h⟩
  have ξm : lubinTateCoordinateRatio U s Z ∈ L.D.holIn (CoefficientIntegersInCp (K.map s.toAlgHom)) := add_mem (con L.D ⟨_, mem U.lt.le⟩).2 (pow_mem hZ.mem _)
  have ξ0 : lubinTateCoordinateRatio U s Z v = 0 := by
    have h1 : Z v ≠ 0 := by simpa [hZ.zero] using hZ.eq_iff 1 0
    have h2 := (hZ.eq_iff U.π 0).2 (by rw [sub_zero]; exact U.lt)
    rw [zero_smul, hZ.zero, hZ.smul, ← pow_sub_one_mul (NeZero.ne _), ← add_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_right h1
  have w : CoefficientIntegersInCp (K.map s.toAlgHom) ≤ CompletedUnramifiedField p K := inf_le_left.trans coefficientFieldInCp_le_completedUnramified
  obtain ⟨ω, hω, -⟩ := Disc.existsUnique_isPeriod z (Disc.holIn_mono w ξm) ξ0
  obtain ⟨E, _, le, r, hr, r0, hF, inv⟩ := hZ.exists_rational (E := K.map s.toAlgHom) hL two hv hω hχ hn (by omega)
  lift r to L.D.holIn (CoefficientIntegersInCp E) using hr
  obtain ⟨ev, he⟩ := exists_ev E L.D (norm_tilt_lt_one (D := L.D) (v := v))
  lift Z to L.D.holIn (CoefficientIntegersInCp E) using Disc.holIn_mono (OI_le_OI_of_le le) hZ.mem
  obtain ⟨ξ, hξ, ξe⟩ : ∃ ξ : L.D.holIn (CoefficientIntegersInCp E), lubinTateCoordinateRatio U s Z.1 = ξ ∧ ξ = con L.D (PadicHodge.inc le ⟨_, mem U.lt.le⟩) + Z ^ (p ^ U.f - 1) := ⟨_, by rfl, rfl⟩
  have sys : L.D.IsSys fun _ => ξ.1 := by
    obtain ⟨ε, l, a, A, e0, hA, h⟩ := (hZ.sys.pow fun _ => p ^ U.f - 1).2
    refine ⟨fun _ => Ser.coe_int _, Max.max ε ‖U.π‖, max_lt l U.lt, a, A, le_max_of_le_left e0, hA, fun i x => ?_⟩
    convert Ser.sub_le' (le_max_of_le_left (h i x)) (le_max_of_le_right (Symb.mul_le (Symb.le_one (hA i 0) x) (norm_emb (emb K s) U.π).le)) using 2
    simp [Matrix.mulVec, dotProduct, ← hξ, lubinTateCoordinateRatio]; ring
  have quot {y} (m : y ∈ Lat (K.map s.toAlgHom)) (h : th y = 0) : ∃ η, u * η * ev ξ = u * y :=
    (exists_quot (U := U) odd (x := ev Z) ((he.res le norm_tilt_lt_one).mem ⟨_, hZ.mem⟩) m (by rw [he.th]; exact ξ0) h).imp fun η h => by
      rw [ξe, map_add, he.con, map_pow, mul_assoc]; exact h u hu
  rw [hξ] at hω hF inv ξm
  clear ξe
  have as : Associated (aD p (xi0 p)) (xiBdRPlus p) := xi0_associated_xi.map (aD p)
  have x0 := as.ne_zero_iff.2 xB_ne_zero
  obtain ⟨η, hη⟩ := quot (ofA_mem_lattice (xi0 p)) ((thetaBdR_eq_zero_iff_xi_dvd _).2 (by rw [cmp_ofA_eq_aD]; exact as.symm.dvd))
  have e (n : ℕ) : u * η ^ n * ev (ξ ^ n) = u * ofA (xi0 p ^ n) := by
    simp only [map_pow]
    induction n with
    | zero => simp
    | succ n ih => linear_combination η * ev ξ * ih + ofA (xi0 p) ^ n * hη
  obtain ⟨_, l, b, hl, hb, ωb⟩ := hω
  obtain rfl := hl.eq
  obtain ⟨m, hm⟩ : aD p (xi0 p) ∣ Rec.mu z := as.dvd.trans (ReciprocityPeriods.mu_assoc (z := z)).symm.dvd
  have one : th η * thD p m * ω = 1 := by
    have := congrArg (cmp 1) hη
    simp only [map_mul, cmp_ofA_eq_aD] at this
    rw [he.eq_lift le w (j := 1) (fun _ _ => rfl) ξ ξm, hb, hm] at this
    have : cmp 1 η * m * b = 1 := mul_left_cancel₀ (mul_ne_zero (ne_zero_of_map (f := thD p) u0) x0) (by linear_combination this)
    simpa [th, ReciprocityPeriods.hasTheta_iff.1 ωb] using congrArg (thD p) this
  have lead : ω ^ n / r.1 v * thD p (m ^ n * cmp 1 (u * η ^ n * ev r)) = th u := by
    rw [map_mul, ← RingHom.comp_apply _ (cmp 1), ← th]
    simp only [map_mul, map_pow, he.th]
    rw [div_mul_eq_mul_div, div_eq_iff r0]; linear_combination th u * r.1 v * congr($one ^ n)
  obtain ⟨h, ex, val⟩ := exists_isExp (K := K) (s := s) (χ := ψ) z (n := n) (by omega) (y := u * η ^ n * ev r) (x := m ^ n * cmp 1 (u * η ^ n * ev r))
    (fun g hg => by
      obtain ⟨a, c, a1, ha, hc, gu, -⟩ := H g hg
      obtain ⟨cm, h, hh, eq⟩ := inv a a1
      rw [hc] at cm eq
      have mor := smul_mor (E := E) hL two hv (fun t h => le (digit_mem_map U h)) a
      have eq : con L.D ⟨_, coe_mem_coefficientIntegersInCp.1 cm⟩ * mor.hom r * ξ ^ n - r * mor.hom (ξ ^ n) = ξ ^ n * mor.hom (ξ ^ n) * ⟨h, hh⟩ := Subtype.ext (funext eq)
      have eq := congrArg ev eq
      have e' := congrArg (tiltEndomorphismMap (σF (s * g * s⁻¹))) (e n)
      have cp := he.comp (φ := (a • ·)) (he.map ha) le mor (fun E _ h => smul_mor hL two hv h a) hu
      simp only [map_sub, map_mul, he.con, Algebra.smul_def] at eq e' gu ⊢
      exact polar_alg (c.isUnit.map (algebraMap _ _)) gu (e n) e' (cp _) (cp r) eq)
    (fun j => by
      by_cases z : cmp j u = 0
      · simp [z]
      by_cases un : IsUnit (cmp j (ev ξ))
      · refine .inr ((un.pow n).dvd_mul_right.1 ⟨cmp j (u * ev r), ?_⟩)
        have := congrArg (cmp j) (e n)
        simp only [map_mul, map_pow, cmp_ofA_eq_aD] at this ⊢
        linear_combination cmp j (ev r) * this
      rw [PadicHodge.G.D_unit, not_not] at un
      have key {a : K} (h : ‖a‖ ≤ 1) : j (s a) = s a := by
        obtain ⟨b, hb⟩ := ai.surj ⟨_, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (coe_mem_coefficientIntegersInCp.2 (mem h)).2⟩
        obtain ⟨η, e⟩ := quot (sub_mem (alg_mem (mem h)) (ofA_mem_lattice b)) (by rw [map_sub, th_alg, theta_ofA, hb, sub_self])
        have e := congrArg (cmp j) e
        simp only [map_mul, mul_assoc, map_sub, cmp_alg, cmp_ofA_eq_aD] at e
        simpa [un, thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus, hb, sub_eq_zero] using congrArg (thD p) (mul_left_cancel₀ z e).symm
      exact .inl fun a => (le_total ‖a‖ 1).elim key fun h => by simpa using key (a := a⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h))
    (by rw [hm, map_pow]; ring) (right_ne_zero_of_mul (lead.trans_ne u0)) ψ0
  refine ⟨h, hn ▸ ex, fun g hg => ?_⟩
  obtain ⟨a, c, -, ha, -, gu, o⟩ := H g (Subgroup.commutator_le_self _ hg)
  obtain ⟨rfl, rfl, ψ1⟩ := o hg
  have cg : s * g * s⁻¹ ∈ commutator (Γ p) := Subgroup.Normal.conj_mem inferInstance _ (Subgroup.commutator_mono le_top le_top hg) s
  have val := val g hg ψ1
  generalize s * g * s⁻¹ = g' at ha gu cg val ⊢
  simp only [ψ1, Units.val_one, one_smul] at ha gu
  have fx (f) : tiltEndomorphismMap (σF g') (ev f) = ev f := (he.map ha).unique he f
  have fN : u * tiltEndomorphismMap (σF g') (η ^ n) = u * η ^ n := cmp_injective fun j => mul_right_cancel₀ (pow_ne_zero n x0) (by
    have e' := congrArg (tiltEndomorphismMap (σF g')) (e n)
    simp only [map_mul, gu, fx, wmap_ofA_eq_wittVector_map, show WittVector.map (σF g') (xi0 p ^ n) = xi0 p ^ n by simp [xi0, commutator_fix_ep cg]] at e'
    rw [← map_pow (aD p), ← cmp_ofA_eq_aD (j := j), ← map_mul, ← map_mul]
    congr 1; linear_combination η ^ n * e' - tiltEndomorphismMap (σF g') (η ^ n) * e n)
  have := he.pair (tilt_ne_zero hv) (fun f => kap_one cg (by rw [map_mul, gu, fx])) (P := ξ ^ n) (sys.pow fun _ => n)
    ((map_pow WittVector.constantCoeff (xi0 p) n).trans_ne (pow_ne_zero n xi0_coeff_zero_ne_zero)) (e n) r
  rw [← lead, mul_assoc _ _ (h g), ← this.trans (val (by rw [map_mul, map_mul, gu, fN, fx])), hF, M.pair, M.pair, ← tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

end ArtinSoluble.C.Rec.Leg
