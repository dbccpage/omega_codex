import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.StableLattice.IntegralSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Equivariance.IteratedInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.Limit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.TwoRadiiStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Equivariance.PolynomialShiftStatement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

def operatorIterateDecay : Prop :=
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C')
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C'))
    (B : polydiscConnectionBundle p C' g act d) (x la' : C'), 0 < p → (p : ℝ) < ‖la'‖ →
    ∀ r ∈ admissibleNormRadii C' p, (∃ s : ℝ, s < ‖la'‖ ∧ ∃ K : ℝ, ∀ w ∈ idempotentBundleSections (B.e r) r,
          ∀ k : ℕ, vectorGaussNorm r ((shiftedConnection B x)^[k] w) ≤ K * s ^ k * vectorGaussNorm r w) →
      ∃ n0 : ℕ, ∀ j i, polyradiusGaussNorm (fun _ : Fin g => r)
        ((normalizedShiftedConnection B x la')^[n0 + 1] (fun l => B.e r l j) i) ≤ 1

def bundleCharpolyEquivariance : Prop :=
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CharZero C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    baseFieldGroupSetting p C' G → isPolydiscActionSetting p actC act d →
    ∀ (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d), isAdmissibleBundleFactor B →
    ∀ (x la' : C') (hla : (p : ℝ) < ‖la'‖),
    (∀ r ∈ admissibleNormRadii C' p, ∃ s : ℝ, s < ‖la'‖ ∧ ∃ K : ℝ, ∀ w ∈ idempotentBundleSections (B.e r) r,
          ∀ k : ℕ, vectorGaussNorm r ((shiftedConnection B x)^[k] w) ≤ K * s ^ k * vectorGaussNorm r w) →
    ∀ σ : G, ∃ c t : C', ‖c‖ = 1 ∧ ‖t‖ ≤ 1 ∧ c * actC σ la' = B.v σ * la' ∧
    ∀ (r : ℝ) (hr : r ∈ admissibleNormRadii C' p)
      (hd : ∀ f ∈ tateAlgebraEqualRadius C' g r, d f ∈ tateAlgebraEqualRadius C' g r ∧
        polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r)
      (hp : 0 < p) [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] (n0 : ℕ)
      (hdec : ∀ j i, polyradiusGaussNorm (fun _ : Fin g => r)
        ((normalizedShiftedConnection B x la')^[n0 + 1] (fun l => B.e r l j) i) ≤ 1)
      (b : Fin B.m → (Fin B.n → tateGaussField C' g (uniformPolyradius g r)))
      (A : Matrix (Fin B.m) (Fin B.m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g (uniformPolyradius g r)))),
      (bundleOperatorData B hr hd hp x la' hla n0 hdec).IsStable b A →
      ∃ (τK : tateGaussField C' g (uniformPolyradius g r) ≃+* tateGaussField C' g (uniformPolyradius g r)),
        (∀ y, ‖τK y‖ = ‖y‖) ∧
        (∀ f (hf : f ∈ tateAlgebraEqualRadius C' g r) (hf' : act σ f ∈ tateAlgebraEqualRadius C' g r),
          τK (algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) _ ⟨f, hf⟩) =
            algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) _ ⟨act σ f, hf'⟩) ∧
        ∀ k, ‖(Matrix.charpoly ((constToGaussFieldHom (C' := C') (g := g) r c)⁻¹ • (A.map Subtype.val).map τK +
            constToGaussFieldHom (C' := C') (g := g) r t • (1 : Matrix (Fin B.m) (Fin B.m) _))).coeff k -
          (A.charpoly.coeff k : tateGaussField C' g (uniformPolyradius g r))‖ ≤
          (bundleOperatorData B hr hd hp x la' hla n0 hdec).ε0

theorem exists_le_norm_lt_one {C' : Type*} [NontriviallyNormedField C'] [IsAlgClosed C'] {p : ℕ}
    (hpn : ‖(p : C')‖ = (p : ℝ)⁻¹) (hp1 : (1 : ℝ) < p) {a : ℝ} (ha : a < 1) :
    ∃ z : C', a ≤ ‖z‖ ∧ ‖z‖ < 1 := by
  have hpi : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hpi1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpi (max_lt ha one_pos : max a 0 < 1)
  have hN0 : N ≠ 0 := by
    rintro rfl; simp at hN; linarith
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p : C') (Nat.pos_of_ne_zero hN0)
  have hzN : ‖z‖ ^ N = (p : ℝ)⁻¹ := by rw [← norm_pow, hz, hpn]
  refine ⟨z, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    have h1 : ‖z‖ < max a 0 := lt_of_lt_of_le hc (le_max_left _ _)
    have h2 : ‖z‖ ^ N < (max a 0) ^ N := pow_lt_pow_left₀ h1 (norm_nonneg _) hN0
    linarith
  · by_contra hc
    push_neg at hc
    have : 1 ≤ ‖z‖ ^ N := one_le_pow₀ hc
    linarith

def scaledConnectionHom {p : ℕ} {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G]
    {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
    {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
    (B : polydiscConnectionBundle p C' g act d) (x la' : C') :
    (Fin B.n → MvPowerSeries (Fin g) C') →+ (Fin B.n → MvPowerSeries (Fin g) C') where
  toFun := normalizedShiftedConnection B x la'
  map_zero' := by funext i; simp [normalizedShiftedConnection, shiftedConnection]
  map_add' v w := by
    funext i
    simp only [normalizedShiftedConnection, shiftedConnection, map_add, smul_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

theorem norm_coeff_le_of_gaussNorm_le {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    {S : Set ℝ} (hS : ∀ r ∈ S, 0 < r ∧ r < 1) (hS1 : ∀ η : ℝ, η < 1 → ∃ r ∈ S, η < r)
    {f : MvPowerSeries (Fin g) C'} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ r ∈ S, f ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) f ≤ M) (I : Fin g →₀ ℕ) :
    ‖coeff I f‖ ≤ M := by
  refine le_of_forall_pos_le_add fun η' hη' => ?_
  have hMη : M / (M + η') < 1 ∨ M = 0 := by
    rcases eq_or_lt_of_le hM with h | h
    · right; exact h.symm
    · left; rw [div_lt_one (by linarith)]; linarith
  rcases hMη with hlt | h0
  · obtain ⟨η, hη1, hη⟩ := bernoulli_exists_lt_one_forall_le_pow (Finsupp.degree I) hlt
    obtain ⟨r, hrS, hr⟩ := hS1 η hη1
    have hw := hη r hr
    have hwp : 0 < r ^ (Finsupp.degree I) := pow_pos (hS r hrS).1 _
    have h1 := (norm_coeff_mul_pow_le_polyradiusGaussNorm (hf r hrS).1 I).trans (hf r hrS).2
    rw [div_le_iff₀ (by linarith)] at hw
    by_contra hc
    push_neg at hc
    nlinarith [norm_nonneg (coeff I f)]
  · subst h0
    obtain ⟨r, hrS, -⟩ := hS1 0 one_pos
    have hwp : 0 < r ^ (Finsupp.degree I) := pow_pos (hS r hrS).1 _
    have h1 := (norm_coeff_mul_pow_le_polyradiusGaussNorm (hf r hrS).1 I).trans (hf r hrS).2
    have : ‖coeff I f‖ * r ^ (Finsupp.degree I) ≤ 0 := h1
    have h2 : ‖coeff I f‖ ≤ 0 := by
      by_contra hc; push_neg at hc; nlinarith
    linarith

theorem charPolyBoundTheorem_of_equivariance_of_decay (hCD : charpolyApproxCompatibleRadii) (hSh : charpolyShiftCongruence) (hSig : bundleCharpolyEquivariance) (hDec : operatorIterateDecay) :
    charPolyBoundTheorem := by
  intro p C' _ _ g G _ _ actC act d hbase hStar hINV m
  have hbase0 := hbase
  have hStar0 := hStar
  obtain ⟨hpP, hcomp, halg, hchar, hpn, -, -, -⟩ := hbase
  haveI := hcomp; haveI := halg; haveI := hchar
  have hp0 : 0 < p := hpP.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
  have hsq1 : 1 < Real.sqrt p := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one hp1
  set e1 : ℝ := (Real.sqrt p)⁻¹ with hyp390
  have he1 : e1 < 1 := inv_lt_one_of_one_lt₀ hsq1
  have he1p : 0 < e1 := inv_pos.mpr (by linarith)
  obtain ⟨hiso, -, hsemi, hconst, -, hactr, hder⟩ := hStar
  obtain ⟨εr, hεr1, he1εr, hεr0, hyp187⟩ :=
    norm_coeff_le_of_iterated_invariance actC act hsemi hconst hINV e1 he1 m
  obtain ⟨ε', hε'lo, hε'hi⟩ := exists_le_norm_lt_one hpn hp1 (max_lt hεr1 he1 : max εr e1 < 1)
  have hrp := rpow_neg_half_eq_inv_sqrt hp0
  refine ⟨ε', ?_, hε'hi, ?_⟩
  · rw [hrp]; exact le_trans (le_max_right _ _) hε'lo
  intro B hBm hSB x la' hla hgr
  subst hBm
  classical
  set L := ‖la'‖ with hL
  have hL0 : 0 < L := lt_trans (by exact_mod_cast hp0) hla
  have hL1 : 1 ≤ L := le_trans hp1.le hla.le
  have hla0 : la' ≠ 0 := norm_pos_iff.mp hL0
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
  have hs0 : 0 < Real.sqrt p := by linarith
  set ε0 : ℝ := Real.sqrt p / L with hε0def
  have hε0p : 0 < ε0 := div_pos hs0 hL0
  have hε0e1 : ε0 < e1 := by
    rw [hε0def, hyp390, div_lt_iff₀ hL0, inv_mul_eq_div, lt_div_iff₀ hs0, hsq]; exact hla
  set S := admissibleNormRadii C' p with hSdef
  have hS : ∀ r ∈ S, 0 < r ∧ r < 1 := fun r hr => ⟨admissible_radius_pos hr hp0, hr.2.1⟩
  have hS1 : ∀ η : ℝ, η < 1 → ∃ r ∈ S, η < r := by
    intro η hη
    obtain ⟨z, hz1, hz2⟩ := exists_le_norm_lt_one hpn hp1
      (max_lt (by linarith : (η + 1) / 2 < 1) he1 : max ((η + 1) / 2) e1 < 1)
    refine ⟨‖z‖, ⟨?_, hz2, z, rfl⟩, ?_⟩
    · rw [hrp]; exact le_trans (le_max_right _ _) hz1
    · linarith [le_trans (le_max_left _ _) hz1]
  have hF : ∀ r ∈ S, Fact (∀ i : Fin g, 0 < uniformPolyradius g r i) := fun r hr =>
    ⟨fun _ => admissible_radius_pos hr hp0⟩
  choose n0 hdec using fun r (hr : r ∈ S) =>
    hDec p C' g G (fun σ f => act σ f) d B x la' hp0 hla r hr (hgr r hr)
  let X : ∀ r (hr : r ∈ S), gaussPointOperatorData (C' := C') (uniformPolyradius g r) B.n B.m := fun r hr =>
    bundleOperatorData B hr (hder r hr) hp0 x la' hla (n0 r hr) (hdec r hr)
  have hXε : ∀ r hr, (X r hr).ε0 = ε0 := fun r hr => rfl
  have hc0 : ∃ c0 : C', ‖c0‖ = ε0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (p : C') two_pos
    refine ⟨(s * la')⁻¹, ?_⟩
    have hs2 : ‖s‖ ^ 2 = (p : ℝ)⁻¹ := by rw [← norm_pow, hs, hpn]
    have hsn : ‖s‖ = (Real.sqrt p)⁻¹ := by
      rw [← Real.sqrt_inv, ← hs2, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_inv, norm_mul, hsn, hε0def, ← hL]
    field_simp
  have hCDapp : ∀ r (hr : r ∈ S) r' (hr' : r' ∈ S) [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)]
      [Fact (∀ i : Fin g, 0 < uniformPolyradius g r' i)], r' ≤ r → ∃ q : ℕ → MvPowerSeries (Fin g) C',
      (∀ k, q k ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) (q k) ≤ 1) ∧
      (∀ b A, (X r hr).IsStable b A →
        ∀ k (h : q k ∈ polyradiusTateAlgebra C' g (uniformPolyradius g r)),
        ‖algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) (tateGaussField C' g (uniformPolyradius g r)) ⟨q k, h⟩ -
          (A.charpoly.coeff k : tateGaussField C' g (uniformPolyradius g r))‖ ≤ ε0) ∧
      (∀ b A, (X r' hr').IsStable b A →
        ∀ k (h : q k ∈ polyradiusTateAlgebra C' g (uniformPolyradius g r')),
        ‖algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r')) (tateGaussField C' g (uniformPolyradius g r')) ⟨q k, h⟩ -
          (A.charpoly.coeff k : tateGaussField C' g (uniformPolyradius g r'))‖ ≤ ε0) := by
    intro r hr r' hr' _ _ hle
    refine hCD C' g r r' (hS r' hr').1 hle (hS r hr).2 hr.2.2 hr'.2.2 B.n B.m d la'⁻¹ ?_
      (X r hr) (X r' hr') (fun f => rfl) (fun f => rfl) rfl hε0p (lt_trans hε0e1 he1) ?_ hc0
      (B.idempotent_compat r hr r' hr' hle).1 (B.idempotent_compat r hr r' hr' hle).2 (scaledConnectionHom B x la')
      (fun w => rfl) (fun w => rfl)
    · rintro s hs f hf
      rcases hs with rfl | hs
      · exact hder s hr f hf
      · rw [Set.mem_singleton_iff] at hs; subst hs; exact hder s hr' f hf
    · change ‖la'⁻¹‖ / r' ≤ Real.sqrt p / L
      rw [norm_inv, ← hL, div_eq_mul_inv, div_eq_mul_inv, mul_comm (Real.sqrt p)]
      exact mul_le_mul_of_nonneg_left (inv_radius_le_sqrt_prime hr' hp0) (inv_nonneg.mpr hL0.le)
  have hgap : ∀ r (hr : r ∈ S) [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] (Q1 Q2 : MvPowerSeries (Fin g) C')
      (h1 : Q1 ∈ tateAlgebraEqualRadius C' g r) (h2 : Q2 ∈ tateAlgebraEqualRadius C' g r) (y : tateGaussField C' g (uniformPolyradius g r)) (ε : ℝ),
      ‖algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) (tateGaussField C' g (uniformPolyradius g r)) ⟨Q1, h1⟩ - y‖ ≤ ε →
      ‖algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) (tateGaussField C' g (uniformPolyradius g r)) ⟨Q2, h2⟩ - y‖ ≤ ε →
      polyradiusGaussNorm (fun _ : Fin g => r) (Q1 - Q2) ≤ ε := by
    intro r hr _ Q1 Q2 h1 h2 y ε e1' e2'
    have h12 : Q1 - Q2 ∈ tateAlgebraEqualRadius C' g r := Subring.sub_mem _ h1 h2
    have := norm_algebraMap_tateGaussField_eq_gaussNorm (C' := C') (uniformPolyradius g r) ⟨Q1 - Q2, h12⟩
    change _ = polyradiusGaussNorm (fun _ : Fin g => r) (Q1 - Q2) at this
    rw [← this]
    have e : (⟨Q1 - Q2, h12⟩ : polyradiusTateAlgebra C' g (uniformPolyradius g r)) = ⟨Q1, h1⟩ - ⟨Q2, h2⟩ := rfl
    rw [e, map_sub, show ∀ a b : tateGaussField C' g (uniformPolyradius g r), a - b = (a - y) - (b - y) from
      fun a b => by ring, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1' ?_)
    rwa [norm_neg]
  have hrestr : ∀ r ∈ S, ∀ r' ∈ S, r' ≤ r → ∀ f ∈ tateAlgebraEqualRadius C' g r,
      f ∈ tateAlgebraEqualRadius C' g r' ∧ polyradiusGaussNorm (fun _ : Fin g => r') f ≤ polyradiusGaussNorm (fun _ : Fin g => r) f := by
    intro r hr r' hr' hle f hf
    have h := tateRestrictionBound_thm (C' := C') (g := g) (fun _ => r) (fun _ => r')
      (fun _ => (hS r' hr').1) (fun _ => hle)
    exact ⟨h.1 hf, h.2 f hf⟩
  choose qq hqq using fun r (hr : r ∈ S) => @hCDapp r hr r hr (hF r hr) (hF r hr) le_rfl
  let qf : ℕ → ℝ → MvPowerSeries (Fin g) C' := fun k r => if hr : r ∈ S then qq r hr k else 0
  have hqf : ∀ k r (hr : r ∈ S), qf k r = qq r hr k := fun k r hr => by simp [qf, hr]
  have hdiff : ∀ k, ∀ r ∈ S, ∀ r' ∈ S, r' ≤ r →
      polyradiusGaussNorm (fun _ : Fin g => r') (qf k r - qf k r') ≤ ε0 := by
    intro k r hr r' hr' hle
    rw [hqf k r hr, hqf k r' hr']
    haveI := hF r hr
    haveI := hF r' hr'
    obtain ⟨q2, hq2a, hq2b, hq2c⟩ := @hCDapp r hr r' hr' (hF r hr) (hF r' hr') hle
    obtain ⟨b, A, hst, -⟩ := (X r hr).exists_stable
    obtain ⟨b', A', hst', -⟩ := (X r' hr').exists_stable
    have m1 : qq r hr k ∈ tateAlgebraEqualRadius C' g r := ((hqq r hr).1 k).1
    have m2 : q2 k ∈ tateAlgebraEqualRadius C' g r := (hq2a k).1
    have m1' := (hrestr r hr r' hr' hle _ m1).1
    have m2' := (hrestr r hr r' hr' hle _ m2).1
    have m3 : qq r' hr' k ∈ tateAlgebraEqualRadius C' g r' := ((hqq r' hr').1 k).1
    have g1 : polyradiusGaussNorm (fun _ : Fin g => r) (qq r hr k - q2 k) ≤ ε0 :=
      hgap r hr _ _ m1 m2 _ ε0 ((hqq r hr).2.1 b A hst k m1) (hq2b b A hst k m2)
    have g1' : polyradiusGaussNorm (fun _ : Fin g => r') (qq r hr k - q2 k) ≤ ε0 :=
      ((hrestr r hr r' hr' hle _ (Subring.sub_mem _ m1 m2)).2).trans g1
    have g2 : polyradiusGaussNorm (fun _ : Fin g => r') (q2 k - qq r' hr' k) ≤ ε0 :=
      hgap r' hr' _ _ m2' m3 _ ε0 (hq2c b' A' hst' k m2') ((hqq r' hr').2.1 b' A' hst' k m3)
    have e : qq r hr k - qq r' hr' k = (qq r hr k - q2 k) + (q2 k - qq r' hr' k) := by ring
    rw [e]
    exact (polyradiusGaussNorm_add_le_max (fun _ => (hS r' hr').1) (Subring.sub_mem _ m1' m2')
      (Subring.sub_mem _ m2' m3)).trans (max_le g1' g2)
  choose Poo hPoo1 hPoo2 using fun k => charpolyCoeffLimit_thm C' g S ε0 e1 hS hS1 hε0p.le hε0e1 he1.le (qf k)
    (fun r hr => by rw [hqf k r hr]; exact (hqq r hr).1 k) (hdiff k)
  let P' : ℕ → MvPowerSeries (Fin g) C' := fun k => if k < B.m then Poo k else if k = B.m then 1 else 0
  have hP'1 : ∀ k I, ‖coeff I (P' k)‖ ≤ 1 := by
    intro k I
    simp only [P']
    split_ifs
    · exact hPoo1 k I
    · rw [coeff_one]; split_ifs <;> simp
    · simp
  have hP'mem : ∀ r ∈ S, ∀ k, P' k ∈ tateAlgebraEqualRadius C' g r := fun r hr k =>
    mem_tateAlgebraEqualRadius_of_norm_coeff_le_one (hS r hr).1.le (hS r hr).2 (hP'1 k)
  have hvalid : ∀ r (hr : r ∈ S) [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] b A, (X r hr).IsStable b A →
      ∀ k, ‖algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) (tateGaussField C' g (uniformPolyradius g r)) ⟨P' k, hP'mem r hr k⟩ -
        (A.charpoly.coeff k : tateGaussField C' g (uniformPolyradius g r))‖ ≤ e1 := by
    intro r hr _ b A hst k
    have hmon := A.charpoly_monic
    have hdeg : A.charpoly.natDegree = B.m := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rcases lt_trichotomy k B.m with hk | hk | hk
    · have e : (⟨P' k, hP'mem r hr k⟩ : polyradiusTateAlgebra C' g (uniformPolyradius g r)) =
          ⟨Poo k, (hPoo2 k r hr).1⟩ := Subtype.ext (by simp [P', hk])
      rw [e]
      have mq : qq r hr k ∈ tateAlgebraEqualRadius C' g r := ((hqq r hr).1 k).1
      have h1 := (hqq r hr).2.1 b A hst k mq
      have h2 : polyradiusGaussNorm (fun _ : Fin g => r) (Poo k - qq r hr k) ≤ e1 := by
        rw [← hqf k r hr]; exact (hPoo2 k r hr).2
      have h3 := norm_algebraMap_tateGaussField_eq_gaussNorm (C' := C') (uniformPolyradius g r) ⟨Poo k - qq r hr k, Subring.sub_mem _ (hPoo2 k r hr).1 mq⟩
      change _ = polyradiusGaussNorm (fun _ : Fin g => r) (Poo k - qq r hr k) at h3
      have e2 : (⟨Poo k - qq r hr k, Subring.sub_mem _ (hPoo2 k r hr).1 mq⟩ : polyradiusTateAlgebra C' g (uniformPolyradius g r)) =
          ⟨Poo k, (hPoo2 k r hr).1⟩ - ⟨qq r hr k, mq⟩ := rfl
      rw [e2, map_sub] at h3
      rw [show ∀ a b c : tateGaussField C' g (uniformPolyradius g r), a - c = (a - b) + (b - c) from fun a b c => by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h3 ▸ h2) (h1.trans hε0e1.le))
    · subst hk
      have e : (⟨P' B.m, hP'mem r hr B.m⟩ : polyradiusTateAlgebra C' g (uniformPolyradius g r)) = 1 :=
        Subtype.ext (by simp [P'])
      have hc : A.charpoly.coeff B.m = 1 := by
        have := hmon.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg] at this
      rw [e, map_one, hc]
      simp [he1p.le]
    · have e : (⟨P' k, hP'mem r hr k⟩ : polyradiusTateAlgebra C' g (uniformPolyradius g r)) = 0 :=
        Subtype.ext (by simp [P', hk.ne', Nat.not_lt.mpr hk.le])
      have hc : A.charpoly.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hk)
      rw [e, map_zero, hc]
      simp [he1p.le]
  let cs : ℕ → MvPowerSeries (Fin g) C' := fun j => MvPowerSeries.C (la' ^ j) * P' (B.m - j)
  have hcs : ∀ k I, ‖coeff I (cs k)‖ ≤ ‖la'‖ ^ k := by
    intro k I
    simp only [cs, coeff_C_mul, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hP'1 _ I)
  have hcs0 : cs 0 = 1 := by simp [cs, P']
  have hσ : ∀ σ : G, ∃ δ : C', ‖δ‖ ≤ ‖la'‖ ∧ ∀ k, 1 ≤ k → k ≤ B.m → ∀ I, I ≠ 0 →
      ‖coeff I (act σ (cs k) - cs k - shiftedCoeffLowerSum B.m k δ cs)‖ ≤ e1 * ‖la'‖ ^ k := by
    intro σ
    obtain ⟨c, t, hc1, ht1, hct, hsig⟩ := hSig p C' g G actC act d hbase0 hStar0 B hSB x la' hla hgr σ
    refine ⟨la' * t, ?_, fun k hk1 hkm I hI => ?_⟩
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht1
    refine norm_coeff_le_of_gaussNorm_le hS hS1 (mul_nonneg he1p.le (pow_nonneg (norm_nonneg _) _)) (fun r hr => ?_) I
    haveI := hF r hr
    obtain ⟨b, A, hst, -⟩ := (X r hr).exists_stable
    obtain ⟨τK, hτiso, hτc, hcp⟩ := hsig r hr (hder r hr) hp0 (n0 r hr) (hdec r hr) b A hst
    have hmP := hP'mem r hr
    have hmA : ∀ j, act σ (P' j) ∈ tateAlgebraEqualRadius C' g r := fun j => (hactr r hr σ (P' j) (hmP j)).1
    set ι := algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) (tateGaussField C' g (uniformPolyradius g r)) with hι
    let PR : ℕ → polyradiusTateAlgebra C' g (uniformPolyradius g r) := fun j => ⟨P' j, hmP j⟩
    let AR : ℕ → polyradiusTateAlgebra C' g (uniformPolyradius g r) := fun j => ⟨act σ (P' j), hmA j⟩
    let cR : C' → polyradiusTateAlgebra C' g (uniformPolyradius g r) := fun a => tateConst (uniformPolyradius g r) a
    let eR : polyradiusTateAlgebra C' g (uniformPolyradius g r) := cR (actC σ la' ^ k) * AR (B.m - k) - cR (la' ^ k) * PR (B.m - k) -
      ∑ j ∈ Finset.range k,
        cR ((((B.m - j).choose (k - j) : ℕ) : C') * (la' * t) ^ (k - j) * la' ^ j) * PR (B.m - j)
    have heR : (eR : MvPowerSeries (Fin g) C') = act σ (cs k) - cs k - shiftedCoeffLowerSum B.m k (la' * t) cs := by
      simp only [eR, cR, AR, PR, cs, shiftedCoeffLowerSum, tateConst, hsemi, map_pow, map_mul, ringAction_C_eq_C_actC actC act hsemi,
        AddSubgroupClass.coe_sub, MulMemClass.coe_mul, AddSubmonoidClass.coe_finset_sum, mul_assoc]
    refine ⟨heR ▸ eR.2, ?_⟩
    have hg : polyradiusGaussNorm (fun _ : Fin g => r) (act σ (cs k) - cs k - shiftedCoeffLowerSum B.m k (la' * t) cs) = ‖ι eR‖ := by
      rw [← heR, hι, norm_algebraMap_tateGaussField_eq_gaussNorm]
    rw [hg]
    set y : ℕ → tateGaussField C' g (uniformPolyradius g r) := fun j => ι (PR j) with hy
    set χ : ℕ → tateGaussField C' g (uniformPolyradius g r) := fun j => (A.charpoly.coeff j : tateGaussField C' g (uniformPolyradius g r)) with hχ
    have hyχ : ∀ j, ‖y j - χ j‖ ≤ e1 := fun j => hvalid r hr b A hst j
    have hAR : ∀ j, ι (AR j) = τK (y j) := fun j => (hτc (P' j) (hmP j) (hmA j)).symm
    have hcR : ∀ a, ι (cR a) = constToGaussFieldHom (C' := C') (g := g) r a := fun a => rfl
    set φ := constToGaussFieldHom (C' := C') (g := g) r with hφ
    have hιe : ι eR = φ (actC σ la') ^ k * τK (y (B.m - k)) - φ la' ^ k * y (B.m - k) -
        ∑ j ∈ Finset.range k, (((B.m - j).choose (k - j) : ℕ) : tateGaussField C' g (uniformPolyradius g r)) *
          (φ la' * φ t) ^ (k - j) * (φ la' ^ j * y (B.m - j)) := by
      simp only [eR, map_sub, map_mul, map_sum, hcR, hAR, map_pow, map_natCast]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hχA : ∀ j, (A.map Subtype.val).charpoly.coeff j = χ j := by
      intro j
      rw [show A.map Subtype.val = A.map (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g (uniformPolyradius g r))).subtype from rfl,
        Matrix.charpoly_map, Polynomial.coeff_map]
      rfl
    have hAint : ∀ i j, ‖(A.map Subtype.val) i j‖ ≤ 1 := fun i j => (A i j).2
    have hsh := hSh (tateGaussField C' g (uniformPolyradius g r)) B.m (A.map Subtype.val) τK (φ c) (φ t) (φ la')
      (φ (actC σ la')) (φ (B.v σ)) ε0 e1 hAint hτiso (by rw [hφ, norm_phi_uniformPolyradius]; exact hc1)
      (by rw [← map_mul, ← map_mul, hct])
      (by
        rw [← map_one φ, ← map_sub, hφ, norm_phi_uniformPolyradius]
        refine (hSB.2.2 σ).trans ?_
        rw [hyp390]
        exact (inv_le_inv₀ (by linarith) hs0).mpr (by nlinarith))
      (by rw [hφ, norm_phi_uniformPolyradius]; exact ht1)
      (by rw [hφ, norm_phi_uniformPolyradius, norm_phi_uniformPolyradius]; exact hiso σ la')
      (by rw [hφ, norm_phi_uniformPolyradius]; exact hL1) hε0p.le hε0e1.le
      (fun j => by rw [hχA]; exact hcp j) k hk1 hkm
    simp only [hχA] at hsh
    rw [hιe]
    have hφl : ‖φ la'‖ = ‖la'‖ := by rw [hφ, norm_phi_uniformPolyradius]
    have hφs : ‖φ (actC σ la')‖ = ‖la'‖ := by rw [hφ, norm_phi_uniformPolyradius]; exact hiso σ la'
    have hφt : ‖φ t‖ ≤ 1 := by rw [hφ, norm_phi_uniformPolyradius]; exact ht1
    rw [hφl] at hsh
    have eq : φ (actC σ la') ^ k * τK (y (B.m - k)) - φ la' ^ k * y (B.m - k) -
        ∑ j ∈ Finset.range k, (((B.m - j).choose (k - j) : ℕ) : tateGaussField C' g (uniformPolyradius g r)) *
          (φ la' * φ t) ^ (k - j) * (φ la' ^ j * y (B.m - j)) =
      (φ (actC σ la') ^ k * τK (χ (B.m - k)) - φ la' ^ k * χ (B.m - k) -
        ∑ j ∈ Finset.range k, (((B.m - j).choose (k - j) : ℕ) : tateGaussField C' g (uniformPolyradius g r)) *
          (φ la' * φ t) ^ (k - j) * (φ la' ^ j * χ (B.m - j))) +
      (φ (actC σ la') ^ k * τK (y (B.m - k) - χ (B.m - k)) - φ la' ^ k * (y (B.m - k) - χ (B.m - k)) -
        ∑ j ∈ Finset.range k, (((B.m - j).choose (k - j) : ℕ) : tateGaussField C' g (uniformPolyradius g r)) *
          (φ la' * φ t) ^ (k - j) * (φ la' ^ j * (y (B.m - j) - χ (B.m - j)))) := by
      rw [map_sub]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [eq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsh ?_)
    have hM : 0 ≤ e1 * ‖la'‖ ^ k := mul_nonneg he1p.le (pow_nonneg (norm_nonneg _) _)
    rw [sub_eq_add_neg, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_pow, hφs, hτiso, mul_comm]
        exact mul_le_mul_of_nonneg_right (hyχ _) (pow_nonneg (norm_nonneg _) _)
      · rw [norm_neg, norm_mul, norm_pow, hφl, mul_comm]
        exact mul_le_mul_of_nonneg_right (hyχ _) (pow_nonneg (norm_nonneg _) _)
    · rw [norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, hφl]
      have h1 : ‖(((B.m - j).choose (k - j) : ℕ) : tateGaussField C' g (uniformPolyradius g r))‖ ≤ 1 :=
        IsUltrametricDist.norm_natCast_le_one _ _
      have h2 : (‖la'‖ * ‖φ t‖) ^ (k - j) ≤ ‖la'‖ ^ (k - j) :=
        pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_le_of_le_one_right (norm_nonneg _) hφt) _
      calc ‖(((B.m - j).choose (k - j) : ℕ) : tateGaussField C' g (uniformPolyradius g r))‖ * (‖la'‖ * ‖φ t‖) ^ (k - j) *
            (‖la'‖ ^ j * ‖y (B.m - j) - χ (B.m - j)‖)
          ≤ 1 * ‖la'‖ ^ (k - j) * (‖la'‖ ^ j * e1) := by
            gcongr
            exact hyχ _
        _ = e1 * ‖la'‖ ^ k := by
            rw [one_mul, mul_comm (‖la'‖ ^ j) e1, ← mul_assoc, mul_comm (‖la'‖ ^ (k - j)) e1, mul_assoc,
              ← pow_add, Nat.sub_add_cancel hjk.le]
  have hcoef := hyp187 la' hla0 cs hcs hcs0 hσ
  have hPc : ∀ j ≤ B.m, ∀ I, I ≠ 0 → ‖coeff I (P' j)‖ ≤ εr := by
    intro j hj I hI
    have := hcoef (B.m - j) (Nat.sub_le _ _) I hI
    simp only [cs, coeff_C_mul, norm_mul, norm_pow, Nat.sub_sub_self hj] at this
    rw [mul_comm] at this
    exact le_of_mul_le_mul_right this (pow_pos hL0 _)
  let P₀ : Polynomial C' := ∑ k ∈ Finset.range (B.m + 1), Polynomial.monomial k (constantCoeff (P' k))
  have hP'big : ∀ k, B.m < k → P' k = 0 := fun k hk => by
    simp [P', hk.ne', Nat.not_lt.mpr hk.le]
  have hP₀c : ∀ k, P₀.coeff k = constantCoeff (P' k) := by
    intro k
    simp only [P₀, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · rw [Finset.mem_range, not_lt] at hk
      rw [hP'big k (by omega), map_zero]
  have hP₀m : P₀.coeff B.m = 1 := by
    rw [hP₀c]; simp [P']
  have hP₀deg : P₀.natDegree = B.m := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hP₀m]; exact one_ne_zero)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hP₀c, hP'big N (by exact_mod_cast hN), map_zero]
  have hP₀1 : ∀ i, ‖P₀.coeff i‖ ≤ 1 := fun i => by
    rw [hP₀c, ← coeff_zero_eq_constantCoeff_apply]; exact hP'1 i 0
  refine ⟨P₀, by rw [Polynomial.Monic, Polynomial.leadingCoeff, hP₀deg, hP₀m], hP₀deg, hP₀1, fun r hr => ?_⟩
  haveI := hF r hr
  obtain ⟨b, A, hst, hLL⟩ := (X r hr).exists_stable
  have hε'pos : 0 < ‖ε'‖ := lt_of_lt_of_le he1p (le_trans (le_max_right _ _) hε'lo)
  have hε'0 : ε' ≠ 0 := norm_pos_iff.mp hε'pos
  refine integralSections_eq_sections_inter_lattice hr (hder r hr) hp0 x la' hla (n0 r hr) (hdec r hr) P₀ hP₀1 ε' hε'0 hε'hi.le
    (le_trans hε0e1.le (le_trans (le_max_right _ _) hε'lo)) hst hLL (fun k => ?_)
  have hv := hvalid r hr b A hst k
  have hmk := hP'mem r hr k
  have hmC : (MvPowerSeries.C (constantCoeff (P' k)) : MvPowerSeries (Fin g) C') ∈ tateAlgebraEqualRadius C' g r :=
    MvPowerSeries.isRestricted_C _ _
  have hd1 : polyradiusGaussNorm (fun _ : Fin g => r) (MvPowerSeries.C (constantCoeff (P' k)) - P' k) ≤ εr := by
    refine polyradiusGaussNorm_le_of_forall_le hεr0 fun I => ?_
    rw [prod_pow_eq_pow_degree, map_sub, coeff_C]
    split_ifs with hI
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, sub_self, norm_zero, zero_mul]; exact hεr0
    · rw [zero_sub, norm_neg]
      have hr1 : r ^ (Finsupp.degree I) ≤ 1 := pow_le_one₀ (hS r hr).1.le (hS r hr).2.le
      rcases le_or_gt k B.m with hk | hk
      · exact (mul_le_of_le_one_right (norm_nonneg _) hr1).trans (hPc k hk I hI)
      · rw [hP'big k hk, map_zero, norm_zero, zero_mul]; exact hεr0
  have h3 := norm_algebraMap_tateGaussField_eq_gaussNorm (C' := C') (uniformPolyradius g r)
    ⟨MvPowerSeries.C (constantCoeff (P' k)) - P' k, Subring.sub_mem _ hmC hmk⟩
  change _ = polyradiusGaussNorm (fun _ : Fin g => r) (MvPowerSeries.C (constantCoeff (P' k)) - P' k) at h3
  have e2 : (⟨MvPowerSeries.C (constantCoeff (P' k)) - P' k, Subring.sub_mem _ hmC hmk⟩ :
      polyradiusTateAlgebra C' g (uniformPolyradius g r)) = tateConst (uniformPolyradius g r) (constantCoeff (P' k)) - ⟨P' k, hmk⟩ := rfl
  rw [e2, map_sub] at h3
  rw [hP₀c, constToGaussFieldHom_apply, show ∀ a b c : tateGaussField C' g (uniformPolyradius g r), a - c = (a - b) + (b - c) from
    fun a b c => by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((h3 ▸ hd1).trans (le_trans (le_max_left _ _) hε'lo))
    (hv.trans (le_trans (le_max_right _ _) hε'lo)))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
