import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
open scoped TensorProduct

theorem exists_valuationSubring_nonunit_of_regular_nonunit (A : Type) [CommRing A] (w : A) (hr : ∀ x, w * x = 0 → x = 0) (hu : ¬ IsUnit w) :
    ∃ (E : Type) (_ : Field E) (V : ValuationSubring E) (φ : A →+* E), (∀ a, φ a ∈ V) ∧ φ w ≠ 0 ∧ (φ w)⁻¹ ∉ V := by
  let S : Submonoid A :=
    { carrier := {x | ∃ (n : ℕ) (a : A), x = w ^ n * (1 - a * w)}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨n, a, rfl⟩ ⟨m, b, rfl⟩
        exact ⟨n + m, a + b - a * b * w, by ring⟩ }
  have hp : ∀ (n : ℕ) x, w ^ n * x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro x hx; exact ih x (hr _ (by rw [← hx]; ring))
  have hd : Disjoint ((⊥ : Ideal A) : Set A) S := by
    rw [Set.disjoint_left]
    rintro x hx ⟨n, a, rfl⟩
    have h := hp n _ (by simpa using hx)
    exact hu (IsUnit.of_mul_eq_one a (by linear_combination -h))
  obtain ⟨Q, hQ, -, hQd⟩ := Ideal.exists_le_prime_disjoint _ S hd
  rw [Set.disjoint_left] at hQd
  obtain ⟨E, _, φ, hφ⟩ : ∃ (E : Type) (_ : Field E) (φ : A →+* E), ∀ a, φ a = 0 → a ∈ Q :=
    ⟨FractionRing (A ⧸ Q), inferInstance, (algebraMap (A ⧸ Q) _).comp (Ideal.Quotient.mk Q), fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.mp ((IsFractionRing.injective (A ⧸ Q) _) (ha.trans (map_zero _).symm))⟩
  have hw : φ w ≠ 0 := fun h => hQd (hφ _ h) ⟨1, 0, by simp⟩
  have hI : Ideal.span {(⟨φ w, w, rfl⟩ : φ.range)} ≠ ⊤ := by
    intro h
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton'] at h
    obtain ⟨⟨_, a, rfl⟩, ha⟩ := h
    have ha' : φ a * φ w = 1 := congrArg Subtype.val ha
    exact hQd (hφ (1 - a * w) (by simp [ha'])) ⟨0, a, by simp⟩
  obtain ⟨V, hV, hn⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨E, inferInstance, V, φ, fun a => hV ⟨a, rfl⟩, hw, ?_⟩
  have : φ w ∈ V.nonunits := hn ⟨_, Ideal.subset_span rfl, rfl⟩
  rw [← inv_inv (φ w), V.inv_mem_nonunits_iff] at this
  exact this.resolve_left (inv_ne_zero hw)

theorem faithfullyFlat_of_injective_of_isLocalHom (R S : Type) [CommRing R] [IsDomain R] [ValuationRing R] [CommRing S] [IsDomain S] [IsLocalRing S] [Algebra R S]
    (hi : Function.Injective (algebraMap R S)) [IsLocalHom (algebraMap R S)] : Module.FaithfullyFlat R S := by
  have : Module.Flat R S := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro x ⟨⟨r, hr⟩, hx⟩
    have h : algebraMap R S r * x = 0 := by simpa [Algebra.smul_def] using hx
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (hi (by simpa using h)) (nonZeroDivisors.ne_zero hr)
    · exact h
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

theorem exists_amalgamation_valuationSubring (R S T : Type) [CommRing R] [IsDomain R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Module.FaithfullyFlat R S] [Module.FaithfullyFlat R T] (w : R) (h0 : w ≠ 0) (hu : ¬ IsUnit w) :
    ∃ (E : Type) (_ : Field E) (V : ValuationSubring E) (φ : S →+* E) (ψ : T →+* E), (∀ a, φ a ∈ V) ∧ (∀ a, ψ a ∈ V) ∧
      (∀ r, φ (algebraMap R S r) = ψ (algebraMap R T r)) ∧ φ (algebraMap R S w) ≠ 0 ∧ (φ (algebraMap R S w))⁻¹ ∉ V := by
  have : Module.FaithfullyFlat R (S ⊗[R] T) := Module.FaithfullyFlat.trans R S _
  have hr := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S ⊗[R] T) (mem_nonZeroDivisors_of_ne_zero h0)
  obtain ⟨E, _, V, φ, h1, h2, h3⟩ := exists_valuationSubring_nonunit_of_regular_nonunit (S ⊗[R] T) (algebraMap R _ w)
    (fun x hx => hr (by rw [← Algebra.smul_def] at hx; simpa using hx)) (fun h => hu (IsUnit.of_map _ _ h))
  refine ⟨E, inferInstance, V, φ.comp (Algebra.TensorProduct.includeLeft (R := R) (S := R)).toRingHom,
    φ.comp (Algebra.TensorProduct.includeRight (R := R)).toRingHom, fun a => h1 _, fun a => h1 _, fun r => ?_, h2, h3⟩
  exact congrArg φ ((AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm)

def normUnitBallSubring₂ (K : Type) [NormedField K] [IsUltrametricDist K] : ValuationSubring K := (NormedField.valuation (K := K)).valuationSubring

theorem mem_normUnitBallSubring_iff {K : Type} [NormedField K] [IsUltrametricDist K] {x : K} : x ∈ normUnitBallSubring₂ K ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem isUnit_normUnitBallSubring_iff {K : Type} [NormedField K] [IsUltrametricDist K] {x : normUnitBallSubring₂ K} : IsUnit x ↔ ‖x.1‖ = 1 := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    have h1 : ‖x.1‖ * ‖y.1‖ = 1 := by rw [← norm_mul, show x.1 * y.1 = 1 from congrArg Subtype.val hy, norm_one]
    have := mem_normUnitBallSubring_iff.mp x.2
    have := mem_normUnitBallSubring_iff.mp y.2
    nlinarith [norm_nonneg x.1, norm_nonneg y.1]
  · intro h
    have h0 : x.1 ≠ 0 := fun e => by simp [e] at h
    exact IsUnit.of_mul_eq_one ⟨x.1⁻¹, mem_normUnitBallSubring_iff.mpr (by simp [h])⟩ (Subtype.ext (mul_inv_cancel₀ h0))

theorem exists_ringHom_extend_normUnitBallSubring {K E : Type} [NormedField K] [IsUltrametricDist K] [Field E] (V : ValuationSubring E) (φ : normUnitBallSubring₂ K →+* E) (u : normUnitBallSubring₂ K)
    (h0 : 0 < ‖u.1‖) (h1 : ‖u.1‖ < 1) (hV : ∀ a, φ a ∈ V) (hu : φ u ≠ 0) (hn : (φ u)⁻¹ ∉ V) :
    ∃ e : K →+* E, (∀ a : normUnitBallSubring₂ K, e a = φ a) ∧ ∀ x, e x ∈ V ↔ ‖x‖ ≤ 1 := by
  have hi : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h
    have ha0 : a.1 ≠ 0 := fun e => h (Subtype.ext e)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ha0) h1
    have hb : u.1 ^ n / a.1 ∈ normUnitBallSubring₂ K := mem_normUnitBallSubring_iff.mpr (by
      rw [norm_div, norm_pow]; exact div_le_one_of_le₀ hn.le (norm_nonneg _))
    have : u ^ n = a * ⟨_, hb⟩ := Subtype.ext (by
      show u.1 ^ n = a.1 * (u.1 ^ n / a.1)
      field_simp)
    exact pow_ne_zero n hu (by rw [← map_pow, this, map_mul, ha, zero_mul])
  have he : ∀ a : normUnitBallSubring₂ K, IsFractionRing.lift hi (a : K) = φ a := fun a => IsFractionRing.lift_algebraMap hi a
  refine ⟨IsFractionRing.lift hi, he, fun x => ⟨fun hx => ?_, fun hx => (he ⟨x, hx⟩) ▸ hV _⟩⟩
  by_contra h
  push Not at h
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt ‖u.1‖⁻¹ h
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hu0 : u.1 ≠ 0 := norm_pos_iff.mp h0
  have hb : u.1⁻¹ / x ^ n ∈ normUnitBallSubring₂ K := mem_normUnitBallSubring_iff.mpr (by
    rw [norm_div, norm_pow, norm_inv]; exact div_le_one_of_le₀ hn'.le (by positivity))
  apply hn
  have : u.1⁻¹ = x ^ n * (u.1⁻¹ / x ^ n) := by field_simp
  rw [← he, ← map_inv₀, this, map_mul, map_pow]
  exact V.mul_mem _ _ (pow_mem hx n) ((he ⟨_, hb⟩) ▸ hV _)

def normUnitBallSubringMap (k L : Type) [NormedField k] [NormedField L] [IsUltrametricDist k] [IsUltrametricDist L] [NormedAlgebra k L] : normUnitBallSubring₂ k →+* normUnitBallSubring₂ L :=
  ((algebraMap k L).comp (normUnitBallSubring₂ k).subtype).codRestrict (normUnitBallSubring₂ L) fun x => mem_normUnitBallSubring_iff.mpr (by
    show ‖algebraMap k L x.1‖ ≤ 1
    rw [norm_algebraMap']; exact x.2)

theorem faithfullyFlat_normUnitBallSubring (k L : Type) [NormedField k] [NormedField L] [IsUltrametricDist k] [IsUltrametricDist L] [NormedAlgebra k L] :
    letI := (normUnitBallSubringMap k L).toAlgebra; Module.FaithfullyFlat (normUnitBallSubring₂ k) (normUnitBallSubring₂ L) := by
  let := (normUnitBallSubringMap k L).toAlgebra
  have : IsLocalHom (algebraMap (normUnitBallSubring₂ k) (normUnitBallSubring₂ L)) := ⟨fun a ha => isUnit_normUnitBallSubring_iff.mpr (by
    rw [← norm_algebraMap' L]; exact isUnit_normUnitBallSubring_iff.mp ha)⟩
  exact faithfullyFlat_of_injective_of_isLocalHom _ _ fun a b h => Subtype.ext ((algebraMap k L).injective (congrArg Subtype.val h))

theorem valuationRingsMaximalIdealSurvives_holds : ValuationRingsMaximalIdealSurvives := by
  intro k L M _ _ _ _ _ _ _ w h0 h1
  have : IsUltrametricDist k := IsUltrametricDist.of_normedAlgebra' L
  let := (normUnitBallSubringMap k L).toAlgebra
  let := (normUnitBallSubringMap k M).toAlgebra
  have := faithfullyFlat_normUnitBallSubring k L
  have := faithfullyFlat_normUnitBallSubring k M
  let u : normUnitBallSubring₂ k := ⟨w, mem_normUnitBallSubring_iff.mpr h1.le⟩
  obtain ⟨E, _, V, φ, ψ, hφ, hψ, hc, hw, hn⟩ := exists_amalgamation_valuationSubring (normUnitBallSubring₂ k) (normUnitBallSubring₂ L) (normUnitBallSubring₂ M) u
    (fun h => norm_pos_iff.mp h0 (congrArg Subtype.val h)) (fun h => h1.ne (isUnit_normUnitBallSubring_iff.mp h))
  have nL : ‖(algebraMap (normUnitBallSubring₂ k) (normUnitBallSubring₂ L) u).1‖ = ‖w‖ := norm_algebraMap' L w
  have nM : ‖(algebraMap (normUnitBallSubring₂ k) (normUnitBallSubring₂ M) u).1‖ = ‖w‖ := norm_algebraMap' M w
  obtain ⟨e, he, he'⟩ := exists_ringHom_extend_normUnitBallSubring V φ _ (nL ▸ h0) (nL ▸ h1) hφ hw hn
  obtain ⟨f, hf, hf'⟩ := exists_ringHom_extend_normUnitBallSubring V ψ _ (nM ▸ h0) (nM ▸ h1) hψ (hc u ▸ hw) (hc u ▸ hn)
  have hO : ∀ x ∈ normUnitBallSubring₂ k, f (algebraMap k M x) = e (algebraMap k L x) := fun x hx =>
    (hf (algebraMap (normUnitBallSubring₂ k) (normUnitBallSubring₂ M) ⟨x, hx⟩)).trans ((hc _).symm.trans (he (algebraMap (normUnitBallSubring₂ k) (normUnitBallSubring₂ L) ⟨x, hx⟩)).symm)
  have hk : ∀ x, f (algebraMap k M x) = e (algebraMap k L x) := fun x => by
    rcases (normUnitBallSubring₂ k).mem_or_inv_mem x with h | h
    · exact hO x h
    · have := hO _ h
      simpa using this
  let : Algebra k E := (e.comp (algebraMap k L)).toAlgebra
  exact ⟨E, inferInstance, inferInstance, V, ⟨e, fun _ => rfl⟩, ⟨f, hk⟩, he', hf'⟩

end ProPGrothendieck.SurfaceActionLimitTower.A
