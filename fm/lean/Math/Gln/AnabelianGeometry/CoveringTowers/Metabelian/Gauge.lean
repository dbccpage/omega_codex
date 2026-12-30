import Gln.AnabelianGeometry.CoveringTowers.Algebra.PowerSeries
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Charts
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Rouquier

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle

open MvPowerSeries

section General

variable {ι κ R S O : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [CommRing R] [CommRing S] [Monoid O]

variable (ι R) in
theorem isAdicComplete_ker_constantCoeff :
    IsAdicComplete (RingHom.ker (constantCoeff : MvPowerSeries ι R →+* R)) (MvPowerSeries ι R) := by
  rw [← RegularLocal.span_X_eq_ker_constantCoeff]
  infer_instance

omit [Fintype ι] in
variable (ι R) in
theorem isLocalHom_constantCoeff : IsLocalHom (constantCoeff : MvPowerSeries ι R →+* R) :=
  ⟨fun _ => isUnit_iff_constantCoeff.2⟩

omit [Fintype ι] in
theorem injective_map_series {φ : R →+* S} (h : Function.Injective φ) :
    Function.Injective (map (σ := ι) φ) := fun _ _ e =>
  ext fun d => h (by simpa using congrArg (coeff d) e)

omit [Fintype ι] in
theorem isUnit_det_of_constantCoeff {u : Matrix κ κ (MvPowerSeries ι R)}
    (h : IsUnit (u.map constantCoeff).det) : IsUnit u.det :=
  isUnit_iff_constantCoeff.2 (by rwa [RingHom.map_det])

theorem exists_pow_eq_of_henselian (I : Ideal R) [HenselianRing R I] {m : ℕ} (hm : m ≠ 0)
    (hu : IsUnit (m : R)) {e : R} (he : 1 - e ∈ I) : ∃ c, c ^ m = e ∧ c - 1 ∈ I := by
  obtain ⟨c, hc, hc₀⟩ := HenselianRing.is_henselian (I := I) _ (Polynomial.monic_X_pow_sub_C e hm) 1
    (by simpa using he) (by simpa [Polynomial.derivative_X_pow] using hu.map (Ideal.Quotient.mk I))
  exact ⟨c, by simpa [sub_eq_zero] using hc, hc₀⟩

theorem exists_det_smul_eq_one [Nontrivial R] (hκ : IsUnit (Fintype.card κ : R))
    {u : Matrix κ κ (MvPowerSeries ι R)} (hu : u.map constantCoeff = 1) :
    ∃ c : MvPowerSeries ι R, (c • u).map constantCoeff = 1 ∧ (c • u).det = 1 := by
  have := isAdicComplete_ker_constantCoeff ι R
  obtain ⟨e, he⟩ := (isUnit_det_of_constantCoeff (u := u) (by simp [hu])).exists_left_inv
  have he₀ : constantCoeff e = 1 := by simpa [RingHom.map_det, hu] using congrArg constantCoeff he
  obtain ⟨c, hc, hc₀⟩ := exists_pow_eq_of_henselian (m := Fintype.card κ) (e := e)
    (RingHom.ker (constantCoeff : MvPowerSeries ι R →+* R)) (fun h => by simp [h] at hκ)
    (isUnit_iff_constantCoeff.2 (by rwa [map_natCast])) (by simp [he₀])
  have hc₀ : constantCoeff c = 1 := by simpa [sub_eq_zero] using hc₀
  exact ⟨c, by rw [← hu]; ext; simp [hc₀], by rw [Matrix.det_smul, hc, he]⟩

theorem eq_one_of_pow_eq_one_of_map [NoZeroDivisors R] [CharZero S] (φ : R →+* S) {c : R} {m : ℕ}
    (hm : m ≠ 0) (hc : c ^ m = 1) (h : φ c = 1) : c = 1 := by
  have e := geom_sum_mul c m
  rw [hc, sub_self, mul_eq_zero] at e
  exact sub_eq_zero.1 (e.resolve_left fun e => by simpa [h, hm] using congrArg φ e)

theorem exists_conjugate (r : O →* Matrix κ κ R) {a b : Matrix κ κ R} (h : b * a = 1) :
    ∃ r' : O →* Matrix κ κ R, ∀ z, r' z = a * r z * b ∧ (r' z).trace = (r z).trace :=
  ⟨{ toFun z := a * r z * b
     map_one' := by simpa using mul_eq_one_comm.1 h
     map_mul' z z' := by simp only [map_mul, mul_assoc]; rw [← mul_assoc b, h, one_mul] },
    fun z => ⟨rfl, (Matrix.trace_mul_cycle ..).trans (by rw [h, one_mul])⟩⟩

end General

variable {p n : ℕ} [Fact p.Prime] {O : Type} [Monoid O]

abbrev Square (n : ℕ) (R : Type) := Matrix (Index n) (Index n) R

def ofChart (f : Plane p) : MvPowerSeries (Index n) (away f) →+* Ambient p n :=
  map (algebraMap (away f) (PlaneField p))

theorem ofChart_injective (f : Plane p) : Function.Injective (ofChart (n := n) f) :=
  injective_map_series Subtype.val_injective

def ofPlane : Plane p →+* Ambient p n := C.comp (algebraMap _ _)

variable {f f' : Plane p} {u u' : Square n (Plane p)} {g g' : Square n (Ambient p n)}

theorem isUnit_algebraMap_away (hf : f ≠ 0) : IsUnit (algebraMap (Plane p) (away f) f) :=
  .of_mul_eq_one ⟨_, inv_mem_away f⟩ (Subtype.ext (by simp [hf]))

theorem isGauge_iff : IsGauge f u g ↔ ∃ a : Square n (MvPowerSeries (Index n) (away f)),
    a.map constantCoeff = u.map (algebraMap _ _) ∧ a.map (ofChart f) = g := by
  constructor
  · intro h
    exact ⟨.of fun i j d => ⟨_, h.mem i j d⟩,
      Matrix.ext fun i j => Subtype.ext (congrFun₂ h.const i j), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun i j d => (coeff d (a i j)).2,
      Matrix.ext fun i j => congrArg Subtype.val (congrFun₂ ha i j)⟩

theorem isGauge_ofPlane (f : Plane p) (u : Square n (Plane p)) : IsGauge f u (u.map ofPlane) :=
  isGauge_iff.2 ⟨u.map fun a => C (algebraMap _ _ a),
    Matrix.ext fun i j => constantCoeff_C (σ := Index n) (algebraMap _ (away f) (u i j)),
    Matrix.ext fun i j => map_C (algebraMap (away f) (PlaneField p)) (algebraMap _ _ (u i j))⟩

namespace IsGauge

theorem one : IsGauge (n := n) f 1 1 := by simpa using isGauge_ofPlane (n := n) f 1

theorem mono (h : IsGauge f u g) (hf : f ∣ f') : IsGauge f' u g :=
  ⟨fun i j d => away_mono hf (h.mem i j d), h.const⟩

theorem mul (h : IsGauge f u g) (h' : IsGauge f u' g') : IsGauge f (u * u') (g * g') := by
  obtain ⟨a, ha, rfl⟩ := isGauge_iff.1 h
  obtain ⟨a', ha', rfl⟩ := isGauge_iff.1 h'
  exact isGauge_iff.2 ⟨a * a', by rw [Matrix.map_mul, Matrix.map_mul, ha, ha'], Matrix.map_mul⟩

theorem add (h : IsGauge f u g) (h' : IsGauge f u' g') : IsGauge f (u + u') (g + g') :=
  ⟨fun i j d => add_mem (h.mem i j d) (h'.mem i j d), by
    rw [Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _), h.const, h'.const]⟩

theorem exists_inverse (h : IsGauge f u g) (hu : IsUnit u.det) :
    ∃ g', IsGauge f u⁻¹ g' ∧ g' * g = 1 ∧ g * g' = 1 := by
  obtain ⟨a, ha, rfl⟩ := isGauge_iff.1 h
  obtain ⟨b, hb⟩ : ∃ b, b * a = 1 := ⟨_, Matrix.nonsing_inv_mul a <| isUnit_det_of_constantCoeff <| by
    rw [ha, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hu.map _⟩
  have e : b.map (ofChart f) * a.map (ofChart f) = 1 := by rw [← Matrix.map_mul, hb]; simp
  refine ⟨_, isGauge_iff.2 ⟨b, left_inv_eq_right_inv (a := a.map constantCoeff) ?_ ?_, rfl⟩, e,
    mul_eq_one_comm.1 e⟩
  · rw [← Matrix.map_mul, hb]; exact Matrix.map_one _ rfl constantCoeff_one
  · rw [ha, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu]; simp

end IsGauge

def SpansOffOrigin (σ : O → Square n (Plane p)) : Prop :=
  ∀ f : Plane p, constantCoeff f = 0 → ∃ k : ℕ, ∀ B : Square n (Plane p),
    f ^ k • B ∈ Submodule.span (Plane p) (Set.range σ)

variable {σ σ' : O → Square n (Plane p)}

omit [Monoid O] in
theorem SpansOffOrigin.span_map (h : SpansOffOrigin σ) {S : Type} [CommRing S] (φ : Plane p →+* S)
    (hf : constantCoeff f = 0) (hφ : IsUnit (φ f)) :
    Submodule.span S (Set.range fun z => (σ z).map φ) = ⊤ := by
  obtain ⟨k, hk⟩ := h f hf
  have key : ∀ B ∈ Submodule.span (Plane p) (Set.range σ),
      B.map φ ∈ Submodule.span S (Set.range fun z => (σ z).map φ) := fun B hB => by
    induction hB using Submodule.span_induction with
    | mem _ h => obtain ⟨z, rfl⟩ := h; exact Submodule.subset_span ⟨z, rfl⟩
    | zero => simp
    | add _ _ _ _ h h' => rw [Matrix.map_add _ (map_add _)]; exact add_mem h h'
    | smul _ _ _ h => rw [Matrix.map_smul' _ _ _ (map_mul _)]; exact Submodule.smul_mem _ _ h
  rw [eq_top_iff, ← Burnside.span_map_eq_top φ (x := @id (Square n (Plane p))) (by simp),
    Submodule.span_le]
  rintro _ ⟨B, rfl⟩
  have := key _ (hk B)
  rwa [Matrix.map_smul' _ _ _ (map_mul _), map_pow, Submodule.smul_mem_iff_of_isUnit _ (hφ.pow k)] at this

theorem SpansOffOrigin.comp (h : SpansOffOrigin σ) (θ : O ≃* O) : SpansOffOrigin (σ ∘ θ) := by
  rwa [SpansOffOrigin, θ.surjective.range_comp]

omit [Monoid O] in
theorem SpansOffOrigin.span_eq_top (h : SpansOffOrigin σ) {r : O → Square n (Ambient p n)}
    (hr : ∀ z, IsGauge f (σ z) (r z)) : Submodule.span (Ambient p n) (Set.range r) = ⊤ := by
  have := isLocalHom_constantCoeff (Index n) (PlaneField p)
  rw [← Burnside.span_map_eq_top_iff constantCoeff]
  simp only [(hr _).const]
  exact h.span_map _ (constantCoeff_X 0) (by simp [planeVariable_ne_zero])

theorem exists_representation_over {τ : O → Total p n} {σ : O →* Square n (Plane p)} (h : IsDatum τ σ)
    {S : Type} [CommRing S] [IsDomain S] (φ : Plane p →+* S) (hφ : Function.Injective φ)
    (hf₀ : constantCoeff f = 0) (hf : IsUnit (φ f)) : ∃ r : O →* Square n (MvPowerSeries (Index n) S),
      ∀ z, (r z).trace = (τ z).map φ ∧ (r z).map constantCoeff = (σ z).map φ := by
  have := isAdicComplete_ker_constantCoeff (Index n) S
  have : IsDomain (MvPowerSeries (Index n) S) := NoZeroDivisors.to_isDomain _
  have hs := SpansOffOrigin.span_map (σ := σ) h.spans φ hf₀ hf
  exact (h.isTrace.map (map φ) (injective_map_series hφ)).exists_lift constantCoeff
    (fun a => ⟨C a, constantCoeff_C a⟩) (φ.mapMatrix.toMonoidHom.comp σ) hs
    fun z => by rw [constantCoeff_map, ← h.trace_eq, AddMonoidHom.map_trace]; rfl

theorem exists_chart_representation {τ : O → Total p n} {σ : O →* Square n (Plane p)} (h : IsDatum τ σ)
    (hf : f ≠ 0) (hf₀ : constantCoeff f = 0) : ∃ r : O →* Square n (Ambient p n),
      ∀ z, IsGauge f (σ z) (r z) ∧ (r z).trace = (τ z).map (algebraMap (Plane p) (PlaneField p)) := by
  obtain ⟨r, hr⟩ := exists_representation_over h (algebraMap (Plane p) (away f))
    (fun _ _ e => IsFractionRing.injective (Plane p) (PlaneField p) (congrArg Subtype.val e)) hf₀
    (isUnit_algebraMap_away hf)
  refine ⟨(ofChart f).mapMatrix.toMonoidHom.comp r, fun z => ⟨isGauge_iff.2 ⟨_, (hr z).2, rfl⟩, ?_⟩⟩
  exact (AddMonoidHom.map_trace (ofChart f) (r z)).symm.trans (congrArg (ofChart f) (hr z).1)

structure Intertwines (f : Plane p) (r r' : O → Square n (Ambient p n)) (u : Square n (Plane p))
    (g : Square n (Ambient p n)) : Prop where
  isGauge : IsGauge f u g
  det : g.det = ofPlane u.det
  comm : ∀ z, r z * g = g * r' z

omit [Monoid O] in
theorem Intertwines.mul {r r' r'' : O → Square n (Ambient p n)} (h : Intertwines f r r' u g)
    (h' : Intertwines f' r' r'' u' g') : Intertwines (f * f') r r'' (u * u') (g * g') where
  isGauge := (h.isGauge.mono (dvd_mul_right ..)).mul (h'.isGauge.mono (dvd_mul_left ..))
  det := by rw [Matrix.det_mul, Matrix.det_mul, map_mul, h.det, h'.det]
  comm z := by rw [← mul_assoc, h.comm, mul_assoc, h'.comm, mul_assoc]

omit [Monoid O] in
theorem Intertwines.unique {r r' : O → Square n (Ambient p n)} (h : Intertwines f r r' u g)
    (h' : Intertwines f' r r' u' g') (hn : 1 ≤ n)
    (hr : Submodule.span (Ambient p n) (Set.range r) = ⊤) (hu : IsUnit u.det) (hd : u'.det = u.det)
    (h₀ : u'.map constantCoeff = u.map constantCoeff) : g' = g := by
  have : CharZero (Plane p) := (constantCoeff : Plane p →+* ℤ_[p]).charZero
  have : CharZero (PlaneField p) := charZero_of_injective_algebraMap (IsFractionRing.injective (Plane p) _)
  obtain ⟨b, hb, hbg, hgb⟩ := h.isGauge.exists_inverse hu
  obtain ⟨c, hc⟩ := Burnside.exists_eq_smul_one hr (a := g' * b) <| by
    rintro _ ⟨z, rfl⟩
    calc r z * (g' * b) = g' * (b * g) * r' z * b := by rw [hbg, mul_one, ← h'.comm, mul_assoc]
      _ = g' * b * (r z * g) * b := by simp only [h.comm, mul_assoc]
      _ = g' * b * r z := by simp only [mul_assoc, hgb, mul_one]
  have hm : Fintype.card (Index n) ≠ 0 := by simp; omega
  have hpow : c ^ Fintype.card (Index n) = 1 := by
    have := congrArg Matrix.det hc
    rwa [Matrix.det_mul, h'.det, hd, ← h.det, ← Matrix.det_mul, hgb, Matrix.det_smul, Matrix.det_one,
      mul_one, eq_comm] at this
  let i : Index n := .inl ⟨0, hn⟩
  have hc₀ : constantCoeff c = algebraMap _ _ ((u' * u⁻¹) i i) := by
    have := congrFun₂ ((h'.isGauge.mono (dvd_mul_right f' f)).mul (hb.mono (dvd_mul_left ..))).const i i
    rwa [hc, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
  have hone : (u' * u⁻¹) i i = 1 := by
    refine eq_one_of_pow_eq_one_of_map constantCoeff hm
      (IsFractionRing.injective (Plane p) (PlaneField p) ?_) ?_
    · rw [map_pow, ← hc₀, ← map_pow, hpow, map_one, map_one]
    · change (u' * u⁻¹).map constantCoeff i i = 1
      rw [Matrix.map_mul, h₀, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu]
      simp
  rw [eq_one_of_pow_eq_one_of_map constantCoeff hm hpow (by rw [hc₀, hone, map_one]), one_smul] at hc
  exact left_inv_eq_right_inv hc hbg

theorem exists_restriction_to_chart {r : O →* Square n (Ambient p n)} (hr : ∀ z, IsGauge f (σ z) (r z)) :
    ∃ a : O →* Square n (MvPowerSeries (Index n) (away f)),
      (∀ z, (a z).map constantCoeff = (σ z).map (algebraMap _ _)) ∧ ∀ z, (a z).map (ofChart f) = r z := by
  choose a ha ha' using fun z => isGauge_iff.1 (hr z)
  exact ⟨⟨⟨a, Matrix.map_injective (ofChart_injective f) (by simp [ha'])⟩,
    fun z z' => Matrix.map_injective (ofChart_injective f) (by simp [ha'])⟩, ha, ha'⟩

theorem exists_intertwines (hn : IsUnit (Fintype.card (Index n) : ℤ_[p])) (hσ : SpansOffOrigin σ)
    (hf : f ≠ 0) (hf₀ : constantCoeff f = 0) (r r' : O →* Square n (Ambient p n))
    (hr : ∀ z, IsGauge f (σ z) (r z)) (hr' : ∀ z, IsGauge f (σ' z) (r' z))
    (ht : ∀ z, (r z).trace = (r' z).trace) (hu : IsUnit u.det) (hc : ∀ z, σ z * u = u * σ' z) :
    ∃ g, Intertwines f r r' u g := by
  have := isLocalHom_constantCoeff (Index n) (away f)
  obtain ⟨b, hb, hbu, -⟩ := (isGauge_ofPlane f u).exists_inverse hu
  obtain ⟨r'', hr''⟩ := exists_conjugate r' hbu
  obtain ⟨a, ha₀, ha⟩ := exists_restriction_to_chart hr
  obtain ⟨a', ha₀', ha'⟩ := exists_restriction_to_chart (f := f) (σ := σ) (r := r'') fun z => by
    have := ((isGauge_ofPlane f u).mul (hr' z)).mul hb
    rwa [← (hr'' z).1, ← hc, Matrix.mul_nonsing_inv_cancel_right _ _ hu] at this
  obtain ⟨v, hv₀, hv⟩ := exists_conj_of_map_eq constantCoeff (fun a => ⟨C a, constantCoeff_C a⟩) a' a
    (by simp only [ha₀']; exact hσ.span_map _ hf₀ (isUnit_algebraMap_away hf))
    (fun z => ofChart_injective f (by
      rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, ha, ha', (hr'' z).2, ht]))
    fun z => by rw [ha₀, ha₀']
  obtain ⟨c, hc₀, hdet⟩ := exists_det_smul_eq_one
    (by simpa only [map_natCast] using hn.map ((algebraMap (Plane p) (away f)).comp C)) hv₀
  have hw (z) : a z * (c • v) = (c • v) * a' z := by rw [Matrix.mul_smul, Matrix.smul_mul, hv]
  generalize c • v = w at hc₀ hdet hw
  refine ⟨w.map (ofChart f) * u.map ofPlane, ?_, ?_, fun z => ?_⟩
  · simpa only [one_mul] using
      ((isGauge_iff (u := 1)).2 ⟨w, by simp [hc₀], rfl⟩).mul (isGauge_ofPlane f u)
  · rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_one, one_mul,
      RingHom.map_det, RingHom.mapMatrix_apply]
  · rw [← mul_assoc, ← ha, ← Matrix.map_mul, hw, Matrix.map_mul, ha', (hr'' z).1]
    simp only [mul_assoc, hbu, mul_one]

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle
