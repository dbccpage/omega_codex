import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ApproximateLifting.CentralLifting
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ApproximateLifting.Polarisation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ApproximateLifting.BaseChangePersistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem InfinitesimalLifting.mem_smul_top {R : Type} [CommRing R] {n : ℕ} {J : Ideal R} {e : Mat n R}
    (he : e ∈ (J • ⊤ : Submodule R (Mat n R))) (i k) : e i k ∈ J := by
  refine Submodule.smul_induction_on (p := fun e : Mat n R => e i k ∈ J) he (fun r hr x _ => ?_) fun a b ha hb => ?_
  · simpa using J.mul_mem_right _ hr
  · simpa using J.add_mem ha hb

theorem InfinitesimalLifting.mem_smul_top_of {R : Type} [CommRing R] {n : ℕ} {J : Ideal R} {e : Mat n R}
    (he : ∀ i k, e i k ∈ J) : e ∈ (J • ⊤ : Submodule R (Mat n R)) := by
  rw [Matrix.matrix_eq_sum_single e]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
  have := Submodule.smul_mem_smul (he i k) (Submodule.mem_top (x := (Matrix.single i k (1 : R) : Mat n R)))
  simpa using this

theorem InfinitesimalLifting.cong_map {R S : Type} [CommRing R] [CommRing S] {n : ℕ} {J : Ideal R} {a b : Mat n R}
    (h : Cong (J • ⊤) a b) (f : R →+* S) (hf : ∀ r ∈ J, f r = 0) : f.mapMatrix a = f.mapMatrix b := by
  obtain ⟨e, he, rfl⟩ := h
  have h0 : f.mapMatrix e = 0 := Matrix.ext fun i k => hf _ (InfinitesimalLifting.mem_smul_top he i k)
  rw [map_mul, map_add, map_one, h0, add_zero, one_mul]

theorem InfinitesimalLifting.cong_of_map {R S : Type} [CommRing R] [CommRing S] {n : ℕ} {J : Ideal R} {a b : Mat n R}
    (hb : IsUnit b) (f : R →+* S) (hf : ∀ r, f r = 0 → r ∈ J) (e : f.mapMatrix a = f.mapMatrix b) :
    Cong (J • ⊤) a b := by
  obtain ⟨u, rfl⟩ := hb
  refine ⟨(a - (u : Mat n R)) * (↑u⁻¹ : Mat n R), InfinitesimalLifting.mem_smul_top_of fun i k => hf _ ?_, ?_⟩
  · have : f.mapMatrix ((a - (u : Mat n R)) * (↑u⁻¹ : Mat n R)) = 0 := by rw [map_mul, map_sub, e, sub_self, zero_mul]
    exact congrFun (congrFun this i) k
  · rw [add_mul, one_mul, mul_assoc, Units.inv_mul, mul_one, add_sub_cancel]

theorem InfinitesimalLifting.cong_bot {R : Type} [CommRing R] {n : ℕ} {a b : Mat n R} (h : Cong ((⊥ : Ideal R) • ⊤) a b) :
    a = b := by
  obtain ⟨e, he, rfl⟩ := h
  rw [Submodule.bot_smul, Submodule.mem_bot] at he
  simp [he]

theorem InfinitesimalLifting.isUnit_res1 {n : ℕ} {a : Mat n (PowerSeries (ZMod p))} (h : IsResiduallyTrivial a) : IsUnit a := by
  have e : (PowerSeries.constantCoeff (R := ZMod p)).mapMatrix a = 1 := by
    refine Matrix.ext fun i k => sub_eq_zero.1 ?_
    have := h i k
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not, Matrix.sub_apply, map_sub] at this
    rcases eq_or_ne i k with rfl | ne
    · simpa using this
    · simpa [Matrix.one_apply_ne ne] using this
  rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, e, Matrix.det_one]
  exact isUnit_one

omit [Fact p.Prime] in
theorem InfinitesimalLifting.exists_ker (H : LimitField p) {M : Type} [Monoid M] {f : 𝔾 p → M}
    (hc : IsLocallyConstant fun g : H => f g) (one : f 1 = 1)
    (mul : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) :
    ∃ L : LimitField p, ∀ g, g ∈ L ↔ g ∈ H ∧ f g = 1 := by
  let U : Subgroup (𝔾 p) :=
    { carrier := {g | g ∈ H ∧ f g = 1}
      one_mem' := ⟨one_mem H, one⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [mul a ha.1 b hb.1, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have e := mul a⁻¹ (inv_mem ha.1) a ha.1
        rw [inv_mul_cancel, one, ha.2, mul_one] at e
        exact e.symm⟩ }
  have o : IsOpen (U : Set (𝔾 p)) := by
    have h1 := H.isOpen.isOpenMap_subtype_val _ (hc {1})
    convert h1 using 1
    ext g
    exact ⟨fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩, fun ⟨⟨a, ha⟩, h, e⟩ => e ▸ ⟨ha, h⟩⟩
  exact ⟨⟨U, o⟩, fun g => .rfl⟩

theorem InfinitesimalLifting.one_sub_pow {R : Type} [CommRing R] {z : R} (hz : z * z = 0) :
    ∀ N : ℕ, (1 - z) ^ N = 1 - N * z
  | 0 => by simp
  | N + 1 => by
    rw [pow_succ, InfinitesimalLifting.one_sub_pow hz N]; push_cast; linear_combination (N : R) * hz

theorem InfinitesimalLifting.finite_quot (k : ℕ) :
    Finite (PowerSeries (ZMod p) ⧸ Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ k}) := by
  refine Finite.of_surjective (fun c : Fin k → ZMod p =>
    Ideal.Quotient.mk _ (PowerSeries.mk fun i => if h : i < k then c ⟨i, h⟩ else 0)) fun r => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨fun i => PowerSeries.coeff i.1 f, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)⟩
  rw [PowerSeries.X_pow_dvd_iff]
  intro i hi
  simp [hi]

theorem InfinitesimalLifting.locallyConstant_map {T : Type} [TopologicalSpace T] {n : ℕ} {f : T → Mat n (PowerSeries (ZMod p))}
    (hc : IsCont (PowerSeries (ZMod p)) f) {S : Type} [CommRing S] {q : PowerSeries (ZMod p) →+* S} {k : ℕ}
    (hq : q (PowerSeries.X ^ k) = 0) : IsLocallyConstant fun t => q.mapMatrix (f t) := by
  obtain ⟨N, -, -, c⟩ := hc
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun t => (c k t).mono fun s hs => ?_
  have le : Ring.jacobson (PowerSeries (ZMod p)) ^ k ≤ Ideal.span {PowerSeries.X ^ k} := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow]
  refine Matrix.ext fun i j => sub_eq_zero.1 ?_
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (InfinitesimalLifting.mem_smul_top (Submodule.smul_mono le (le_top (a := N)) hs) i j)
  rw [Matrix.sub_apply] at hz
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [← map_sub, hz, map_mul, hq, zero_mul]

theorem exists_baseSolution_lift_succ {D : Setting p} {T T' : Finset ℕ} {n m : ℕ} (G : Guards D T T') (hN : ¬ p ∣ n + 1) (hm : 2 ≤ m) {y : Arc p n}
    (hy : IsFirstOrderSurjectiveSolution D (pPlaces p) m (.span {PowerSeries.X ^ m}) y) :
    ∃ D', Further D T T' D' ∧ ∃ y' : Arc p n, IsFirstOrderSurjectiveSolution D' (pPlaces p) (m + 1) (.span {PowerSeries.X ^ (m + 1)}) y' ∧
      ∀ g ∈ D'.k, Cong ((Ideal.span {PowerSeries.X ^ m} : Ideal (PowerSeries (ZMod p))) • ⊤) (y' g) (y g) := by
  classical
  have p2 : p ≠ 2 := by have := D.B.seven_le; omega
  have cInv : (complexConjugation p)⁻¹ = complexConjugation p := inv_eq_of_mul_eq_one_right complexConjugation_sq₂
  have ck : ∀ g ∈ D.k, complexConjugation p * g * complexConjugation p ∈ D.k := fun g hg => by
    have := D.galois_k.conj_mem _ D.c_mem g hg
    rwa [cInv] at this
  let PS := PowerSeries (ZMod p)
  let P : Ideal PS := .span {PowerSeries.X ^ (m + 1)}
  let q : PS →+* PS ⧸ P := Ideal.Quotient.mk P
  let I : Ideal (PS ⧸ P) := (Ideal.span {(PowerSeries.X : PS) ^ m}).map q
  let 𝔫 : Ideal (PS ⧸ P) := (Ideal.span {(PowerSeries.X : PS)}).map q
  let r : PS ⧸ P →+* (PS ⧸ P) ⧸ I := Ideal.Quotient.mk I
  have : Finite (PS ⧸ P) := InfinitesimalLifting.finite_quot _
  have sur : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hI𝔫 : I ≤ 𝔫 := Ideal.map_mono <| (Ideal.span_singleton_le_span_singleton).2 (dvd_pow_self _ (by omega))
  have h𝔫 : 𝔫 * I ≤ ⊥ := by
    rw [← Ideal.map_mul, Ideal.span_singleton_mul_span_singleton, ← pow_succ', Ideal.map_quotient_self]
  have sq : ∀ a ∈ I, ∀ b ∈ I, a * b = 0 := fun a ha b hb => h𝔫 (Ideal.mul_mem_mul (hI𝔫 ha) hb)
  have rq : ∀ f, r (q f) = 0 ↔ f ∈ Ideal.span {(PowerSeries.X : PS) ^ m} := fun f => by
    refine ⟨fun h => ?_, fun h => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem q h)⟩
    obtain ⟨z, hz, e⟩ := (Ideal.mem_map_iff_of_surjective q sur).1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    have : f - z ∈ Ideal.span {(PowerSeries.X : PS) ^ m} :=
      (Ideal.span_singleton_le_span_singleton).2 (pow_dvd_pow _ m.le_succ) (Ideal.Quotient.eq.1 e.symm)
    simpa using add_mem this hz
  let Q₁ : Mat n PS →+* Mat n (PS ⧸ P) := q.mapMatrix
  let Q₂ : Mat n PS →+* Mat n ((PS ⧸ P) ⧸ I) := (r.comp q).mapMatrix
  let x : 𝔾 p → Mat n (PS ⧸ P) := fun g => Q₁ (y g)
  have rx : ∀ g, r.mapMatrix (x g) = Q₂ (y g) := fun g => rfl
  have down : ∀ {a b : Mat n PS}, Cong (Ideal.span {(PowerSeries.X : PS) ^ m} • ⊤) a b → Q₂ a = Q₂ b :=
    fun h => InfinitesimalLifting.cong_map h _ fun f hf => (rq f).2 hf
  have cg : ∀ {a b : Mat n (PS ⧸ P)}, IsUnit b → r.mapMatrix a = r.mapMatrix b → Cong (I • ⊤) a b :=
    fun hb e => InfinitesimalLifting.cong_of_map hb r (fun _ h => Ideal.Quotient.eq_zero_iff_mem.1 h) e
  have cgm : ∀ {a b : Mat n (PS ⧸ P)}, Cong (I • ⊤) a b → r.mapMatrix a = r.mapMatrix b :=
    fun h => InfinitesimalLifting.cong_map h r fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 h
  have ux : ∀ g ∈ D.k, IsUnit (x g) := fun g hg => (InfinitesimalLifting.isUnit_res1 (hy.res g hg)).map Q₁
  have xres : ∀ g ∈ D.k, ∀ i k, (x g - 1) i k ∈ 𝔫 := fun g hg i k => by
    have hX : (y g - 1) i k ∈ Ideal.span {(PowerSeries.X : PS)} := by
      have := hy.res g hg i k
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at this
      exact Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 this)
    have e : x g - 1 = Q₁ (y g - 1) := by rw [map_sub, map_one]
    rw [e]; exact Ideal.mem_map_of_mem q hX
  have xcont : IsLocallyConstant fun g : D.k => x g :=
    InfinitesimalLifting.locallyConstant_map (q := q) (k := m + 1) hy.cont
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl))
  have xmul : ∀ g ∈ D.k, ∀ h ∈ D.k, r.mapMatrix (x (g * h)) = r.mapMatrix (x g) * r.mapMatrix (x h) :=
    fun g hg h hh => by rw [rx, rx, rx, down (hy.mul g hg h hh), map_mul]
  have xone : r.mapMatrix (x 1) = 1 := by
    have e := xmul 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at e
    exact ((ux 1 (one_mem _)).map r.mapMatrix).mul_eq_left.1 e.symm
  have fixP : ∀ w ∈ pPlaces p, w.IsFixed := fun w hw => ⟨p, hw⟩
  have kfix : IsFixedField D.k.toSubgroup := fun g hg => D.K_le_k (D.fixed_K g hg)
  have xunr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.k.toSubgroup, r.mapMatrix (x g) = 1 := fun w hw g hg => by
    rw [rx, down (hy.unr w hw g hg.1 hg.2), map_one]
  obtain ⟨L₀, hL₀⟩ := InfinitesimalLifting.exists_ker D.k (f := fun g => r.mapMatrix (x g)) (xcont.comp r.mapMatrix) xone xmul
  have L₀fix : IsFixedField L₀.toSubgroup :=
    isFixedField_of_unramOutside (K := D.k) kfix (isLevel_pPlaces _).1 fixP
      (fun w hw g hg => (hL₀ g).2 ⟨hg.2, xunr w hw g hg⟩)
  obtain ⟨σn, v, hv⟩ := (isLevel_pPlaces D.k.toSubgroup).1.exists_reps
  obtain ⟨x', Q, pQ, QT, cont', fx', lift', mul', unr', loc'⟩ := GaloisApproximation.lift (H := D.k) p2 kfix D.complex_k
    (isLevel_pPlaces _) fixP hv (I := I) (I' := ⊥) bot_le hI𝔫 h𝔫
    (show (p : PS ⧸ P) ∈ 𝔫 by
      have : (p : PS) = 0 := by rw [← map_natCast (PowerSeries.C (R := ZMod p)) p, ZMod.natCast_self, map_zero]
      rw [← map_natCast q p, this, map_zero]; exact zero_mem _)
    xres xcont (fun g hg e => cg isUnit_one (by rw [map_one]; exact ((hL₀ g).1 (L₀fix g e)).2))
    (fun g hg h hh => cg ((ux g hg).mul (ux h hh)) (by rw [map_mul]; exact xmul g hg h hh))
    (fun w hw g hg => cg isUnit_one (by rw [map_one]; exact xunr w hw g hg))
    (fun _ _ => 1) (fun _ => IsLocallyConstant.const _) (fun _ _ _ _ => ⟨0, zero_mem _, by simp⟩)
    (fun i g hg => ⟨0, zero_mem _, by
      have e : y g = 1 := hy.wild _ (hv.mem i) g hg.1 hg.2
      simp [x, e]⟩)
    (fun _ _ _ _ _ => ⟨0, zero_mem _, by simp⟩) T
  have mulE : ∀ g ∈ D.k, ∀ h ∈ D.k, x' (g * h) = x' g * x' h := fun g hg h hh => InfinitesimalLifting.cong_bot (mul' g hg h hh)
  have oneE : x' 1 = 1 := InfinitesimalLifting.cong_bot (fx' 1 (one_mem _) (map_one _))
  have wild' : ∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ D.k → x' g = 1 := fun w hw g hwg hg => by
    obtain ⟨i, h, hh, rfl⟩ := hv.surj w hw
    have md : h⁻¹ * g * h ∈ D.k := mul_mem (mul_mem (inv_mem hh) hg) hh
    obtain ⟨e, he, loc⟩ := loc' i
    have le : (1 + e) * x' (h⁻¹ * g * h) = 1 + e := by
      simpa using InfinitesimalLifting.cong_bot (loc _ ⟨Place.mem_D_smul.1 hwg, md⟩)
    have ue : IsUnit (1 + e) := by
      refine IsUnit.of_mul_eq_one (1 - e) ?_
      have : e * e = 0 := Matrix.ext fun a b => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun c _ =>
        sq _ (InfinitesimalLifting.mem_smul_top he a c) _ (InfinitesimalLifting.mem_smul_top he c b)
      rw [add_mul, one_mul, mul_sub, mul_one, this]; abel
    have one' : x' (h⁻¹ * g * h) = 1 := ue.mul_eq_left.1 le
    have e1 : g = h * (h⁻¹ * g * h) * h⁻¹ := by group
    rw [e1, mulE _ (mul_mem hh md) _ (inv_mem hh), mulE h hh _ md, one', mul_one, ← mulE h hh _ (inv_mem hh),
      mul_inv_cancel, oneE]
  obtain ⟨z, zcont, zlift, zmul', zpol', zone⟩ := polar_mid (D := D) (I := I) (I' := ⊥) bot_le hI𝔫 h𝔫
    (show IsUnit (2 : PS ⧸ P) by
      have h2 : IsUnit (2 : PS) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat, isUnit_iff_ne_zero]
        intro e
        exact p2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e)))
      have := h2.map q
      rwa [map_ofNat] at this)
    xres
    (fun g hg => cg isUnit_one (by
      have e : x (complexConjugation p * g * complexConjugation p) * (x g).transpose = Q₁ (y (complexConjugation p * g * complexConjugation p) * (y g).transpose) := by
        simp [x, Q₁, map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map]
      rw [e, map_one]; exact (down (hy.pol g hg)).trans (map_one _)))
    lift' cont' mul'
  have zmul : ∀ g ∈ D.k, ∀ h ∈ D.k, z (g * h) = z g * z h := fun g hg h hh => InfinitesimalLifting.cong_bot (zmul' g hg h hh)
  have zpol : ∀ g ∈ D.k, z (complexConjugation p * g * complexConjugation p) * (z g).transpose = 1 := fun g hg => InfinitesimalLifting.cong_bot (zpol' g hg)
  have triv : ∀ g ∈ D.k, x' g = 1 → x' (complexConjugation p * g * complexConjugation p) = 1 → z g = 1 := fun g hg a b =>
    InfinitesimalLifting.cong_bot (zone g hg ⟨0, zero_mem _, by simp [a]⟩ ⟨0, zero_mem _, by simp [b]⟩)
  have fxz : ∀ g, toAbsoluteGalois p g = 1 → z g = 1 := fun g e => by
    have e' : toAbsoluteGalois p (complexConjugation p * g * complexConjugation p) = 1 := by
      rw [map_mul, map_mul, e, mul_one, ← map_mul, complexConjugation_sq₂, map_one]
    exact triv g (kfix g e) (InfinitesimalLifting.cong_bot (fx' g (kfix g e) e)) (InfinitesimalLifting.cong_bot (fx' _ (kfix _ e') e'))
  let d : 𝔾 p → PS ⧸ P := fun g => (z g).det - 1
  have dI : ∀ g ∈ D.k, d g ∈ I := fun g hg => Ideal.Quotient.eq_zero_iff_mem.1 <| by
    have e : r (z g).det = (r.comp q) (y g).det := by
      rw [RingHom.map_det, RingHom.map_det, cgm (zlift g hg), rx]
    show r ((z g).det - 1) = 0
    rw [map_sub, map_one, e, sub_eq_zero, ← sub_eq_zero, ← map_one (r.comp q), ← map_sub]
    exact (rq _).2 (hy.det g hg)
  obtain ⟨a, ha⟩ : ∃ a : PS ⧸ P, a * (n + 1 : ℕ) = 1 := by
    have hu : IsUnit ((n + 1 : ℕ) : PS) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_natCast, isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
      exact hN
    obtain ⟨u, hu⟩ := hu.map q
    exact ⟨↑u⁻¹, by rw [← map_natCast q, ← hu, Units.inv_mul]⟩
  let t : 𝔾 p → Mat n (PS ⧸ P) := fun g => (1 - a * d g) • z g
  have tcont : IsLocallyConstant fun g : D.k => t g := zcont.comp fun A => (1 - a * (A.det - 1)) • A
  have dmul : ∀ g ∈ D.k, ∀ h ∈ D.k, d (g * h) = d g + d h := fun g hg h hh => by
    have e := sq _ (dI g hg) _ (dI h hh)
    simp only [d, zmul g hg h hh, Matrix.det_mul] at e ⊢
    linear_combination e
  have tmul : ∀ g ∈ D.k, ∀ h ∈ D.k, t (g * h) = t g * t h := fun g hg h hh => by
    simp only [t, smul_mul_assoc, mul_smul_comm, smul_smul, zmul g hg h hh, dmul g hg h hh]
    congr 1
    linear_combination (-a * a) * sq _ (dI g hg) _ (dI h hh)
  have tz : ∀ g, z g = 1 → t g = 1 := fun g e => by simp [t, d, e]
  have tlift : ∀ g ∈ D.k, r.mapMatrix (t g) = Q₂ (y g) := fun g hg => by
    have : r (a * d g) = 0 := by rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (dI g hg), mul_zero]
    rw [← rx, ← cgm (zlift g hg)]
    refine Matrix.ext fun i k => ?_
    simp only [t, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_sub, map_one] at this ⊢
    rw [this, sub_zero, one_mul]
  have tdet : ∀ g ∈ D.k, (t g).det = 1 := fun g hg => by
    have hd : d g * d g = 0 := sq _ (dI g hg) _ (dI g hg)
    have hz : a * d g * (a * d g) = 0 := by linear_combination a * a * hd
    simp only [t, Matrix.det_smul, Fintype.card_fin, InfinitesimalLifting.one_sub_pow hz]
    have hdet : (z g).det = 1 + d g := by simp [d]
    rw [hdet]
    linear_combination (-d g) * ha - hd * (a * ((n + 1 : ℕ) : PS ⧸ P))
  have invariantPairingEquivariance_holds : ∀ g ∈ D.k, t (complexConjugation p * g * complexConjugation p) * (t g).transpose = 1 := fun g hg => by
    have hd := sq _ (dI _ (ck g hg)) _ (dI g hg)
    have hs : d (complexConjugation p * g * complexConjugation p) + d g = 0 := by
      have e := congrArg Matrix.det (zpol g hg)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at e
      simp only [d] at hd ⊢
      linear_combination e - hd
    simp only [t, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, zpol g hg]
    rw [show (1 - a * d g) * (1 - a * d (complexConjugation p * g * complexConjugation p)) = 1 by linear_combination (-a) * hs + a * a * hd,
      one_smul]
  have twild : ∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ D.k → t g = 1 := fun w hw g hwg hg => by
    refine tz g (triv g hg (wild' w hw g hwg hg) (wild' (complexConjugation p • w) ?_ _ ?_ (ck g hg)))
    · show (complexConjugation p • w).char = _
      rw [Place.char_smul]; exact hw
    · have := (Place.conj_mem_D_smul (g := complexConjugation p) (w := w) (x := g)).2 hwg
      rwa [cInv] at this
  have tabove : ∀ w ∈ above p T, ∀ g ∈ w.I, g ∈ D.k → t g = 1 := fun w ⟨l, hl, hw⟩ g hwg hg => by
    have off : ∀ u : Place p, u.char = Filter.Germ.const l → ∀ g ∈ u.I, g ∈ D.k → x' g = 1 := fun u hu g hug hg =>
      InfinitesimalLifting.cong_bot (unr' u (fun h => G.notMem (Filter.Germ.const_inj.1 (hu.symm.trans h) ▸ hl)) ⟨l, hu⟩
        (fun ⟨l', hl', h⟩ => Finset.disjoint_left.1 QT hl' (Filter.Germ.const_inj.1 (hu.symm.trans h) ▸ hl))
        g ⟨hug, hg⟩)
    refine tz g (triv g hg (off w hw g hwg hg) (off (complexConjugation p • w) (by rw [Place.char_smul]; exact hw) _ ?_ (ck g hg)))
    rw [Place.mem_I_smul]
    simpa [cInv, mul_assoc, complexConjugation_sq₂, ← mul_assoc (complexConjugation p) (complexConjugation p)] using hwg
  have tone : t 1 = 1 := tz 1 (fxz 1 (map_one _))
  obtain ⟨M, hM⟩ := InfinitesimalLifting.exists_ker D.k (f := t) tcont tone tmul
  obtain ⟨D', hD', absorb, -⟩ := exists_further (T := T) (T' := T') G (M := M)
    (fun g e => (hM g).2 ⟨kfix g e, tz g (fxz g e)⟩)
  have keep := isIrreducibleBaseSolution_and_indep_baseChange (ι := Unit) (y := fun _ => y) G hD' hm (fun _ => hy)
    (fun X hX => (hy.onto (X ()) (hX ())).imp fun g h => ⟨h.1, fun _ => h.2⟩)
  have kk : D'.k ≤ D.k := by
    obtain ⟨F', h, -, rfl⟩ := hD'
    exact inf_le_inf_right _ h.le
  let Φ : Mat n (PS ⧸ P) → Mat n PS := fun A => if A = 1 then 1 else A.map (Function.surjInv sur)
  have hΦ : ∀ A, Q₁ (Φ A) = A := fun A => by
    simp only [Φ]
    split_ifs with h
    · rw [map_one, h]
    · exact Matrix.ext fun i k => Function.surjInv_eq sur _
  let y' : Arc p n := fun g => Φ (t g)
  have ey : ∀ g, t g = 1 → y' g = 1 := fun g e => by simp [y', Φ, e]
  have qy : ∀ g, Q₁ (y' g) = t g := fun g => hΦ _
  have near : ∀ g ∈ D.k, Q₂ (y' g) = Q₂ (y g) := fun g hg => by
    rw [← tlift g hg, ← qy]; rfl
  have res' : ∀ g ∈ D.k, IsResiduallyTrivial (y' g) := fun g hg i k hu => hy.res g hg i k <| by
    have e : Q₂ (y' g - 1) = Q₂ (y g - 1) := by rw [map_sub, map_sub, near g hg]
    have e' := congrFun (congrFun e i) k
    change r (q ((y' g - 1) i k)) = r (q ((y g - 1) i k)) at e'
    rw [← sub_eq_zero, ← map_sub, ← map_sub, rq, Ideal.mem_span_singleton] at e'
    obtain ⟨c, hc⟩ := (dvd_pow_self (PowerSeries.X : PS) (by omega : m ≠ 0)).trans e'
    rw [PowerSeries.isUnit_iff_constantCoeff] at hu ⊢
    have := congrArg PowerSeries.constantCoeff hc
    rw [map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_eq_zero] at this
    rwa [← this]
  have up : ∀ {a b : Mat n PS}, IsUnit b → Q₁ a = Q₁ b → Cong (P • ⊤) a b :=
    fun hb e => InfinitesimalLifting.cong_of_map hb q (fun _ h => Ideal.Quotient.eq_zero_iff_mem.1 h) e
  have ycong : ∀ g ∈ D.k, Cong ((Ideal.span {(PowerSeries.X : PS) ^ m}) • ⊤) (y' g) (y g) := fun g hg =>
    InfinitesimalLifting.cong_of_map (InfinitesimalLifting.isUnit_res1 (hy.res g hg)) (r.comp q) (fun f h => (rq f).1 h) (near g hg)
  refine ⟨D', hD', y', ⟨⟨?_, fun g hg => res' g (kk hg), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, fun g hg => ycong g (kk hg)⟩
  · refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun j s => ?_⟩
    have lc : IsLocallyConstant fun g : D'.k.toSubgroup => y' g :=
      (tcont.comp_continuous (f := fun g : D'.k.toSubgroup => (⟨g.1, kk g.2⟩ : D.k))
        (continuous_subtype_val.subtype_mk _)).comp Φ
    exact ((IsLocallyConstant.iff_eventually_eq _).1 lc s).mono fun s' e => by simp [e]
  · exact fun g hg h hh => up ((InfinitesimalLifting.isUnit_res1 (res' g (kk hg))).mul (InfinitesimalLifting.isUnit_res1 (res' h (kk hh))))
      (by rw [map_mul, qy, qy, qy, tmul g (kk hg) h (kk hh)])
  · refine fun g hg => up isUnit_one ?_
    have e : Q₁ ((y' g).transpose) = (t g).transpose := by
      rw [← qy g]; simp [Q₁, RingHom.mapMatrix_apply, Matrix.transpose_map]
    rw [map_mul, map_one, qy, e, invariantPairingEquivariance_holds g (kk hg)]
  · intro w hw g hwg hg
    refine up isUnit_one ?_
    rw [map_one, qy]
    by_cases hT : w ∈ above p T
    · exact tabove w hT g hwg (kk hg)
    · exact ((hM g).1 (absorb w (by simp [hw, hT]) ⟨hwg, hg.1⟩)).2
  · exact fun u hu h => absurd (fixP _ hu) h.moving
  · exact fun g hg => Ideal.Quotient.eq_zero_iff_mem.1 <| by
      show q ((y' g).det - 1) = 0
      rw [map_sub, map_one, RingHom.map_det, sub_eq_zero, show q.mapMatrix (y' g) = t g from qy g, tdet g (kk hg)]
  · exact fun w hw g hwg hg => ey g (twild w hw g hwg (kk hg))
  · intro X hX
    obtain ⟨g, hg, e⟩ := (keep.1 ()).onto X hX
    refine ⟨g, hg, ?_⟩
    rw [← e]
    refine Matrix.ext fun i k => ?_
    have e' := congrFun (congrFun (near g (kk (D'.L_le_k (D'.Γ_le_L hg)))) i) k
    change r (q (y' g i k)) = r (q (y g i k)) at e'
    rw [← sub_eq_zero, ← map_sub, ← map_sub, rq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at e'
    simpa [sub_eq_zero] using e' 1 (by omega)

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
