import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LinkingRepresentations
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
open IsLocalRing

section Matrices
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem mem_smul_top {I : Ideal R} {e : Mat n R} : e ∈ (I • ⊤ : Submodule R (Mat n R)) ↔ ∀ i k, e i k ∈ I := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Submodule.smul_induction_on h (fun a ha m _ i k => ?_) fun a b ha hb i k => ?_
    · simpa using I.mul_mem_right (m i k) ha
    · simpa using add_mem (ha i k) (hb i k)
  · rw [Matrix.matrix_eq_sum_single e]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
    rw [show Matrix.single i k (e i k) = e i k • Matrix.single i k (1 : R) by simp]
    exact Submodule.smul_mem_smul (h i k) trivial

theorem Cong.map_eq {I : Ideal R} {a b : Mat n R} (f : R →+* S) (hf : I ≤ RingHom.ker f) (h : Cong (I • ⊤) a b) :
    f.mapMatrix a = f.mapMatrix b := by
  obtain ⟨e, he, rfl⟩ := h
  have : f.mapMatrix e = 0 := Matrix.ext fun i k => hf (mem_smul_top.1 he i k)
  rw [map_mul, map_add, map_one, this, add_zero, one_mul]

theorem cong_of_sub {I : Ideal R} {a b : Mat n R} (hb : IsUnit b) (h : ∀ i k, (a - b) i k ∈ I) : Cong (I • ⊤) a b := by
  obtain ⟨u, rfl⟩ := hb
  refine ⟨(a - u) * (↑u⁻¹ : Mat n R), mem_smul_top.2 fun i k => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    exact Ideal.sum_mem _ fun l _ => I.mul_mem_right _ (h i l)
  · simp [add_mul, mul_assoc]

theorem eq_of_cong_bot {a b : Mat n R} (h : Cong ((⊥ : Ideal R) • ⊤) a b) : a = b := by
  obtain ⟨e, he, rfl⟩ := h
  have e0 : e = 0 := Matrix.ext fun i k => mem_smul_top.1 he i k
  simp [e0]

theorem cong_refl {I : Ideal R} (a : Mat n R) : Cong (I • ⊤) a a := ⟨0, zero_mem _, by simp⟩

theorem isUnit_of_sub_one {I : Ideal R} (hI : I ≤ Ring.jacobson R) {b : Mat n R} (h : ∀ i k, (b - 1) i k ∈ I) : IsUnit b := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have e : (Ideal.Quotient.mk I).mapMatrix b = 1 := Matrix.ext fun i k => by
    rw [← map_one (Ideal.Quotient.mk I).mapMatrix]; exact Ideal.Quotient.eq.2 (h i k)
  have d : b.det - 1 ∈ I := by rw [← Ideal.Quotient.eq, RingHom.map_det, e, Matrix.det_one, map_one]
  have := hI d
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot] at this
  simpa using this 1

theorem isLocallyConstant_mk {T : Type} [TopologicalSpace T] {h : T → Mat n R} (a : IsCont R h) (J : Ideal R) {k : ℕ}
    (hk : Ring.jacobson R ^ k ≤ J) : IsLocallyConstant fun t => (Ideal.Quotient.mk J).mapMatrix (h t) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
  obtain ⟨N, -, -, c⟩ := a
  filter_upwards [c k t] with s hs
  refine Matrix.ext fun i l => Ideal.Quotient.eq.2 (hk ?_)
  exact mem_smul_top.1 (Submodule.smul_mono le_rfl le_top hs) i l

end Matrices

section Kernel
variable {p : ℕ} [Fact p.Prime] {M : Type} [Monoid M] {H : LimitField p}

def kernelLimitField (H : LimitField p) (f : 𝔾 p → M) (mul : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) (one : f 1 = 1)
    (lc : IsLocallyConstant fun g : H => f g) : LimitField p where
  carrier := {g | g ∈ H ∧ f g = 1}
  one_mem' := ⟨one_mem _, one⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [mul _ a.1 _ b.1, a.2, b.2, one_mul]⟩
  inv_mem' {g} a := ⟨inv_mem a.1, by
    have := mul _ (inv_mem a.1) _ a.1
    rwa [inv_mul_cancel, one, a.2, mul_one, eq_comm] at this⟩
  isOpen' := by
    have h := H.isOpen.isOpenMap_subtype_val _ (lc.isOpen_fiber 1)
    convert h using 1
    ext g
    exact ⟨fun a => ⟨⟨g, a.1⟩, a.2, rfl⟩, fun ⟨⟨x, m⟩, e, he⟩ => he ▸ ⟨m, e⟩⟩

theorem mem_kernelLimitField {f : 𝔾 p → M} {mul one lc} {g : 𝔾 p} : g ∈ kernelLimitField H f mul one lc ↔ g ∈ H ∧ f g = 1 := .rfl

theorem eq_one_of_unramified_of_toAbsGaloisRat_eq_one (fxH : IsFixedField H.toSubgroup) (f : 𝔾 p → M) (mul : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h)
    (one : f 1 = 1) (lc : IsLocallyConstant fun g : H => f g) (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ H.toSubgroup, f g = 1)
    {g : 𝔾 p} (h : toAbsoluteGalois p g = 1) : f g = 1 :=
  (isFixedField_of_unramOutside (L := kernelLimitField H f mul one lc) fxH (isLevel_pPlaces _).toIsPrimeSet (fun _ hw => ⟨p, hw⟩)
    (fun w hw x hx => mem_kernelLimitField.2 ⟨hx.2, unr w hw x hx⟩) g h).2

end Kernel

section Ring
variable {p : ℕ} [Fact p.Prime] (E : PField p) [FiniteDimensional ℚ_[p] E] (j : ℕ)

abbrev PrimePowerIdeal : Ideal (IntegerSubring₂ E) := Ideal.span {(p : IntegerSubring₂ E) ^ j}

abbrev Bd : Ideal (PowerSeries (IntegerSubring₂ E)) :=
  (Ideal.span {(PowerSeries.X : PowerSeries (IntegerSubring₂ E ⧸ PrimePowerIdeal E j)) ^ j}).comap (PowerSeries.map (Ideal.Quotient.mk (PrimePowerIdeal E j)))

abbrev Rg : Type := PowerSeries (IntegerSubring₂ E) ⧸ Bd E j

abbrev mk : PowerSeries (IntegerSubring₂ E) →+* Rg E j := Ideal.Quotient.mk _

theorem mem_Bd {f : PowerSeries (IntegerSubring₂ E)} : f ∈ Bd E j ↔ ∀ m < j, (p : IntegerSubring₂ E) ^ j ∣ PowerSeries.coeff m f := by
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff, PowerSeries.coeff_map,
    Ideal.Quotient.eq_zero_iff_mem, PrimePowerIdeal]

theorem p_mem : (p : IntegerSubring₂ E) ∈ maximalIdeal (IntegerSubring₂ E) := DomainFamilyAlgebra.p_nonunit E

theorem exists_pow_le : ∃ k, maximalIdeal (IntegerSubring₂ E) ^ k ≤ PrimePowerIdeal E j := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (IntegerSubring₂ E)
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (s := PrimePowerIdeal E j)
    (by simp [PrimePowerIdeal, pow_ne_zero j (NeZero.ne (p : IntegerSubring₂ E))]) hϖ
  exact ⟨k, by rw [hk, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]⟩

instance : Finite (IntegerSubring₂ E ⧸ PrimePowerIdeal E j) := by
  obtain ⟨k, hk⟩ := exists_pow_le E j
  have : Finite (IntegerSubring₂ E ⧸ maximalIdeal (IntegerSubring₂ E)) := inferInstanceAs (Finite (ResidueField (IntegerSubring₂ E)))
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal (IntegerSubring₂ E))) k
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hk)

instance : Finite (Rg E j) := by
  refine Finite.of_injective (fun (a : Rg E j) (m : Fin j) => Ideal.Quotient.mk (PrimePowerIdeal E j) (PowerSeries.coeff m.1 a.out)) fun a b h => ?_
  rw [← Ideal.Quotient.mk_out a, ← Ideal.Quotient.mk_out b, Ideal.Quotient.eq, mem_Bd]
  intro m hm
  rw [map_sub, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  exact congrFun h ⟨m, hm⟩

def πA : Rg E j →+* IntegerSubring₂ E ⧸ PrimePowerIdeal E j :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (PrimePowerIdeal E j)).comp PowerSeries.constantCoeff) fun f hf => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp
    · simpa using (mem_Bd E j).1 hf 0 h

abbrev Kx : Type := PowerSeries (ResidueField (IntegerSubring₂ E)) ⧸ Ideal.span {(PowerSeries.X : PowerSeries (ResidueField (IntegerSubring₂ E))) ^ j}

def πB : Rg E j →+* Kx E j :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (PowerSeries.map (residue (IntegerSubring₂ E)))) fun f hf => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [PowerSeries.coeff_map, residue_eq_zero_iff]
    exact Ideal.mem_of_dvd _ ((dvd_pow_self _ (by omega)).trans ((mem_Bd E j).1 hf m hm)) (p_mem E)

abbrev JointProjectionKernel : Ideal (Rg E j) := RingHom.ker (πA E j) ⊓ RingHom.ker (πB E j)

theorem πA_mk (f : PowerSeries (IntegerSubring₂ E)) : πA E j (mk E j f) = Ideal.Quotient.mk (PrimePowerIdeal E j) (PowerSeries.constantCoeff f) := rfl
theorem πB_mk (f : PowerSeries (IntegerSubring₂ E)) : πB E j (mk E j f) = Ideal.Quotient.mk _ (PowerSeries.map (residue (IntegerSubring₂ E)) f) := rfl

theorem mk_mem_jointProjectionKernel_iff {f : PowerSeries (IntegerSubring₂ E)} :
    mk E j f ∈ JointProjectionKernel E j ↔ (p : IntegerSubring₂ E) ^ j ∣ PowerSeries.coeff 0 f ∧ ∀ m < j, ¬ IsUnit (PowerSeries.coeff m f) := by
  simp only [Ideal.mem_inf, RingHom.mem_ker, πA_mk, πB_mk, Ideal.Quotient.eq_zero_iff_mem, PrimePowerIdeal, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff, PowerSeries.coeff_map, residue_eq_zero_iff, PowerSeries.coeff_zero_eq_constantCoeff, mem_maximalIdeal,
    mem_nonunits_iff]

abbrev TruncatedRadical₂ : Ideal (Rg E j) := (maximalIdeal (PowerSeries (IntegerSubring₂ E))).map (mk E j)

theorem truncatedRadical_le_jacobson : TruncatedRadical₂ E j ≤ Ring.jacobson (Rg E j) := fun a ha => by
  obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
  intro b
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_one (mk E j), ← map_add]
  refine IsUnit.map _ ?_
  have hfg := Ideal.mul_mem_right g _ hf
  simpa [add_comm] using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(f * g)) ((mem_maximalIdeal _).1 (neg_mem hfg))

theorem exists_truncatedRadical_pow_mul_le_bot : ∃ k, TruncatedRadical₂ E j ^ k * JointProjectionKernel E j ≤ ⊥ := by
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := Rg E j)
  refine ⟨k, Ideal.mul_le_left.trans ?_⟩
  calc TruncatedRadical₂ E j ^ k ≤ Ring.jacobson (Rg E j) ^ k := Ideal.pow_right_mono (truncatedRadical_le_jacobson E j) k
    _ = ⊥ := by rw [← Ideal.jacobson_bot]; exact hk

theorem p_mem_truncatedRadical : (p : Rg E j) ∈ TruncatedRadical₂ E j := by
  rw [← map_natCast (mk E j)]
  refine Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 fun h => DomainFamilyAlgebra.p_nonunit E ?_)
  simpa using h.map PowerSeries.constantCoeff

theorem mem_truncatedRadical_of_not_isUnit {f : PowerSeries (IntegerSubring₂ E)} (h : ¬ IsUnit (PowerSeries.coeff 0 f)) : mk E j f ∈ TruncatedRadical₂ E j :=
  Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 fun u => h (by simpa using u.map PowerSeries.constantCoeff))

theorem truncatedSeries_IA_le_Nm : JointProjectionKernel E j ≤ TruncatedRadical₂ E j := fun a ha => by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : mk E 0 f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ((mem_Bd E 0).2 fun m hm => absurd hm (by omega))
    rw [this]; exact zero_mem _
  · exact mem_truncatedRadical_of_not_isUnit E j (((mk_mem_jointProjectionKernel_iff E j).1 ha).2 0 hj)

def cst : IntegerSubring₂ E →+* Rg E j := (mk E j).comp PowerSeries.C

theorem cst_eq {a b : IntegerSubring₂ E} (h : Ideal.Quotient.mk (PrimePowerIdeal E j) a = Ideal.Quotient.mk (PrimePowerIdeal E j) b) : cst E j a = cst E j b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  refine Ideal.Quotient.eq.2 ((mem_Bd E j).2 fun m _ => ?_)
  rw [← map_sub, PowerSeries.coeff_C]
  split_ifs
  exacts [h, dvd_zero _]

theorem πA_cst (a : IntegerSubring₂ E) : πA E j (cst E j a) = Ideal.Quotient.mk (PrimePowerIdeal E j) a := by simp [cst, πA_mk]
theorem πB_cst (a : IntegerSubring₂ E) : πB E j (cst E j a) = Ideal.Quotient.mk _ (PowerSeries.C (residue (IntegerSubring₂ E) a)) := by simp [cst, πB_mk]

theorem exists_φ : Nonempty (ZMod p →+* ResidueField (IntegerSubring₂ E)) := by
  have h : (p : ResidueField (IntegerSubring₂ E)) = 0 := by
    rw [← map_natCast (residue (IntegerSubring₂ E)), residue_eq_zero_iff]; exact p_mem E
  have := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 h
  exact ⟨ZMod.castHom dvd_rfl _⟩

def φ : ZMod p →+* ResidueField (IntegerSubring₂ E) := Classical.choice (exists_φ E)

theorem φ_eq (a : ZMod p) : φ E a = residue (IntegerSubring₂ E) (a.val : IntegerSubring₂ E) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast, map_natCast]

def ψ : PowerSeries (ZMod p) →+* Kx E j := (Ideal.Quotient.mk _).comp (PowerSeries.map (φ E))

theorem ψ_eq {a b : PowerSeries (ZMod p)} (h : a - b ∈ Ideal.span {PowerSeries.X ^ j}) : ψ E j a = ψ E j b := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at h
  refine Ideal.Quotient.eq.2 ?_
  rw [← map_sub, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [PowerSeries.coeff_map, h m hm, map_zero]

theorem jacobson_pow_X : Ring.jacobson (PowerSeries (ZMod p)) ^ j ≤ Ideal.span {PowerSeries.X ^ j} := by
  rw [ringJacobson_eq_maximalIdeal, PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow]

def pair (a : IntegerSubring₂ E) (b : PowerSeries (ZMod p)) : PowerSeries (IntegerSubring₂ E) :=
  PowerSeries.mk fun m => if m = 0 then a else ((PowerSeries.coeff m b).val : IntegerSubring₂ E)

theorem πA_pair (a : IntegerSubring₂ E) (b : PowerSeries (ZMod p)) : πA E j (mk E j (pair E a b)) = Ideal.Quotient.mk (PrimePowerIdeal E j) a := by
  simp [πA_mk, pair, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem πB_pair {a : IntegerSubring₂ E} {b : PowerSeries (ZMod p)} (h : residue (IntegerSubring₂ E) a = φ E (PowerSeries.coeff 0 b)) :
    πB E j (mk E j (pair E a b)) = ψ E j b := by
  rw [πB_mk, ψ, RingHom.comp_apply]
  refine congrArg _ (PowerSeries.ext fun m => ?_)
  simp only [PowerSeries.coeff_map, pair, PowerSeries.coeff_mk, φ_eq]
  split_ifs with hm
  · subst hm; rw [h, φ_eq]
  · rfl

theorem pair_eq {a a' : IntegerSubring₂ E} {b b' : PowerSeries (ZMod p)} (ha : Ideal.Quotient.mk (PrimePowerIdeal E j) a = Ideal.Quotient.mk (PrimePowerIdeal E j) a')
    (hb : b - b' ∈ Ideal.span {PowerSeries.X ^ j}) : mk E j (pair E a b) = mk E j (pair E a' b') := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hb
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at ha
  refine Ideal.Quotient.eq.2 ((mem_Bd E j).2 fun m hm => ?_)
  rw [map_sub, pair, pair, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs
  · exact ha
  · rw [show PowerSeries.coeff m b = PowerSeries.coeff m b' from sub_eq_zero.1 (by rw [← map_sub]; exact hb m hm), sub_self]; exact dvd_zero _

end Ring

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LinkingRepresentations
