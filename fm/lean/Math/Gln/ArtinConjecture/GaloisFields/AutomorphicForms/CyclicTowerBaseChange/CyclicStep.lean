import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8T_tower
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)

abbrev alg {A C : Fld} (h : A ≤ C) : Algebra A C := (IntermediateField.inclusion h).toRingHom.toAlgebra

theorem numberField_of {C : Fld} (h : FiniteDimensional ℚ C) : NumberField C := { to_finiteDimensional := h }

section places
variable {A C : Fld} [NumberField A] [NumberField C]

def pu (h : A ≤ C) (w : RamanujanSelberg.Pl C) : RamanujanSelberg.Pl A := letI := alg h; w.under (𝓞 A)

def dg (h : A ≤ C) (w : RamanujanSelberg.Pl C) : ℕ := letI := alg h; w.asIdeal.inertiaDeg (𝓞 A)

theorem towerZ (h : A ≤ C) : letI := alg h; IsScalarTower (𝓞 A) (𝓞 C) Zb := by
  letI := alg h
  exact IsScalarTower.of_algebraMap_eq fun x => RingOfIntegers.ext rfl

theorem integralZ (A : Fld) : Algebra.IsIntegral (𝓞 A) Zb := ⟨fun y => by
  have h := RingOfIntegers.isIntegral_coe y
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom (𝓞 A) Zb Qb) RingOfIntegers.coe_injective).1 h.tower_top⟩

theorem exists_lies (w : RamanujanSelberg.Pl A) : ∃ P : Ideal Zb, Lies P w := by
  have := integralZ A
  have : FaithfulSMul (𝓞 A) Zb := (faithfulSMul_iff_algebraMap_injective _ _).2 fun x y hxy =>
    RingOfIntegers.ext (Subtype.ext (congrArg (fun z : Zb => (z : Qb)) hxy))
  obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (R := 𝓞 A) (S := Zb) w.asIdeal
  exact ⟨P, hP, hl.over.symm⟩

theorem under_lies (h : A ≤ C) {P : Ideal Zb} {w : RamanujanSelberg.Pl C} (hP : Lies P w) : Lies P (pu h w) := by
  letI := alg h
  have := towerZ h
  refine ⟨hP.1, ?_⟩
  show P.under (𝓞 A) = w.asIdeal.under (𝓞 A)
  rw [← hP.2, Ideal.under_under]

theorem ov_pu_self (h : A ≤ C) (w : RamanujanSelberg.Pl C) : PlaceLiesAbove w (pu h w) := by
  obtain ⟨P, hP⟩ := exists_lies w
  exact ⟨P, hP.1, hP.2, (under_lies h hP).2⟩

theorem eq_placeUnder_of_liesOver (h : A ≤ C) {w : RamanujanSelberg.Pl C} {v : RamanujanSelberg.Pl A} (hov : PlaceLiesAbove w v) : v = pu h w := by
  obtain ⟨P, hP, h1, h2⟩ := hov
  exact HeightOneSpectrum.ext (h2.symm.trans (under_lies h ⟨hP, h1⟩).2)

theorem residueDegree_pos₄ (h : A ≤ C) (w : RamanujanSelberg.Pl C) : 0 < dg h w := by
  letI := alg h
  exact Ideal.inertiaDeg_pos _ _

theorem liesOverWithResidueDegree_pu (h : A ≤ C) (w : RamanujanSelberg.Pl C) : LiesOverWithResidueDegree w (pu h w) (dg h w) := by
  letI := alg h
  refine ⟨ov_pu_self h w, ?_⟩
  have : w.asIdeal.LiesOver (pu h w).asIdeal := ⟨rfl⟩
  have := (pu h w).isMaximal
  have := w.isMaximal
  rw [dg, ← Ideal.inertiaDeg'_eq_inertiaDeg (pu h w).asIdeal w.asIdeal]
  exact Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver _ _ (pu h w).isPrime (pu h w).ne_bot

theorem absNorm_gt (v : RamanujanSelberg.Pl A) : 1 < Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem ovDeg_eq (h : A ≤ C) {w : RamanujanSelberg.Pl C} {v : RamanujanSelberg.Pl A} {f : ℕ} (hov : LiesOverWithResidueDegree w v f) : v = pu h w ∧ f = dg h w := by
  obtain rfl := eq_placeUnder_of_liesOver h hov.1
  exact ⟨rfl, Nat.pow_right_injective (absNorm_gt _) (hov.2.symm.trans (liesOverWithResidueDegree_pu h w).2)⟩

theorem under_ae (h : A ≤ C) {p : RamanujanSelberg.Pl A → Prop} (hp : ∀ᶠ v in cofinite, p v) :
    ∀ᶠ w : RamanujanSelberg.Pl C in cofinite, p (pu h w) := by
  letI := alg h
  exact ArtinGaloisProofs.WeakTransferDataEquality.under_ae hp

end places

theorem placeUnder_refl_and_residueDegree_refl {A : Fld} [NumberField A] (w : RamanujanSelberg.Pl A) : pu le_rfl w = w ∧ dg le_rfl w = 1 := by
  have h0 : LiesOverWithResidueDegree w w 1 := by
    obtain ⟨P, hP⟩ := exists_lies w
    exact ⟨⟨P, hP.1, hP.2, hP.2⟩, (pow_one _).symm⟩
  exact ⟨(ovDeg_eq le_rfl h0).1.symm, (ovDeg_eq le_rfl h0).2.symm⟩

theorem pu_pu_and_dg_mul_dg {A B C : Fld} [NumberField A] [NumberField B] [NumberField C] (h : A ≤ B) (h' : B ≤ C)
    (w : RamanujanSelberg.Pl C) : pu h (pu h' w) = pu (h.trans h') w ∧ dg h (pu h' w) * dg h' w = dg (h.trans h') w := by
  have h0 : LiesOverWithResidueDegree w (pu h (pu h' w)) (dg h (pu h' w) * dg h' w) := by
    obtain ⟨P, hP⟩ := exists_lies w
    refine ⟨⟨P, hP.1, hP.2, (under_lies h (under_lies h' hP)).2⟩, ?_⟩
    rw [(liesOverWithResidueDegree_pu h' w).2, (liesOverWithResidueDegree_pu h (pu h' w)).2, ← pow_mul]
  exact ovDeg_eq (h.trans h') h0

theorem isTotallyComplex_of_le₉ {A C : Fld} [NumberField A] [NumberField C] [IsTotallyComplex A] (h : A ≤ C) : IsTotallyComplex C := by
  letI := alg h
  exact isTotallyComplex_of_algebra A C

def PS (A C : Fld) : Prop := ∃ l, l.Prime ∧ ArtinGalois.Data.CycExt l A C

inductive PrimeDegreeTower (K : Fld) : Fld → Prop
  | refl : PrimeDegreeTower K K
  | tail {A C : Fld} : PrimeDegreeTower K A → PS A C → PrimeDegreeTower K C

theorem cyc_split {l d : ℕ} (hl : 0 < l) (hd : 0 < d) {A C : Fld} [NumberField A] (hc : ArtinGalois.Data.CycExt (l * d) A C) :
    ∃ A1, ArtinGalois.Data.CycExt l A A1 ∧ ArtinGalois.Data.CycExt d A1 C := by
  obtain ⟨h, fd, hdeg, hinv, σ, hσ, hgen⟩ := hc
  let E : IntermediateField A Qb := IntermediateField.extendScalars h
  haveI : FiniteDimensional ℚ E := fd
  haveI : FiniteDimensional A E := Module.Finite.of_restrictScalars_finite ℚ A E
  have hA0 : 0 < Module.finrank ℚ A := Module.finrank_pos
  have hE : Module.finrank A E = l * d := by
    refine Nat.eq_of_mul_eq_mul_left hA0 ?_
    rw [Module.finrank_mul_finrank ℚ A E, mul_comm]
    exact hdeg
  let up : ∀ g : AbsGaloisRat, g ∈ Gal A → (Qb ≃ₐ[A] Qb) := fun g hg =>
    AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun a => hg ⟨a.1, a.2⟩
  have dn : ∀ g : Qb ≃ₐ[A] Qb, g.restrictScalars ℚ ∈ Gal A := fun g a => g.commutes ⟨a.1, a.2⟩
  haveI : Normal A E := IntermediateField.normal_iff_forall_map_le'.2 fun g x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact hinv _ (dn g) y hy
  haveI : IsGalois A E := ⟨⟩
  let r : (Qb ≃ₐ[A] Qb) →* (E ≃ₐ[A] E) := AlgEquiv.restrictNormalHom E
  have hr : ∀ (g : Qb ≃ₐ[A] Qb) (x : E), ((r g x : E) : Qb) = g x := fun g x => g.restrictNormal_commutes E x
  let s := r (up σ hσ)
  have hs : ∀ (m : ℕ) (x : E), (((s ^ m) x : E) : Qb) = (σ ^ m) x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, hr, ih]
      rfl
  have hall : ∀ (g : AbsGaloisRat) (hg : g ∈ Gal A), ∃ m : ℕ, r (up g hg) = s ^ m := fun g hg => by
    obtain ⟨m, hm⟩ := hgen g hg
    exact ⟨m, AlgEquiv.ext fun x => Subtype.ext ((hr _ x).trans ((hm x x.2).trans (hs m x).symm))⟩
  have hpow : ∀ t : E ≃ₐ[A] E, ∃ m : ℕ, t = s ^ m := fun t => by
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Qb t
    exact hall _ (dn g)
  have hord : orderOf s = l * d := by
    rw [← hE, ← IsGalois.card_aut_eq_finrank]
    refine orderOf_eq_card_of_forall_mem_zpowers fun t => ?_
    obtain ⟨m, rfl⟩ := hpow t
    exact ⟨m, zpow_natCast s m⟩
  let H := Subgroup.zpowers (s ^ l)
  let F1 : IntermediateField A E := IntermediateField.fixedField H
  have hmem : ∀ x : E, x ∈ F1 ↔ (s ^ l) x = x := fun x => by
    refine ⟨fun hx => hx ⟨_, Subgroup.mem_zpowers _⟩, fun hx t => ?_⟩
    have : H ≤ MulAction.stabilizer (E ≃ₐ[A] E) x := Subgroup.zpowers_le.2 hx
    exact this t.2
  have hF1 : Module.finrank F1 E = d := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, orderOf_pow' _ hl.ne', hord,
      Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ hl]
  let F2 : IntermediateField A Qb := IntermediateField.lift F1
  let A1 : Fld := F2.restrictScalars ℚ
  haveI : FiniteDimensional A F2 := LinearEquiv.finiteDimensional (IntermediateField.liftAlgEquiv F1).toLinearEquiv
  have hF2 : Module.finrank A F2 = l := by
    rw [← LinearEquiv.finrank_eq (IntermediateField.liftAlgEquiv F1).toLinearEquiv]
    have := Module.finrank_mul_finrank A F1 E
    rw [hF1, hE] at this
    exact Nat.eq_of_mul_eq_mul_right hd this
  have hm1 : ∀ x : Qb, x ∈ A1 ↔ ∃ hx : x ∈ C, (σ ^ l) x = x := fun x => by
    refine ⟨fun hx => ?_, fun ⟨hx, he⟩ => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y.2, (hs l y).symm.trans (congrArg Subtype.val ((hmem y).1 hy))⟩
    · exact ⟨⟨x, hx⟩, (hmem ⟨x, hx⟩).2 (Subtype.ext ((hs l ⟨x, hx⟩).trans he)), rfl⟩
  have hAA1 : A ≤ A1 := fun x hx => F2.algebraMap_mem ⟨x, hx⟩
  have hfd1 : FiniteDimensional ℚ A1 := Module.Finite.trans (R := ℚ) A F2
  have hdeg1 : Module.finrank ℚ A1 = l * Module.finrank ℚ A := by
    rw [← hF2, mul_comm]
    exact (Module.finrank_mul_finrank ℚ A F2).symm
  refine ⟨A1, ⟨hAA1, hfd1, hdeg1, fun g hg x hx => ?_, σ, hσ, fun g hg => ?_⟩,
    fun x hx => ((hm1 x).1 hx).choose, fd, ?_, fun g hg x hx => ?_, σ ^ l, ?_, fun g hg => ?_⟩
  · obtain ⟨hxC, he⟩ := (hm1 x).1 hx
    refine (hm1 _).2 ⟨hinv g hg x hxC, ?_⟩
    obtain ⟨m, hm⟩ := hgen g hg
    rw [hm x hxC, ← AlgEquiv.mul_apply, ← pow_add, add_comm, pow_add, AlgEquiv.mul_apply, he]
  · obtain ⟨m, hm⟩ := hgen g hg
    exact ⟨m, fun x hx => hm x ((hm1 x).1 hx).choose⟩
  · rw [hdeg, hdeg1]; ring
  · exact hinv g (fun a => hg ⟨a.1, hAA1 a.2⟩) x hx
  · rintro ⟨x, hx⟩
    exact ((hm1 x).1 hx).choose_spec
  · have hgA : g ∈ Gal A := fun a => hg ⟨a.1, hAA1 a.2⟩
    have ht : r (up g hgA) ∈ H := by
      rw [← IntermediateField.fixingSubgroup_fixedField H]
      rintro ⟨x, hx⟩
      refine Subtype.ext ((hr _ x).trans ?_)
      exact hg ⟨x, ⟨x, hx, rfl⟩⟩
    obtain ⟨k, hk⟩ := (isOfFinOrder_of_finite (s ^ l)).mem_powers_iff_mem_zpowers.2 ht
    refine ⟨k, fun x hx => ?_⟩
    have := congrArg (fun t : E ≃ₐ[A] E => ((t ⟨x, hx⟩ : E) : Qb)) hk
    simp only [← pow_mul, hs, hr] at this
    rw [← pow_mul]
    exact this.symm

theorem cyc_tower : ∀ e, ∀ K A C : Fld, PrimeDegreeTower K A → NumberField A → ArtinGalois.Data.CycExt e A C → PrimeDegreeTower K C := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro K A C hKA _ hc
    have hA0 : 0 < Module.finrank ℚ A := Module.finrank_pos
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with rfl | he
      · haveI := hc.2.1
        have := hc.2.2.1
        rw [zero_mul] at this
        exact absurd this (Module.finrank_pos (R := ℚ) (M := C)).ne'
      · exact he
    by_cases h1 : e = 1
    · subst h1
      haveI := hc.2.1
      obtain rfl := IntermediateField.eq_of_le_of_finrank_eq hc.1 (by rw [hc.2.2.1, one_mul])
      exact hKA
    by_cases hp : e.Prime
    · exact hKA.tail ⟨e, hp, hc⟩
    obtain ⟨l, hld, hl1, hle⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    obtain ⟨d, rfl⟩ := hld
    have hd : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at he
    obtain ⟨A1, h2, h3⟩ := cyc_split (by omega) hd hc
    have : d < l * d := lt_mul_left hd (by omega)
    exact ih d this K A1 C (ih l hle K A A1 hKA inferInstance h2) (numberField_of h2.2.1) h3

theorem reach_tower {K C : Fld} [NumberField K] (h : Reach K C) : PrimeDegreeTower K C ∧ FiniteDimensional ℚ C := by
  induction h with
  | refl => exact ⟨.refl, inferInstance⟩
  | tail _ hs ih =>
    obtain ⟨e, he⟩ := hs
    exact ⟨cyc_tower e _ _ _ ih.1 (numberField_of ih.2) he, he.2.1⟩

theorem PrimeDegreeTower.le {K C : Fld} (h : PrimeDegreeTower K C) : K ≤ C := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    obtain ⟨_, _, hc⟩ := hs
    exact ih.trans hc.1

theorem PrimeDegreeTower.fd {K C : Fld} [NumberField K] (h : PrimeDegreeTower K C) : FiniteDimensional ℚ C := by
  cases h with
  | refl => infer_instance
  | tail _ hs =>
    obtain ⟨_, _, hc⟩ := hs
    exact hc.2.1

theorem step_data {l : ℕ} (hl : l.Prime) {A C : Fld} [NumberField A] (hc : ArtinGalois.Data.CycExt l A C) :
    ∃ (σ : AbsGaloisRat) (η : Gal A →* ℂˣ), σ ∈ Gal A ∧ σ ∉ Gal C ∧ ∀ g : Gal A, η g = 1 ↔ g.1 ∈ Gal C := by
  obtain ⟨h, fd, hdeg, hinv, σ, hσ, hgen⟩ := hc
  let E : IntermediateField A Qb := IntermediateField.extendScalars h
  haveI : FiniteDimensional ℚ E := fd
  haveI : FiniteDimensional A E := Module.Finite.of_restrictScalars_finite ℚ A E
  have hE : Module.finrank A E = l := by
    refine Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := A)) ?_
    rw [Module.finrank_mul_finrank ℚ A E, mul_comm]
    exact hdeg
  have dn : ∀ g : Qb ≃ₐ[A] Qb, g.restrictScalars ℚ ∈ Gal A := fun g a => g.commutes ⟨a.1, a.2⟩
  haveI : Normal A E := IntermediateField.normal_iff_forall_map_le'.2 fun g x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact hinv _ (dn g) y hy
  haveI : IsGalois A E := ⟨⟩
  let up : Gal A →* (Qb ≃ₐ[A] Qb) :=
    { toFun := fun g => AlgEquiv.ofRingEquiv (f := g.1.toRingEquiv) fun a => g.2 ⟨a.1, a.2⟩
      map_one' := AlgEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  let r : Gal A →* (E ≃ₐ[A] E) := (AlgEquiv.restrictNormalHom E).comp up
  have hr : ∀ (g : Gal A) (x : E), ((r g x : E) : Qb) = g.1 x := fun g x => (up g).restrictNormal_commutes E x
  have hker : ∀ g : Gal A, r g = 1 ↔ g.1 ∈ Gal C := fun g =>
    ⟨fun hg x => (hr g ⟨x.1, x.2⟩).symm.trans (by rw [hg]; rfl),
      fun hg => AlgEquiv.ext fun x => Subtype.ext ((hr g x).trans (hg ⟨x.1, x.2⟩))⟩
  let s := r ⟨σ, hσ⟩
  have hz : ∀ t : E ≃ₐ[A] E, t ∈ Subgroup.zpowers s := fun t => by
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Qb t
    obtain ⟨m, hm⟩ := hgen _ (dn g)
    refine ⟨m, ?_⟩
    rw [show (fun k : ℤ => s ^ k) (m : ℤ) = s ^ m from zpow_natCast s m, ← map_pow]
    refine AlgEquiv.ext fun x => Subtype.ext ((hr _ x).trans ?_)
    rw [SubgroupClass.coe_pow]
    exact (hm x x.2).symm.trans (g.restrictNormal_commutes E x).symm
  have hord : orderOf s = l := by
    rw [← hE, ← IsGalois.card_aut_eq_finrank]
    exact orderOf_eq_card_of_forall_mem_zpowers hz
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ l := ⟨_, Complex.isPrimitiveRoot_exp l hl.ne_zero⟩
  let u : ℂˣ := (hζ.isUnit hl.ne_zero).unit
  have hu : orderOf u = l := by
    rw [← orderOf_units]
    exact hζ.eq_orderOf.symm
  let χ := monoidHomOfForallMemZpowers hz (g' := u) (by rw [hu, hord])
  refine ⟨σ, χ.comp r, hσ, fun hC => ?_, fun g => ?_⟩
  · have : s = 1 := (hker ⟨σ, hσ⟩).2 hC
    rw [this, orderOf_one] at hord
    exact hl.ne_one hord.symm
  · rw [← hker g, MonoidHom.comp_apply]
    refine ⟨fun hg => ?_, fun hg => by rw [hg, map_one]⟩
    obtain ⟨k, hk⟩ := hz (r g)
    dsimp only at hk
    rw [← hk, map_zpow, monoidHomOfForallMemZpowers_apply_gen, ← orderOf_dvd_iff_zpow_eq_one, hu, ← hord,
      orderOf_dvd_iff_zpow_eq_one, hk] at hg
    exact hg

end ArtinGaloisProofs.F8T_tower
end
