import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.PlacesAndPoints.CentredValuation
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear.FrobeniusValuationCriterion
open HE FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution FunctionFieldLanglands.FrobeniusPower FunctionFieldLanglands.SpecializationOpenStabilizer CentredValuation
variable {ka kb K A : Type} [Field ka] [Field kb] [Field K] [Algebra ka K] [Algebra ka kb] [CommRing A] [IsDomain A] [Algebra ka A] [Algebra A K] [IsScalarTower ka A K] [IsFractionRing A K]
def Gd (a : A) (V : ValuationSubring K) : Prop := (∀ x : A, algebraMap A K x ∈ V) ∧ V.valuation (algebraMap A K a) = 1
def Rel (z : A →ₐ[ka] kb) (V : ValuationSubring K) : Prop := ∀ x, z x = 0 ↔ V.valuation (algebraMap A K x) < 1
theorem eqv (s : ValuationSubring (Cl K)) : (below s).valuation.IsEquiv (s.valuation.comap (algebraMap K (Cl K))) := by
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]; rfl
variable [Finite ka] [IsAlgClosure ka kb] (hK : B.IsFunField ka K) {a : A} (h : Nice ka A a) {V W : ValuationSubring K} {z : A →ₐ[ka] kb}
include hK h
theorem uq (v : Gd a V) (w : Gd a W) (v' : Rel z V) (w' : Rel z W) : V = W := by
  have : ∀ {V W : ValuationSubring K}, Gd a V → Gd a W → Rel z V → Rel z W → V ≤ W := fun {V W} v w v' w' x hx => by
    obtain ⟨b, c, e1, e2⟩ := valuationSubring_eq_localization_at_centre hK h v.1 v.2 hx
    have : W.valuation (algebraMap A K c) = 1 := ((W.valuation_le_one_iff _).2 (w.1 c)).eq_of_not_lt fun n => ((v' c).1 ((w' c).2 n)).ne e1
    rw [← W.valuation_le_one_iff, ← one_mul (W.valuation x), ← this, ← map_mul, e2, this, W.valuation_le_one_iff]; exact w.1 b
  exact le_antisymm (this v w v' w') (this w v w' v')
theorem ex (hz : z a ≠ 0) : ∃ V : P ka K, Gd a V.1 ∧ Rel z V.1 := by
  obtain ⟨s, h1, h2⟩ := ctr (ka := ka) (algebraMap A K) (IsFractionRing.injective A K) z.toRingHom
  refine ⟨⟨s, fun c => by rw [IsScalarTower.algebraMap_apply ka A K]; exact h1 _, ?_⟩, ⟨h1, ((s.valuation_le_one_iff _).2 (h1 a)).eq_of_not_lt fun n => hz ((h2 a).2 n)⟩, h2⟩
  rintro rfl
  obtain ⟨t, ht⟩ := tr A hK
  have : Function.Injective z := (injective_iff_map_eq_zero _).2 fun x hx => by_contra fun n => top (V := ⊤) (y := algebraMap A K x) (by simpa using n) trivial ((h2 x).1 hx)
  exact ht ((isAlgebraic_algHom_iff z this).1 (Algebra.IsAlgebraic.isAlgebraic (z t))).algebraMap
variable (kb) in
theorem cnt (V : P ka K) (v : Gd a V.1) : {z : A →ₐ[ka] kb | Rel z V.1}.ncard = V.deg ∧ ∀ z : A →ₐ[ka] kb, Rel z V.1 → ∀ n, (LocalSystemEquidistribution.Rat n z ↔ V.deg ∣ n) := by
  have := IsAlgClosure.isAlgClosed ka (K := kb)
  have := Fintype.ofFinite ka
  obtain ⟨-, hc⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hK).2.2.2.2.2.2.1 V
  let k := IsLocalRing.ResidueField V.1
  let r0 : A →+* k := (IsLocalRing.residue V.1).comp ((algebraMap A K).codRestrict V.1 v.1)
  let _ : Algebra ka k := (r0.comp (algebraMap ka A)).toAlgebra
  let r : A →ₐ[ka] k := ⟨r0, fun _ => rfl⟩
  have : Finite k := Nat.finite_of_card_ne_zero (hc ▸ (pow_pos Nat.card_pos _).ne')
  have hd : Module.finrank ka k = V.deg := Nat.pow_right_injective (Finite.one_lt_card (α := ka)) ((Module.natCard_eq_pow_finrank (K := ka) (V := k)).symm.trans hc)
  have hr : ∀ x, r x = 0 ↔ V.1.valuation (algebraMap A K x) < 1 := fun x => (IsLocalRing.residue_eq_zero_iff _).trans (V.1.valuation_lt_one_iff _)
  have hs : Function.Surjective r := fun y => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨b, c, e1, e2⟩ := valuationSubring_eq_localization_at_centre hK h v.1 v.2 x.2
    have e3 : r c * IsLocalRing.residue _ x = r b := by
      refine (map_mul (IsLocalRing.residue V.1) _ _).symm.trans (congrArg _ (Subtype.ext e2))
    have c0 : r c ≠ 0 := fun n => ((hr c).1 n).ne e1
    rw [show IsLocalRing.residue _ x = (r c)⁻¹ * r b by rw [← e3, inv_mul_cancel_left₀ c0]]
    exact mul_mem (r.range.inv_mem_of_algebraic (x := ⟨r c, c, rfl⟩) (Algebra.IsAlgebraic.isAlgebraic _)) (⟨b, rfl⟩ : r b ∈ r.range)
  have key : ∀ z : A →ₐ[ka] kb, Rel z V.1 ↔ ∃ f : k →ₐ[ka] kb, f.comp r = z := fun z => by
    refine ⟨fun e => ?_, by rintro ⟨f, rfl⟩ x; rw [← hr]; simp⟩
    let f := r0.liftOfSurjective hs ⟨z.toRingHom, fun x hx => (e x).2 ((hr x).1 hx)⟩
    have hf : ∀ x, f (r0 x) = z x := fun x => RingHom.liftOfRightInverse_comp_apply _ _ _ _ x
    exact ⟨⟨f, fun c => (hf _).trans (z.commutes c)⟩, AlgHom.ext hf⟩
  refine ⟨?_, fun z e n => ?_⟩
  · rw [show {z : A →ₐ[ka] kb | Rel z V.1} = Set.range fun f : k →ₐ[ka] kb => f.comp r from Set.ext key,
      Set.ncard_range_of_injective fun f g e => AlgHom.ext (hs.forall.2 (DFunLike.congr_fun e)), AlgHom.natCard_of_splits _ _ _ fun _ => IsAlgClosed.splits _, hd]
  · obtain ⟨f, rfl⟩ := (key z).1 e
    rw [← hd, ← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one, AlgHom.ext_iff, hs.forall]
    refine forall_congr' fun x => ?_
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply, AlgHom.comp_apply, ← map_pow, Nat.card_eq_fintype_card]
    exact f.injective.eq_iff
variable {E : FractionFieldClosure A ≃+* Cl K} (hE : ∀ x, E (algebraMap A _ x) = algebraMap K _ (algebraMap A K x)) {s : ValuationSubring (Cl K)}
include hE
theorem mem (v : Gd a (below s)) (x : Ab A) : E x ∈ s :=
  ab_mem (O := s.comap E.toRingHom) (fun y => by show E _ ∈ s; rw [hE]; exact v.1 y) x.2
theorem lo (v : Gd a (below s)) {x} (hx : x ∈ s) : ∃ u w : Ab A, s.valuation (E w) = 1 ∧ E w * x = E u := by
  let β := E.toRingHom.comp (Ab A).val.toRingHom
  let e : Ab A ≃+* β.range := RingEquiv.ofBijective β.rangeRestrict ⟨fun a b h => Subtype.ext (E.injective (congrArg Subtype.val h)), β.rangeRestrict_surjective⟩
  obtain ⟨_, ⟨w, rfl⟩, h1, u, h2⟩ := loc (K := K) β.range (fun y hy => ⟨⟨E.symm y, isIntegral_trans (A := Ab A) _ (hy.map_of_comp_eq e.symm.toRingHom E.symm.toRingHom
    (RingHom.ext (e.surjective.forall.2 fun a => by
      have : e.symm.toRingHom (e a) = a := e.symm_apply_apply a
      rw [RingHom.comp_apply, this]; exact (E.symm_apply_apply _).symm)))⟩, E.apply_symm_apply y⟩) s (by rintro _ ⟨w, rfl⟩; exact mem hK h hE v w) (fun y hy => by
    obtain ⟨b, c, e1, e2⟩ := valuationSubring_eq_localization_at_centre hK h v.1 v.2 (x := y) hy
    exact ⟨_, ⟨algebraMap A _ _, hE c⟩, (eqv s).eq_one_iff_eq_one.1 e1, algebraMap A _ _, (hE b).trans (by rw [← map_mul, e2])⟩)
    (Algebra.IsAlgebraic.isAlgebraic x) hx
  exact ⟨u, w, h1, h2.symm⟩
theorem frb (v : Gd a V) (v' : Rel z V) {g : FractionFieldGaloisGroup A} {γ : GK K} (e : ∀ x, γ (E x) = E (g x)) (n : ℕ) :
    Frb z n g ↔ ∃ s, below s = V ∧ (∀ a, γ a ∈ s ↔ a ∈ s) ∧ ∀ a ∈ s, s.valuation (γ a - a ^ Nat.card ka ^ n) < 1 := by
  have := IsAlgClosure.isAlgClosed ka (K := kb)
  constructor
  · rintro ⟨ph, h1, h2⟩
    obtain ⟨s, ho, h3⟩ := ctr (ka := ka) (E.toRingHom.comp (Ab A).val.toRingHom) (E.injective.comp Subtype.val_injective) ph
    replace h3 : ∀ x : Ab A, ph x = 0 ↔ s.valuation (E x) < 1 := h3
    have r : Rel z (below s) := fun x => by
      rw [← h1, h3, (eqv s).lt_one_iff_lt_one, Valuation.comap_apply, ← hE]; rfl
    have m : ∀ x : A, algebraMap A K x ∈ below s := fun x => by
      show algebraMap K _ _ ∈ s
      rw [← hE]; exact ho (algebraMap A _ x)
    have hb : Gd a (below s) := ⟨m, (((below s).valuation_le_one_iff _).2 (m a)).eq_of_not_lt fun n => ((v' a).1 ((r a).2 n)).ne v.2⟩
    let G : Ab A ≃+* Ab A := ((g.restrictScalars A).mapIntegralClosure).toRingEquiv
    have e1 : ∀ x : Ab A, γ (E x) = E (G x) := fun x => e x
    have e2 : ∀ x, ph (G x) = ph x ^ Nat.card ka ^ n := fun x => h2 _ _ rfl
    have le := fun x => (s.valuation_le_one_iff _).2 (mem hK h hE hb x)
    have h4 : ∀ x, s.valuation (E (G x)) = 1 ↔ s.valuation (E x) = 1 := fun x => by
      rw [← (le _).not_lt_iff_eq, ← (le _).not_lt_iff_eq, ← h3, ← h3, e2, pow_eq_zero_iff (pow_pos Nat.card_pos _).ne']
    have h5 : ∀ (u w : Ab A) a, s.valuation (E w) = 1 → E w * a = E u → a ∈ s := fun u w a e e' => by
      rw [← s.valuation_le_one_iff, ← one_mul (s.valuation a), ← e, ← map_mul, e', e]; exact le u
    refine ⟨s, uq hK h hb v r v', fun a => ⟨fun H => ?_, fun H => ?_⟩, fun a H => ?_⟩ <;> obtain ⟨u, w, a1, a2⟩ := lo hK h hE hb H
    · obtain ⟨u, rfl⟩ := G.surjective u
      obtain ⟨w, rfl⟩ := G.surjective w
      exact h5 u w _ ((h4 _).1 a1) (γ.injective (by rw [map_mul, e1, e1, a2]))
    · exact h5 (G u) (G w) _ ((h4 _).2 a1) (by rw [← e1, ← e1, ← a2, map_mul])
    · have := (h3 (G u * w ^ Nat.card ka ^ n - u ^ Nat.card ka ^ n * G w)).1 (by simp only [map_sub, map_mul, map_pow, e2, sub_self])
      have e3 : E ((G u * w ^ Nat.card ka ^ n - u ^ Nat.card ka ^ n * G w : Ab A) : FractionFieldClosure A) = E (G w) * E w ^ Nat.card ka ^ n * (γ a - a ^ Nat.card ka ^ n) := by
        simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow, map_sub, map_mul, map_pow, ← e1, ← a2]; ring
      rwa [e3, map_mul, map_mul, map_pow, (h4 _).2 a1, a1, one_pow, one_mul, one_mul] at this
  · rintro ⟨s, rfl, -, h2⟩
    let I : Ideal (Ab A) := (IsLocalRing.maximalIdeal s).comap ((E.toRingHom.comp (Ab A).val.toRingHom).codRestrict s (mem hK h hE v))
    have hI : ∀ x : Ab A, x ∈ I ↔ s.valuation (E x) < 1 := fun x => s.valuation_lt_one_iff _
    obtain ⟨ψ, hψ⟩ := U.SpecExtA.SpecExtA_extend (B := Ab A ⧸ I) z.toRingHom fun x hx => (v' x).2 (by
      rw [(eqv s).lt_one_iff_lt_one, Valuation.comap_apply, ← hE]
      exact (hI (algebraMap A _ x)).1 (Ideal.Quotient.eq_zero_iff_mem.1 hx))
    refine ⟨ψ.comp (Ideal.Quotient.mk I), DFunLike.congr_fun hψ, fun x y H => ?_⟩
    rw [← map_pow]; refine congrArg ψ (Ideal.Quotient.eq.2 ?_)
    rw [hI, Subalgebra.coe_sub, Subalgebra.coe_pow, map_sub, map_pow, ← H, ← e]
    exact h2 _ (mem hK h hE v x)
end PadicSections.G.PurityGeneralLinear.FrobeniusValuationCriterion
