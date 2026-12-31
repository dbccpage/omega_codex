import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime]
def padicComplexUnitBall₂ (l : ℕ) [Fact l.Prime] : ValuationSubring ℂ_[l] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {x y} hx hy => by
    show ‖x * y‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by show ‖(1 : ℂ_[l])‖ ≤ 1; rw [norm_one]
  add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by show ‖(0 : ℂ_[l])‖ ≤ 1; rw [norm_zero]; exact zero_le_one
  neg_mem' := fun {x} hx => by show ‖-x‖ ≤ 1; rw [norm_neg]; exact hx
  mem_or_inv_mem' := fun x => by
    rcases le_total ‖x‖ 1 with h | h
    · exact Or.inl h
    · exact Or.inr (by show ‖x⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ h)
theorem residue_eq_zero_of_norm_lt_one {x : ℂ_[l]} (h : x ∈ padicComplexUnitBall₂ l) (hx : ‖x‖ < 1) : IsLocalRing.residue (padicComplexUnitBall₂ l) ⟨x, h⟩ = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hu
  have e : x * y.1 = 1 := congrArg Subtype.val hy
  have n := congrArg norm e
  rw [norm_mul, norm_one] at n
  have hy1 : ‖y.1‖ ≤ 1 := y.2
  nlinarith [norm_nonneg x, norm_nonneg y.1]
variable {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ)
def unitBallConstantsToResidueField : b.O →+* IsLocalRing.ResidueField (padicComplexUnitBall₂ l) :=
  (IsLocalRing.residue (padicComplexUnitBall₂ l)).comp ((b.j.comp b.O.subtype).codRestrict (padicComplexUnitBall₂ l) fun c => (b.ok.2.2.1 c.1).1 c.2)
theorem ker_le_ker_constantsToResidueField : RingHom.ker b.r ≤ RingHom.ker (unitBallConstantsToResidueField b) := by
  intro c hc
  rw [RingHom.mem_ker] at hc ⊢
  refine residue_eq_zero_of_norm_lt_one ((b.ok.2.2.1 c.1).1 c.2) (lt_of_le_of_ne ((b.ok.2.2.1 c.1).1 c.2) fun h1 => ?_)
  have hc0 : (c : Ω) ≠ 0 := by intro h; rw [h, map_zero, norm_zero] at h1; exact zero_ne_one h1
  have hinv : (c : Ω)⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv, h1, inv_one])
  have h2 : b.r c * b.r ⟨_, hinv⟩ = 1 := by
    rw [← map_mul, ← map_one b.r]; congr 1; ext; simp [hc0]
  rw [hc, zero_mul] at h2; exact zero_ne_one h2
def baseToResidueField : κ →+* IsLocalRing.ResidueField (padicComplexUnitBall₂ l) := (b.r.liftOfSurjective b.ok.2.1) ⟨unitBallConstantsToResidueField b, ker_le_ker_constantsToResidueField b⟩
theorem baseToResidueField_apply (c : b.O) : baseToResidueField b (b.r c) = IsLocalRing.residue (padicComplexUnitBall₂ l) ⟨b.j c, (b.ok.2.2.1 c.1).1 c.2⟩ := by
  rw [baseToResidueField, RingHom.liftOfSurjective_comp_apply]; rfl
omit [Fact l.Prime] in
theorem eq_zero_of_prime_smul_eq_zero_special_fibre {L : Type} [Field L] [Algebra κ L] {a : κ} {ε : ℤˣ} (hs : IsSupersingularParameter l ε a) (a' : L) (h : a' = algebraMap κ L a) (Q : Pt a') (hQ : l • Q = 0) : Q = 0 := by
  subst h
  by_contra h0
  obtain ⟨x, y, hc⟩ : ∃ x y, PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ Q x y := by
    cases Q with
    | zero => exact absurd rfl h0
    | some x y hn => exact ⟨x, y, hn, rfl⟩
  obtain ⟨hn, e⟩ := hs.2.2 L Q x y hc
  rw [mul_smul, natCast_zsmul, hQ, smul_zero] at e
  exact WeierstrassCurve.Affine.Point.some_ne_zero hn e.symm
variable {b} {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {a : κ} {ε : ℤˣ} (E : El P b a ε)
theorem mem_ball_of_prime_smul_mem_ball {p : Pt E.la.1} (h : l • p ∈ NearOriginSubgroup E.la.1 1) : p ∈ NearOriginSubgroup E.la.1 1 := by
  obtain ⟨hla, hla1⟩ := norm_lift_parameter_eq_one E
  obtain ⟨c₀, hj, hr⟩ := E.ok.2.2.2.2.1
  letI : Algebra κ (IsLocalRing.ResidueField (padicComplexUnitBall₂ l)) := (baseToResidueField b).toAlgebra
  have hV : E.la.1 ∈ padicComplexUnitBall₂ l := hla.le
  have ha : IsLocalRing.residue (padicComplexUnitBall₂ l) ⟨E.la.1, hV⟩ = algebraMap κ _ a := by
    have e1 : IsLocalRing.residue (padicComplexUnitBall₂ l) ⟨E.la.1, hV⟩ = IsLocalRing.residue (padicComplexUnitBall₂ l) ⟨b.j c₀, (b.ok.2.2.1 c₀.1).1 c₀.2⟩ := by
      congr 2
      exact hj.symm
    exact e1.trans ((baseToResidueField_apply b c₀).symm.trans (congrArg (baseToResidueField b) hr))
  have hOa := E.ok.2.1.1
  have inj := (algebraMap κ (IsLocalRing.ResidueField (padicComplexUnitBall₂ l))).injective
  have hOk : IsLegendreParameter (IsLocalRing.residue (padicComplexUnitBall₂ l) ⟨E.la.1, hV⟩) := by
    rw [ha]
    exact ⟨fun e => hOa.1 (inj (by rw [map_ofNat, e, map_zero])), fun e => hOa.2.1 (inj (by rw [e, map_zero])), fun e => hOa.2.2 (inj (by rw [e, map_one]))⟩
  obtain ⟨φ, hφ⟩ := hE1 ℂ_[l] _ (padicComplexUnitBall₂ l) (IsLocalRing.residue (padicComplexUnitBall₂ l)) ⟨E.la.1, hV⟩ inferInstance hOk
  have hE : ∀ q ∈ NearOriginSubgroup E.la.1 1, φ q = 0 := fun q hq => by
    induction hq using AddSubgroup.closure_induction with
    | mem q hq =>
      rw [hφ, im, dif_neg]
      rintro ⟨-, x, y, -, -, hc, ⟨hx, -⟩, -⟩
      exact absurd (hq x y hc).1 (not_lt.2 hx)
    | zero => exact map_zero φ
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | neg x _ hx => rw [map_neg, hx, neg_zero]
  cases p with
  | zero => exact zero_mem _
  | some x y hn =>
    have hC : PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x y hn) x y := ⟨hn, rfl⟩
    by_cases hx : 1 < ‖x‖
    · exact mem_nearOriginSubgroup_of_one_lt_norm hC hx (by rw [one_mul]; exact norm_x_le_norm_y_of_one_lt hla hC hx)
    exfalso
    have hx1 : ‖x‖ ≤ 1 := not_lt.1 hx
    have e := legendre_equation_of_coords₂ hC
    have n1 : ‖x - 1‖ ≤ 1 := (padicComplexUnitBall₂ l).sub_mem hx1 (padicComplexUnitBall₂ l).one_mem
    have n2 : ‖x - E.la.1‖ ≤ 1 := (padicComplexUnitBall₂ l).sub_mem hx1 hV
    have hy1 : ‖y‖ ≤ 1 := by
      have : ‖y‖ ^ 2 ≤ 1 := by
        rw [← norm_pow, e, norm_mul, norm_mul]
        exact mul_le_one₀ (mul_le_one₀ hx1 (norm_nonneg _) n1) (norm_nonneg _) n2
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    have e' : (⟨y, hy1⟩ : padicComplexUnitBall₂ l) ^ 2 = ⟨x, hx1⟩ * (⟨x, hx1⟩ - 1) * (⟨x, hx1⟩ - ⟨E.la.1, hV⟩) := Subtype.ext e
    have e'' := congrArg (IsLocalRing.residue (padicComplexUnitBall₂ l)) e'
    simp only [map_pow, map_mul, map_sub, map_one] at e''
    have hex : ∃ P' : Pt (IsLocalRing.residue (padicComplexUnitBall₂ l) ⟨E.la.1, hV⟩), ∃ x₁ y₁ x' y', PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x y hn) x₁ y₁ ∧
        (∃ h : x₁ ∈ padicComplexUnitBall₂ l, IsLocalRing.residue (padicComplexUnitBall₂ l) ⟨x₁, h⟩ = x') ∧ (∃ h : y₁ ∈ padicComplexUnitBall₂ l, IsLocalRing.residue (padicComplexUnitBall₂ l) ⟨y₁, h⟩ = y') ∧ PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ P' x' y' :=
      ⟨_, x, y, _, _, hC, ⟨hx1, rfl⟩, ⟨hy1, rfl⟩, legendre_nonsingular_of_equation₂ hOk.1 hOk.2.1 hOk.2.2 e'', rfl⟩
    have h0 := eq_zero_of_prime_smul_eq_zero_special_fibre E.ok.2.1 _ ha (φ (WeierstrassCurve.Affine.Point.some x y hn)) (by rw [← map_nsmul]; exact hE _ h)
    rw [hφ, im, dif_pos hex] at h0
    obtain ⟨_, _, _, _, _, _, _, hn', e3⟩ := hex.choose_spec
    exact WeierstrassCurve.Affine.Point.some_ne_zero hn' (e3.symm.trans h0)
theorem exists_prime_smul_eq_point (p : Pt E.la.1) : ∃ p', l • p' = p := by
  obtain ⟨hla, hla1⟩ := norm_lift_parameter_eq_one E
  have h2 : (2 : ℂ_[l]) ≠ 0 := two_ne_zero
  have h0 : E.la.1 ≠ 0 := fun h => by rw [h, norm_zero] at hla; exact zero_ne_one hla
  have h1 : E.la.1 ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hla1; exact zero_ne_one hla1
  obtain ⟨r1, rr⟩ := hT0 ℂ_[l] E.la.1 ⊤ ⟨h2, h0, h1⟩ trivial
  have r0 : PadicSections.G.LocalCurveModels.IsRationalEndomorphism E.la.1 ((⊤ : Subfield ℂ_[l]) : Set ℂ_[l]) 0 := Or.inl rfl
  have rn : ∀ n : ℕ, PadicSections.G.LocalCurveModels.IsRationalEndomorphism E.la.1 ((⊤ : Subfield ℂ_[l]) : Set ℂ_[l]) (n : AddMonoid.End (Pt E.la.1)) := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero]; exact r0
    | succ n ih =>
      rw [Nat.cast_succ, show ((n : AddMonoid.End (Pt E.la.1)) + 1) = n - (0 - 1) by abel]
      exact (rr _ _ ih (rr _ _ r0 r1).1).1
  have hn0 : (PadicSections.G.LocalCurveModels.LegendreAffineCurve E.la.1).Nonsingular 0 0 := legendre_nonsingular_of_equation₂ h2 h0 h1 (by ring)
  have hneg : -(WeierstrassCurve.Affine.Point.some 0 0 hn0) = WeierstrassCurve.Affine.Point.some 0 0 hn0 := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    exact point_eq_of_coords_eq₂ (coords_some_of_eq _ rfl (by simp [WeierstrassCurve.Affine.negY, PadicSections.G.LocalCurveModels.LegendreAffineCurve])) ⟨hn0, rfl⟩
  have hne : (l : AddMonoid.End (Pt E.la.1)) ≠ 0 := fun h => by
    have e := DFunLike.congr_fun h (WeierstrassCurve.Affine.Point.some 0 0 hn0)
    rw [AddMonoid.End.natCast_apply] at e
    obtain ⟨m, hm⟩ := (Fact.out : l.Prime).eq_two_or_odd'.resolve_left E.ok.1
    have t2 : 2 • (WeierstrassCurve.Affine.Point.some 0 0 hn0) = 0 := by
      rw [two_nsmul]; nth_rewrite 1 [← hneg]; exact neg_add_cancel _
    have t3 : (2 * m + 1) • (WeierstrassCurve.Affine.Point.some 0 0 hn0) = WeierstrassCurve.Affine.Point.some 0 0 hn0 := by
      rw [add_smul, mul_comm, mul_smul, t2, smul_zero, zero_add, one_smul]
    rw [← hm] at t3
    exact WeierstrassCurve.Affine.Point.some_ne_zero hn0 (t3.symm.trans e)
  obtain ⟨p', hp'⟩ := ((rr _ _ (rn l) r0).2.2 hne).1 p
  exact ⟨p', by rw [← hp', AddMonoid.End.natCast_apply]⟩
theorem exists_smul_eq_of_mem_eb {p : Pt E.la.1} (h : p ∈ NearOriginSubgroup E.la.1 1) : ∃ p' ∈ NearOriginSubgroup E.la.1 1, l • p' = p := by
  obtain ⟨p', e⟩ := exists_prime_smul_eq_point E p
  exact ⟨p', mem_ball_of_prime_smul_mem_ball E (e ▸ h), e⟩
theorem exists_prime_smul_eq_class {g : E.C.toCe.Q} (hg : g ∈ E.C.toCe.G 1) : ∃ g' ∈ E.C.toCe.G 1, l • g' = g := by
  obtain ⟨hi, ha, him, -⟩ := E.ok.2.2.2.2.2.2
  have h1 : E.γ g ∈ NearOriginSubgroup E.la.1 1 := by
    rw [← SetLike.mem_coe, ← him 1 zero_le_one]; exact ⟨g, hg, rfl⟩
  obtain ⟨p', hp', e⟩ := exists_smul_eq_of_mem_eb E h1
  rw [← SetLike.mem_coe, ← him 1 zero_le_one] at hp'
  obtain ⟨g', hg', rfl⟩ := hp'
  have z : E.γ 0 = 0 := by
    have := ha 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at this
    simpa using this
  have hn : ∀ n : ℕ, E.γ (n • g') = n • E.γ g' := fun n => by
    induction n with
    | zero => rw [zero_smul, zero_smul, z]
    | succ n ih => rw [succ_nsmul, succ_nsmul, ha _ (nsmul_mem hg' n) _ hg', ih]
  exact ⟨g', hg', hi (nsmul_mem hg' l) hg ((hn l).trans e)⟩
theorem exists_system_level_zero_eq {g : E.C.toCe.Q} (hg : g ∈ E.C.toCe.G 1) : ∃ z : E.toSv.Z, E.toSv.at z 0 = g := by
  choose! d hd1 hd2 using fun g (hg : g ∈ E.C.toCe.G 1) => exists_prime_smul_eq_class E hg
  let w : ℕ → E.C.toCe.G 1 := fun n => Nat.rec ⟨g, hg⟩ (fun _ x => ⟨d x.1, hd1 x.1 x.2⟩) n
  exact ⟨⟨w, mem_Sy_of_nsmul_succ_sub_eq_zero w fun n => sub_eq_zero.2 (Subtype.ext (hd2 _ (w n).2))⟩, rfl⟩
end
end ProPGrothendieck.ProPGrothendieckLemmas
