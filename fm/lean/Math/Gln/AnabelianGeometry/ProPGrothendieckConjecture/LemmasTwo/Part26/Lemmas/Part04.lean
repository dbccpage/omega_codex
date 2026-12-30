import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Filter Topology Multiplicative AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {l n : ℕ} {a b : Fin n → Q}
def surfaceCupForm (a b : Fin n → Q) (f h : Q →* Multiplicative (ZMod l)) : ZMod l := ∑ i, ((f (a i)).toAdd * (h (b i)).toAdd - (f (b i)).toAdd * (h (a i)).toAdd)
omit [TopologicalSpace Q] in
theorem om_form_mul_right (f h h' : Q →* Multiplicative (ZMod l)) : surfaceCupForm a b f (h * h') = surfaceCupForm a b f h + surfaceCupForm a b f h' := by
  rw [surfaceCupForm, surfaceCupForm, surfaceCupForm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [MonoidHom.mul_apply, MonoidHom.mul_apply, toAdd_mul, toAdd_mul]; ring
omit [TopologicalSpace Q] in
theorem om_form_pow_right (f h : Q →* Multiplicative (ZMod l)) (k : ℕ) : surfaceCupForm a b f (h ^ k) = k * surfaceCupForm a b f h := by
  rw [surfaceCupForm, surfaceCupForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [MonoidHom.pow_apply, MonoidHom.pow_apply, toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul]; ring
omit [TopologicalSpace Q] in
theorem om_form_antisymm (f h : Q →* Multiplicative (ZMod l)) : surfaceCupForm a b f h = -surfaceCupForm a b h f := by
  rw [surfaceCupForm, surfaceCupForm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
def heisenbergFirstCoord₃ : kap_Heis l →* Multiplicative (ZMod l) := .mk' (fun x => ofAdd x.a) fun x y => by rw [kap_t_heis_mul]; rfl
def heisenbergSecondCoord₂ : kap_Heis l →* Multiplicative (ZMod l) := .mk' (fun x => ofAdd x.b) fun x y => by rw [kap_t_heis_mul]; rfl
omit [TopologicalSpace Q] in
theorem surfaceCupForm_heisenberg_eq_zero (r : rel a b = 1) (ψ : Q →* kap_Heis l) : surfaceCupForm a b (heisenbergFirstCoord₃.comp ψ) (heisenbergSecondCoord₂.comp ψ) = 0 := by
  have := ProSigmaSurfaceGroups.map_surfaceRel ψ a b
  rw [r, map_one, SurfaceGroupOuterActions.K.heisenberg_relator_eq, kap_t_heis_one] at this
  exact (congrArg kap_Heis.c this).symm
variable [Fact l.Prime]
theorem isPGroup_multiplicative_zmod₆ : IsPGroup l (Multiplicative (ZMod l)) := .of_card (n := 1) (by rw [Nat.card_congr toAdd, Nat.card_zmod, pow_one])
theorem finite_heisenberg : Finite (kap_Heis l) := Nat.finite_of_card_ne_zero (by rw [kap_t_heis_card]; exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
omit [Fact l.Prime] in
theorem isPGroup_heisenberg : IsPGroup l (kap_Heis l) := .of_card (kap_t_heis_card l)
theorem exists_continuous_character_of_generator_values (s : IsProPSurfaceGroup l a b) (x y : Fin n → ZMod l) : ∃ f : Q →* Multiplicative (ZMod l), Continuous f ∧ (∀ i, (f (a i)).toAdd = x i) ∧ ∀ i, (f (b i)).toAdd = y i := by
  obtain ⟨f, ⟨c, fa, fb⟩, -⟩ := s.2.2 (Multiplicative (ZMod l)) isPGroup_multiplicative_zmod₆ (fun i => ofAdd (x i)) (fun i => ofAdd (y i)) (by
    have : (fun i => ofAdd (x i) * ofAdd (y i) * (ofAdd (x i))⁻¹ * (ofAdd (y i))⁻¹) = fun _ => 1 := funext fun i => by
      rw [mul_comm (ofAdd (x i)), mul_inv_cancel_right, mul_inv_cancel]
    rw [rel, this]; simp)
  exact ⟨f, c.continuous, fun i => congrArg toAdd (congrFun fa i), fun i => congrArg toAdd (congrFun fb i)⟩
theorem continuous_character_ext_generators (s : IsProPSurfaceGroup l a b) {f h : Q →* Multiplicative (ZMod l)} (cf : Continuous f) (ch : Continuous h) (ea : ∀ i, f (a i) = h (a i)) (eb : ∀ i, f (b i) = h (b i)) : f = h :=
  (s.2.2 _ isPGroup_multiplicative_zmod₆ (h ∘ a) (h ∘ b) (by rw [← ProSigmaSurfaceGroups.map_surfaceRel, s.2.1, map_one])).unique ⟨(IsLocallyConstant.iff_continuous _).2 cf, funext ea, funext eb⟩ ⟨(IsLocallyConstant.iff_continuous _).2 ch, rfl, rfl⟩
theorem exists_heisenberg_lift_of_surfaceCupForm_eq_zero (s : IsProPSurfaceGroup l a b) {f h : Q →* Multiplicative (ZMod l)} (cf : Continuous f) (ch : Continuous h) (z : surfaceCupForm a b f h = 0) :
    ∃ φ : Q →* kap_Heis l, IsLocallyConstant φ ∧ heisenbergFirstCoord₃.comp φ = f ∧ heisenbergSecondCoord₂.comp φ = h := by
  have := finite_heisenberg (l := l)
  obtain ⟨φ, ⟨c, fa, fb⟩, -⟩ := s.2.2 (kap_Heis l) isPGroup_heisenberg (fun i => ⟨(f (a i)).toAdd, (h (a i)).toAdd, 0⟩) (fun i => ⟨(f (b i)).toAdd, (h (b i)).toAdd, 0⟩) (by
    rw [SurfaceGroupOuterActions.K.heisenberg_relator_eq, kap_t_heis_one]; congr 1)
  exact ⟨φ, c, continuous_character_ext_generators s (c.comp heisenbergFirstCoord₃).continuous cf (fun i => congrArg heisenbergFirstCoord₃ (congrFun fa i)) fun i => congrArg heisenbergFirstCoord₃ (congrFun fb i),
    continuous_character_ext_generators s (c.comp heisenbergSecondCoord₂).continuous ch (fun i => congrArg heisenbergSecondCoord₂ (congrFun fa i)) fun i => congrArg heisenbergSecondCoord₂ (congrFun fb i)⟩
theorem om_form_nondegenerate (s : IsProPSurfaceGroup l a b) {f : Q →* Multiplicative (ZMod l)} (cf : Continuous f) (ne : f ≠ 1) : ∃ h : Q →* Multiplicative (ZMod l), Continuous h ∧ surfaceCupForm a b f h ≠ 0 := by
  by_contra H
  push Not at H
  refine ne (continuous_character_ext_generators s cf continuous_const (fun i => ?_) fun i => ?_)
  · obtain ⟨h, c, ha, hb⟩ := exists_continuous_character_of_generator_values s 0 (Pi.single i 1)
    have := H h c
    simp only [surfaceCupForm, ha, hb, Pi.zero_apply, mul_zero, sub_zero, Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact toAdd.injective this
  · obtain ⟨h, c, ha, hb⟩ := exists_continuous_character_of_generator_values s (Pi.single i 1) 0
    have := H h c
    simp only [surfaceCupForm, ha, hb, Pi.zero_apply, mul_zero, zero_sub, Pi.single_apply, mul_ite, mul_one, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_eq_zero] at this
    exact toAdd.injective this
end
theorem isProPSurfaceGroup_val_of_eq_top {P : Type} [Group P] [TopologicalSpace P] {l n : ℕ} {O : Subgroup P} (e : O = ⊤) {a b : Fin n → O} (s : IsProPSurfaceGroup l a b) : IsProPSurfaceGroup l (fun i => (a i).1) fun i => (b i).1 := by
  refine ⟨s.1, ?_, fun H _ _ pg α β r => ?_⟩
  · have := ProSigmaSurfaceGroups.map_surfaceRel O.subtype a b
    rw [s.2.1, map_one] at this
    exact this.symm
  obtain ⟨t, ⟨c, ta, tb⟩, u⟩ := s.2.2 H pg α β r
  let j : P →* O := (MonoidHom.id P).codRestrict O fun x => e ▸ Subgroup.mem_top x
  refine ⟨t.comp j, ⟨c.comp_continuous (Continuous.subtype_mk continuous_id _), ta, tb⟩, fun t' ⟨c', a', b'⟩ => ?_⟩
  have := u (t'.comp O.subtype) ⟨c'.comp_continuous continuous_subtype_val, a', b'⟩
  rw [← this]
  rfl
end ProPGrothendieck.MotivicMarkedExtensions.T1
