import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.MinusCharacter.LocalCharacter
set_option autoImplicit false
open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.GlobalMinusCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement

def cj (K : Fld) (s : G) (hs : ∀ g ∈ Gal K, s⁻¹ * g * s ∈ Gal K) (P : Ideal Zb) :
    AutomorphyLiftingStatement.loc K (s • P) →* AutomorphyLiftingStatement.loc K P where
  toFun g := ⟨s⁻¹ * g * s, mem_Dec_smul.1 g.2.1, hs g g.2.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

theorem coe_conj_decompositionGroup (K : Fld) (s : G) (hs : ∀ g ∈ Gal K, s⁻¹ * g * s ∈ Gal K) (P : Ideal Zb) (g) :
    ((cj K s hs P g : AutomorphyLiftingStatement.loc K P) : G) = s⁻¹ * g * s := rfl

theorem continuous_conj_decompositionGroup (K : Fld) (s : G) (hs : ∀ g ∈ Gal K, s⁻¹ * g * s ∈ Gal K) (P : Ideal Zb) :
    Continuous (cj K s hs P) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem hconj {H : Subgroup G} {A : Type} [CommGroup A] (f : H →* A) (a b : H) : f (a * b * a⁻¹) = f b := by
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

theorem monoidHom_eq_of_eq_conj {H : Subgroup G} {A : Type} [CommGroup A] (f : H →* A) {a b c : H}
    (e : (c : G) = a * b * (a : G)⁻¹) : f c = f b := by
  rw [show c = a * b * a⁻¹ from Subtype.ext (by simpa using e), hconj]


theorem core_app (p : ℕ) [hp : Fact p.Prime] (K Kp : Fld) [NumberField K] [NumberField Kp]
    [NumberField.IsTotallyReal Kp] [NumberField.IsTotallyComplex K] (le : Kp ≤ K) (σ : K ≃+* K)
    (q : WeilDeligneTheory.A.Qd Kp K le σ) (pl : AutomorphicRepresentationsGL.Plus Kp K) (nz : AutomorphyLiftingStatement.NoZeta p K)
    (c₀ : G) (c₀1 : c₀ ∈ Gal Kp) (c₀2 : c₀ ∉ Gal K)
    (hpK : ∀ P : Ideal Zb, ArtinGalois.Data.Over p P → Ine P ≤ Gal K)
    (J : Type) [Finite J] (R : J → Ideal Zb) (hR : ∀ j, (R j).IsMaximal)
    (hRd : ∀ j j', Same Kp (R j) (R j') → j = j') (hRp : ∀ j, (p : Zb) ∉ R j)
    (hRs : ∀ j, Dec (R j) ⊓ Gal Kp ≤ Gal K)
    (φ : ∀ j, AutomorphyLiftingStatement.loc K (R j) →* (Ql p)ˣ) (hφc : ∀ j, Continuous (φ j)) (a : J → ℕ)
    (hφa : ∀ j g, φ j g ^ p ^ a j = 1) :
    ∃ θ : Gal K →* (Ql p)ˣ, Continuous θ ∧
      (∀ s ∈ Gal Kp, s ∉ Gal K → ∀ g g' : Gal K, (g' : G) = s * g * s⁻¹ → θ g * θ g' = 1) ∧
      (∀ j (g : Gal K) (g' : AutomorphyLiftingStatement.loc K (R j)), (g : G) ∈ WeilDeligneTheory.LocalInertiaGroup K (R j) → (g' : G) = g → θ g = φ j g') ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ g : Gal K, (g : G) ∈ Ine Q → θ g = 1) ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → (∀ j, ¬ Same Kp (R j) Q) →
        ∀ g : Gal K, (g : G) ∈ Ine Q → θ g = 1) := by
  classical
  let Pp : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := {w | (p : 𝓞 K) ∈ w.asIdeal}
  have fPp : Finite Pp := ((WeilDeligneTheory.R.PlacesOverPrime₅ K p).finite_toSet.subset fun w hw => WeilDeligneTheory.R.mem_Sl.2 hw).to_subtype
  let rep : Pp → Ideal Zb := fun w => Classical.choose (WeilDeligneTheory.exists_over K w.1)
  have hrep : ∀ w, (rep w).IsMaximal ∧ (rep w).under (𝓞 K) = w.1.asIdeal :=
    fun w => Classical.choose_spec (WeilDeligneTheory.exists_over K w.1)
  let I := (J × Bool) ⊕ Pp
  let t : Bool → G := fun b => cond b c₀ 1
  have t1 : ∀ b, t b ∈ Gal Kp := fun b => by cases b; exacts [one_mem _, c₀1]
  have hs : ∀ b, ∀ g ∈ Gal K, (t b)⁻¹ * g * t b ∈ Gal K := fun b g hg => by
    simpa using AutomorphicRepresentationsGL.La.P.nml pl (inv_mem (t1 b)) hg
  let P : I → Ideal Zb := fun i => match i with
    | .inl x => t x.2 • R x.1
    | .inr w => rep w
  have hPm : ∀ i, (P i).IsMaximal := fun i => match i with
    | .inl x => WeilDeligneTheory.A.max_smul (hR x.1) _
    | .inr w => (hrep w).1
  let ψ : ∀ i, AutomorphyLiftingStatement.loc K (P i) →* (Ql p)ˣ := fun i => match i with
    | .inl (j, b) => if b then ((φ j).comp (cj K (t b) (hs b) (R j)))⁻¹ else (φ j).comp (cj K (t b) (hs b) (R j))
    | .inr _ => 1
  have pmem : ∀ (s : G) (Q : Ideal Zb), (p : Zb) ∈ s • Q ↔ (p : Zb) ∈ Q := fun s Q => by
    have e : s⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) p
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, e]
  have psame : ∀ {k : Fld} {Q Q' : Ideal Zb}, Same k Q Q' → ((p : Zb) ∈ Q' ↔ (p : Zb) ∈ Q) := by
    rintro k Q Q' ⟨g, -, rfl⟩; exact pmem g Q
  have cyclotomicInertia_in : ∀ x : J × Bool, (p : Zb) ∉ P (.inl x) := fun x => by
    show (p : Zb) ∉ t x.2 • R x.1
    rw [pmem]; exact hRp _
  have pr_in : ∀ w, (p : Zb) ∈ P (.inr w) := fun w =>
    (nat_mem_under K (rep w) p).1 (by rw [(hrep w).2]; exact w.2)
  have key : ∀ x y : J × Bool, ∀ g ∈ Gal Kp, t y.2 • R y.1 = g • t x.2 • R x.1 →
      x.1 = y.1 ∧ (t y.2)⁻¹ * g * t x.2 ∈ AutomorphyLiftingStatement.loc K (R x.1) := fun x y g hg e => by
    have m := mul_mem (mul_mem (inv_mem (t1 y.2)) hg) (t1 x.2)
    have e' : R y.1 = ((t y.2)⁻¹ * g * t x.2) • R x.1 := by
      rw [mul_smul, mul_smul, eq_inv_smul_iff]; exact e
    have i := hRd _ _ ⟨_, m, e'⟩
    have d : (t y.2)⁻¹ * g * t x.2 ∈ Dec (R x.1) := e'.symm.trans (congrArg R i).symm
    exact ⟨i, d, hRs _ ⟨d, m⟩⟩
  have all : ∀ j, ∀ g ∈ Gal Kp, ∃ b, Same K (t b • R j) (g • R j) := fun j g hg => by
    by_cases c : g ∈ Gal K
    · exact ⟨false, g, c, by simp [t]⟩
    · exact ⟨true, g * c₀⁻¹, AutomorphicRepresentationsGL.La.P.idx pl hg (inv_mem c₀1) c (mt inv_mem_iff.1 c₀2), by simp [t, mul_smul]⟩
  have h1 : ∀ i i', Same K (P i) (P i') → i = i' := fun i i' e => by
    rcases i with ⟨j, b⟩ | w <;> rcases i' with ⟨j', b'⟩ | w'
    · obtain ⟨g, hg, e⟩ := e
      obtain ⟨i, c⟩ := key (j, b) (j', b') g (CharactersWithLocalConditions.Gal_anti le hg) e
      have c := c.2
      simp only at i
      subst i
      cases b <;> cases b' <;> simp [t, mul_mem_cancel_left hg, mul_mem_cancel_right hg, c₀2] at c ⊢
    · exact absurd ((psame e).1 (pr_in w')) (cyclotomicInertia_in _)
    · exact absurd ((psame e).2 (pr_in w)) (cyclotomicInertia_in _)
    · have := Same.under e
      rw [show Ideal.under (𝓞 K) (P (.inr w)) = w.1.asIdeal from (hrep w).2,
        show Ideal.under (𝓞 K) (P (.inr w')) = w'.1.asIdeal from (hrep w').2] at this
      exact congrArg Sum.inr (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext this))
  have h2 : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∃ w : Pp, Same K (rep w) Q := fun Q hQ hpQ => by
    have hv : CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K Q ∈ Pp := (nat_mem_under K Q p).2 hpQ
    refine ⟨⟨_, hv⟩, ?_⟩
    have := (hrep ⟨_, hv⟩).1.isPrime
    have := hQ.isPrime
    obtain ⟨g, hg, e⟩ := CharactersWithLocalConditions.trans_primes K (rep ⟨_, hv⟩) Q ((hrep _).2.trans rfl)
    exact ⟨g, hg, e⟩
  have h3 : ∀ i, ∀ s ∈ Gal Kp, ∃ i', Same K (P i') (s • P i) := fun i s hs' => by
    rcases i with ⟨j, b⟩ | w
    · obtain ⟨b', hb'⟩ := all j (s * t b) (mul_mem hs' (t1 b))
      exact ⟨.inl (j, b'), by rw [mul_smul] at hb'; exact hb'⟩
    · obtain ⟨w', hw'⟩ := h2 (s • rep w) (WeilDeligneTheory.A.max_smul (hrep w).1 s) ((pmem s _).2 (pr_in w))
      exact ⟨.inr w', hw'⟩
  have h5 : ∀ i, WeilDeligneTheory.LocalInertiaGroup Kp (P i) ≤ Gal K := fun i g hg => by
    rcases i with ⟨j, b⟩ | w
    · have d : (t b)⁻¹ * g * t b ∈ Dec (R j) := mem_Dec_smul.1 (Ine_le_Dec _ hg.1)
      have m := mul_mem (mul_mem (inv_mem (t1 b)) hg.2) (t1 b)
      simpa [mul_assoc] using AutomorphicRepresentationsGL.La.P.nml pl (t1 b) (hRs j ⟨d, m⟩)
    · exact hpK (rep w) ⟨(hrep w).1, pr_in w⟩ hg.1
  have h4 : ∀ i i', ∀ s ∈ Gal Kp, s ∉ Gal K → P i' = s • P i → ∀ (g : AutomorphyLiftingStatement.loc K (P i)) (g' : AutomorphyLiftingStatement.loc K (P i'))
      (g₀ : Gal Kp), (g : G) ∈ WeilDeligneTheory.LocalInertiaGroup K (P i) → (g' : G) = s * g * s⁻¹ → (g₀ : G) = g →
      ψ i g * ψ i' g' = (1 : Gal Kp →* (Ql p)ˣ) g₀ := fun i i' s hs1 hs2 e g g' g₀ hg eg' _ => by
    rw [MonoidHom.one_apply]
    rcases i with ⟨j, b⟩ | w <;> rcases i' with ⟨j', b'⟩ | w'
    · obtain ⟨i, c⟩ := key (j, b) (j', b') s hs1 e
      simp only at i
      subst i
      cases b <;> cases b'
      · exact absurd (by simpa [t] using c.2) hs2
      · show (φ j) (cj K (t false) (hs false) (R j) g) * ((φ j) (cj K (t true) (hs true) (R j) g'))⁻¹ = 1
        rw [mul_inv_eq_one]
        symm
        exact monoidHom_eq_of_eq_conj (φ j) (a := ⟨_, c⟩) (by simp only [coe_conj_decompositionGroup, t, cond_true, cond_false, eg']; group)
      · show ((φ j) (cj K (t true) (hs true) (R j) g))⁻¹ * (φ j) (cj K (t false) (hs false) (R j) g') = 1
        rw [inv_mul_eq_one]
        symm
        exact monoidHom_eq_of_eq_conj (φ j) (a := ⟨_, c⟩) (by simp only [coe_conj_decompositionGroup, t, cond_true, cond_false, eg']; group)
      · exact absurd (by simpa [t, mul_assoc] using AutomorphicRepresentationsGL.La.P.nml pl c₀1 c.2) hs2
    · exact absurd ((pmem s _).1 (e ▸ pr_in w')) (cyclotomicInertia_in _)
    · exact absurd (e ▸ (pmem s _).2 (pr_in w)) (cyclotomicInertia_in _)
    · show (1 : AutomorphyLiftingStatement.loc K (P (.inr w)) →* (Ql p)ˣ) g * (1 : AutomorphyLiftingStatement.loc K (P (.inr w')) →* (Ql p)ˣ) g' = 1
      simp
  have b2 : ∀ i (g : AutomorphyLiftingStatement.loc K (P i)), ψ i g ∈ LocalCoefficients.Lift.B1 p := fun i g => by
    rcases i with ⟨j, b⟩ | w
    · cases b
      · exact B1_of_pow (hφa j _)
      · exact inv_mem (B1_of_pow (hφa j _))
    · exact one_mem _
  have hc : ∀ i, Continuous (ψ i) := fun i => by
    rcases i with ⟨j, b⟩ | w
    · cases b
      · exact (hφc j).comp (continuous_conj_decompositionGroup K _ _ _)
      · exact ((hφc j).comp (continuous_conj_decompositionGroup K _ _ _)).inv
    · exact continuous_const
  obtain ⟨θ, a1, a2, a3, a4⟩ := LocalCoefficients.Lift.core2 (l := p) q ClassFieldsTheory.classFieldTheory_of_reciprocity (I := I) P hPm 1 (by exact continuous_const)
    (fun _ _ _ => rfl) ψ hc h1 (fun Q hQ hpQ => (h2 Q hQ hpQ).elim fun w hw => ⟨.inr w, hw⟩) h3 h4 h5 nz
    (fun _ => one_mem _) b2 (fun _ _ _ _ _ => rfl)
  refine ⟨θ, a1, fun s hs1 hs2 g g' e => ?_, fun j g g' hg e => ?_, fun Q hQ hpQ g hg => ?_,
    fun Q hQ hpQ hn g hg => ?_⟩
  · exact a2 s hs1 hs2 g g' ⟨g, CharactersWithLocalConditions.Gal_anti le g.2⟩ e rfl
  · have m : (g : G) ∈ AutomorphyLiftingStatement.loc K (P (.inl (j, false))) := by
      show (g : G) ∈ AutomorphyLiftingStatement.loc K (t false • R j); simpa [t, ← e] using g'.2
    have hg' : (g : G) ∈ WeilDeligneTheory.LocalInertiaGroup K (P (.inl (j, false))) := by
      show (g : G) ∈ WeilDeligneTheory.LocalInertiaGroup K (t false • R j); simpa [t] using hg
    rw [a3 (.inl (j, false)) g ⟨g, m⟩ hg' rfl]
    show (φ j) (cj K (t false) (hs false) (R j) ⟨g, m⟩) = φ j g'
    exact congrArg (φ j) (Subtype.ext (by simp [coe_conj_decompositionGroup, t, e]))
  · obtain ⟨w, h, hh, eQ⟩ := h2 Q hQ hpQ
    rw [eQ] at hg
    have i1 : h⁻¹ * g * h ∈ Ine (rep w) := mem_Ine_smul.1 hg
    have i2 : h⁻¹ * g * h ∈ Gal K := mul_mem (mul_mem (inv_mem hh) g.2) hh
    have := a3 (.inr w) ⟨_, i2⟩ ⟨_, Ine_le_Dec _ i1, i2⟩ ⟨i1, i2⟩ rfl
    rw [show θ g = θ ⟨_, i2⟩ from monoidHom_eq_of_eq_conj θ (a := ⟨h, hh⟩) (by simp [mul_assoc]), this]
    rfl
  · refine a4 Q hQ (fun i e => ?_) g hg
    rcases i with ⟨j, b⟩ | w
    · exact hn j (Same.trans ⟨t b, t1 b, rfl⟩ e)
    · exact hpQ ((psame e).2 (pr_in w))

end ArtinGaloisProofs.GlobalMinusCharacter
