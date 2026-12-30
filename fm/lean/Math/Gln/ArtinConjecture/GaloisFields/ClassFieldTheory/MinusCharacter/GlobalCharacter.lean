import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.MinusCharacter.FiniteOrder
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.MinusCharacter.DecompositionGroupConjugation
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.MinusCharacter.PlaceRepresentatives
set_option autoImplicit false
open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.GlobalMinusCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem move (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (P Q : Ideal Zb) [hP : P.IsMaximal]
    [hQ : Q.IsMaximal] (s : G) (σ : K ≃+* K) (hσ : ∀ a : K, (σ a : Qb) = s a) (e : Q = s • P)
    (w : (pt K P).W) (hw : ((WeilDeligneTheory.weilReciprocityMap (pt K P) w : (pt K P).K)) ^ p = 1) :
    ∃ w' : (pt K Q).W, (w' : G) = s * w * s⁻¹ ∧ ((WeilDeligneTheory.weilReciprocityMap (pt K Q) w' : (pt K Q).K)) ^ p = 1 := by
  obtain ⟨F, t⟩ := WeilDeligneTheory.A.exists_localTransport (x := pt K P) (x' := pt K Q) (σ := σ) hσ e
  obtain ⟨w', h1, h2⟩ := t.rc ClassFieldsTheory.classFieldTheory_of_reciprocity w
  refine ⟨w', h1, ?_⟩
  rw [h2]
  show (F ((WeilDeligneTheory.weilReciprocityMap (pt K P) w : (pt K P).K))) ^ p = 1
  rw [← map_pow, hw, map_one]


theorem pow_ne {p : ℕ} [hp : Fact p.Prime] {M : Type} [Monoid M] {z : M} {a m : ℕ} (h1 : z ≠ 1)
    (h2 : z ^ p ^ a = 1) (hm : ¬ p ∣ m) : z ^ m ≠ 1 := by
  intro h3
  have o1 : orderOf z ∣ p ^ a := orderOf_dvd_of_pow_eq_one h2
  obtain ⟨r, -, hr'⟩ := (Nat.dvd_prime_pow hp.out).1 o1
  have r0 : r ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hr'
    exact h1 (orderOf_eq_one_iff.1 hr')
  have : p ∣ orderOf z := hr' ▸ dvd_pow_self p r0
  exact hm (this.trans (orderOf_dvd_of_pow_eq_one h3))

theorem main (p : ℕ) [hp : Fact p.Prime] (p2 : p ≠ 2) (F E K : Fld) [FiniteDimensional ℚ K] (hFE : F ≤ E)
    (hEK : E ≤ K) (hnE : ∀ g ∈ Gal F, ∀ h ∈ Gal E, g * h * g⁻¹ ∈ Gal E)
    (c₀ : G) (hc : RegularReciprocity.St.IsComplexConjugationElement c₀) (c₀F : c₀ ∈ Gal F) (c₀E : c₀ ∉ Gal E)
    (hall : ∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → c' * c₀ ∈ Gal K) (hn : ∀ g ∈ Gal K, c₀ * g * c₀ ∈ Gal K)
    (hpK : ∀ P : Ideal Zb, ArtinGalois.Data.Over p P → Ine P ≤ Gal K)
    (T : Finset (Ideal Zb))
    (hT : ∀ P₀ ∈ T, P₀.IsMaximal ∧ (p : Zb) ∉ P₀ ∧ Dec P₀ ⊓ Gal F ≤ Gal E ⊓ Gal (AutomorphyLiftingStatement.cyc p)) :
    ∃ χ : DworkFamily.St.Rep p 1, DworkFamily.St.IsRep K χ ∧ (∃ a : ℕ, ∀ g ∈ Gal K, χ g ^ p ^ a = 1) ∧
      (∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → ∀ g ∈ Gal K, χ (c' * g * c') = (χ g)⁻¹) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (∀ P₀ ∈ T, ¬ ArtinGalois.Data.LieOverSamePlace F P P₀) → ∀ g ∈ Ine P ⊓ Gal K, χ g = 1) ∧
      ∀ P₀ ∈ T, ∀ x : WeilDeligneTheory.Pt, x.k = K → ArtinGalois.Data.LieOverSamePlace F x.P P₀ →
        ∃ w : x.W, (WeilDeligneTheory.weilReciprocityMap x w : x.K) ^ p = 1 ∧ χ (w : G) ≠ 1 := by
  classical
  have c₀K : c₀ ∉ Gal K := fun h => c₀E (CharactersWithLocalConditions.Gal_anti hEK h)
  let _ : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have cm : NumberField.IsCMField K := isCMField_of_complexConj hc hn hall c₀K
  have pl : AutomorphicRepresentationsGL.Plus (ConjugationFixedSubfield K c₀) K := plus hc hn hall c₀K
  have fKp : FiniteDimensional ℚ (ConjugationFixedSubfield K c₀) := AutomorphicRepresentationsGL.La.P.fd pl
  let _ : NumberField (ConjugationFixedSubfield K c₀) := { to_charZero := inferInstance, to_finiteDimensional := fKp }
  have : NumberField.IsTotallyReal (ConjugationFixedSubfield K c₀) := LocalCoefficients.Lift.plus_tr pl
  have le : ConjugationFixedSubfield K c₀ ≤ K := AutomorphicRepresentationsGL.La.P.le pl
  obtain ⟨σ, q⟩ := WeilDeligneTheory.A.exists_isQuadraticWithConj le (LocalCoefficients.Lift.plus_two pl cm)
  have nz := noZeta p2 hpK
  have c₀1 : c₀ ∈ Gal (ConjugationFixedSubfield K c₀) := CharactersWithLocalConditions.mem_Gal.2 fun a ha => ha.2
  have hFKp : F ≤ ConjugationFixedSubfield K c₀ := fun a ha => ⟨hEK (hFE ha), CharactersWithLocalConditions.mem_Gal.1 c₀F a ha⟩
  obtain ⟨J, fJ, R, hR, hRd, hRp, hRs, hRc, hRT, hRall⟩ :=
    reps p F E K (ConjugationFixedSubfield K c₀) hFKp pl c₀ c₀1 c₀K c₀E hEK hnE T hT
  have lc : ∀ j, ∃ (φ : AutomorphyLiftingStatement.loc K (R j) →* (Ql p)ˣ) (a : ℕ), Continuous φ ∧ (∀ g, φ g ^ p ^ a = 1) ∧
      ∃ w : (@pt K _ (R j) (hR j)).W, (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup K (R j) ∧
        (∀ hw : (w : G) ∈ AutomorphyLiftingStatement.loc K (R j), φ ⟨w, hw⟩ ≠ 1) ∧
        ((WeilDeligneTheory.weilReciprocityMap (@pt K _ (R j) (hR j)) w : (@pt K _ (R j) (hR j)).K)) ^ p = 1 :=
    fun j => @loc_char p _ K _ (R j) (hR j) (hRc j)
  choose φ a hφc hφa hw using lc
  obtain ⟨θ, hθc, hθa, hθφ, hθp, hθo⟩ :=
    core_app p K (ConjugationFixedSubfield K c₀) le σ q pl nz c₀ c₀1 c₀K hpK J R hR hRd hRp hRs φ hφc a hφa
  have conjv : ∀ s ∈ Gal (ConjugationFixedSubfield K c₀), ∀ g g' : Gal K, (g : G) = s * g' * s⁻¹ →
      θ g = θ g' ∨ θ g = (θ g')⁻¹ := by
    intro s hs g g' e
    by_cases h : s ∈ Gal K
    · exact .inl (monoidHom_eq_of_eq_conj θ (a := ⟨s, h⟩) e)
    · exact .inr (eq_inv_of_mul_eq_one_right (hθa s hs h g' g e))
  have ineQ : ∀ j (Q : Ideal Zb), Same (ConjugationFixedSubfield K c₀) (R j) Q → ∀ g : Gal K, (g : G) ∈ Ine Q →
      ∃ g' : Gal K, (g' : G) ∈ WeilDeligneTheory.LocalInertiaGroup K (R j) ∧ (θ g = θ g' ∨ θ g = (θ g')⁻¹) := by
    rintro j Q ⟨s, hs, rfl⟩ g hg
    have i1 : s⁻¹ * g * s ∈ Ine (R j) := mem_Ine_smul.1 hg
    have i2 : s⁻¹ * g * s ∈ Gal K := by simpa using AutomorphicRepresentationsGL.La.P.nml pl (inv_mem hs) g.2
    exact ⟨⟨_, i2⟩, ⟨i1, i2⟩, conjv s hs g ⟨_, i2⟩ (by simp [mul_assoc])⟩
  have _ := Fintype.ofFinite J
  let e : ℕ := ∏ j, p ^ a j
  have e0 : 0 < e := Finset.prod_pos fun j _ => pow_pos hp.out.pos _
  have hdvd : ∀ j, p ^ a j ∣ e := fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hI : ∀ Q : Ideal Zb, Q.IsMaximal → ∀ g : Gal K, (g : G) ∈ Ine Q → θ g ^ e = 1 := by
    intro Q hQ g hg
    by_cases hpQ : (p : Zb) ∈ Q
    · rw [hθp Q hQ hpQ g hg, one_pow]
    by_cases hj : ∃ j, Same (ConjugationFixedSubfield K c₀) (R j) Q
    · obtain ⟨j, hj⟩ := hj
      obtain ⟨g', hII, hv⟩ := ineQ j Q hj g hg
      have h1 : θ g' ^ e = 1 := by
        rw [hθφ j g' ⟨g', Ine_le_Dec _ hII.1, hII.2⟩ hII rfl]
        obtain ⟨k, hk⟩ := hdvd j
        rw [hk, pow_mul, hφa, one_pow]
      rcases hv with hv | hv <;> rw [hv]
      · exact h1
      · rw [inv_pow, h1, inv_one]
    · simp only [not_exists] at hj
      rw [hθo Q hQ hpQ hj g hg, one_pow]
  obtain ⟨n, n0, hnθ⟩ := fin_order p K θ hθc e e0 hI
  set m := n / p ^ n.factorization p with hm
  have nm : m * p ^ n.factorization p = n := by rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self n p
  have pm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out n0.ne'
  let sc : (Ql p)ˣ →* GL (Fin 1) (Ql p) :=
    Units.map (Matrix.scalar (Fin 1) : Ql p →+* Matrix (Fin 1) (Fin 1) (Ql p)).toMonoidHom
  have sc_inj : ∀ u : (Ql p)ˣ, sc u = 1 → u = 1 := fun u h => Units.ext (by
    have := congrArg (fun M : GL (Fin 1) (Ql p) => (M : Matrix (Fin 1) (Fin 1) (Ql p)) 0 0) h
    simpa [sc] using this)
  let χ : DworkFamily.St.Rep p 1 := fun g => if h : g ∈ Gal K then sc (θ ⟨g, h⟩ ^ m) else 1
  have χK : ∀ (g : G) (h : g ∈ Gal K), χ g = sc (θ ⟨g, h⟩ ^ m) := fun g h => dif_pos h
  refine ⟨χ, ⟨fun x hx y hy => ?_, ?_⟩, ⟨n.factorization p, fun g hg => ?_⟩, fun c' hc' g hg => ?_,
    fun P hP hT' g hg => ?_, ?_⟩
  · rw [χK x hx, χK y hy, χK _ (mul_mem hx hy), ← map_mul, ← mul_pow, ← map_mul]; rfl
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (Continuous.matrix_diagonal (continuous_pi fun _ => Units.continuous_val.comp (hθc.pow m))).congr ?_
    intro g
    show _ = ((χ g : GL (Fin 1) (Ql p)) : Matrix (Fin 1) (Fin 1) (Ql p))
    rw [χK g g.2]
    simp [sc, Matrix.scalar_apply, Matrix.diagonal_pow]
  · rw [χK g hg, ← map_pow, ← pow_mul, nm, hnθ, map_one]
  · have c1 : c' ∈ Gal (ConjugationFixedSubfield K c₀) := CharactersWithLocalConditions.mem_Gal.2 fun a ha => (cc_agree hc hn hall hc' ha.1).trans ha.2
    have c2 : c' ∉ Gal K := fun h => c₀K (by simpa using mul_mem (inv_mem h) (hall c' hc'))
    have c3 : c' * g * c' ∈ Gal K := AutomorphicRepresentationsGL.La.P.conj_mul_conj_mem_gal pl (isComplexConjugation_of_isCC hc') hg
    have ci : c'⁻¹ = c' := inv_eq_of_mul_eq_one_right (cc_sq hc')
    have := hθa c' c1 c2 ⟨g, hg⟩ ⟨_, c3⟩ (by rw [ci])
    rw [χK _ c3, χK g hg, eq_inv_of_mul_eq_one_right this, inv_pow, map_inv]
  · have : θ ⟨g, hg.2⟩ = 1 := by
      by_cases hpP : (p : Zb) ∈ P
      · exact hθp P hP hpP _ hg.1
      · refine hθo P hP hpP (fun j hj => ?_) _ hg.1
        obtain ⟨P₀, h0, hs⟩ := hRT j
        obtain ⟨s, hs', e⟩ := hj
        refine hT' P₀ h0 ?_
        show P.under (𝓞 F) = P₀.under (𝓞 F)
        exact (Same.under ⟨s, CharactersWithLocalConditions.Gal_anti hFKp hs', e⟩).symm.trans hs
    rw [χK g hg.2, this, one_pow, map_one]
  · intro P₀ h0 x hxk hxs
    obtain ⟨k, fd, v, Q, hQ, ov⟩ := x
    simp only at hxk hxs
    subst hxk
    have hv : v = CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k Q := IsDedekindDomain.HeightOneSpectrum.ext ov.symm
    subst hv
    obtain ⟨j, s, hs, eQ⟩ := hRall Q hQ P₀ h0 hxs
    obtain ⟨w, hwI, hwne, hwp⟩ := hw j
    obtain ⟨σ', hσ'⟩ : ∃ σ' : k ≃+* k, ∀ a : k, (σ' a : Qb) = s a := by
      by_cases h : s ∈ Gal k
      · exact ⟨RingEquiv.refl k, fun a => (CharactersWithLocalConditions.mem_Gal.1 h a a.2).symm⟩
      · exact ⟨σ, q.res s hs h⟩
    obtain ⟨w', hw'1, hw'2⟩ := @move p _ k _ (R j) Q (hR j) hQ s σ' hσ' eQ w hwp
    refine ⟨w', hw'2, ?_⟩
    have wK : (w : G) ∈ Gal k := loc_le (WeilDeligneTheory.weilGroup_le_loc w.2)
    have w'K : (w' : G) ∈ Gal k := loc_le (WeilDeligneTheory.weilGroup_le_loc w'.2)
    have wl : (w : G) ∈ AutomorphyLiftingStatement.loc k (R j) := WeilDeligneTheory.weilGroup_le_loc w.2
    have hθw : θ ⟨w, wK⟩ = φ j ⟨w, wl⟩ := hθφ j ⟨w, wK⟩ ⟨w, wl⟩ hwI rfl
    have z1 := hwne wl
    have z2 := hφa j ⟨w, wl⟩
    rw [χK _ w'K]
    intro h
    have h2 := sc_inj _ h
    rcases conjv s hs ⟨w', w'K⟩ ⟨w, wK⟩ hw'1 with hv | hv <;> rw [hv, hθw] at h2
    · exact pow_ne z1 z2 pm h2
    · rw [inv_pow] at h2
      exact pow_ne z1 z2 pm (inv_eq_one.1 h2)

end ArtinGaloisProofs.GlobalMinusCharacter
