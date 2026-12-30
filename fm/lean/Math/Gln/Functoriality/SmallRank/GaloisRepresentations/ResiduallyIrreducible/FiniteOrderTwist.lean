import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CoefficientExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ExtensionClassTransfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.FiniteOrderTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.Dickson
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (c1 tn)
open TotallyRealModularity.FontaineLaffaille.h (Tm)
noncomputable section
namespace TotallyRealModularity.FiniteOrderTwistLifting.FiniteOrderCharacterTwist
variable {l : ℕ} [Fact l.Prime]

lemma cris_fin {L N : Fld} {P : Ideal Zb} {θ : G → (Ol l)ˣ} [NumberField (L ⊔ N : Fld)] (mP : P.IsMaximal) (lP : (l : Zb) ∈ P)
    (iθ : IsRep (Gal L) (c1 θ)) (hN : ∀ g ∈ Gal L, g ∈ Gal N → θ g = 1) : PadicHodge.D.cris 1 l (L ⊔ N) P (c1 θ) :=
  DworkFamily.FiniteOrderTwist.cris_unr (PadicHodge.local_admissibility_laws l) (PadicHodge.trans l) mP lP (iθ.mono (Gal_anti le_sup_left)) fun g hg => by
    have m := mem_Gal_sup.1 hg.2
    show TensorProductLifting.dg (fun _ => θ) g = 1
    exact Units.ext (by rw [DworkFamily.CharacterTwistImage.diagonalRep_const_eq_smul_one, hN g m.1 m.2]; simp)

theorem sim_tw {L : Fld} {P : Ideal Zb} {τ x : Rep 2 (Ol l)} {θ : G → (Ol l)ˣ} (fL : FiniteDimensional ℚ L)
    (lP : (l : Zb) ∈ P) (iθ : IsRep (Gal L) (c1 θ)) (sθ : Sm (Gal L) θ) (h : simB PadicHodge.D 2 l L P τ x) :
    simB PadicHodge.D 2 l L P (TensorProductLifting.tw τ θ) (TensorProductLifting.tw x θ) := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have mP := h.2.1
  have t : At l L P := ⟨fL, mP, lP⟩
  have : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fL }
  obtain ⟨N, fN, hN⟩ := id sθ
  have fM : FiniteDimensional ℚ (L ⊔ N : Fld) := inferInstance
  have : NumberField (L ⊔ N : Fld) := { to_charZero := inferInstance, to_finiteDimensional := fM }
  have iL : IsRep (loc L P) (c1 θ) := iθ.mono inf_le_right
  have cθ := cris_fin mP lP iθ hN
  have dθ := DworkFamily.FiniteOrderTwist.deRham_weight_zero_of_smooth (PadicHodge.local_admissibility_laws l) (PadicHodge.trans l) mP lP iθ sθ
  have s1 : simB PadicHodge.D 1 l L P (c1 θ) (c1 θ) := Q.of_conn t le_sup_left fM (.refl iL ⟨dθ, cθ⟩)
  have s2 := (PolarisedDeformation.K.sim l 2 1 L P τ (c1 θ) t h.2.2.1 iL).2.2.2.1 x (c1 θ) h s1
  refine Q.res (n := 2) fL le_rfl ⟨1, fun g hg => ?_⟩ ⟨1, fun g hg => ?_⟩ s2
  all_goals
    simp only [one_mul, inv_one, mul_one]
    exact Units.ext (Matrix.ext fun i j => by
      rw [DworkFamily.CharacterTwistImage.tw_val, Matrix.smul_apply, smul_eq_mul, mul_comm]
      exact (H.t.tn_c1_entry_eq_mul _ _ g i j).symm)

theorem Pcr_and_dR_twist_of_finite_order {L : Fld} {P : Ideal Zb} {R : Rep 2 (Ol l)} {θ : G → (Ol l)ˣ} (fL : FiniteDimensional ℚ L) (mP : P.IsMaximal)
    (lP : (l : Zb) ∈ P) (rR : IsRep (loc L P) R) (iθ : IsRep (Gal L) (c1 θ)) (sθ : Sm (Gal L) θ)
    (c : PadicHodge.D.IsPotentiallyCrystalline₂ L P R) (d : PadicHodge.D.dR 2 l L P R (PolarisedDeformation.eta l 2)) :
    PadicHodge.D.IsPotentiallyCrystalline₂ L P (TensorProductLifting.tw R θ) ∧ PadicHodge.D.dR 2 l L P (TensorProductLifting.tw R θ) (PolarisedDeformation.eta l 2) := by
  have t : At l L P := ⟨fL, mP, lP⟩
  have : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fL }
  obtain ⟨N, fN, hN⟩ := id sθ
  obtain ⟨k, lek, fk, c⟩ := c
  have fM : FiniteDimensional ℚ (L ⊔ N : Fld) := inferInstance
  have : NumberField (L ⊔ N : Fld) := { to_charZero := inferInstance, to_finiteDimensional := fM }
  have fS : FiniteDimensional ℚ ((L ⊔ N) ⊔ k : Fld) := inferInstance
  have lo1 : loc ((L ⊔ N) ⊔ k) P ≤ loc k P := inf_le_inf_left _ (Gal_anti le_sup_right)
  have lo2 : loc ((L ⊔ N) ⊔ k) P ≤ loc (L ⊔ N) P := inf_le_inf_left _ (Gal_anti le_sup_left)
  have lo3 : loc ((L ⊔ N) ⊔ k) P ≤ loc L P := inf_le_inf_left _ (Gal_anti (le_sup_left.trans le_sup_left))
  have i1 : IsRep (loc ((L ⊔ N) ⊔ k) P) R := rR.mono lo3
  have i2 : IsRep (loc ((L ⊔ N) ⊔ k) P) (c1 θ) := iθ.mono (lo3.trans inf_le_right)
  have c₁ : PadicHodge.D.cris 2 l ((L ⊔ N) ⊔ k) P R := PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fS lo1 ⟨1, by simp⟩ c
  have c₂ : PadicHodge.D.cris 1 l ((L ⊔ N) ⊔ k) P (c1 θ) := PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fS lo2 ⟨1, by simp⟩ (cris_fin mP lP iθ hN)
  refine ⟨⟨(L ⊔ N) ⊔ k, le_sup_left.trans le_sup_left, fS, DworkFamily.ClearedFamilyPolarisation.cris_tw PolarisedDeformation.K.sim ⟨fS, mP, lP⟩ i1 i2 c₁ c₂⟩, ?_⟩
  have e := DworkFamily.ClearedFamilyPolarisation.deRham_twist_weights_sum PolarisedDeformation.K.sim t rR (iθ.mono inf_le_right) d (DworkFamily.FiniteOrderTwist.deRham_weight_zero_of_smooth (PadicHodge.local_admissibility_laws l) (PadicHodge.trans l) mP lP iθ sθ)
  convert e using 2 with j
  simp only [PolarisedDeformation.multisetSumset, Multiset.map_singleton, add_zero]
  have := Multiset.bind_singleton (PolarisedDeformation.eta l 2 j) id
  simpa using this.symm

theorem exists_teichmuller_lift_character {B : Fld} (fB : FiniteDimensional ℚ B) {ψ : G → (kl l)ˣ} (h : EllipticTateModule.IsOpenKernelHom (Gal B) ψ) :
    ∃ θ : G → (Ol l)ˣ, EllipticTateModule.IsOpenKernelHom (Gal B) θ ∧ Q.IsPrimeToLOrderCharacter (Gal B) θ ∧ IsRep (Gal B) (c1 θ) ∧
      ∀ g ∈ Gal B, Tm ((θ g : Ol l) : Ql l) ∧ DworkFamily.CharacterTwistImage.residueUnit₃ l (θ g) = ψ g := by
  obtain ⟨N, fN, hN⟩ := h.2
  have fz : EllipticTateModule.IsOpenKernelHom (Gal B) fun g => (ψ g : kl l) :=
    ⟨fun a ha b hb => by simp only [h.1 a ha b hb, Units.val_mul], N, fN, fun g hg => by simp only [hN g hg, Units.val_one]⟩
  obtain ⟨μ, fμ, hμ⟩ := H.w.teich (D := Gal B) (fun g _ => (ψ g).ne_zero) fz
  have sm : Sm (Gal B) μ := let ⟨_, M, fM, hM⟩ := fμ; ⟨M, fM, fun g a b => hM g ⟨a, b⟩⟩
  have fin := DworkFamily.CharacterTwistImage.fin_img fB fμ.1 sm
  have key : ∀ S : Set (Ol l)ˣ, S.Finite → (∀ u ∈ S, Tm ((u : Ol l) : Ql l)) → ∃ m : ℕ, m.Coprime l ∧ ∀ u ∈ S, u ^ m = 1 := by
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨1, by simp, by simp⟩
    | @insert a S _ _ ih =>
      intro t
      obtain ⟨m, hm, h1⟩ := ih fun u hu => t u (Set.mem_insert_of_mem _ hu)
      obtain ⟨n, hn, h2⟩ := t a (Set.mem_insert _ _)
      have hu : a ^ n = 1 := Units.ext (Subtype.ext (by simpa using h2))
      refine ⟨n * m, Nat.Coprime.mul_left hn hm, fun u h => ?_⟩
      rcases Set.mem_insert_iff.1 h with rfl | c
      · rw [pow_mul, hu, one_pow]
      · rw [mul_comm, pow_mul, h1 u c, one_pow]
  obtain ⟨m, hm, h1⟩ := key _ fin (by
    rintro _ ⟨g, hg, rfl⟩
    exact (hμ g hg).1)
  have hl : l.Prime := Fact.out
  refine ⟨μ, fμ, ⟨fμ, m, fun d => ?_, fun g hg => h1 _ ⟨g, hg, rfl⟩⟩, WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (DworkFamily.CharacterTwistImage.isCh_of_isHom_of_sm fμ.1 sm), fun g hg =>
    ⟨(hμ g hg).1, Units.ext (hμ g hg).2⟩⟩
  exact (Nat.Prime.coprime_iff_not_dvd hl).1 hm.symm d

lemma sq_eq {u v : (Ol l)ˣ} {m : ℕ} (hu : Tm ((u : Ol l) : Ql l)) (hm : ¬ l ∣ m) (hv : v ^ m = 1)
    (e : DworkFamily.CharacterTwistImage.residueUnit₃ l u ^ 2 = DworkFamily.CharacterTwistImage.residueUnit₃ l v) : u ^ 2 = v := by
  have hl : l.Prime := Fact.out
  have tv : Tm ((v : Ol l) : Ql l) := ⟨m, (Nat.Prime.coprime_iff_not_dvd hl).2 hm |>.symm, by
    have := congrArg (fun x : (Ol l)ˣ => ((x : Ol l) : Ql l)) hv
    simpa using this⟩
  refine H.w.teichmuller_unit_ext (by simpa [pow_two] using H.w.teichmuller_mul_mem hu hu) tv ?_
  have := congrArg (fun x : (kl l)ˣ => (x : kl l)) e
  simpa [DworkFamily.CharacterTwistImage.residueUnit₃] using this

lemma coe_unit_mul_coe_inv (u : (Ol l)ˣ) : ((u : Ol l) : Ql l) * (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
  rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl

def coefficientRingUnit₂ {E : Cf l} (u : (Ol l)ˣ) (h : ((u : Ol l) : Ql l) ∈ E) : (OE E)ˣ :=
  have h' : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) ∈ E := by
    have : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l)⁻¹ :=
      eq_inv_of_mul_eq_one_right (coe_unit_mul_coe_inv u)
    rw [this]; exact inv_mem h
  ⟨⟨_, mem_coefficientRing_iff.2 ⟨h, mem_padicClosureIntegers_iff_norm_le_one₂.1 (u : Ol l).2⟩⟩, ⟨_, mem_coefficientRing_iff.2 ⟨h', mem_padicClosureIntegers_iff_norm_le_one₂.1 ((u⁻¹ : (Ol l)ˣ) : Ol l).2⟩⟩,
    Subtype.ext (coe_unit_mul_coe_inv u), Subtype.ext ((mul_comm _ _).trans (coe_unit_mul_coe_inv u))⟩

def coefficientCharacter (θ : G → (Ol l)ˣ) (E : Cf l) (g : G) : (OE E)ˣ :=
  if h : ((θ g : Ol l) : Ql l) ∈ E then coefficientRingUnit₂ (θ g) h else 1

variable {E : Cf l} {θ : G → (Ol l)ˣ} {D : Subgroup G}

lemma coe_coefficientCharacter {g : G} (h : ((θ g : Ol l) : Ql l) ∈ E) : ((coefficientCharacter θ E g : OE E) : Ql l) = ((θ g : Ol l) : Ql l) := by
  unfold coefficientCharacter
  rw [dif_pos h]
  rfl

lemma coefficientCharacter_eq_one {g : G} (h : θ g = 1) : coefficientCharacter θ E g = 1 := by
  unfold coefficientCharacter
  split_ifs with c
  · refine Units.ext (Subtype.ext ?_)
    show ((θ g : Ol l) : Ql l) = 1
    rw [h]
    rfl
  · rfl

lemma coefficientCharacter_mul {a b : G} (ha : ((θ a : Ol l) : Ql l) ∈ E) (hb : ((θ b : Ol l) : Ql l) ∈ E) (hab : ((θ (a * b) : Ol l) : Ql l) ∈ E)
    (e : θ (a * b) = θ a * θ b) : coefficientCharacter θ E (a * b) = coefficientCharacter θ E a * coefficientCharacter θ E b := by
  refine Units.ext (Subtype.ext ?_)
  have : (((coefficientCharacter θ E a * coefficientCharacter θ E b : (OE E)ˣ) : OE E) : Ql l) = ((coefficientCharacter θ E a : OE E) : Ql l) * ((coefficientCharacter θ E b : OE E) : Ql l) := rfl
  rw [this, coe_coefficientCharacter ha, coe_coefficientCharacter hb, coe_coefficientCharacter hab, e]
  rfl

lemma isCharacter_coefficientCharacter (fz : EllipticTateModule.IsOpenKernelHom D θ) (iE : Q.InE θ E D) : PolarisedDeformation.mk1.Chr D (coefficientCharacter θ E) := by
  obtain ⟨hh, N, fN, hN⟩ := fz
  refine ⟨fun a ha b hb => coefficientCharacter_mul (iE a ha) (iE b hb) (iE _ (mul_mem ha hb)) (hh a ha b hb), fun n =>
    ⟨Gal N, (isOpen_Gal N).mem_nhds (one_mem _), fun g hg hD => ?_⟩⟩
  rw [coefficientCharacter_eq_one (hN g ⟨hD, hg⟩), Units.val_one, sub_self]
  exact zero_mem _

lemma residue_coefficientCharacter {g : G} (h : ((θ g : Ol l) : Ql l) ∈ E) : PolarisedDeformation.mk1.uB (coefficientCharacter θ E) g = DworkFamily.CharacterTwistImage.residueUnit₃ l (θ g) := by
  refine Units.ext ?_
  show rs E (coefficientCharacter θ E g : OE E) = residue (Ol l) (θ g : Ol l)
  unfold coefficientCharacter
  rw [dif_pos h]
  exact congrArg (residue (Ol l)) (Subtype.ext rfl)

theorem irr_disj {B L X C : Fld} {ρ : Rep 2 (kl l)} (hb : IsHom (Gal B) ρ) (hk : ∀ g ∈ Gal B ⊓ Gal X, ρ g = 1)
    (dj : LinearlyDisjointFromGalois B L X) (cX : cyc l ≤ X) (BL : B ≤ L) (h : Irr (Gal (B ⊔ C) ⊓ Gal (cyc l)) ρ) :
    Irr (Gal L ⊓ Gal (cyc l)) ρ := fun V hV => h V fun g hg v hv => by
  have gB : g ∈ Gal B := Gal_anti le_sup_left hg.1
  obtain ⟨t, ht, e⟩ := dj g gB
  have tB : t ∈ Gal B := Gal_anti BL ht
  have xB : t⁻¹ * g ∈ Gal B := mul_mem (inv_mem tB) gB
  have e1 : ρ g = ρ t := by
    have h1 : ρ (t * (t⁻¹ * g)) = ρ t * ρ (t⁻¹ * g) := hb _ tB _ xB
    rw [mul_inv_cancel_left, hk _ ⟨xB, e⟩, mul_one] at h1
    exact h1
  have tc : t ∈ Gal (cyc l) := by
    have xc : t⁻¹ * g ∈ Gal (cyc l) := Gal_anti cX e
    have := (Gal (cyc l)).mul_mem hg.2 ((Gal (cyc l)).inv_mem xc)
    simpa [mul_assoc] using this
  rw [e1]
  exact hV t ⟨ht, tc⟩ v hv
end TotallyRealModularity.FiniteOrderTwistLifting.FiniteOrderCharacterTwist
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts c1)
open PolarisedDeformation.mk1 (uA uB val_tw)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
open TotallyRealModularity.FiniteOrderTwistLifting.FiniteOrderCharacterTwist
noncomputable section
namespace TotallyRealModularity.FiniteOrderTwistLifting.FiniteOrderTwistLimit
open H.g H.j H.y
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma lam_max (C : CompleteNoetherianLocalAlgebra E) (o : OE E) (ho : o ∈ maximalIdeal (OE E)) : algebraMap _ C.R o ∈ maximalIdeal C.R :=
  C.lam o (mem_lam.1 ho)

lemma chr_mono {H H' : Subgroup G} {u : G → (OE E)ˣ} (h : PolarisedDeformation.mk1.Chr H u) (le : H' ≤ H) : PolarisedDeformation.mk1.Chr H' u :=
  ⟨h.hom.mono le, fun N => (h.cont N).imp fun _ a => ⟨a.1, fun g hg hH => a.2 g hg (le hH)⟩⟩

theorem lim_tw {H : Subgroup G} {ρb : Rep 2 (kl l)} {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} {θ : G → (Ol l)ˣ} {S S' : Rep 2 (Ol l) → Prop}
    (hu : PolarisedDeformation.mk1.Chr H (coefficientCharacter θ E)) (iE : Q.InE θ E H)
    (hS : ∀ τ τ', (∀ g ∈ H, τ' g = TensorProductLifting.tw τ θ g) → S τ → S' τ') (h : Lim H ρb A r S) :
    Lim H (TensorProductLifting.tw ρb (uB (coefficientCharacter θ E))) A (TensorProductLifting.tw r (uA A.R (coefficientCharacter θ E))) S' := by
  obtain ⟨C, σ, u, γ, Z, l1, o, p, v, s⟩ := h
  refine ⟨C, TensorProductLifting.tw σ (uA C.R (coefficientCharacter θ E)), u, γ, Z, PolarisedDeformation.mk1.lift_tw hu (lam_max C) l1, o, fun g hg => ?_, v, fun y hy σ' hp => ?_⟩
  · rw [PolarisedDeformation.mk1.push_tw]
    refine Units.ext ?_
    rw [val_tw, p g hg]
    simp only [cj, Units.val_mul, val_tw, Matrix.mul_smul, Matrix.smul_mul]
  · refine hS (TensorProductLifting.tw σ' fun g => (θ g)⁻¹) σ' (fun g _ => Units.ext ?_) (s y hy _ fun g hg => ?_)
    · rw [val_tw, val_tw, smul_smul]
      simp
    · have e := hp g hg
      have yu : (y : C.R →+* Ql l) (uA C.R (coefficientCharacter θ E) g : C.R) = ((θ g : Ol l) : Ql l) := by
        have : (uA C.R (coefficientCharacter θ E) g : C.R) = algebraMap _ C.R (coefficientCharacter θ E g : OE E) := rfl
        rw [this]
        exact (y.commutes _).trans (coe_coefficientCharacter (iE g hg))
      refine Units.ext (Matrix.ext fun i j => ?_)
      have e' := congrArg (fun M : GL (Fin 2) (Ql l) => M.val i j) e
      change (y : C.R →+* Ql l) ((TensorProductLifting.tw σ (uA C.R (coefficientCharacter θ E)) g).val i j) = ((σ' g).val i j : Ql l) at e'
      rw [val_tw, Matrix.smul_apply, smul_eq_mul, map_mul, yu] at e'
      change (y : C.R →+* Ql l) ((σ g).val i j) = (((TensorProductLifting.tw σ' fun g => (θ g)⁻¹) g).val i j : Ql l)
      rw [val_tw, Matrix.smul_apply, smul_eq_mul]
      have c := coe_unit_mul_coe_inv (θ g)
      push_cast
      rw [← e', ← mul_assoc, mul_comm _ ((θ g : Ol l) : Ql l), c, one_mul]
      rfl

theorem finite_of_finite_over_extension {w : G → (Ol l)ˣ} {F L N₁ N : Fld} {T T₀ : Finset (Ideal Zb)} {B : Finset ℕ} {ρb : Rep 2 (kl l)}
    (fd : FiniteDimensional ℚ_[l] E) (fL : FiniteDimensional ℚ L) (fN : FiniteDimensional ℚ N) (hFL : F ≤ L)
    (hb : IsHom (Gal F) ρb) (hX : ∀ g ∈ Gal F, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g)
    (covB : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → ¬ PolarisedDeformation.GreenbergWilesCohomology.Out F T P)
    (outB : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Off B P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P)
    (nN : ∀ s g, g ∈ Gal N₁ → s * g * s⁻¹ ∈ Gal N₁) {σ : Ideal Zb → Rep 2 (Ol l)} {Nv : Ideal Zb → Fld}
    (hN : ∀ P ∈ T, (l : Zb) ∉ P → ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), (l : A.R) = 0 →
      IsHom (Ine P ⊓ Gal F) r → Cont (Ine P ⊓ Gal F) (maximalIdeal A.R) r →
      (∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal (Nv P) → ((r g).val - 1) ^ 2 = 0) → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N₁ → r g = 1)
    {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {Z : ∀ P, Set (Pt (Rv P))} (lo : AreUniversalLocalLifts F ρb Rv ρv)
    (sim : ∀ P : T, (l : Zb) ∈ P.1 → ∀ y ∈ Z P, ∀ τ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) τ →
      simB PadicHodge.D 2 l F P.1 τ (σ P.1))
    (un : ∀ P : T, (l : Zb) ∉ P.1 → ∀ g ∈ Ine P.1 ⊓ Gal F, g ∈ Gal (Nv P.1) → ∀ i j, (((ρv P g).val - 1 : Matrix (Fin 2) (Fin 2) (Rv P).R) ^ 2) i j ∈ van _ (Z P))
    {x : Ideal Zb → Rep 2 (Ol l)}
    (hx : ∀ P₀ ∈ T₀, ∃ P₁ ∈ T, (l : Zb) ∈ P₁ ∧ ∃ s ∈ Gal F, ∃ Y : GL (Fin 2) (Ol l), P₀ = s • P₁ ∧
      ∀ g ∈ loc L P₀, x P₀ g = Y * σ P₁ (s⁻¹ * g * s) * Y⁻¹)
    (fu : ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), IsDomain A.R → (l : A.R) = 0 → IsLift E (Gal L) ρb (IsLocalRing.maximalIdeal A.R) r →
      IsHom (Gal F) r → Q.Det w E (Gal F) r →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (Off B P → Unram L P r) ∧ ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal N₁, ¬ Off B P → r g = 1) →
      (∀ P ∈ T₀, Lim (loc L P) ρb A r fun τ => simB PadicHodge.D 2 l L P τ (x P)) →
      ∀ g ∈ Gal L ⊓ Gal N, IsIntegral (OE E) (r g).val.trace) :
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) (γ : T → GL (Fin 2) A.R) f, IsDomain A.R → (l : A.R) = 0 → Q.IsFixedDetGlobalLift w F T ρb A r →
      (∀ P, One A (γ P)) → Cls F ρv r γ f → (∀ P, van _ (Z P) ≤ RingHom.ker (f P)) →
      ∀ g ∈ Gal F, IsIntegral (OE E) (r g).val.trace := by
  intro A r γ f dom l0 gl one cl kf g hg
  have le := Gal_anti hFL
  have hom := gl.lift.hom
  have key := fu A r dom l0 (lift_mono gl.lift le) hom gl.det
    (fun P m nl => ⟨fun o x hx => gl.unr P m (outB P m nl o) x ⟨hx.1, le hx.2⟩, fun x hx nO => by
      have hO := covB P m nO
      simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
      obtain ⟨P₀, a, s, hs, rfl⟩ := hO
      have nl₀ : (l : Zb) ∉ P₀ := fun h => nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
      have x₁ := conj_mem_inertia₇ hFL hs hx.1
      have x₂ : s⁻¹ * x * s ∈ Gal N₁ := by simpa using nN s⁻¹ x hx.2
      have h3 : r (s⁻¹ * x * s) = 1 := hN P₀ a nl₀ A r l0 (hom.mono inf_le_right)
        (fun n => (gl.lift.cont n).imp fun U h => ⟨h.1, fun y hy hH => h.2 y hy hH.2⟩)
        (fun y hy hy' => sub_one_sq_eq_zero_of_conj (cl ⟨P₀, a⟩ y (mem_local_of_mem_inertia hy)) (by
          refine (sq_map (f ⟨P₀, a⟩ : (Rv ⟨P₀, a⟩).R →+* A.R) _).trans ?_
          ext i j
          exact kf ⟨P₀, a⟩ (un ⟨P₀, a⟩ nl₀ y hy hy' i j))) _ x₁ x₂
      have xF := le hx.1.2
      rw [hom _ (mul_mem (inv_mem hs) xF) _ hs, hom _ (inv_mem hs) _ xF, AutomorphyLiftingStatement.IsHom.inv hom hs] at h3
      have : r x = r s * ((r s)⁻¹ * r x * r s) * (r s)⁻¹ := by group
      rw [this, h3]; simp⟩)
    (fun P₀ hP₀ => by
      obtain ⟨P₁, a, lP₁, s, hs, Y, e, hY⟩ := hx P₀ hP₀
      subst e
      obtain ⟨X, eX⟩ := hX s hs
      refine lim_tr hFL hs hb eX (lo ⟨P₁, a⟩).1 gl.lift (f ⟨P₁, a⟩) (γ ⟨P₁, a⟩) (one _) (cl ⟨P₁, a⟩) (kf ⟨P₁, a⟩)
        (Z := Z ⟨P₁, a⟩) fun y hy σ' hp => ?_
      have hc : ∀ z ∈ loc L (s • P₁), s⁻¹ * z * s ∈ loc F P₁ := fun z hz => conj_mem hFL hs hz
      obtain ⟨⟨σ₀, h₀⟩, -⟩ := (LocalLiftingRing.ptInt l E (Rv ⟨P₁, a⟩) y fd).2.2 2 _ ρb (ρv ⟨P₁, a⟩) (lo ⟨P₁, a⟩).1
      exact sim_tr fL hc (sim ⟨P₁, a⟩ lP₁ y hy σ₀ h₀) (pt_tr hc hp h₀) hY)
  obtain ⟨m, hm, hgm⟩ := power_mem_aux (fd_sup fL fN) g
  refine tr_int _ _ (det_eq hom gl.det hg) hm ?_
  have := key _ (mem_Gal_sup.1 hgm)
  rwa [hom_pow hom (hom_one hom) hg, Units.val_pow_eq_pow_val] at this

end TotallyRealModularity.FiniteOrderTwistLifting.FiniteOrderTwistLimit
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts c1)
open PolarisedDeformation.mk1 (uA uB val_tw)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.FiniteOrderTwistLifting.FiniteOrderCharacterTwist TotallyRealModularity.FiniteOrderTwistLifting.FiniteOrderTwistLimit
noncomputable section
namespace TotallyRealModularity.FiniteOrderTwistLifting.TwistSquareBase
open H.g H.j H.y
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma twist_coefficientCharacter_of_eq_one {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} {θ : G → (Ol l)ˣ} {g : G} (e : θ g = 1) : TensorProductLifting.tw r (uA A.R (coefficientCharacter θ E)) g = r g := by
  refine Units.ext ?_
  have : uA A.R (coefficientCharacter θ E) g = 1 := by
    unfold uA
    rw [coefficientCharacter_eq_one e, map_one]
  rw [val_tw, this, Units.val_one, one_smul]

lemma tw_hom {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} {c : G → (OE E)ˣ} {K F : Fld} (hc : PolarisedDeformation.mk1.Chr (Gal K) c) (GF : Gal K ≤ Gal F)
    (hr : IsHom (Gal F) r) : IsHom (Gal K) (TensorProductLifting.tw r (uA A.R c)) := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, val_tw, val_tw, val_tw, hr a (GF ha) b (GF hb), Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  simp only [uA, hc.hom a ha b hb, map_mul, Units.val_mul])

lemma tw_det {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} {w θ : G → (Ol l)ˣ} {g : G} (iE : ((θ g : Ol l) : Ql l) ∈ E)
    (iW : ((w g : Ol l) : Ql l) ∈ E) (sq : θ g ^ 2 = w g) (d : algebraMap _ A.R (Q.eO w E g) * (r g).val.det = 1) :
    algebraMap _ A.R (integralCyclotomicChar E g) * (TensorProductLifting.tw r (uA A.R (coefficientCharacter θ E)) g).val.det = 1 := by
  have e : (coefficientCharacter θ E g : OE E) ^ 2 = Q.wE w E g := Subtype.ext (by
    rw [Q.wE, dif_pos iW]
    show ((coefficientCharacter θ E g : OE E) : Ql l) ^ 2 = _
    rw [coe_coefficientCharacter iE]
    show _ = ((w g : Ol l) : Ql l)
    rw [← sq]
    rfl)
  have u : (uA A.R (coefficientCharacter θ E) g : A.R) = algebraMap _ A.R (coefficientCharacter θ E g : OE E) := rfl
  rw [Q.eO, map_mul, ← e, map_pow, ← u] at d
  rw [val_tw, Matrix.det_smul, Fintype.card_fin, ← d]
  ring

theorem finiteness_of_twist {w θ : G → (Ol l)ˣ} {ψ : G → (kl l)ˣ} {F K L N₁ Nθ N : Fld} {T₀ : Finset (Ideal Zb)} {B : Finset ℕ}
    {ρb : Rep 2 (kl l)} {x : Ideal Zb → Rep 2 (Ol l)} (fL : FiniteDimensional ℚ L) (tK : TR K) (hFK : F ≤ K) (hKL : K ≤ L)
    (fz : EllipticTateModule.IsOpenKernelHom (Gal K) θ) (iθ : IsRep (Gal K) (c1 θ)) (iE : Q.InE θ E (Gal K)) (iW : Q.InE w E (Gal F))
    (sq : ∀ g ∈ Gal K, θ g ^ 2 = w g) (rd : ∀ g ∈ Gal K, DworkFamily.CharacterTwistImage.residueUnit₃ l (θ g) = ψ g)
    (fNθ : FiniteDimensional ℚ Nθ) (hNθ : ∀ g ∈ Gal K, g ∈ Gal Nθ → θ g = 1)
    (hB : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal K, θ g = 1)
    (lT : ∀ P ∈ T₀, (l : Zb) ∈ P)
    (fin : ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), IsDomain A.R → (l : A.R) = 0 →
      IsLift E (Gal L) (TensorProductLifting.tw ρb ψ) (IsLocalRing.maximalIdeal A.R) r →
      Pol (kp L) L (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (Off B P → Unram L P r) ∧
        ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal (N₁ ⊔ Nθ), ¬ Off B P → r g = 1) →
      (∀ P ∈ T₀, Lim (loc L P) (TensorProductLifting.tw ρb ψ) A r fun τ => simB PadicHodge.D 2 l L P τ (TensorProductLifting.tw (x P) θ)) →
      ∀ g ∈ Gal L ⊓ Gal N, IsIntegral (OE E) (r g).val.trace)
    (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) (dom : IsDomain A.R) (l0 : (l : A.R) = 0)
    (lf : IsLift E (Gal L) ρb (IsLocalRing.maximalIdeal A.R) r) (hr : IsHom (Gal F) r) (dt : Q.Det w E (Gal F) r)
    (ram : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (Off B P → Unram L P r) ∧
      ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal N₁, ¬ Off B P → r g = 1)
    (lim : ∀ P ∈ T₀, Lim (loc L P) ρb A r fun τ => simB PadicHodge.D 2 l L P τ (x P)) :
    ∀ g ∈ Gal L ⊓ Gal (N ⊔ Nθ), IsIntegral (OE E) (r g).val.trace := by
  have GK : Gal L ≤ Gal K := Gal_anti hKL
  have GF : Gal K ≤ Gal F := Gal_anti hFK
  have hc : PolarisedDeformation.mk1.Chr (Gal K) (coefficientCharacter θ E) := isCharacter_coefficientCharacter fz iE
  have hcL : PolarisedDeformation.mk1.Chr (Gal L) (coefficientCharacter θ E) := chr_mono hc GK
  have bψ : ∀ g ∈ Gal K, TensorProductLifting.tw ρb ψ g = TensorProductLifting.tw ρb (uB (coefficientCharacter θ E)) g := fun g hg =>
    DworkFamily.CharacterTwistImage.tw_congr ρb (H := Gal K) (fun g hg => by rw [residue_coefficientCharacter (iE g hg), rd g hg]) g hg
  have one : ∀ {g}, θ g = 1 → TensorProductLifting.tw r (uA A.R (coefficientCharacter θ E)) g = r g := fun e => twist_coefficientCharacter_of_eq_one e
  have hom' : IsHom (Gal K) (TensorProductLifting.tw r (uA A.R (coefficientCharacter θ E))) := tw_hom hc GF hr
  have det' : ∀ g ∈ Gal K, algebraMap _ A.R (integralCyclotomicChar E g) * (TensorProductLifting.tw r (uA A.R (coefficientCharacter θ E)) g).val.det = 1 := fun g hg =>
    tw_det (iE g hg) (iW g (GF hg)) (sq g hg) (dt g (GF hg))
  have key := fin A (TensorProductLifting.tw r (uA A.R (coefficientCharacter θ E))) dom l0
    (PolarisedDeformation.mk1.IsLift.congr' (PolarisedDeformation.mk1.lift_tw hcL (lam_max A) lf) fun g hg => bψ g (GK hg))
    (pol_of A (hom'.mono (Gal_anti (le_maximalRealSubfield_of_totallyReal₂ tK hKL))) (Gal_anti inf_le_left) fun g hg => det' g (Gal_anti (le_maximalRealSubfield_of_totallyReal₂ tK hKL) hg))
    (fun P m nl => ⟨fun o g hg => by
      rw [one (hB P m o g ⟨hg.1, GK hg.2⟩)]
      exact (ram P m nl).1 o g hg, fun g hg nO => by
      have m2 := mem_Gal_sup.1 hg.2
      rw [one (hNθ g (GK hg.1.2) m2.2)]
      exact (ram P m nl).2 g ⟨hg.1, m2.1⟩ nO⟩)
    (fun P hP => by
      have ll : Lim (loc L P) (TensorProductLifting.tw ρb (uB (coefficientCharacter θ E))) A (TensorProductLifting.tw r (uA A.R (coefficientCharacter θ E))) fun τ => simB PadicHodge.D 2 l L P τ (TensorProductLifting.tw (x P) θ) :=
        lim_tw (chr_mono hcL inf_le_right) (fun g hg => iE g (GK hg.2))
          (fun τ τ' e s => BreuilKisin.deformationRing_hypotheses_holds.res fL le_rfl ⟨1, fun g hg => by simpa using e g hg⟩ (.refl _ _)
            (sim_tw fL (lT P hP) (iθ.mono GK) ⟨Nθ, fNθ, fun g a b => hNθ g (GK a) b⟩ s)) (lim P hP)
      obtain ⟨C, σ, u, γ, Z, a, b⟩ := ll
      exact ⟨C, σ, u, γ, Z, PolarisedDeformation.mk1.IsLift.congr' a fun g hg => bψ g (GK hg.2), b⟩)
  intro g hg
  have m2 := mem_Gal_sup.1 hg.2
  have := key g ⟨hg.1, m2.1⟩
  rwa [one (hNθ g (GK hg.1) m2.2)] at this

lemma sq_base {w θ : G → (Ol l)ˣ} {ψ : G → (kl l)ˣ} {ρb : Rep 2 (kl l)} {g : G} {m : ℕ} (hm : ¬ l ∣ m) (hw : w g ^ m = 1)
    (tθ : TotallyRealModularity.FontaineLaffaille.h.Tm ((θ g : Ol l) : Ql l)) (rθ : DworkFamily.CharacterTwistImage.residueUnit₃ l (θ g) = ψ g) (d : Q.eK w g * (ρb g).val.det = 1)
    (d' : ek l g * (TensorProductLifting.tw ρb ψ g).val.det = 1) : θ g ^ 2 = w g := by
  refine sq_eq tθ hm hw (Units.ext ?_)
  rw [rθ]
  rw [DworkFamily.CharacterTwistImage.tw_val, Matrix.det_smul, Fintype.card_fin] at d'
  rw [Q.eK] at d
  have e0 : ek l g * (ρb g).val.det ≠ 0 := fun e => by
    rw [show ek l g * (((ψ g : kl l)) ^ 2 * (ρb g).val.det) = (ψ g : kl l) ^ 2 * (ek l g * (ρb g).val.det) by ring, e] at d'
    simp at d'
  have : (ψ g : kl l) ^ 2 * (ek l g * (ρb g).val.det) = residue (Ol l) (w g : Ol l) * (ek l g * (ρb g).val.det) := by
    calc _ = ek l g * (((ψ g : kl l)) ^ 2 * (ρb g).val.det) := by ring
      _ = 1 := d'
      _ = _ := by rw [← d]; ring
  simpa [DworkFamily.CharacterTwistImage.residueUnit₃] using mul_right_cancel₀ e0 this
end TotallyRealModularity.FiniteOrderTwistLifting.TwistSquareBase
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts IsGeometricallyIrreducibleSet quotientKrullDim c1)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
open TotallyRealModularity.FiniteOrderTwistLifting.FiniteOrderCharacterTwist TotallyRealModularity.FiniteOrderTwistLifting.FiniteOrderTwistLimit TotallyRealModularity.FiniteOrderTwistLifting.TwistSquareBase
noncomputable section
namespace TotallyRealModularity
open Q H.g H.j
variable {l : ℕ} [Fact l.Prime]

theorem liftIOf : ResiduallyIrreducible.LiftIOf := by
  intro kw fS fW pL pT lV fC adequate₂ bex rpd l _ w F ρb hl tF od tw ev hdet
  have lp : l.Prime := Fact.out
  have l7 : 7 ≤ l := by omega
  have l2 : l ≠ 2 := by omega
  have fF := tF.1
  obtain ⟨hb, Nr, fNr, kr⟩ := id od.fz
  have fzM : ∀ H : Subgroup G, H ≤ Gal F → EllipticTateModule.IsOpenKernelHom H ρb := fun H h => ⟨hb.mono h, Nr, fNr, fun g hg => kr g ⟨h hg.1, hg.2⟩⟩
  obtain ⟨K₀, ψ, N₀, f₀, sB, -, fψ, bs⟩ := bex l F F ρb l2 tF fF ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ od
  have tK₀ := bs.tr
  have fK₀ : FiniteDimensional ℚ K₀ := tK₀.1
  have hFK : F ≤ K₀ := sB.1
  have GFK : Gal K₀ ≤ Gal F := Gal_anti hFK
  obtain ⟨θ, zθ, cθ, iθ, hθ⟩ := exists_teichmuller_lift_character fK₀ fψ
  obtain ⟨Z₀, hZ₀⟩ := bs.rat
  obtain ⟨mw, hmw, hw⟩ := tw.ord
  have sq : ∀ g ∈ Gal K₀, θ g ^ 2 = w g := fun g hg =>
    sq_base hmw (hw g (GFK hg)) (hθ g hg).1 (hθ g hg).2 (hdet g (GFK hg)) (hZ₀ g hg).2
  obtain ⟨h₁, Nρ, fNρ, kρ⟩ := id bs.fz
  have fcy := fd_cyc (n := l) lp.pos
  obtain ⟨X, fX, leX, nX⟩ := exists_normal (Nρ ⊔ cyc l ⊔ K₀)
  have gX : GalOver K₀ X := ⟨le_sup_right.trans leX, fun g _ h hh => nX g h hh⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨K, E₀, L, nL, cL, eL, gK, tK, iE, dj, ra⟩ := rpd l K₀ X ι _ N₀ f₀ hl bs fX gX
  have fL : FiniteDimensional ℚ L := inferInstance
  have h0L : K₀ ≤ L := gK.1.trans (eL ▸ le_sup_left)
  have hFL : F ≤ L := hFK.trans h0L
  have GLF := Gal_anti hFL
  have GLK := Gal_anti h0L
  have irL : Irr (Gal L ⊓ Gal (cyc l)) (TensorProductLifting.tw ρb ψ) := irr_disj h₁
    (fun g hg => kρ g ⟨hg.1, Gal_anti ((le_sup_left.trans le_sup_left).trans leX) hg.2⟩) dj
    ((le_sup_right.trans le_sup_left).trans leX) h0L bs.irr
  have bigL : PolarisedDeformation.Big L (TensorProductLifting.tw ρb ψ) := adequate₂ l L _ l7 fL ⟨h₁.mono GLK, Nρ, fNρ, fun g hg => kρ g ⟨GLK hg.1, hg.2⟩⟩ irL
  obtain ⟨-, Nθ, fNθ, kθ⟩ := id zθ
  have hNθ : ∀ g ∈ Gal K₀, g ∈ Gal Nθ → θ g = 1 := fun g a b => kθ g ⟨a, b⟩
  have smL : Sm (Gal L) θ := ⟨Nθ, fNθ, fun g a b => hNθ g (GLK a) b⟩
  have iL : IsRep (Gal L) (c1 θ) := iθ.mono GLK
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal (fd_sup fNr fNθ)
  have unrF : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P ρb := fun P m o g hg =>
    kr g ⟨hg.2, (mem_Gal_sup.1 (hB P m o hg.1)).1⟩
  obtain ⟨T, rT, nT, mem, cov⟩ := T_ex (l := l) fF B
  have outB : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Off B P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P := fun P m nl o P' a sm => by
    obtain ⟨x, -, rfl⟩ := sm
    rcases mem P' a with h | h
    · exact nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
    · exact h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 o)
  have rl : ∀ P : Ideal Zb, P.IsMaximal → TeichmullerResidualLocalData w F P ρb := fun P m =>
    ⟨by omega, fF, m, H.y.teichmullerCharacter_local tw, fzM _ inf_le_right, fun g hg => hdet g hg.2⟩
  have pts' : ∀ P : Ideal Zb, ∃ (σ : Rep 2 (Ol l)) (Ev : Cf l), P.IsMaximal → FiniteDimensional ℚ_[l] Ev ∧ IsRep (loc F P) σ ∧
      (IsTeichmullerDetLocalLift w F P ρb σ ∨ ((l : Zb) ∉ P ∧ H.y.LocalLiftSecondCase w F P ρb Ev)) := fun P => by
    by_cases m : P.IsMaximal
    swap
    · exact ⟨fun _ => 1, ⊥, fun h => absurd h m⟩
    by_cases lP : (l : Zb) ∈ P
    · have : ∃ σ, IsTeichmullerDetLocalLift w F P ρb σ := by
        by_cases ns : NSt (loc F P) ρb
        · exact pL l w F P ρb (rl P m) lP ns
        · exact pT l w F P ρb (rl P m) lP (by_contra fun c => ns fun X h => absurd ⟨X, h⟩ c)
      obtain ⟨σ, h⟩ := this
      exact ⟨σ, ⊥, fun _ => ⟨inferInstance, h.lift.1, .inl h⟩⟩
    · rcases lV l w F P ρb (rl P m) lP with ⟨σ, h⟩ | ⟨Ev, f₀, st⟩
      · exact ⟨σ, ⊥, fun _ => ⟨inferInstance, h.lift.1, .inl h⟩⟩
      · exact ⟨fun _ => 1, Ev, fun _ => ⟨f₀, H.j.rep_one _, .inr ⟨lP, st⟩⟩⟩
  choose σ Ev hσ using pts'
  have pnl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsTeichmullerDetLocalLift w F P ρb (σ P) := fun P m lP =>
    (hσ P m).2.2.resolve_right fun h => h.1 lP
  have nv : ∀ P : Ideal Zb, ∃ N : Fld, FiniteDimensional ℚ N ∧ (P.IsMaximal → (l : Zb) ∉ P →
      (IsTeichmullerDetLocalLift w F P ρb (σ P) ∧ ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N → σ P g = 1) ∨
      (H.y.LocalLiftSecondCase w F P ρb (Ev P) ∧ ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N → ρb g = 1)) := fun P => by
    by_cases c : P.IsMaximal ∧ (l : Zb) ∉ P
    · rcases (hσ P c.1).2.2 with h | h
      · obtain ⟨e, he, hh⟩ := h.off c.2
        obtain ⟨N, fN, hN⟩ := exists_open_trivial_of_torsion h.lift.1 (fun g hg => mem_local_of_mem_inertia hg) l2 he hh
        exact ⟨N, fN, fun _ _ => .inl ⟨h, fun g a b => hN g ⟨a, b⟩⟩⟩
      · exact ⟨Nr, fNr, fun _ _ => .inr ⟨h.2, fun g a b => kr g ⟨a.2, b⟩⟩⟩
    · exact ⟨⊥, inferInstance, fun a b => absurd ⟨a, b⟩ c⟩
  choose Nv fNv hNv using nv
  have nk : ∀ P : Ideal Zb, ∃ M : Fld, FiniteDimensional ℚ M ∧ (P.IsMaximal → (l : Zb) ∉ P →
      ∀ (E : LocalLiftingRing.Cf l) (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), (l : A.R) = 0 →
      IsHom (Ine P ⊓ Gal F) r → Cont (Ine P ⊓ Gal F) (maximalIdeal A.R) r →
      (∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal (Nv P) → ((r g).val - 1) ^ 2 = 0) → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal M → r g = 1) := fun P => by
    by_cases c : P.IsMaximal ∧ (l : Zb) ∉ P
    · obtain ⟨M, fM, -, h⟩ := N_kill ⟨fF, c.1, c.2⟩ (fNv P)
      exact ⟨M, fM, fun _ _ => h⟩
    · exact ⟨⊥, inferInstance, fun a b => absurd ⟨a, b⟩ c⟩
  choose Nk fNk hNk using nk
  obtain ⟨N₁, fN₁, leN, nN⟩ := N_ex T Nk fun P _ => fNk P
  obtain ⟨T₀, h1, -, h3⟩ := AutomorphyLiftingStatement.reps fL (fun P => P.IsMaximal ∧ (l : Zb) ∈ P) {l} fun P h =>
    ⟨h.1, fun o => o l (Finset.mem_singleton_self _) lp h.2⟩
  have sY : ∀ P₀ : Ideal Zb, ∃ (P₁ : Ideal Zb) (t : G) (Y : GL (Fin 2) (Ol l)), P₀ ∈ T₀ →
      P₁ ∈ T ∧ (l : Zb) ∈ P₁ ∧ t ∈ Gal F ∧ P₀ = t • P₁ ∧ map (residue (Ol l)) Y = ρb t := fun P₀ => by
    by_cases c : P₀ ∈ T₀
    · have a := h1 P₀ c
      have hO := cov P₀ a.1 (.inl a.2)
      simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
      obtain ⟨P₁, b, t, ht, e⟩ := hO
      obtain ⟨Y, hY⟩ := exists_map_residue_eq (ρb t)
      exact ⟨P₁, t, Y, fun _ => ⟨b, (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 (e ▸ a.2), ht, e, hY⟩⟩
    · exact ⟨⊥, 1, 1, fun h => absurd h c⟩
  choose P₁ st Y' hst using sY
  let x : Ideal Zb → Rep 2 (Ol l) := fun P₀ g => Y' P₀ * σ (P₁ P₀) ((st P₀)⁻¹ * g * st P₀) * (Y' P₀)⁻¹
  obtain ⟨E₂, N, f₂, fN, fin⟩ := fC l L (N₁ ⊔ Nθ) ι (TensorProductLifting.tw ρb ψ) B T₀ (fun P => TensorProductLifting.tw (x P) θ) l2 ra bigL (fd_sup fN₁ fNθ)
    (fun P m lP => by
      obtain ⟨P', a, t, ht, e⟩ := h3 P ⟨m, lP⟩
      exact ⟨P', a, t, ht, e⟩)
    (fun P hP => by
      obtain ⟨a, b, c, e, f⟩ := hst P hP
      have m := rT.1 _ a
      have pn := pnl _ m b
      obtain ⟨x1, x2, x3⟩ := x_all fL hFL c hb m b e f pn.lift (pn.ell b).1 (pn.ell b).2 (x := x P) fun _ _ => rfl
      have mP := (h1 P hP).1
      have lP := (h1 P hP).2
      obtain ⟨y2, y3⟩ := Pcr_and_dR_twist_of_finite_order fL mP lP x1.1 iL smL x2 x3
      refine ⟨mP, lP, ⟨AutomorphicRepresentationsGL.rep_tw x1.1 (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 (iL.mono inf_le_right)), fun g hg => ?_⟩, y2, y3⟩
      rw [DworkFamily.CharacterTwistImage.red_tw]
      refine Units.ext ?_
      rw [DworkFamily.CharacterTwistImage.tw_val, DworkFamily.CharacterTwistImage.tw_val, x1.2 g hg, (hθ g (GLK hg.2)).2])
  obtain ⟨Ew, fEw, iEw⟩ := H.y.exists_finite_coefficientField_character tw
  obtain ⟨Eθ, fEθ, iEθ⟩ := H.y.exists_finite_coefficientField_character cθ
  obtain ⟨Es, fEs, hEs⟩ := H.y.sup_ex T Ev fun P a => (hσ P (rT.1 P a)).1
  have f₃ : FiniteDimensional ℚ_[l] (E₂ ⊔ (Ew ⊔ (Eθ ⊔ Es)) : Cf l) := by
    have : FiniteDimensional ℚ_[l] (Eθ ⊔ Es : Cf l) := IntermediateField.finiteDimensional_sup _ _
    have : FiniteDimensional ℚ_[l] (Ew ⊔ (Eθ ⊔ Es) : Cf l) := IntermediateField.finiteDimensional_sup _ _
    exact IntermediateField.finiteDimensional_sup _ _
  obtain ⟨E, le₃, fE, lar, ent, ovE⟩ := exists_large_coefficientField fF T σ (fun P a => ⟨rT.1 P a, (hσ P (rT.1 P a)).2.1⟩) (E₂ ⊔ (Ew ⊔ (Eθ ⊔ Es))) f₃ hb
    ⟨Nr, fNr, fun g hg hN => kr g ⟨hg, hN⟩⟩
  have le₂ : E₂ ≤ E := le_sup_left.trans le₃
  have iE' : InE w E (Gal F) := fun g hg => (le_sup_left.trans (le_sup_right.trans le₃) : Ew ≤ E) (iEw g hg)
  have iEt : InE θ E (Gal K₀) := fun g hg =>
    (le_sup_left.trans (le_sup_right.trans (le_sup_right.trans le₃)) : Eθ ≤ E) (iEθ g hg)
  have lEv : ∀ P ∈ T, Ev P ≤ E := fun P a =>
    (hEs P a).trans (le_sup_right.trans (le_sup_right.trans (le_sup_right.trans le₃)))
  have hX : ∀ g ∈ Gal F, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g := fun g hg => exists_map_residue_eq_of_mem_range fE _ (ovE g hg)
  have ovr : ∀ H : Subgroup G, H ≤ Gal F → Over E H ρb := fun H h => ⟨hb.mono h, ⟨Nr, fNr, fun g hg hN => kr g ⟨h hg, hN⟩⟩,
    fun g hg a b => ovE g (h hg) a b⟩
  have dE : ∀ g ∈ Gal F, LocalLiftingRing.rs E (eO w E g) * (ρb g).val.det = 1 := fun g hg => by
    rw [H.y.residue_twistedCyclotomic (iE' g hg)]
    exact hdet g hg
  have rd : TeichmullerResidualData w F T E ρb := ⟨l2, tw, iE', ev, tF, fE, rT, nT, fun P m o h => cov P m (.inl h) o, ovr _ le_rfl, dE,
    fun P m o => unrF P m (by
      by_contra c
      exact cov P m (.inr c) o), od.irr⟩
  choose Rv ρv hU using fun P : T => LocalLiftingRing.univEx l 2 E (loc F P.1) ρb fE (LocalLiftingRing.goodLoc l F P.1 lp fF (rT.1 _ P.2)) (ovr _ inf_le_right)
  let e : T → ℕ := fun P => if (l : Zb) ∈ P.1 then 3 + PerfectRingCohomology.deg l F P.1 else 3
  have ld : ∀ P : T, IsTeichmullerDetLocalLift w F P.1 ρb (σ P.1) → TeichmullerLocalProblemData w E F P.1 ρb (Rv P) (ρv P) (σ P.1) := fun P pn => ⟨l2, fF, rT.1 _ P.2, fE, H.y.teichmullerCharacter_local tw,
    fun g hg => iE' g hg.2, hU P, fun g hg => dE g hg.2, pn, fun g hg a b => ent _ P.2 g hg a b⟩
  have fam : ∀ P : T, ∃ Z : Set (Pt (Rv P)), (IsGeometricallyIrreducibleSet _ Z ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (PolarisedDeformation.van _ Z) ∧ dI w (loc F P.1) (Rv P) (ρv P) ≤ PolarisedDeformation.van _ Z) ∧
      ((l : Zb) ∈ P.1 → ∀ y ∈ PolarisedDeformation.V _ (PolarisedDeformation.van _ Z), ∀ τ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) τ → simB PadicHodge.D 2 l F P.1 τ (σ P.1)) ∧
      ((l : Zb) ∉ P.1 → ∀ g ∈ Ine P.1 ⊓ Gal F, g ∈ Gal (Nv P.1) → ∀ a b,
        (((ρv P g).val - 1 : Matrix (Fin 2) (Fin 2) (Rv P).R) ^ 2) a b ∈ PolarisedDeformation.van _ Z) := fun P => by
    have m := rT.1 _ P.2
    by_cases lP : (l : Zb) ∈ P.1
    · obtain ⟨Z, a, b, c, d⟩ := fS l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P (pnl _ m lP)) lP (lar _ P.2)
      have he : e P = 3 + PerfectRingCohomology.deg l F P.1 := if_pos lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun _ => d, fun h => absurd lP h⟩
    · have he : e P = 3 := if_neg lP
      rcases hNv P.1 m lP with ⟨pn, h⟩ | ⟨st', h⟩
      · obtain ⟨Z, a, b, c, d⟩ := fW l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P pn) lP
        exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun h => absurd h lP, fun _ g x y => sq_mem (d g x (h g x y))⟩
      · obtain ⟨Z, a, b, c, d⟩ := st' E (lEv _ P.2) fE (Rv P) (ρv P) (hU P)
        refine ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun h => absurd h lP, fun _ g x y p q => PolarisedDeformation.ca1.mem_van.2 fun t ht => ?_⟩
        exact congrFun₂ ((sq_map (t : (Rv P).R →+* Ql l) (ρv P g).val).symm.trans (d t ht g x (h g x y))) p q
  choose Z z1 z2 z3 using fam
  obtain ⟨σ', hσ', dσ, uσ, pσ⟩ := kw l w E F T ρb rd Rv ρv Z e hU z1 (cnt_T fF tF fun P m h => cov P m (.inl h))
    (finite_of_finite_over_extension fE fL (fd_sup fN fNθ) hFL hb hX (fun P m c => cov P m (.inr c)) outB nN (Nv := Nv)
      (fun P a nl A r l0 hr hc hs g hg hg' => hNk P (rT.1 P a) nl E A r l0 hr hc hs g hg (Gal_anti (leN P a) hg')) hU
      (fun P lP y hy τ p => z2 P lP y (fun a ha => PolarisedDeformation.ca1.mem_van.1 ha y hy) τ p) z3 (x := x)
      (fun P hP => by
        obtain ⟨a, b, c, d, -⟩ := hst P hP
        exact ⟨_, a, b, _, c, _, d, fun _ _ => rfl⟩)
      (finiteness_of_twist fL tK₀ hFK h0L zθ iθ iEt iE' sq (fun g hg => (hθ g hg).2) fNθ hNθ
        (fun P m o g hg => hNθ g hg.2 (mem_Gal_sup.1 (hB P m o hg.1)).2) (fun P hP => (h1 P hP).2) (fin E le₂ fE)))
  have hom := hσ'.1.1
  have tr : ∀ (γ : GL (Fin 2) (Ol l)) (t : G), t ∈ Gal F → ∀ g ∈ Gal F,
      σ' g = (σ' t * γ⁻¹) * cj γ σ' (t⁻¹ * g * t) * (σ' t * γ⁻¹)⁻¹ := fun γ t ht g hg => by
    simp only [cj]
    rw [hom _ (mul_mem (inv_mem ht) hg) _ ht, hom _ (inv_mem ht) _ hg, AutomorphyLiftingStatement.IsHom.inv hom ht]
    group
  refine ⟨σ', ⟨hσ'.1, ⟨insert l B, fun P m o => uσ P m (outB P m (o l (Finset.mem_insert_self _ _) lp)
      fun p hp pp => o p (Finset.mem_insert_of_mem hp) pp)⟩, fun P m lP => ?_⟩, dσ, hσ'.2⟩
  have hO := cov P m (.inl lP)
  simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
  obtain ⟨P₀, a, t, ht, rfl⟩ := hO
  have lP₀ : (l : Zb) ∈ P₀ := (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 lP
  obtain ⟨γ, y, hy, hp⟩ := pσ ⟨P₀, a⟩
  have m₀ := rT.1 _ a
  have S := z2 ⟨P₀, a⟩ lP₀ y hy _ hp
  obtain ⟨X, -, c1', c2, h, d1, d2, -⟩ := S.2.2.2.2.2 lP₀
  have at₀ : At l F P₀ := ⟨fF, m₀, lP₀⟩
  have pn := pnl _ m₀ lP₀
  have u := (BreuilKisin.deformationRing_hypotheses_holds.L.uniq 2 l F P₀ (σ P₀) h (eta l 2) at₀ pn.lift.1 d2).1 (pn.ell lP₀).2
  have d3 : PadicHodge.D.dR 2 l F P₀ (cj γ σ') (eta l 2) := (BreuilKisin.deformationRing_hypotheses_holds.L.uniq 2 l F P₀ _ h (eta l 2) at₀ S.2.2.1 d1).2 u
  have hτ : ∀ g ∈ loc F (t • P₀), σ' g = (σ' t * γ⁻¹) * cj γ σ' (t⁻¹ * g * t) * (σ' t * γ⁻¹)⁻¹ :=
    fun g hg => tr γ t ht g hg.2
  exact ⟨Pcr_smul_of_conj fF m₀ lP₀ c1' hτ, deRham_smul_of_conj fF m₀ lP₀ (fun g hg => conj_mem le_rfl ht hg) d3 hτ⟩
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts IsGeometricallyIrreducibleSet quotientKrullDim c1)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
open TotallyRealModularity.FiniteOrderTwistLifting.FiniteOrderCharacterTwist TotallyRealModularity.FiniteOrderTwistLifting.FiniteOrderTwistLimit TotallyRealModularity.FiniteOrderTwistLifting.TwistSquareBase
noncomputable section
namespace TotallyRealModularity.IrreducibleLiftMain.IrreducibleResidualLift
open Q H.g H.j
variable {l : ℕ} [Fact l.Prime]

theorem lift_main : ResiduallyIrreducible.TotallyRealIrreducibleLiftingOf := by
  intro kw fS fW pL pT pV fC adequate₂ bex rpd l _ w F ρb hl tF od tw ev hdet tame
  have lp : l.Prime := Fact.out
  have l7 : 7 ≤ l := by omega
  have l2 : l ≠ 2 := by omega
  have fF := tF.1
  obtain ⟨F₀, sF, tF₀, m0⟩ := H.y.fw0 tF tw ev
  have le0 : F ≤ F₀ := sF.1
  have G0 : Gal F₀ ≤ Gal F := Gal_anti le0
  have w₀ : ∀ g ∈ Gal F₀, w g = 1 := fun g hg => ((m0 g).1 hg).2
  obtain ⟨hb, Nr, fNr, kr⟩ := id od.fz
  have fzM : ∀ H : Subgroup G, H ≤ Gal F → EllipticTateModule.IsOpenKernelHom H ρb := fun H h => ⟨hb.mono h, Nr, fNr, fun g hg => kr g ⟨h hg.1, hg.2⟩⟩
  obtain ⟨K₀, ψ, N₀, f₀, sB, -, fψ, bs⟩ := bex l F F ρb l2 tF fF ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ od
  have tK₀ := bs.tr
  have fK₀ : FiniteDimensional ℚ K₀ := tK₀.1
  have hFK : F ≤ K₀ := sB.1
  have GFK : Gal K₀ ≤ Gal F := Gal_anti hFK
  obtain ⟨θ, zθ, cθ, iθ, hθ⟩ := exists_teichmuller_lift_character fK₀ fψ
  obtain ⟨Z₀, hZ₀⟩ := bs.rat
  obtain ⟨mw, hmw, hw⟩ := tw.ord
  have sq : ∀ g ∈ Gal K₀, θ g ^ 2 = w g := fun g hg =>
    sq_base hmw (hw g (GFK hg)) (hθ g hg).1 (hθ g hg).2 (hdet g (GFK hg)) (hZ₀ g hg).2
  obtain ⟨h₁, Nρ, fNρ, kρ⟩ := id bs.fz
  have fcy := fd_cyc (n := l) lp.pos
  obtain ⟨X, fX, leX, nX⟩ := exists_normal (Nρ ⊔ cyc l ⊔ K₀)
  have gX : GalOver K₀ X := ⟨le_sup_right.trans leX, fun g _ h hh => nX g h hh⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨K, E₀, L, nL, cL, eL, gK, tK, iE, dj, ra⟩ := rpd l K₀ X ι _ N₀ f₀ hl bs fX gX
  have fL : FiniteDimensional ℚ L := inferInstance
  have h0L : K₀ ≤ L := gK.1.trans (eL ▸ le_sup_left)
  have hFL : F ≤ L := hFK.trans h0L
  have GLF := Gal_anti hFL
  have GLK := Gal_anti h0L
  have irL : Irr (Gal L ⊓ Gal (cyc l)) (TensorProductLifting.tw ρb ψ) := irr_disj h₁
    (fun g hg => kρ g ⟨hg.1, Gal_anti ((le_sup_left.trans le_sup_left).trans leX) hg.2⟩) dj
    ((le_sup_right.trans le_sup_left).trans leX) h0L bs.irr
  have bigL : PolarisedDeformation.Big L (TensorProductLifting.tw ρb ψ) := adequate₂ l L _ l7 fL ⟨h₁.mono GLK, Nρ, fNρ, fun g hg => kρ g ⟨GLK hg.1, hg.2⟩⟩ irL
  obtain ⟨-, Nθ, fNθ, kθ⟩ := id zθ
  have hNθ : ∀ g ∈ Gal K₀, g ∈ Gal Nθ → θ g = 1 := fun g a b => kθ g ⟨a, b⟩
  have smL : Sm (Gal L) θ := ⟨Nθ, fNθ, fun g a b => hNθ g (GLK a) b⟩
  have iL : IsRep (Gal L) (c1 θ) := iθ.mono GLK
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal (fd_sup fNr fNθ)
  have unrF : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P ρb := fun P m o g hg =>
    kr g ⟨hg.2, (mem_Gal_sup.1 (hB P m o hg.1)).1⟩
  obtain ⟨T, rT, nT, mem, cov⟩ := T_ex (l := l) fF B
  have outB : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Off B P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P := fun P m nl o P' a sm => by
    obtain ⟨x, -, rfl⟩ := sm
    rcases mem P' a with h | h
    · exact nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
    · exact h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 o)
  have rl : ∀ P : Ideal Zb, P.IsMaximal → TeichmullerResidualLocalData w F P ρb := fun P m =>
    ⟨by omega, fF, m, H.y.teichmullerCharacter_local tw, fzM _ inf_le_right, fun g hg => hdet g hg.2⟩
  have pts' : ∀ P : Ideal Zb, ∃ σ, P.IsMaximal → IsTeichmullerDetLocalLift w F P ρb σ := fun P => by
    by_cases m : P.IsMaximal
    swap
    · exact ⟨fun _ => 1, fun h => absurd h m⟩
    have : ∃ σ, IsTeichmullerDetLocalLift w F P ρb σ := by
      by_cases lP : (l : Zb) ∈ P
      · by_cases ns : NSt (loc F P) ρb
        · exact pL l w F P ρb (rl P m) lP ns
        · exact pT l w F P ρb (rl P m) lP (by_contra fun c => ns fun X h => absurd ⟨X, h⟩ c)
      · exact pV l w F P ρb (rl P m) lP (tame P m lP)
    exact this.imp fun _ h _ => h
  choose σ hσ using pts'
  have nv : ∀ P : Ideal Zb, ∃ N : Fld, FiniteDimensional ℚ N ∧ (P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, σ P g = 1) := fun P => by
    by_cases c : P.IsMaximal ∧ (l : Zb) ∉ P
    · obtain ⟨e, he, h⟩ := (hσ P c.1).off c.2
      obtain ⟨N, fN, hN⟩ := exists_open_trivial_of_torsion (hσ P c.1).lift.1 (fun g hg => mem_local_of_mem_inertia hg) l2 he h
      exact ⟨N, fN, fun _ _ => hN⟩
    · exact ⟨⊥, inferInstance, fun a b => absurd ⟨a, b⟩ c⟩
  choose Nv fNv hNv using nv
  have nk : ∀ P : Ideal Zb, ∃ M : Fld, FiniteDimensional ℚ M ∧ (P.IsMaximal → (l : Zb) ∉ P → Nv P ≤ M ∧
      ∀ (E : LocalLiftingRing.Cf l) (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), (l : A.R) = 0 →
      IsHom (Ine P ⊓ Gal F) r → Cont (Ine P ⊓ Gal F) (maximalIdeal A.R) r →
      (∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal (Nv P) → ((r g).val - 1) ^ 2 = 0) → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal M → r g = 1) := fun P => by
    by_cases c : P.IsMaximal ∧ (l : Zb) ∉ P
    · obtain ⟨M, fM, le, h⟩ := N_kill ⟨fF, c.1, c.2⟩ (fNv P)
      exact ⟨M, fM, fun _ _ => ⟨le, h⟩⟩
    · exact ⟨⊥, inferInstance, fun a b => absurd ⟨a, b⟩ c⟩
  choose Nk fNk hNk using nk
  obtain ⟨N₁, fN₁, leN, nN⟩ := N_ex T Nk fun P _ => fNk P
  have hV : ∀ P ∈ T, (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal (Nv P) → σ P g = 1 := fun P a nl g hg hg' =>
    hNv P (rT.1 P a) nl g ⟨hg, hg'⟩
  have hN : ∀ P ∈ T, (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N₁ → σ P g = 1 := fun P a nl g hg hg' =>
    hV P a nl g hg (Gal_anti (((hNk P (rT.1 P a) nl).1).trans (leN P a)) hg')
  obtain ⟨T₀, h1, -, h3⟩ := AutomorphyLiftingStatement.reps fL (fun P => P.IsMaximal ∧ (l : Zb) ∈ P) {l} fun P h =>
    ⟨h.1, fun o => o l (Finset.mem_singleton_self _) lp h.2⟩
  have sY : ∀ P₀ : Ideal Zb, ∃ (P₁ : Ideal Zb) (t : G) (Y : GL (Fin 2) (Ol l)), P₀ ∈ T₀ →
      P₁ ∈ T ∧ (l : Zb) ∈ P₁ ∧ t ∈ Gal F ∧ P₀ = t • P₁ ∧ map (residue (Ol l)) Y = ρb t := fun P₀ => by
    by_cases c : P₀ ∈ T₀
    · have a := h1 P₀ c
      have hO := cov P₀ a.1 (.inl a.2)
      simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
      obtain ⟨P₁, b, t, ht, e⟩ := hO
      obtain ⟨Y, hY⟩ := exists_map_residue_eq (ρb t)
      exact ⟨P₁, t, Y, fun _ => ⟨b, (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 (e ▸ a.2), ht, e, hY⟩⟩
    · exact ⟨⊥, 1, 1, fun h => absurd h c⟩
  choose P₁ st Y' hst using sY
  let x : Ideal Zb → Rep 2 (Ol l) := fun P₀ g => Y' P₀ * σ (P₁ P₀) ((st P₀)⁻¹ * g * st P₀) * (Y' P₀)⁻¹
  obtain ⟨E₂, N, f₂, fN, fin⟩ := fC l L (N₁ ⊔ Nθ) ι (TensorProductLifting.tw ρb ψ) B T₀ (fun P => TensorProductLifting.tw (x P) θ) l2 ra bigL (fd_sup fN₁ fNθ)
    (fun P m lP => by
      obtain ⟨P', a, t, ht, e⟩ := h3 P ⟨m, lP⟩
      exact ⟨P', a, t, ht, e⟩)
    (fun P hP => by
      obtain ⟨a, b, c, e, f⟩ := hst P hP
      have m := rT.1 _ a
      have pn := hσ _ m
      obtain ⟨x1, x2, x3⟩ := x_all fL hFL c hb m b e f pn.lift (pn.ell b).1 (pn.ell b).2 (x := x P) fun _ _ => rfl
      have mP := (h1 P hP).1
      have lP := (h1 P hP).2
      obtain ⟨y2, y3⟩ := Pcr_and_dR_twist_of_finite_order fL mP lP x1.1 iL smL x2 x3
      refine ⟨mP, lP, ⟨AutomorphicRepresentationsGL.rep_tw x1.1 (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 (iL.mono inf_le_right)), fun g hg => ?_⟩, y2, y3⟩
      rw [DworkFamily.CharacterTwistImage.red_tw]
      refine Units.ext ?_
      rw [DworkFamily.CharacterTwistImage.tw_val, DworkFamily.CharacterTwistImage.tw_val, x1.2 g hg, (hθ g (GLK hg.2)).2])
  obtain ⟨Ew, fEw, iEw⟩ := H.y.exists_finite_coefficientField_character tw
  obtain ⟨Eθ, fEθ, iEθ⟩ := H.y.exists_finite_coefficientField_character cθ
  have f₃ : FiniteDimensional ℚ_[l] (E₂ ⊔ (Ew ⊔ Eθ) : Cf l) := by
    have : FiniteDimensional ℚ_[l] (Ew ⊔ Eθ : Cf l) := IntermediateField.finiteDimensional_sup _ _
    exact IntermediateField.finiteDimensional_sup _ _
  obtain ⟨E, le₃, fE, lar, ent, ovE⟩ := exists_large_coefficientField fF T σ (fun P a => ⟨rT.1 P a, (hσ P (rT.1 P a)).lift.1⟩) (E₂ ⊔ (Ew ⊔ Eθ)) f₃ hb
    ⟨Nr, fNr, fun g hg hN => kr g ⟨hg, hN⟩⟩
  have le₂ : E₂ ≤ E := le_sup_left.trans le₃
  have iE' : InE w E (Gal F) := fun g hg => (le_sup_left.trans (le_sup_right.trans le₃) : Ew ≤ E) (iEw g hg)
  have iEt : InE θ E (Gal K₀) := fun g hg => (le_sup_right.trans (le_sup_right.trans le₃) : Eθ ≤ E) (iEθ g hg)
  have hX : ∀ g ∈ Gal F, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g := fun g hg => exists_map_residue_eq_of_mem_range fE _ (ovE g hg)
  have ovr : ∀ H : Subgroup G, H ≤ Gal F → Over E H ρb := fun H h => ⟨hb.mono h, ⟨Nr, fNr, fun g hg hN => kr g ⟨h hg, hN⟩⟩,
    fun g hg a b => ovE g (h hg) a b⟩
  have dE : ∀ g ∈ Gal F, LocalLiftingRing.rs E (eO w E g) * (ρb g).val.det = 1 := fun g hg => by
    rw [H.y.residue_twistedCyclotomic (iE' g hg)]
    exact hdet g hg
  have rd : TeichmullerResidualData w F T E ρb := ⟨l2, tw, iE', ev, tF, fE, rT, nT, fun P m o h => cov P m (.inl h) o, ovr _ le_rfl, dE,
    fun P m o => unrF P m (by
      by_contra c
      exact cov P m (.inr c) o), od.irr⟩
  choose Rv ρv hU using fun P : T => LocalLiftingRing.univEx l 2 E (loc F P.1) ρb fE (LocalLiftingRing.goodLoc l F P.1 lp fF (rT.1 _ P.2)) (ovr _ inf_le_right)
  let e : T → ℕ := fun P => if (l : Zb) ∈ P.1 then 3 + PerfectRingCohomology.deg l F P.1 else 3
  have ld : ∀ P : T, TeichmullerLocalProblemData w E F P.1 ρb (Rv P) (ρv P) (σ P.1) := fun P => ⟨l2, fF, rT.1 _ P.2, fE, H.y.teichmullerCharacter_local tw,
    fun g hg => iE' g hg.2, hU P, fun g hg => dE g hg.2, hσ _ (rT.1 _ P.2), fun g hg a b => ent _ P.2 g hg a b⟩
  have fam : ∀ P : T, ∃ Z : Set (Pt (Rv P)), (IsGeometricallyIrreducibleSet _ Z ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ Z) ∧ dI w (loc F P.1) (Rv P) (ρv P) ≤ van _ Z) ∧
      ((l : Zb) ∈ P.1 → ∀ y ∈ V _ (van _ Z), ∀ τ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) τ → simB PadicHodge.D 2 l F P.1 τ (σ P.1)) ∧
      ((l : Zb) ∉ P.1 → ∀ g ∈ Ine P.1 ⊓ Gal F, σ P.1 g = 1 → ∀ a b, ((ρv P g).val - 1) a b ∈ van _ Z) := fun P => by
    by_cases lP : (l : Zb) ∈ P.1
    · obtain ⟨Z, a, b, c, d⟩ := fS l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P) lP (lar _ P.2)
      have he : e P = 3 + PerfectRingCohomology.deg l F P.1 := if_pos lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun _ => d, fun h => absurd lP h⟩
    · obtain ⟨Z, a, b, c, d⟩ := fW l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P) lP
      have he : e P = 3 := if_neg lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun h => absurd h lP, fun _ => d⟩
  choose Z z1 z2 z3 using fam
  obtain ⟨σ', hσ', dσ, uσ, pσ⟩ := kw l w E F T ρb rd Rv ρv Z e hU z1 (cnt_T fF tF fun P m h => cov P m (.inl h))
    (finite_of_finite_over_extension fE fL (fd_sup fN fNθ) hFL hb hX (fun P m c => cov P m (.inr c)) outB nN (Nv := Nv)
      (fun P a nl A r l0 hr hc hs g hg hg' => (hNk P (rT.1 P a) nl).2 E A r l0 hr hc hs g hg (Gal_anti (leN P a) hg')) hU
      (fun P lP y hy τ p => z2 P lP y (fun a ha => PolarisedDeformation.ca1.mem_van.1 ha y hy) τ p)
      (fun P nl g hg hg' => sq_mem (z3 P nl g hg (hV P.1 P.2 nl g hg hg'))) (x := x)
      (fun P hP => by
        obtain ⟨a, b, c, d, -⟩ := hst P hP
        exact ⟨_, a, b, _, c, _, d, fun _ _ => rfl⟩)
      (finiteness_of_twist fL tK₀ hFK h0L zθ iθ iEt iE' sq (fun g hg => (hθ g hg).2) fNθ hNθ
        (fun P m o g hg => hNθ g hg.2 (mem_Gal_sup.1 (hB P m o hg.1)).2) (fun P hP => (h1 P hP).2) (fin E le₂ fE)))
  have hom := hσ'.1.1
  have tr : ∀ (γ : GL (Fin 2) (Ol l)) (t : G), t ∈ Gal F → ∀ g ∈ Gal F,
      σ' g = (σ' t * γ⁻¹) * cj γ σ' (t⁻¹ * g * t) * (σ' t * γ⁻¹)⁻¹ := fun γ t ht g hg => by
    simp only [cj]
    rw [hom _ (mul_mem (inv_mem ht) hg) _ ht, hom _ (inv_mem ht) _ hg, AutomorphyLiftingStatement.IsHom.inv hom ht]
    group
  refine ⟨σ', ⟨hσ'.1, ⟨insert l B, fun P m o => uσ P m (outB P m (o l (Finset.mem_insert_self _ _) lp)
      fun p hp pp => o p (Finset.mem_insert_of_mem hp) pp)⟩, fun P m nl => ?_, ⟨F₀, tF₀, sF, fun g hg => ?_⟩, fun P m lP => ?_⟩, dσ, hσ'.2⟩
  · by_cases hO : PolarisedDeformation.GreenbergWilesCohomology.Out F T P
    · exact ⟨⊥, inferInstance, fun g hg => uσ P m hO g hg.1⟩
    · simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
      obtain ⟨P₀, a, t, ht, rfl⟩ := hO
      have nl₀ : (l : Zb) ∉ P₀ := fun h => nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
      obtain ⟨γ, y, hy, hp⟩ := pσ ⟨P₀, a⟩
      refine ⟨N₁, fN₁, fun g hg => ?_⟩
      have x₁ := conj_mem_inertia₇ le_rfl ht hg.1
      have x₂ : t⁻¹ * g * t ∈ Gal N₁ := by simpa using nN t⁻¹ g hg.2
      have h1 := z3 ⟨P₀, a⟩ nl₀ _ x₁ (hN P₀ a nl₀ _ x₁ x₂)
      have h2 : push (y : (Rv ⟨P₀, a⟩).R →+* Ql l) (ρv ⟨P₀, a⟩) (t⁻¹ * g * t) = 1 := push_one _ fun i j => hy (h1 i j)
      rw [hp _ (mem_local_of_mem_inertia x₁)] at h2
      have h3 : cj γ σ' (t⁻¹ * g * t) = 1 := gen_inj (by simpa [gen] using h2)
      rw [tr γ t ht g hg.1.2, h3]; simp
  · have := dσ g (G0 hg)
    simpa [eQ, w₀ g hg] using this
  · have hO := cov P m (.inl lP)
    simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
    obtain ⟨P₀, a, t, ht, rfl⟩ := hO
    have lP₀ : (l : Zb) ∈ P₀ := (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 lP
    obtain ⟨γ, y, hy, hp⟩ := pσ ⟨P₀, a⟩
    have m₀ := rT.1 _ a
    have S := z2 ⟨P₀, a⟩ lP₀ y hy _ hp
    obtain ⟨X, -, c1', c2, h, d1, d2, -⟩ := S.2.2.2.2.2 lP₀
    have at₀ : At l F P₀ := ⟨fF, m₀, lP₀⟩
    have pn := hσ _ m₀
    have u := (BreuilKisin.deformationRing_hypotheses_holds.L.uniq 2 l F P₀ (σ P₀) h (eta l 2) at₀ pn.lift.1 d2).1 (pn.ell lP₀).2
    have d3 : PadicHodge.D.dR 2 l F P₀ (cj γ σ') (eta l 2) := (BreuilKisin.deformationRing_hypotheses_holds.L.uniq 2 l F P₀ _ h (eta l 2) at₀ S.2.2.1 d1).2 u
    have hτ : ∀ g ∈ loc F (t • P₀), σ' g = (σ' t * γ⁻¹) * cj γ σ' (t⁻¹ * g * t) * (σ' t * γ⁻¹)⁻¹ :=
      fun g hg => tr γ t ht g hg.2
    have e : eta l 2 = fun _ => (Multiset.range 2).map fun j : ℕ => ((0 : ℤ) + ((1 : ℕ) : ℤ) * (j : ℤ)) := by
      funext _
      simp [eta]
      exact Multiset.cons_swap 0 1 0
    exact ⟨Pcr_smul_of_conj fF m₀ lP₀ c1' hτ, e ▸ deRham_smul_of_conj fF m₀ lP₀ (fun g hg => conj_mem le_rfl ht hg) d3 hτ⟩
end TotallyRealModularity.IrreducibleLiftMain.IrreducibleResidualLift
end
end
