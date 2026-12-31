import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.KummerDataHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.KummerData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.PadicLinearRelations.Proportionality

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

theorem sum_mul_alternating_eq_sum_lt {R : Type} [CommRing R] {h : ℕ} (a b : Fin h → Fin h → R)
    (hb : ∀ i l, b i l = -b l i) (h0 : ∀ i, b i i = 0) :
    ∑ i, ∑ l, a i l * b i l = ∑ i, ∑ l, (if l < i then (a i l - a l i) * b i l else 0) := by
  have e1 : ∀ i l, a i l * b i l =
      (if l < i then a i l * b i l else 0) + (if i < l then a i l * b i l else 0) := by
    intro i l
    rcases lt_trichotomy l i with h1 | h1 | h1
    · simp [h1, not_lt.2 h1.le]
    · subst h1; simp [h0]
    · simp [h1, not_lt.2 h1.le]
  have e2 : ∀ i l, (if l < i then (a i l - a l i) * b i l else 0) =
      (if l < i then a i l * b i l else 0) + (if l < i then a l i * b l i else 0) := by
    intro i l
    split_ifs
    · rw [hb l i]; ring
    · simp
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => e1 i l,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => e2 i l]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_isKummerData_of_compatibleRoots (S : gaussFieldSetting p CC) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) :
    ∃ (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]), isKummerData S ε r κ := by
  obtain ⟨-, h2, h3, -⟩ := kummerDataExists_thm p CC S
  choose r hr using fun i => h2 (S.y i)
  choose κ hκ using fun i => h3 ε hε (S.y i) (gaussVariable_mem_FF S i) (gaussField_variable_ne_zero S i) (r i) (hr i)
  exact ⟨r, κ, hε, fun i => ⟨hr i, hκ i⟩⟩

theorem sum_eta_wedge_eq_zero (hEta : EtaFormProperties) (S : gaussFieldSetting p CC) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε)
    {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) {h : ℕ} (Q : Fin h → isometricAutFixing S.FF → ℤ_[p])
    (hQ : ∀ i, Hom S.FF (Q i)) (m : ℕ) (hm : 1 ≤ m) (ψ : Fin h → Fin h → ℤ_[p])
    (h3 : cupIsCoboundaryModPow S Q m ψ) (j j' : Fin S.g) :
    ∑ i, ∑ l, (if l < i then S.zp (ψ i l) * (eta S ε D (Q i) j * eta S ε D (Q l) j' -
      eta S ε D (Q i) j' * eta S ε D (Q l) j) else 0) = 0 := by
  obtain ⟨r, κ, hK⟩ := exists_isKummerData_of_compatibleRoots S hε
  have hE := (hEta p CC S ε r κ D hK hD).1
  choose f hf hlim using fun i => (hE (Q i) (hQ i)).1
  choose rf ka hk using hf
  have hdat : isKummerApproxData S ε Q f rf ka (fun _ _ => 0) :=
    ⟨fun i k => hk i k, fun _ _ => ⟨S.C'.zero_mem, by simp⟩⟩
  have hC := logDerivLimitTheoremOfKummerData_thm p CC S ε r κ D h Q f rf ka (fun _ _ => 0) hK hD hdat
  exact (hC.2 (fun i => eta S ε D (Q i)) (fun i j => hlim i j)).2.2.1 m hm ψ h3 j j'

theorem apply_zp_of_isRes (hR : RestrictionStatement) {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S)
    {res : isometricAutFixing A.H →* A.U} (hres : IsRes A res) (σ : isometricAutFixing A.H) (a : ℤ_[p]) :
    σ.1 (S.zp a) = S.zp a := by
  rw [(hR p CC S A).2.1 a, hres σ]
  exact congrArg A.io (padicAbsGalois_smul_algebraMap (p := p) _ (a : ℚ_[p]))

theorem zp_injective₂ (hR : RestrictionStatement) {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S) :
    Function.Injective S.zp := by
  intro a b hab
  rw [(hR p CC S A).2.1 a, (hR p CC S A).2.1 b] at hab
  have h1 := (algebraMap ℚ_[p] ℂ_[p]).injective (A.io.injective hab)
  exact Subtype.ext h1

theorem eta_geometricComponent_wedge_eq (hEta : EtaFormProperties) (hR : RestrictionStatement) (hA : AxFixedFieldsTwistedInvariants) (hDe : DescentTheorem)
    {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S) {res : isometricAutFixing A.H →* A.U} {ε : ℕ → CC}
    {D : Fin S.g → CC → CC} {h : ℕ} {ρ : Rep A.U h} {P : isometricAutFixing A.H → Fin h → ℤ_[p]}
    (hp3 : 3 ≤ p) (hres : IsRes A res) (hε : isCompatibleRootsOfUnity p ε) (hD : isLogDerivations S D)
    (hc : Coc A res ρ P) (hW : WedgeHyp A ρ P) (i i' : Fin h) (k l : Fin S.g) :
    eta S ε D (geometricComponent A P i) k * eta S ε D (geometricComponent A P i') l =
      eta S ε D (geometricComponent A P i) l * eta S ε D (geometricComponent A P i') k := by
  obtain ⟨hHom, heq, -, -⟩ := hDe p CC S A res ε D h ρ P hp3 hres hε hD hc
  obtain ⟨m, hm, hW⟩ := hW
  set la : Fin h → Fin S.g → CC := fun i => eta S ε D (geometricComponent A P i) with hla
  set Om : Fin h → Fin h → CC := fun a b => la a k * la b l - la a l * la b k with hOm
  have halt : ∀ a b, Om a b = -Om b a := fun a b => by simp only [hOm]; ring
  have hdiag : ∀ a, Om a a = 0 := fun a => by simp only [hOm]; ring
  have hM : ∀ ψ : Fin h → Fin h → ℤ_[p], cupIsCoboundaryModPow S (geometricComponent A P) m ψ →
      ∑ a, ∑ b, (if b < a then S.zp (ψ a b) * Om a b else 0) = 0 := fun ψ h3 =>
    sum_eta_wedge_eq_zero hEta S hε hD (geometricComponent A P) hHom m hm ψ h3 k l
  suffices hz : Om i i' = 0 by exact sub_eq_zero.1 hz
  rcases hW with hall | ⟨ω, hω, hωa, hωw, hψ⟩
  · have hlt : ∀ a b, b < a → Om a b = 0 := fun a b hab => by
      have e := hM (elementaryPadicMatrix a b) (hall _)
      rwa [sum_elementaryPadicMatrix_mul S a b hab] at e
    rcases lt_trichotomy i' i with h1 | h1 | h1
    · exact hlt _ _ h1
    · rw [h1]; exact hdiag i
    · rw [halt, hlt _ _ h1, neg_zero]
  · have hωd : ∀ a, ω a a = 0 := fun a => by
      have e := hωa a a
      have e2 : (2 : ℤ_[p]) * ω a a = 0 := by linear_combination e
      exact (mul_eq_zero.1 e2).resolve_left two_ne_zero
    have hinj := zp_injective₂ hR A
    obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.GaussFields.PadicLinearRelations.padicLineProportionality_thm.{0, 0} p CC S.zp hinj (Fin h × Fin h)
      (fun q => ω q.1 q.2) (fun q => Om q.1 q.2)
      (fun h0 => hω (funext fun a => funext fun b => congrFun h0 (a, b))) (fun ψ h0 => by
        rw [Fintype.sum_prod_type] at h0 ⊢
        rw [sum_mul_alternating_eq_sum_lt (fun a b => ψ (a, b)) ω hωa hωd] at h0
        have e := hM (fun a b => ψ (a, b) - ψ (b, a)) (hψ _ h0)
        rw [sum_mul_alternating_eq_sum_lt (fun a b => S.zp (ψ (a, b))) Om halt hdiag]
        simpa only [map_sub] using e)
    have hζ' : ∀ a b, Om a b = ζ * S.zp (ω a b) := fun a b => hζ (a, b)
    obtain ⟨a0, b0, hab⟩ : ∃ a b, ω a b ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hω (funext fun a => funext fun b => hn a b)
    have hz0 : ζ = 0 := by
      refine ((hA p CC S A res hp3 hres).2.2 ⊤ isOpen_univ).1 (-1) ζ (by norm_num) ?_
      intro σ _
      set χ : ℤ_[p]ˣ := inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) with hχ
      set R : Fin h → Fin h → ℤ_[p] := fun a b => ρ (res σ) (Pi.single b 1) a with hRd
      have e1 : ∑ a, ∑ b, S.zp (R a0 a) * S.zp (R b0 b) * σ.1 (Om a b) =
          S.zp χ * S.zp χ * Om a0 b0 := by
        have q1 := heq σ a0 k
        have q2 := heq σ a0 l
        have q3 := heq σ b0 k
        have q4 := heq σ b0 l
        have : S.zp χ * S.zp χ * Om a0 b0 =
            (S.zp χ * la a0 k) * (S.zp χ * la b0 l) - (S.zp χ * la a0 l) * (S.zp χ * la b0 k) := by
          simp only [hOm]; ring
        rw [this, ← q1, ← q2, ← q3, ← q4, Finset.sum_mul_sum, Finset.sum_mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hOm, map_sub, map_mul, hRd, hla]
        ring
      have e2 : ∑ a, ∑ b, S.zp (R a0 a) * S.zp (R b0 b) * σ.1 (Om a b) =
          σ.1 ζ * (S.zp χ * S.zp (ω a0 b0)) := by
        rw [← map_mul, ← hωw (res σ) a0 b0, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hζ', map_mul, apply_zp_of_isRes hR A hres, map_mul, map_mul]
        ring
      have hu : S.zp ((χ ^ (-1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) * S.zp χ = 1 := by
        rw [← map_mul, ← Units.val_mul, zpow_neg_one, inv_mul_cancel, Units.val_one, map_one]
      have hw0 : S.zp (ω a0 b0) ≠ 0 := fun h0 => hab (hinj (by rw [h0, map_zero]))
      have hx0 : S.zp χ ≠ 0 := right_ne_zero_of_mul_eq_one hu
      have e3 : σ.1 ζ = S.zp χ * ζ := by
        have e4 := e2.symm.trans e1
        rw [hζ'] at e4
        apply mul_right_cancel₀ (mul_ne_zero hx0 hw0)
        linear_combination e4
      rw [e3, ← mul_assoc, hu, one_mul]
    rw [hζ', hz0, zero_mul]

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
