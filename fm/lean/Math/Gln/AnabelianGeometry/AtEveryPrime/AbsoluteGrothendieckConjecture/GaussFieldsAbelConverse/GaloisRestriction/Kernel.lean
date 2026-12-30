import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.Kernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {S : gaussFieldSetting p CC}

theorem re_ker_one_atEveryPrime (hK : HiggsFieldZeroKillsInertia) (hR : RestrictionStatement) (hD : DescentTheoremAtEveryPrime) (A : GaussFieldArithmeticForm S)
    (res : isometricAutFixing A.H →* A.U) (ε : ℕ → CC) (D : Fin S.g → CC → CC) (h : ℕ) (ρ : Rep A.U h)
    (P : isometricAutFixing A.H → Fin h → ℤ_[p]) (hp : 2 ≤ p) (hres : IsRes A res) (hε : isCompatibleRootsOfUnity p ε)
    (hDD : isLogDerivations S D) (hρc : ∀ a : Fin h → ℤ_[p], Continuous fun u : A.U => ρ u a)
    (hcl : Clean ρ) (hP : Coc A res ρ P)
    (heta : ∀ i k, eta S ε D (geometricComponent A P i) k = 0) (τ : isometricAutFixing S.FF) : P (inc A τ) = 0 := by
  obtain ⟨hst, hk, -, -, -, W, hWf, hW⟩ := (hR p CC S A).2.2.2.2 res hres
  have hHom := (hD p CC S A res ε D h ρ P hp hres hε hDD hP).1
  have hin : ∀ γ : isometricAutFixing S.FF, Inert γ.1 → P (inc A γ) = 0 := by
    intro γ hγ
    funext i
    exact hK p CC S ε D (geometricComponent A P i) hε hDD (hHom i) (fun k => heta i k) γ hγ
  have hinv : ∀ s : isometricAutFixing A.H, Inert s.1 → ρ (res s) (P (inc A τ)) = P (inc A τ) := by
    intro s hs
    have hfix : ∀ a ∈ S.FF, (s * inc A τ * s⁻¹).1 a = a := by
      intro a ha
      have h1 : (s⁻¹).1 a ∈ S.FF := hst s⁻¹ a ha
      change s.1 (τ.1 ((s⁻¹).1 a)) = a
      rw [isometricAutFixing_fix τ h1, ← isometricAutFixing_mul_apply, mul_inv_cancel]
      rfl
    let c : isometricAutFixing S.FF := ⟨(s * inc A τ * s⁻¹).1, (s * inc A τ * s⁻¹).2.1, hfix⟩
    have hc : inc A c = s * inc A τ * s⁻¹ := Subtype.ext rfl
    have hγ : Inert (c * τ⁻¹).1 := re_inert_comm s.1 τ.1 s.2.1 τ.2.1 hs
    have hsplit : inc A c = inc A (c * τ⁻¹) * inc A τ := Subtype.ext (by
      change c.1 = (c * τ⁻¹ * τ).1
      rw [inv_mul_cancel_right])
    have hr1 : res (inc A (c * τ⁻¹)) = 1 := (hk _).2 (fun a ha => isometricAutFixing_fix (c * τ⁻¹) ha)
    have hadd : P (inc A c) = P (inc A τ) := by
      rw [hsplit, hP.1, hin _ hγ, zero_add, hr1, map_one]
      rfl
    rw [← re_conj hP hk s (inc A τ) (fun a ha => isometricAutFixing_fix τ ha), ← hc, hadd]
  set v := P (inc A τ) with hv
  let St : Subgroup A.U := Subgroup.comap ρ (MulAction.stabilizer _ v)
  have hmemSt : ∀ u : A.U, u ∈ St ↔ ρ u v = v := fun u => Iff.rfl
  have hWSt : W ≤ St := by
    intro u hu
    obtain ⟨σ, hσ, rfl⟩ := hW u hu
    exact (hmemSt _).2 (hinv σ hσ)
  haveI : St.FiniteIndex := Subgroup.finiteIndex_of_le hWSt
  have hclosed : IsClosed (St : Set A.U) := by
    have e : (St : Set A.U) = {u | ρ u v = v} := Set.ext hmemSt
    rw [e]
    exact isClosed_eq (hρc v) continuous_const
  have hopen : IsOpen (St : Set A.U) := Subgroup.isOpen_of_isClosed_of_finiteIndex St hclosed
  let V : Subgroup (padicInertiaSubgroup p) := St.map A.U.subtype
  have hVo : IsOpen (V : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_map, Subgroup.coe_subtype]
    exact A.U_open.isOpenMap_subtype_val _ hopen
  apply hcl V hVo v
  intro u hu
  obtain ⟨u', hu', he⟩ := Subgroup.mem_map.1 hu
  have hu'u : u' = u := Subtype.ext he
  rw [← hu'u]
  exact (hmemSt u').1 hu'

end

theorem re_ker_atEveryPrime (hK : HiggsFieldZeroKillsInertia) (hR : RestrictionStatement) (hD : DescentTheoremAtEveryPrime) : EigenvectorSumsEqKernelAtEveryPrime := by
  intro p _ CC _ _ _ _ _ S A res ε D h ρ P hp hres hε hDD hρc hcl hP
  refine ⟨re_ker_one_atEveryPrime hK hR hD A res ε D h ρ P hp hres hε hDD hρc hcl hP, ?_⟩
  intro n e w up hw hup hnz hwe τ
  apply re_ker_one_atEveryPrime hK hR hD A res ε D h ρ P hp hres hε hDD hρc hcl hP _ τ
  have hwt := (hD p CC S A res ε D h ρ P hp hres hε hDD hP).2.2.2
  intro i k
  have hz := re_lin (ι := Fin n ⊕ Fin e) A.io (Sum.elim w up)
    (fun v hv => hnz v (fun a => hv (Sum.inl a)) (fun l => hv (Sum.inr l)))
    (fun i => eta S ε D (geometricComponent A P i) k) (by
      intro j
      cases j with
      | inl a => exact hwe a k
      | inr l => exact hwt 0 (up l) zero_ne_one (hup l) k)
  exact congrFun hz i

end AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

end
