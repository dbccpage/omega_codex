import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.DualSelmerInclusion
set_option autoImplicit false
open scoped Matrix Classical Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointSelmerVanishing
variable {p : ℕ} [Fact p.Prime]

theorem count_low {X : Type} [AddCommGroup X] (Sz : Set X) (hfin : Sz.Finite) (z : X) (B : AddSubgroup X)
    (M : ℕ) (hS : Sz.ncard < (M + 1) * Nat.card B) (hmem : ∀ j : ℕ, j ≤ M → ∀ b ∈ B, j • z + b ∈ Sz) :
    ∃ j, 1 ≤ j ∧ j ≤ M ∧ j • z ∈ B := by
  by_contra hne
  push Not at hne
  have := hfin.to_subtype
  let f : Fin (M + 1) × B → Sz := fun jb => ⟨(jb.1 : ℕ) • z + jb.2, hmem _ (Nat.lt_succ_iff.1 jb.1.2) _ jb.2.2⟩
  have hf : Function.Injective f := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ h
    have h' : (j : ℕ) • z + b = (j' : ℕ) • z + b' := congrArg Subtype.val h
    have key : ∀ (a a' : Fin (M + 1)) (c c' : B), (a : ℕ) ≤ a' → (a : ℕ) • z + c = (a' : ℕ) • z + c' →
        a = a' ∧ c = c' := by
      intro a a' c c' hle e
      have hz : ((a' : ℕ) - a) • z ∈ B := by
        have : ((a' : ℕ) - a) • z = (c : X) - c' := by
          have e2 : (a' : ℕ) • z = ((a' : ℕ) - a) • z + (a : ℕ) • z := by
            rw [← add_nsmul, Nat.sub_add_cancel hle]
          rw [e2] at e
          calc ((a' : ℕ) - a) • z = (((a' : ℕ) - a) • z + (a : ℕ) • z + c') - (a : ℕ) • z - c' := by abel
            _ = ((a : ℕ) • z + c) - (a : ℕ) • z - c' := by rw [← e]
            _ = (c : X) - c' := by abel
        rw [this]; exact B.sub_mem c.2 c'.2
      by_cases hjj : (a : ℕ) = a'
      · have ha : a = a' := Fin.ext hjj
        subst ha
        exact ⟨rfl, Subtype.ext (add_left_cancel e)⟩
      · exact absurd hz (hne _ (by omega) (by have := a'.2; omega))
    rcases le_total (j : ℕ) j' with hle | hle
    · obtain ⟨h1, h2⟩ := key j j' b b' hle h'
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := key j' j b' b hle h'.symm
      rw [h1, h2]
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (M + 1)), Fintype.card_fin,
    Nat.card_coe_set_eq] at this
  omega

theorem card_ker_mul {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite A] (f : A →+ B) :
    Nat.card A = Nat.card f.ker * Nat.card f.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]

theorem card_tors (E : Cf p) (m ν : ℕ) (hνm : ν ≤ m) [Finite (IntegersModPrimePow₃ E m)] [Finite (IntegersModPrimePow₃ E ν)] :
    Nat.card {x : Mx E m // (p : IntegersModPrimePow₃ E m) ^ ν • x = 0} ≤ Nat.card (Mx E ν) := by
  have hle : Ideal.span {(p : OE E) ^ m} ≤ Ideal.span {(p : OE E) ^ ν} := by
    rw [Ideal.span_singleton_le_span_singleton]; exact pow_dvd_pow _ hνm
  let φ : Mx E m →+ Mx E m := DistribMulAction.toAddMonoidHom _ ((p : IntegersModPrimePow₃ E m) ^ ν)
  let ψ : Mx E m →+ Mx E ν := (Ideal.Quotient.factor hle).toAddMonoidHom.mapMatrix
  have hsub : ψ.ker ≤ φ.range := by
    intro x hx
    have hx : ∀ i j, Ideal.Quotient.factor hle (x i j) = 0 := fun i j =>
      congrFun (congrFun (congrArg (fun M : Mx E ν => (M : Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ E ν))) hx) i) j
    have : ∀ i j, ∃ b : IntegersModPrimePow₃ E m, x i j = (p : IntegersModPrimePow₃ E m) ^ ν * b := fun i j => by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x i j)
      have h0 := hx i j
      rw [← ha, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
      obtain ⟨b, rfl⟩ := h0
      exact ⟨Ideal.Quotient.mk _ b, by rw [← ha]; simp [map_mul, map_pow]⟩
    choose y hy using this
    exact ⟨fun i j => y i j, by ext i j; rw [hy]; rfl⟩
  have e1 := card_ker_mul φ
  have e2 := card_ker_mul ψ
  have h3 : Nat.card ψ.ker ≤ Nat.card φ.range := Nat.card_mono (Set.toFinite _) hsub
  have h4 : Nat.card ψ.range ≤ Nat.card (Mx E ν) := Nat.card_mono (Set.toFinite _) (Set.subset_univ _) |>.trans_eq
    (Nat.card_univ)
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  have h5 : Nat.card {x : Mx E m // (p : IntegersModPrimePow₃ E m) ^ ν • x = 0} = Nat.card φ.ker := rfl
  rw [h5]
  have : Nat.card φ.ker * Nat.card φ.range ≤ Nat.card (Mx E ν) * Nat.card φ.range := by
    rw [← e1, e2]; calc _ ≤ Nat.card φ.range * Nat.card ψ.range := Nat.mul_le_mul_right _ h3
      _ ≤ Nat.card φ.range * Nat.card (Mx E ν) := Nat.mul_le_mul_left _ h4
      _ = _ := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right this hpos

end ArtinGaloisProofs.AdjointSelmerVanishing
