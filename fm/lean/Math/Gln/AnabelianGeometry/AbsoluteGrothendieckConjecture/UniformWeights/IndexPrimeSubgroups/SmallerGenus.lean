import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.QuotientFactorization

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isPGroup_multiplicative_zmod₁₀ : IsPGroup p (Multiplicative (ZMod p)) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  apply IsPGroup.of_card (n := 1)
  rw [pow_one]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)

theorem co_comm_rel {g : ℕ} (α β : Fin g → Multiplicative (ZMod p)) :
    (List.ofFn fun i : Fin g => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1 := by
  have : ∀ i, α i * β i * (α i)⁻¹ * (β i)⁻¹ = 1 := fun i => by
    rw [mul_right_comm (α i), mul_inv_cancel, one_mul, mul_inv_cancel]
  simp [this]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

theorem co_chi {g h : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hS : SurfSys p ⊤ g a b) {N : Subgroup F}
    (hQ : IsProPSurfaceQuotient p ⊤ N h) (hgh : h < g) :
    ∃ t : (⊤ : Subgroup F) →* Multiplicative (ZMod p), IsLocallyConstant t ∧
      ∃ y : (⊤ : Subgroup F), (y : F) ∈ N ∧ t y ≠ 1 := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_contra hc
  push_neg at hc
  obtain ⟨Γ, _, _, _, _, _, _, π, a', b', hQ', hSr⟩ := hQ
  have hV : IsOpen ((⊤ : Subgroup F) : Set F) := by rw [Subgroup.coe_top]; exact isOpen_univ
  let P := Multiplicative (ZMod p)
  let tv : (Fin g → ZMod p) × (Fin g → ZMod p) → ((⊤ : Subgroup F) →* P) := fun v =>
    Classical.choose (hS.2.2 P (isPGroup_multiplicative_zmod₁₀ p) (fun i => Multiplicative.ofAdd (v.1 i))
      (fun i => Multiplicative.ofAdd (v.2 i)) (co_comm_rel p _ _))
  have htv : ∀ v, IsLocallyConstant (tv v) ∧ (∀ i, tv v (a i) = Multiplicative.ofAdd (v.1 i)) ∧
      ∀ i, tv v (b i) = Multiplicative.ofAdd (v.2 i) := fun v =>
    (Classical.choose_spec (hS.2.2 P (isPGroup_multiplicative_zmod₁₀ p) (fun i => Multiplicative.ofAdd (v.1 i))
      (fun i => Multiplicative.ofAdd (v.2 i)) (co_comm_rel p _ _))).1
  have hfac : ∀ v, ∃ t' : (⊤ : Subgroup Γ) →* P, IsLocallyConstant t' ∧
      ∀ w : (⊤ : Subgroup F), t' ⟨π w, trivial⟩ = tv v w := fun v =>
    co_fac hV hQ' (tv v) (htv v).1 (fun w hw => hc _ (htv v).1 w hw)
  let T : (Fin g → ZMod p) × (Fin g → ZMod p) → ((⊤ : Subgroup Γ) →* P) := fun v => Classical.choose (hfac v)
  have hT : ∀ v, IsLocallyConstant (T v) ∧ ∀ w : (⊤ : Subgroup F), T v ⟨π w, trivial⟩ = tv v w :=
    fun v => Classical.choose_spec (hfac v)
  let Φ : (Fin g → ZMod p) × (Fin g → ZMod p) → (Fin h → ZMod p) × (Fin h → ZMod p) := fun v =>
    (fun i => Multiplicative.toAdd (T v (a' i)), fun i => Multiplicative.toAdd (T v (b' i)))
  have hinj : Function.Injective Φ := by
    intro v w hvw
    have h1 : ∀ i, T v (a' i) = T w (a' i) := fun i => congrFun (congrArg Prod.fst hvw) i
    have h2 : ∀ i, T v (b' i) = T w (b' i) := fun i => congrFun (congrArg Prod.snd hvw) i
    have hTT : T v = T w :=
      (hSr.2 P (isPGroup_multiplicative_zmod₁₀ p) (fun i => T v (a' i)) (fun i => T v (b' i)) (co_comm_rel p _ _)).unique
        ⟨(hT v).1, fun _ => rfl, fun _ => rfl⟩ ⟨(hT w).1, fun i => (h1 i).symm, fun i => (h2 i).symm⟩
    have ha : ∀ i, v.1 i = w.1 i := fun i => by
      have := (hT v).2 (a i)
      rw [hTT, (hT w).2, (htv v).2.1, (htv w).2.1] at this
      exact (Multiplicative.ofAdd.injective this).symm
    have hb : ∀ i, v.2 i = w.2 i := fun i => by
      have := (hT v).2 (b i)
      rw [hTT, (hT w).2, (htv v).2.2, (htv w).2.2] at this
      exact (Multiplicative.ofAdd.injective this).symm
    exact Prod.ext (funext ha) (funext hb)
  have hle := Fintype.card_le_of_injective Φ hinj
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have : p ^ g ≤ p ^ h := Nat.mul_self_le_mul_self_iff.1 hle
  have := (Nat.pow_le_pow_iff_right hp).1 this
  omega

end

end
end AbsoluteGrothendieck.UniformWeights.Core
