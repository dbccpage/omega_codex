import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.PairingOrthogonality

noncomputable section

open Classical

namespace PadicSections.G.ThetaTranslationProjector

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws PadicSections.G.ThetaTranslationOperators PadicSections.G.WeilPairingOrthogonality

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}

theorem W_smul (m : ℕ) (A B : T.M) (a : Ω) (f : T.M → Ω) :
    W T m A B (a • f) = a • W T m A B f := by
  funext X; simp only [W, Pi.smul_apply, smul_eq_mul]; ring

theorem W_sum {ι : Type} (s : Finset ι) (m : ℕ) (A B : T.M) (F : ι → T.M → Ω) :
    W T m A B (∑ i ∈ s, F i) = ∑ i ∈ s, W T m A B (F i) := by
  funext X; simp only [W, Finset.sum_apply, Finset.sum_div]

theorem W_zero (m : ℕ) (A B : T.M) : W T m A B 0 = 0 := by
  funext X; simp [W]

variable (T) (m : ℕ) (A : T.M) (b : T.TorsionQuotient m → T.M) [Fintype (T.TorsionQuotient m)]

def P (x : T.TorsionQuotient m) (f : T.M → Ω) : T.M → Ω :=
  ∑ z, (((Fintype.card (T.TorsionQuotient m) : Ω) * T.ee m (b z) (b x))⁻¹) • W T m A (b z) f

variable {T m A b}

theorem P_lin (x : T.TorsionQuotient m) {ι : Type} [Fintype ι] (c : ι → Ω) (F : ι → T.M → Ω) :
    P T m A b x (∑ i, c i • F i) = ∑ i, c i • P T m A b x (F i) := by
  simp only [P, W_sum, W_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [smul_comm]

variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem P_eig (hT : T.IsThetaVariety p k h) (hE : E2 T m)
    (hb : ∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x)
    (f : T.M → Ω) (hWl : ∀ y ∈ T.Λ, W T m A y f = f) (x : T.TorsionQuotient m) {B : T.M} (hB : B ∈ T.TorsionPreimageSubgroup m) :
    W T m A B (P T m A b x f) = T.ee m B (b x) • P T m A b x f := by
  set z0 : T.TorsionQuotient m := QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup m)
  have hbx := lift_mem hb x
  have hyz : ∀ z, B + b z - b (z + z0) ∈ T.Λ := by
    intro z
    have h1 := lift_add hb z z0
    have h2 := lift_of hb hB
    have : B + b z - b (z + z0) = -(b (z + z0) - (b z + b z0)) - (b z0 - B) := by abel
    rw [this]; exact T.Λ.sub_mem (T.Λ.neg_mem h1) h2
  have hW : ∀ z, W T m A B (W T m A (b z) f) = W T m A (b (z + z0)) f := by
    intro z
    rw [← W_add hT m A hB (lift_mem hb z)]
    have e : B + b z = b (z + z0) + (B + b z - b (z + z0)) := by abel
    rw [e, W_add hT m A (lift_mem hb _) (mem_torsion_of_mem_lattice₂ (hyz z)), hWl _ (hyz z)]
  have hee : ∀ z, T.ee m (b (z + z0)) (b x) = T.ee m B (b x) * T.ee m (b z) (b x) := by
    intro z
    have hs : B + b z ∈ T.TorsionPreimageSubgroup m := (T.TorsionPreimageSubgroup m).add_mem hB (lift_mem hb z)
    rw [pairing_ee_eq_of_sub_mem_lattice_left hE (lift_mem hb _) hs hbx (by
      have := T.Λ.neg_mem (hyz z); rwa [neg_sub] at this), (hE.1 _ _ _ hB (lift_mem hb z) hbx).1]
  have hne : T.ee m B (b x) ≠ 0 := weilPairing_ne_zero₂ hE hB hbx
  simp only [P, W_sum, W_smul, hW, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight z0) _ _ (fun z => ?_)
  simp only [Equiv.coe_addRight, smul_smul, hee]
  congr 1
  have := weilPairing_ne_zero₂ hE (lift_mem hb z) hbx
  by_cases hN : (Fintype.card (T.TorsionQuotient m) : Ω) = 0
  · simp [hN]
  · field_simp

theorem P_sum (hT : T.IsThetaVariety p k h) (hE : E2 T m)
    (hb : ∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x)
    (hN : (Fintype.card (T.TorsionQuotient m) : Ω) ≠ 0)
    (f : T.M → Ω) (hWl : ∀ y ∈ T.Λ, W T m A y f = f) :
    ∑ x, P T m A b x f = f := by
  simp only [P]
  rw [Finset.sum_comm]
  have h0 : b 0 ∈ T.Λ := by
    have := lift_of hb (T.TorsionPreimageSubgroup m).zero_mem
    rw [sub_zero] at this
    convert this using 2
  have hc : ∀ z, ∑ x, (((Fintype.card (T.TorsionQuotient m) : Ω) * T.ee m (b z) (b x))⁻¹) • W T m A (b z) f
      = if z = 0 then f else 0 := by
    intro z
    rw [← Finset.sum_smul]
    have e1 : ∀ x, ((Fintype.card (T.TorsionQuotient m) : Ω) * T.ee m (b z) (b x))⁻¹ =
        (Fintype.card (T.TorsionQuotient m) : Ω)⁻¹ * T.ee m (b x) (b z) := by
      intro x
      have := pairing_ee_mul_swap_eq_one hE (lift_mem hb z) (lift_mem hb x)
      rw [mul_inv, eq_inv_of_mul_eq_one_right this]
    simp only [e1]
    rw [← Finset.mul_sum, orth hE hb (lift_mem hb z)]
    split_ifs with h1 h2 h2
    · subst h2; rw [inv_mul_cancel₀ hN, one_smul, hWl _ h0]
    · exact absurd (lift_inj hb (by simpa using T.Λ.sub_mem h1 h0)) h2
    · subst h2; exact absurd h0 h1
    · simp
  rw [Finset.sum_congr rfl (fun z _ => hc z)]
  simp

theorem P_g (hT : T.IsThetaVariety p k h) (hE : E2 T m)
    (hb : ∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x)
    (hN : (Fintype.card (T.TorsionQuotient m) : Ω) ≠ 0) (x x' : T.TorsionQuotient m) :
    P T m A b x (g m A (b x')) = if x' = x then g m A (b x) else 0 := by
  simp only [P]
  rw [Finset.sum_congr rfl (fun z _ => by rw [W_g hT m A (lift_mem hb z) (lift_mem hb x'),
    smul_smul])]
  rw [← Finset.sum_smul]
  have hD : b x' - b x ∈ T.TorsionPreimageSubgroup m := (T.TorsionPreimageSubgroup m).sub_mem (lift_mem hb x') (lift_mem hb x)
  have e1 : ∀ z, ((Fintype.card (T.TorsionQuotient m) : Ω) * T.ee m (b z) (b x))⁻¹ * T.ee m (b z) (b x')
      = (Fintype.card (T.TorsionQuotient m) : Ω)⁻¹ * T.ee m (b z) (b x' - b x) := by
    intro z
    have e : b x' = b x + (b x' - b x) := by abel
    have hne := weilPairing_ne_zero₂ hE (lift_mem hb z) (lift_mem hb x)
    conv_lhs => rw [e, (hE.1 _ _ _ (lift_mem hb x) hD (lift_mem hb z)).2]
    field_simp
  simp only [e1]
  rw [← Finset.mul_sum, orth hE hb hD]
  split_ifs with h1 h2 h2
  · subst h2; rw [inv_mul_cancel₀ hN, one_smul]
  · exact absurd (lift_inj hb h1) h2
  · subst h2; simp at h1
  · simp

end PadicSections.G.ThetaTranslationProjector
