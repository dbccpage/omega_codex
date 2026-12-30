import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockRegularity.ObstructionClass
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockRegularity.Pushout
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockRegularity.CharacterLifts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DecompositionCharacterLifts
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Function ArtinAllFields ArtinAllFields.Gal
open scoped Topology
variable {p : ℕ} [Fact p.Prime] {EE : ImagQuad p} {F : Fld EE} {v : F.Prime} {N : ℕ} {A : Type} [CommRing A] {V Q : Ideal A}


def supportedIdealMatrices (V : Ideal A) (T : Fin N → Fin N → Prop) : Submodule A (Matrix (Fin N) (Fin N) A) where
  carrier := {X | ∀ i k, X i k ∈ V ∧ (¬T i k → X i k = 0)}
  zero_mem' := fun _ _ => ⟨V.zero_mem, fun _ => rfl⟩
  add_mem' := fun hx hy i k => ⟨V.add_mem (hx i k).1 (hy i k).1, fun h => by simp [(hx i k).2 h, (hy i k).2 h]⟩
  smul_mem' := fun a X hx i k => ⟨V.mul_mem_left a (hx i k).1, fun h => by simp [(hx i k).2 h]⟩

theorem mem_supportedIdealMatrices {T : Fin N → Fin N → Prop} {X : Matrix (Fin N) (Fin N) A} : X ∈ supportedIdealMatrices V T ↔ ∀ i k, X i k ∈ V ∧ (¬T i k → X i k = 0) := Iff.rfl

structure Supp (N : ℕ) where
  S : Fin N → Fin N → Prop
  T : Fin N → Fin N → Prop
  refl : ∀ i, S i i
  sub : ∀ i k, T i k → S i k
  trans : ∀ i j k, S i j → S j k → S i k
  left : ∀ i j k, S i j → T j k → T i k
  right : ∀ i j k, T i j → S j k → T i k

theorem mul_mem_supportedIdealMatrices_left {Z : Supp N} {X Y : Matrix (Fin N) (Fin N) A} (hX : ∀ i k, ¬Z.S i k → X i k = 0) (hY : Y ∈ supportedIdealMatrices V Z.T) :
    X * Y ∈ supportedIdealMatrices V Z.T := fun i k => by
  refine ⟨by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun j _ => V.mul_mem_left _ (hY j k).1, fun h => ?_⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases a : Z.S i j
  · rw [(hY j k).2 fun b => h (Z.left i j k a b), mul_zero]
  · rw [hX i j a, zero_mul]

theorem mul_mem_supportedIdealMatrices_right {Z : Supp N} {X Y : Matrix (Fin N) (Fin N) A} (hX : X ∈ supportedIdealMatrices V Z.T) (hY : ∀ i k, ¬Z.S i k → Y i k = 0) :
    X * Y ∈ supportedIdealMatrices V Z.T := fun i k => by
  refine ⟨by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun j _ => V.mul_mem_right _ (hX i j).1, fun h => ?_⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases a : Z.S j k
  · rw [(hX i j).2 fun b => h (Z.right i j k b a), zero_mul]
  · rw [hY j k a, mul_zero]

structure Lift (v : F.Prime) (Z : Supp N) (V : Ideal A) where
  s : Dec v → Matrix (Fin N) (Fin N) A
  supp : ∀ g i k, ¬Z.S i k → s g i k = 0
  defect : ∀ a b, s a * s b - s (a * b) ∈ supportedIdealMatrices V Z.T
  one : s 1 - 1 ∈ supportedIdealMatrices V (fun _ _ => True)
  lc : IsLocallyConstant s

variable {Z : Supp N}

theorem mul_eq_zero_of_mem_supportedIdealMatrices (V2 : ∀ a ∈ V, ∀ b ∈ V, a * b = 0) {T T' : Fin N → Fin N → Prop} {X Y : Matrix (Fin N) (Fin N) A}
    (hX : X ∈ supportedIdealMatrices V T) (hY : Y ∈ supportedIdealMatrices V T') : X * Y = 0 := by
  ext i k
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ => V2 _ (hX i j).1 _ (hY j k).1

namespace Lift
variable (L : Lift v Z V) (V2 : ∀ a ∈ V, ∀ b ∈ V, a * b = 0)
include V2

theorem mul_inv {X : Matrix (Fin N) (Fin N) A} (hX : X ∈ supportedIdealMatrices V Z.T) (a b : Dec v) : X * (L.s a * L.s b) = X * L.s (a * b) := by
  rw [← sub_eq_zero, ← mul_sub]; exact mul_eq_zero_of_mem_supportedIdealMatrices V2 hX (L.defect a b)

theorem inv_mul {X : Matrix (Fin N) (Fin N) A} (hX : X ∈ supportedIdealMatrices V Z.T) (a b : Dec v) : L.s a * L.s b * X = L.s (a * b) * X := by
  rw [← sub_eq_zero, ← sub_mul]; exact mul_eq_zero_of_mem_supportedIdealMatrices V2 (L.defect a b) hX

theorem mul_one' {X : Matrix (Fin N) (Fin N) A} (hX : X ∈ supportedIdealMatrices V Z.T) : X * L.s 1 = X ∧ L.s 1 * X = X :=
  ⟨by rw [← sub_eq_zero]; nth_rw 2 [← mul_one X]; rw [← mul_sub]; exact mul_eq_zero_of_mem_supportedIdealMatrices V2 hX L.one,
   by rw [← sub_eq_zero]; nth_rw 2 [← one_mul X]; rw [← sub_mul]; exact mul_eq_zero_of_mem_supportedIdealMatrices V2 L.one hX⟩

def ad : Dec v →* Module.End A (supportedIdealMatrices V Z.T) where
  toFun g :=
    { toFun := fun X => ⟨L.s g * X.1 * L.s g⁻¹, mul_mem_supportedIdealMatrices_right (mul_mem_supportedIdealMatrices_left (L.supp g) X.2) (L.supp g⁻¹)⟩
      map_add' := fun X Y => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun a X => Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun X => Subtype.ext (by
    change L.s 1 * X.1 * L.s 1⁻¹ = X.1
    rw [inv_one, (L.mul_one' V2 X.2).2, (L.mul_one' V2 X.2).1])
  map_mul' a b := LinearMap.ext fun X => Subtype.ext (by
    change L.s (a * b) * X.1 * L.s (a * b)⁻¹ = L.s a * (L.s b * X.1 * L.s b⁻¹) * L.s a⁻¹
    rw [mul_inv_rev, ← L.inv_mul V2 X.2 a b,
      ← L.mul_inv V2 (mul_mem_supportedIdealMatrices_left (fun i k h => by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun j _ => by
          by_cases c : Z.S i j
          · rw [L.supp b j k fun d => h (Z.trans i j k c d), mul_zero]
          · rw [L.supp a i j c, zero_mul]) X.2) b⁻¹ a⁻¹]
    noncomm_ring)

@[simp] theorem ad_apply (g : Dec v) (X : supportedIdealMatrices V Z.T) : ((L.ad V2 g X : supportedIdealMatrices V Z.T) : Matrix (Fin N) (Fin N) A) = L.s g * X.1 * L.s g⁻¹ := rfl

theorem lc_ad : IsLocallyConstant (L.ad V2) := by
  have h : IsLocallyConstant fun g => (L.s g, L.s g⁻¹) := L.lc.prodMk (L.lc.comp_continuous continuous_inv)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => (h.eventually_eq g).mono fun g' e => LinearMap.ext fun X => Subtype.ext ?_
  simp only [Prod.mk.injEq] at e
  simp [ad_apply, e.1, e.2]

def κ (a b : Dec v) : supportedIdealMatrices V Z.T := ⟨(L.s a * L.s b - L.s (a * b)) * L.s (a * b)⁻¹, mul_mem_supportedIdealMatrices_right (L.defect a b) (L.supp _)⟩

theorem cocycle (a b c : Dec v) : L.ad V2 a (L.κ b c) - L.κ (a * b) c + L.κ a (b * c) - L.κ a b = 0 := by
  apply Subtype.ext
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_zero, ad_apply, κ]
  have x1 := mul_mem_supportedIdealMatrices_left (L.supp a) (L.defect b c)
  have e1 : L.s a * ((L.s b * L.s c - L.s (b * c)) * L.s (b * c)⁻¹) * L.s a⁻¹
      = L.s a * (L.s b * L.s c - L.s (b * c)) * L.s (a * b * c)⁻¹ := by
    rw [show L.s a * ((L.s b * L.s c - L.s (b * c)) * L.s (b * c)⁻¹) * L.s a⁻¹
        = L.s a * (L.s b * L.s c - L.s (b * c)) * (L.s (b * c)⁻¹ * L.s a⁻¹) by noncomm_ring,
      L.mul_inv V2 x1, ← mul_inv_rev, mul_assoc a b c]
  have e2 : (L.s a * L.s b - L.s (a * b)) * L.s (a * b)⁻¹ = (L.s a * L.s b - L.s (a * b)) * L.s c * L.s (a * b * c)⁻¹ := by
    rw [mul_assoc _ (L.s c), L.mul_inv V2 (L.defect a b), mul_inv_rev (a * b) c, mul_inv_cancel_left]
  rw [e1, e2, mul_assoc a b c]
  noncomm_ring

end Lift

variable {u : A} {E : Type} [CommRing E] (P : Push V u E)

open Classical in
def Push.j' (a : A) : E := if h : a ∈ V then P.j ⟨a, h⟩ else 0

theorem Push.j'_eq {a : A} (h : a ∈ V) : P.j' a = P.j ⟨a, h⟩ := dif_pos h

def Push.J {T : Fin N → Fin N → Prop} : supportedIdealMatrices V T →+ Matrix (Fin N) (Fin N) E where
  toFun X := .of fun i k => P.j ⟨X.1 i k, (X.2 i k).1⟩
  map_zero' := by ext i k; exact P.j.map_zero
  map_add' X Y := by
    ext i k
    exact P.j.map_add ⟨_, (X.2 i k).1⟩ ⟨_, (Y.2 i k).1⟩

theorem Push.J_mul {X : supportedIdealMatrices V Z.T} {Y : Matrix (Fin N) (Fin N) A} (hY : ∀ i k, ¬Z.S i k → Y i k = 0) :
    P.J X * Y.map P.ι = P.J (⟨X.1 * Y, mul_mem_supportedIdealMatrices_right X.2 hY⟩ : supportedIdealMatrices V Z.T) := by
  ext i k
  refine (Matrix.mul_apply).trans ?_
  change ∑ j, P.j ⟨X.1 i j, (X.2 i j).1⟩ * P.ι (Y j k) = P.j ⟨(X.1 * Y) i k, _⟩
  rw [show (⟨(X.1 * Y) i k, (mul_mem_supportedIdealMatrices_right X.2 hY i k).1⟩ : V) = ∑ j, Y j k • (⟨X.1 i j, (X.2 i j).1⟩ : V) from
    Subtype.ext (by simp [Matrix.mul_apply, mul_comm]), map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [P.j_smul, mul_comm]

theorem Push.mul_J {X : Matrix (Fin N) (Fin N) A} {Y : supportedIdealMatrices V Z.T} (hX : ∀ i k, ¬Z.S i k → X i k = 0) :
    X.map P.ι * P.J Y = P.J (⟨X * Y.1, mul_mem_supportedIdealMatrices_left hX Y.2⟩ : supportedIdealMatrices V Z.T) := by
  ext i k
  refine (Matrix.mul_apply).trans ?_
  change ∑ j, P.ι (X i j) * P.j ⟨Y.1 j k, (Y.2 j k).1⟩ = P.j ⟨(X * Y.1) i k, _⟩
  rw [show (⟨(X * Y.1) i k, (mul_mem_supportedIdealMatrices_left hX Y.2 i k).1⟩ : V) = ∑ j, X i j • (⟨Y.1 j k, (Y.2 j k).1⟩ : V) from
    Subtype.ext (by simp [Matrix.mul_apply]), map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [P.j_smul]

theorem Push.J_J (X Y : supportedIdealMatrices V Z.T) : P.J X * P.J Y = 0 := by
  ext i k
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ => P.j_mul _ _

theorem Push.ι_J (X : supportedIdealMatrices V Z.T) : X.1.map P.ι = P.J (u • X) := by
  ext i k
  exact P.ι_V ⟨_, (X.2 i k).1⟩

theorem exists_corrected (V2 : ∀ a ∈ V, ∀ b ∈ V, a * b = 0) (L : Lift v Z V) (hp : IsTorsionKilledByPow p (supportedIdealMatrices V Z.T))
    (rel : ∀ m : supportedIdealMatrices V Z.T, u • m ∈ Submodule.span A {x | ∃ (g : Dec v) (m' : supportedIdealMatrices V Z.T), x = L.ad V2 g m' - pmul ((eps p g.1.1 : ℤ_[p]ˣ) : ℤ_[p]) m'}) :
    ∃ c : Dec v → Matrix (Fin N) (Fin N) E, IsLocallyConstant c ∧ (∀ a b, c (a * b) = c a * c b) ∧
      (∀ g i k, ¬Z.S i k → c g i k = 0) ∧ (∀ g i, ¬Z.T i i → c g i i = P.ι (L.s g i i)) ∧
      ∀ g i k, P.res (c g i k) = Ideal.Quotient.mk V (L.s g i k) := by
  have sκ : IsLocallyConstant (uncurry (L.κ)) := by
    have h : IsLocallyConstant fun ab : Dec v × Dec v => ((L.s ab.1, L.s ab.2), (L.s (ab.1 * ab.2), L.s (ab.1 * ab.2)⁻¹)) :=
      ((L.lc.comp_continuous continuous_fst).prodMk (L.lc.comp_continuous continuous_snd)).prodMk
        ((L.lc.comp_continuous continuous_mul).prodMk (L.lc.comp_continuous continuous_mul.inv))
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => (h.eventually_eq g).mono fun g' e => Subtype.ext ?_
    simp only [Prod.mk.injEq] at e
    simp [uncurry, Lift.κ, e.1.1, e.1.2, e.2.1, e.2.2, -mul_inv_rev]
  obtain ⟨β, sβ, hβ⟩ := exists_smul_cocycle_eq_coboundary v hp (L.ad V2) (L.lc_ad V2) u rel L.κ sκ fun a b c => (sub_eq_zero.1 (Eq.trans (by abel) (L.cocycle V2 a b c))).symm
  let γ (g : Dec v) : supportedIdealMatrices V Z.T := ⟨(-(β g)).1 * L.s g, mul_mem_supportedIdealMatrices_right (-(β g)).2 (L.supp g)⟩
  classical
  refine ⟨fun g => (L.s g).map P.ι + P.J (γ g), ?_, fun a b => ?_, fun g i k h => ?_, fun g i h => ?_, fun g i k => ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ((L.lc.prodMk sβ).eventually_eq g).mono fun g' e => ?_
    simp only [Prod.mk.injEq] at e
    simp [γ, e.1, e.2]
  · have d := P.ι_J (⟨L.s a * L.s b - L.s (a * b), L.defect a b⟩ : supportedIdealMatrices V Z.T)
    simp only [Matrix.map_sub _ (map_sub P.ι), Matrix.map_mul, sub_eq_iff_eq_add] at d
    rw [add_mul, mul_add, mul_add, P.J_J, d, P.mul_J (L.supp a), P.J_mul (L.supp b), add_zero]
    have hb := congrArg (fun X : supportedIdealMatrices V Z.T => X.1 * L.s (a * b)) (hβ a b)
    simp only [Submodule.coe_smul, Submodule.coe_add, Submodule.coe_sub, Lift.ad_apply, Lift.κ, add_mul, sub_mul, Matrix.smul_mul] at hb
    have k1 : (L.s a * L.s b - L.s (a * b)) * L.s (a * b)⁻¹ * L.s (a * b) = L.s a * L.s b - L.s (a * b) := by
      rw [mul_assoc, L.mul_inv V2 (L.defect a b), inv_mul_cancel, (L.mul_one' V2 (L.defect a b)).1]
    have k2 : L.s a * (β b).1 * L.s a⁻¹ * L.s (a * b) = L.s a * (β b).1 * L.s b := by
      rw [mul_assoc, L.mul_inv V2 (mul_mem_supportedIdealMatrices_left (L.supp a) (β b).2), inv_mul_cancel_left]
    have k3 : (β a).1 * L.s (a * b) = (β a).1 * L.s a * L.s b := by rw [mul_assoc, L.mul_inv V2 (β a).2]
    rw [sub_mul] at k1
    rw [k2, k3, ← sub_mul, k1] at hb
    rw [add_comm (P.J _) ((L.s (a * b)).map P.ι), add_assoc, add_assoc, ← map_add, ← map_add]
    change (L.s (a * b)).map P.ι + P.J (γ (a * b)) = _
    congr 2
    apply Subtype.ext
    simp only [γ, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_neg, neg_mul, mul_neg, ← mul_assoc]
    rw [hb]
    abel
  · change P.ι (L.s g i k) + P.j _ = 0
    rw [L.supp g i k h, map_zero, zero_add, show (⟨(γ g).1 i k, ((γ g).2 i k).1⟩ : V) = 0 from
      Subtype.ext ((γ g).2 i k |>.2 fun t => h (Z.sub i k t)), map_zero]
  · change P.ι (L.s g i i) + P.j _ = _
    rw [show (⟨(γ g).1 i i, ((γ g).2 i i).1⟩ : V) = 0 from Subtype.ext ((γ g).2 i i |>.2 h), map_zero, add_zero]
  · change P.res (P.ι (L.s g i k) + P.j _) = _
    rw [map_add, P.res_ι, P.res_j, add_zero]

end ArtinAllFieldsProofs.DecompositionCharacterLifts
