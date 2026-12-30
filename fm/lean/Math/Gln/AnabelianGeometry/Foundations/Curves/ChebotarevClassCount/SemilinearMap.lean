import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.Counting
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.SemilinearFixedVectorsSpan

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

section
variable {q : ℕ} {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mul_apply_mem_riemannRochSpace (pi : ConstantPreservingAut₃ k F) {D : HDiv k F} {u : F}
    (hu : IsDivOf k F u (HDiv.push pi D - D)) {f : F} (hf : f ∈ LSp D) :
    u * pi.σ f ∈ LSp D := by
  have h := inL_sub_mul_of_inL_of_isDivOf (PadicSections.K.inL_push_apply pi (mem_lSp_iff_inL.1 hf)) hu
  rw [sub_sub_cancel] at h
  exact mem_lSp_iff_inL.2 h

noncomputable def RiemannRochTwistedFrobenius (pi : ConstantPreservingAut₃ k F) (D : HDiv k F) (u : F)
    (hu : IsDivOf k F u (HDiv.push pi D - D)) : LSp D →+ LSp D where
  toFun f := ⟨u * pi.σ f, mul_apply_mem_riemannRochSpace pi hu f.2⟩
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [mul_add]

variable (pi : ConstantPreservingAut₃ k F) {s : ℕ} (hcst : ∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ s)))
  {D : HDiv k F} {u : F} (hu : IsDivOf k F u (HDiv.push pi D - D))

theorem riemannRochTwistedFrobenius_val (f : LSp D) : (RiemannRochTwistedFrobenius pi D u hu f : F) = u * pi.σ f := rfl

include hcst in
theorem riemannRochTwistedFrobenius_smul (c : k) (f : LSp D) :
    RiemannRochTwistedFrobenius pi D u hu (c • f) = c ^ (q ^ s) • RiemannRochTwistedFrobenius pi D u hu f := by
  ext
  simp only [riemannRochTwistedFrobenius_val, SetLike.val_smul, Algebra.smul_def, map_mul, hcst]
  ring

theorem riemannRochTwistedFrobenius_bij (hu0 : u ≠ 0) : Function.Bijective (RiemannRochTwistedFrobenius pi D u hu) := by
  constructor
  · intro f g h
    have := congrArg Subtype.val h
    simp only [riemannRochTwistedFrobenius_val] at this
    exact Subtype.ext (pi.σ.injective (mul_left_cancel₀ hu0 this))
  · intro g
    have h1 : InL (HDiv.push pi D) (u⁻¹ * g) := by
      have := inL_sub_mul_of_inL_of_isDivOf (mem_lSp_iff_inL.1 g.2) (PadicSections.K.HyperellipticPrincipalDivisors.div_inv hu)
      rwa [sub_neg_eq_add, add_sub_cancel] at this
    have h2 := PadicSections.K.inL_push_apply pi.inv h1
    rw [hDiv_push_inv_push] at h2
    refine ⟨⟨pi.inv.σ (u⁻¹ * g), mem_lSp_iff_inL.2 h2⟩, ?_⟩
    ext
    rw [riemannRochTwistedFrobenius_val]
    change u * pi.σ (pi.σ.symm (u⁻¹ * g)) = g
    rw [RingEquiv.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]

theorem riemannRochTwistedFrobenius_div {f : LSp D} {E : HDiv k F} (hf : IsDivOf k F (f : F) E) :
    IsDivOf k F (RiemannRochTwistedFrobenius pi D u hu f : F) ((HDiv.push pi D - D) + HDiv.push pi E) :=
  PadicSections.K.HyperellipticPrincipalDivisors.div_mul hu (PadicSections.K.HyperellipticPrincipalDivisors.div_push pi hf)

end

theorem card_ne_zero_eq_card_sub_one {α : Type} [Zero α] (P : α → Prop) (h0 : P 0) :
    Nat.card {c : α // P c ∧ c ≠ 0} = Nat.card {c // P c} - 1 := by
  have e1 : Nat.card {c // P c} = ({c | P c} : Set α).ncard := Nat.card_coe_set_eq _
  have e2 : Nat.card {c : α // P c ∧ c ≠ 0} = (({c | P c} : Set α) \ {0}).ncard := by
    rw [← Nat.card_coe_set_eq]; rfl
  rw [e1, e2, Set.ncard_sdiff_singleton_of_mem (s := {c | P c}) h0]

theorem card_invariant_effective_mul_eq {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (q : ℕ) [CharP k q] (hq : q.Prime) (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hDiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hL0 : Module.finrank k (LSp (0 : HDiv k F)) = 1) (pi : ConstantPreservingAut₃ k F) (s : ℕ) (hs : 0 < s)
    (hcst : ∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ s))) (D : HDiv k F)
    (hD : HDiv.push pi D - D ∈ Prin k F) (hL : LSp D ≠ ⊥) [FiniteDimensional k (LSp D)] :
    Finite {E : HDiv k F // HDiv.push pi E = E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F} ∧
      Nat.card {E : HDiv k F // HDiv.push pi E = E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F} * (q ^ s - 1) =
        (q ^ s) ^ Module.finrank k (LSp D) - 1 := by
  obtain ⟨u, hu0, hu⟩ := hD
  obtain ⟨n, b, hb⟩ := langSemilinearFixedSpan_holds q k hq (LSp D) s hs (RiemannRochTwistedFrobenius pi D u hu)
    (riemannRochTwistedFrobenius_bij pi hu hu0) (riemannRochTwistedFrobenius_smul pi hcst hu)
  have hrk : Module.finrank k (LSp D) = n := by
    have e := Module.finrank_eq_card_basis b
    rwa [Fintype.card_fin] at e
  have hQ1 : 1 < q ^ s := Nat.one_lt_pow hs.ne' hq.one_lt
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact absurd (Submodule.finrank_eq_zero.1 (hrk.trans h0)) hL
    · exact h0
  have hfix : Nat.card {w : LSp D // RiemannRochTwistedFrobenius pi D u hu w = w} = (q ^ s) ^ n := by
    rw [card_fixed_semilinear_eq_pow (q ^ s) n b _ (riemannRochTwistedFrobenius_smul pi hcst hu) hb,
      card_pow_prime_pow_eq_self q s hq hs]
  have hZcard : Nat.card {w : LSp D // RiemannRochTwistedFrobenius pi D u hu w = w ∧ w ≠ 0} =
      (q ^ s) ^ n - 1 := by
    rw [card_ne_zero_eq_card_sub_one (fun w : LSp D => RiemannRochTwistedFrobenius pi D u hu w = w) (map_zero _), hfix]
  have hmucard : Nat.card {c : k // c ^ (q ^ s) = c ∧ c ≠ 0} = q ^ s - 1 := by
    rw [card_ne_zero_eq_card_sub_one (fun c : k => c ^ (q ^ s) = c) (zero_pow (pow_pos hq.pos _).ne'),
      card_pow_prime_pow_eq_self q s hq hs]
  have hz0 : ∀ z : {w : LSp D // RiemannRochTwistedFrobenius pi D u hu w = w ∧ w ≠ 0}, ((z.1 : LSp D) : F) ≠ 0 :=
    fun z h => z.2.2 (Subtype.ext h)
  choose dv hdv using fun z : {w : LSp D // RiemannRochTwistedFrobenius pi D u hu w = w ∧ w ≠ 0} => hDiv _ (hz0 z)
  have hval : ∀ (c : k) (w : LSp D), ((c • w : LSp D) : F) = algebraMap k F c * w := fun c w => by
    rw [SetLike.val_smul, Algebra.smul_def]
  have hdiv_fix : ∀ {w : LSp D} {E : HDiv k F}, RiemannRochTwistedFrobenius pi D u hu w = w →
      IsDivOf k F (w : F) E → HDiv.push pi D - D + HDiv.push pi E = E := fun hw hE =>
    PadicSections.K.HyperellipticPrincipalDivisors.div_unique hU (by have := riemannRochTwistedFrobenius_div pi hu hE; rwa [hw] at this) hE
  have hmem : ∀ z, HDiv.push pi (D + dv z) = D + dv z ∧ (∀ V, 0 ≤ (D + dv z) V) ∧ D + dv z - D ∈ Prin k F := by
    intro z
    refine ⟨?_, fun V => ?_, ?_⟩
    · have h := hdiv_fix z.2.1 (hdv z)
      rw [map_add]
      calc HDiv.push pi D + HDiv.push pi (dv z)
          = (HDiv.push pi D - D + HDiv.push pi (dv z)) + D := by abel
        _ = D + dv z := by rw [h]; abel
    · rw [Finsupp.add_apply]
      exact add_nonneg_of_isDivOf_of_inL hU (hdv z) (mem_lSp_iff_inL.1 z.1.2) V
    · rw [add_sub_cancel_left]; exact ⟨_, hz0 z, hdv z⟩
  let ρ : {w : LSp D // RiemannRochTwistedFrobenius pi D u hu w = w ∧ w ≠ 0} →
      {E : HDiv k F // HDiv.push pi E = E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F} :=
    fun z => ⟨D + dv z, hmem z⟩
  have hρ : Function.Surjective ρ := by
    rintro ⟨E, hR, hE0, f0, hf00, hf0⟩
    have hf0L : f0 ∈ LSp D := mem_lSp_iff_inL.2 (inL_of_isDivOf_of_add_nonneg₂ hf0 fun V => by
      rw [Finsupp.sub_apply]; linarith [hE0 V])
    have hφ0 : IsDivOf k F (RiemannRochTwistedFrobenius pi D u hu ⟨f0, hf0L⟩ : F) (E - D) := by
      have h := riemannRochTwistedFrobenius_div pi hu (f := ⟨f0, hf0L⟩) hf0
      have e : HDiv.push pi D - D + HDiv.push pi (E - D) = E - D := by
        rw [map_sub, show HDiv.push pi E = E from hR]; abel
      rwa [e] at h
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_mul_of_isDivOf hL0 hf00 hf0 hφ0
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, riemannRochTwistedFrobenius_val] at hc
      exact mul_ne_zero hu0 ((map_ne_zero _).2 hf00) hc
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (show 0 < q ^ s - 1 by omega)
    have ha0 : a ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at ha; exact inv_ne_zero hc0 ha.symm
    have hac : a ^ (q ^ s) * c = a := by
      rw [← Nat.sub_add_cancel hQ1.le, pow_succ, ha]; field_simp
    have hfx : RiemannRochTwistedFrobenius pi D u hu (a • ⟨f0, hf0L⟩) = a • ⟨f0, hf0L⟩ := by
      ext
      rw [riemannRochTwistedFrobenius_smul pi hcst hu, hval, hval, hc, ← mul_assoc, ← map_mul, hac]
    have hnz : a • (⟨f0, hf0L⟩ : LSp D) ≠ 0 :=
      smul_ne_zero ha0 (fun h => hf00 (congrArg Subtype.val h))
    let z : {w : LSp D // RiemannRochTwistedFrobenius pi D u hu w = w ∧ w ≠ 0} := ⟨a • ⟨f0, hf0L⟩, hfx, hnz⟩
    refine ⟨z, Subtype.ext ?_⟩
    show D + dv z = E
    have h2 : IsDivOf k F ((a • (⟨f0, hf0L⟩ : LSp D) : LSp D) : F) (E - D) := by
      rw [hval]; exact isDivOf_algebraMap_mul₂ hf0 ha0
    rw [PadicSections.K.HyperellipticPrincipalDivisors.div_unique hU (hdv z) h2]; abel
  have exists_place_above₆ : ∀ E, Nat.card {z // ρ z = E} = q ^ s - 1 := by
    intro E
    obtain ⟨z0, hz0E⟩ := hρ E
    rw [← hmucard]
    have hmap : ∀ c : {c : k // c ^ (q ^ s) = c ∧ c ≠ 0},
        RiemannRochTwistedFrobenius pi D u hu (c.1 • z0.1) = c.1 • z0.1 ∧ c.1 • z0.1 ≠ 0 := fun c =>
      ⟨by rw [riemannRochTwistedFrobenius_smul pi hcst hu, z0.2.1, c.2.1], smul_ne_zero c.2.2 z0.2.2⟩
    have hmapE : ∀ c : {c : k // c ^ (q ^ s) = c ∧ c ≠ 0}, ρ ⟨c.1 • z0.1, hmap c⟩ = E :=
      fun c => by
        rw [← hz0E]; apply Subtype.ext
        show D + dv ⟨c.1 • z0.1, hmap c⟩ = D + dv z0
        rw [PadicSections.K.HyperellipticPrincipalDivisors.div_unique hU (hdv ⟨c.1 • z0.1, hmap c⟩)
          (show IsDivOf k F ((c.1 • z0.1 : LSp D) : F) (dv z0) by
            rw [hval]; exact isDivOf_algebraMap_mul₂ (hdv z0) c.2.2)]
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun c => ⟨⟨c.1 • z0.1, hmap c⟩, hmapE c⟩) ⟨?_, ?_⟩)
    · intro c c' h
      have h1 : c.1 • z0.1 = c'.1 • z0.1 := congrArg (fun x => x.1.1) h
      exact Subtype.ext (smul_left_injective k z0.2.2 h1)
    · rintro ⟨z, hzE⟩
      have hd : dv z = dv z0 := by
        have := congrArg Subtype.val (hzE.trans hz0E.symm)
        exact add_left_cancel this
      have hz' : IsDivOf k F ((z.1 : LSp D) : F) (dv z0) := hd ▸ hdv z
      obtain ⟨c, hc⟩ := exists_eq_algebraMap_mul_of_isDivOf hL0 (hz0 z0) (hdv z0) hz'
      have hc0 : c ≠ 0 := by
        rintro rfl; rw [map_zero, zero_mul] at hc; exact hz0 z hc
      have hzc : z.1 = c • z0.1 := Subtype.ext (by rw [hval]; exact hc)
      have hcq : c ^ (q ^ s) = c := by
        have h1 := z.2.1
        rw [hzc, riemannRochTwistedFrobenius_smul pi hcst hu, z0.2.1] at h1
        exact smul_left_injective k z0.2.2 h1
      refine ⟨⟨c, hcq, hc0⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact hzc.symm
  have hZfin : Finite {w : LSp D // RiemannRochTwistedFrobenius pi D u hu w = w ∧ w ≠ 0} :=
    Nat.finite_of_card_ne_zero (by rw [hZcard]; have := Nat.one_lt_pow hn.ne' hQ1; omega)
  have hcount := card_eq_card_mul_of_card_fiber ρ hρ _ exists_place_above₆
  rw [hZcard] at hcount
  refine ⟨Finite.of_surjective ρ hρ, ?_⟩
  rw [hrk]
  exact hcount.symm

end G
end PadicSections
