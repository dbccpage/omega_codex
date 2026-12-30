import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.AugmentationNilpotence.ReductionKernel
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.AugmentationNilpotence.CommutativeIdealPowers
set_option linter.deprecated false
namespace AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
open MonoidAlgebra
open scoped Pointwise
noncomputable section

variable {F : Type} [Group F]

theorem om_eq_one_of_mem_normal (p : ℕ) (N : Subgroup F) [N.Normal] (n : F) (hn : n ∈ N) : quotientModPMonoidHom p N n = 1 := by
  simp [quotientModPMonoidHom, (QuotientGroup.eq_one_iff n).mpr hn]; rfl

theorem quotientModPAlgHom_augmentationProd_eq_zero (p : ℕ) [Fact p.Prime] (N V : Subgroup F) [N.Normal] (h m : ℕ) (s : Fin h → F)
    (hs : ∀ i, s i ∈ V) (hV : V ≤ Subgroup.closure (Set.range s) ⊔ N)
    (hc : ∀ u ∈ V, ∀ v ∈ V, u * v * u⁻¹ * v⁻¹ ∈ N) (hpw : ∀ v ∈ V, v ^ p ^ m ∈ N)
    (l : List F) (hl : ∀ v ∈ l, v ∈ V) (hlen : h * p ^ m + 1 ≤ l.length) :
    quotientModPAlgHom p N (augmentationProd l) = 0 := by
  classical
  set Q := MonoidAlgebra (ZMod p) (F ⧸ N)
  set ω := quotientModPMonoidHom p N
  have hcomm : ∀ a ∈ ω '' V, ∀ b ∈ ω '' V, a * b = b * a := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [← map_mul, ← map_mul]
    have e : ((u * v : F) : F ⧸ N) = ((v * u : F) : F ⧸ N) := by
      refine QuotientGroup.eq.mpr ?_
      convert hc v⁻¹ (inv_mem hv) u⁻¹ (inv_mem hu) using 1
      group
    simp only [ω, quotientModPMonoidHom, MonoidHom.comp_apply, QuotientGroup.mk'_apply, e]
  set S := Algebra.adjoin (ZMod p) (ω '' V)
  let _ : CommRing S := Algebra.adjoinCommRingOfComm (ZMod p) (fun a_ ha_ b_ hb_ _ => (hcomm) a_ ha_ b_ hb_)
  have memS : ∀ v ∈ V, ω v ∈ S := fun v hv => Algebra.subset_adjoin ⟨v, hv, rfl⟩
  let e : F → S := fun v => if hv : ω v ∈ S then ⟨ω v, hv⟩ else 1
  have he : ∀ v ∈ V, (e v : Q) = ω v := fun v hv => by simp [e, memS v hv]
  have : CharP Q p := charP_of_injective_algebraMap (algebraMap (ZMod p) Q).injective p
  have : ExpChar Q p := ExpChar.prime (Fact.out)
  set I : Ideal S := Ideal.span (Set.range fun i => e (s i) - 1)
  have hfrob : ∀ i, (e (s i) - 1) ^ p ^ m = 0 := by
    intro i
    apply Subtype.ext
    have h1 : ((e (s i) - 1) ^ p ^ m : S) = ((e (s i) : Q) - 1) ^ p ^ m := rfl
    rw [h1, he _ (hs i), sub_pow_expChar_pow_of_commute _ _ (Commute.one_right _), one_pow,
      ← map_pow, om_eq_one_of_mem_normal p N _ (hpw _ (hs i)), sub_self]
    rfl
  have hbot : I ^ (h * p ^ m + 1) = ⊥ := by
    have := span_pow_bot (p ^ m) (List.ofFn fun i => e (s i) - 1)
      (by intro y hy; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy; exact hfrob i)
    rw [List.length_ofFn] at this
    have hset : {x | x ∈ List.ofFn fun i => e (s i) - 1} = Set.range fun i => e (s i) - 1 := by
      ext x; simp [List.mem_ofFn]
    rw [hset] at this
    exact this
  have hcl : Subgroup.closure (Set.range s) ≤ V :=
    (Subgroup.closure_le V).mpr (by rintro _ ⟨i, rfl⟩; exact hs i)
  have e_map_mul : ∀ x ∈ V, ∀ y ∈ V, e (x * y) = e x * e y := fun x hx y hy => Subtype.ext (by
    rw [he _ (mul_mem hx hy)]
    show ω (x * y) = (e x : Q) * (e y : Q)
    rw [he x hx, he y hy, map_mul])
  have eone : e 1 = 1 := Subtype.ext (by rw [he 1 (one_mem _), map_one]; rfl)
  have einv : ∀ x ∈ V, e x * e x⁻¹ = 1 := by
    intro x hx; rw [← e_map_mul x hx _ (inv_mem hx), mul_inv_cancel, eone]
  have hmemI : ∀ y (hy : y ∈ Subgroup.closure (Set.range s)), e y - 1 ∈ I := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Ideal.subset_span ⟨i, rfl⟩
    | one => rw [eone, sub_self]; exact I.zero_mem
    | mul x y hx hy ihx ihy =>
      rw [e_map_mul x (hcl hx) y (hcl hy)]
      have : e x * e y - 1 = (e x - 1) * e y + (e y - 1) := by ring
      rw [this]; exact I.add_mem (I.mul_mem_right _ ihx) ihy
    | inv x hx ihx =>
      have h1 := einv x (hcl hx)
      have : e x⁻¹ - 1 = -((e x - 1) * e x⁻¹) := by linear_combination h1
      rw [this]; exact neg_mem (I.mul_mem_right _ ihx)
  have hV' : ∀ v ∈ V, e v - 1 ∈ I := by
    intro v hv
    have hv2 : v ∈ ((Subgroup.closure (Set.range s) : Set F) * (N : Set F)) := by
      rw [← Subgroup.mul_normal]; exact hV hv
    obtain ⟨y, hy, n, hn, rfl⟩ := Set.mem_mul.mp hv2
    have : e (y * n) = e y := Subtype.ext (by
      rw [he _ hv, he _ (hcl hy), map_mul, om_eq_one_of_mem_normal p N n hn, mul_one])
    rw [this]; exact hmemI y hy
  have hprod : ∀ l : List F, (∀ v ∈ l, v ∈ V) →
      quotientModPAlgHom p N (augmentationProd l) = (((l.map fun v => e v - 1).prod : S) : Q) := by
    intro l hl
    induction l with
    | nil => rw [augmentationProd_nil, map_one, List.map_nil, List.prod_nil]; rfl
    | cons v l ih =>
      rw [augmentationProd_cons, map_mul, map_sub, map_one, quotientModPAlgHom_of,
        ih (fun u hu => hl u (List.mem_cons_of_mem v hu)), List.map_cons, List.prod_cons]
      show _ = ((e v : Q) - 1) * _
      rw [he v (hl v List.mem_cons_self)]
  rw [hprod l hl]
  have h2 := list_prod_mem_ideal_pow_length I (l.map fun v => e v - 1)
    (by intro x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact hV' v (hl v hv))
  rw [List.length_map] at h2
  have hmem := Ideal.pow_le_pow_right hlen h2
  rw [hbot, Ideal.mem_bot] at hmem
  rw [hmem]; rfl

end
end AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
