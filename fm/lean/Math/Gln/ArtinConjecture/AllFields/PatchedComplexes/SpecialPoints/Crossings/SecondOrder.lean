import Mathlib
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.S1.X
open IsLocalRing

theorem eq_mul_of_symm {U k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {Y G L u : U → k}
    (rel : ∀ a b, Y a * G b + Y b * G a = u a * L b + u b * L a) {a b : U} (D : L a * G b - L b * G a ≠ 0) :
    ∃ c, ∀ x, Y x = c * L x := by
  have w : L a * Y b - L b * Y a = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right (mul_ne_zero h2 D)
    linear_combination L a ^ 2 * rel b b - 2 * (L a * L b) * rel a b + L b ^ 2 * rel a a
  refine ⟨(L a * u b - L b * u a) / (L a * G b - L b * G a), fun x => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff D]
  linear_combination L a * rel x b - L b * rel x a - G x * w

variable {p : ℕ} [hpr : Fact p.Prime]

theorem sum_eq_zero_aux {R V G : Type*} [CommRing R] [CommGroup G] [AddCommGroup V] [Module (ZMod p) V] (φ : V →+ R)
    (cast : ∀ (a : ZMod p) (w : V), φ (a • w) = (a.val : R) * φ w) (F : G → V)
    (hF : ∀ g h, F (g * h) = F g + F h) (s : Finset G) (z : G → R)
    (chars : ∀ χ : G →* Multiplicative (ZMod p), ∀ w, (∑ h ∈ s, z h * ((χ h).toAdd.val : R)) * φ w = 0) :
    ∑ h ∈ s, z h * φ (F h) = 0 := by
  classical
  let B := Module.Basis.ofVectorSpace (ZMod p) V
  have expand : ∀ h : G, φ (F h) = ∑ i ∈ (B.repr (F h)).support, (((B.repr (F h)) i).val : R) * φ (B i) := fun h => by
    conv_lhs => rw [← B.linearCombination_repr (F h)]
    simp [Finsupp.linearCombination_apply, Finsupp.sum, cast]
  let T := s.biUnion fun h => (B.repr (F h)).support
  calc _ = ∑ h ∈ s, ∑ i ∈ T, z h * (((B.repr (F h)) i).val : R) * φ (B i) := Finset.sum_congr rfl fun h hh => by
        rw [expand, Finset.mul_sum]
        exact (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun h => (B.repr (F h)).support) hh)
          fun i _ hi => by simp [Finsupp.notMem_support_iff.1 hi]).trans (Finset.sum_congr rfl fun i _ => by rw [mul_assoc])
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_mul]
      exact chars (.mk' (fun h => .ofAdd (B.repr (F h) i)) fun g h => by rw [hF, map_add, Finsupp.add_apply, ofAdd_add]) _

theorem sum_eq_zero_of_chars {R : Type*} [CommRing R] (hp : (p : R) = 0) {G : Type*} [CommGroup G] (J : Ideal R) (F : G → R)
    (hF : ∀ g h, F (g * h) = F g + F h) (mem : ∀ g, F g ∈ J) (s : Finset G) (z : G → R)
    (chars : ∀ χ : G →* Multiplicative (ZMod p), ∀ w ∈ J, (∑ h ∈ s, z h * ((χ h).toAdd.val : R)) * w = 0) :
    ∑ h ∈ s, z h * F h = 0 := by
  let V := J.toAddSubgroup
  let : Module (ZMod p) V := AddCommGroup.zmodModule fun x =>
    Subtype.ext (show p • (x : R) = 0 by rw [nsmul_eq_mul, hp, zero_mul])
  refine sum_eq_zero_aux (p := p) V.subtype (fun a w => ?_) (fun h => ⟨F h, mem h⟩) (fun g h => Subtype.ext (hF g h)) s z
    fun χ w => chars χ _ w.2
  conv_lhs => rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul (ZMod p), map_nsmul, nsmul_eq_mul]

variable {Λ : Type*} [CommRing Λ] (𝔤 : Ideal Λ) [𝔤.IsPrime]

theorem second_order_of_der {G : Type*} [CommGroup G] {U : Type*} (D : U → Derivation ℤ Λ Λ) (ρ : G →* Λ) (δ : G → Λ)
    (hρ : ∀ h, ρ h - 1 ∈ 𝔤) (chars : ∀ χ : G →* Multiplicative (ZMod p), ∃ x, ∀ h,
      D x (δ h * (ρ h - 1)) - ((χ h).toAdd.val : Λ) * δ h ∈ 𝔤)
    {r : Λ} (hr : r ∈ Ideal.span (Set.range fun h => δ h * (ρ h - 1))) (hd : ∀ x, D x r ∈ 𝔤) :
    algebraMap Λ (Localization.AtPrime 𝔤) r ∈ maximalIdeal (Localization.AtPrime 𝔤) ^ 2 ⊔ Ideal.span {(p : Localization.AtPrime 𝔤)} := by
  classical
  let M : Ideal (Localization.AtPrime 𝔤) := maximalIdeal _ ^ 2 ⊔ Ideal.span {(p : Localization.AtPrime 𝔤)}
  have mem : ∀ x ∈ 𝔤, algebraMap Λ (Localization.AtPrime 𝔤) x ∈ maximalIdeal _ := fun x hx =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔤 x).2 hx
  let f : Λ →+* Localization.AtPrime 𝔤 ⧸ M := (Ideal.Quotient.mk M).comp (algebraMap Λ _)
  have fp : (p : Localization.AtPrime 𝔤 ⧸ M) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk M), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have kill : ∀ x ∈ 𝔤, ∀ w ∈ (maximalIdeal (Localization.AtPrime 𝔤)).map (Ideal.Quotient.mk M), f x * w = 0 := fun x hx w hw => by
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hw
    show Ideal.Quotient.mk M (algebraMap Λ _ x) * Ideal.Quotient.mk M y = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (by rw [pow_two]; exact Ideal.mul_mem_mul (mem x hx) hy)
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hr
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  show f _ = 0
  rw [Finsupp.sum, map_sum]
  refine (Finset.sum_congr rfl fun h _ => by rw [smul_eq_mul, ← mul_assoc, map_mul]).trans
    (sum_eq_zero_of_chars fp _ (fun h => f (ρ h - 1)) (fun g h => ?_) (fun h => Ideal.mem_map_of_mem (Ideal.Quotient.mk M) (mem _ (hρ h)))
      c.support (fun h => f (c h * δ h)) fun χ w hw => ?_)
  · have := kill _ (hρ g) _ (Ideal.mem_map_of_mem (Ideal.Quotient.mk M) (mem _ (hρ h)))
    change f (ρ g - 1) * f (ρ h - 1) = 0 at this
    simp only [map_mul, map_sub, map_one] at this ⊢
    linear_combination this
  · obtain ⟨x, hx⟩ := chars χ
    have e : (∑ h ∈ c.support, c h * δ h * ((χ h).toAdd.val : Λ)) ∈ 𝔤 := by
      have d := hd x
      rw [Finsupp.sum, map_sum] at d
      refine (Submodule.sub_mem_iff_right _ d).1 ?_
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun h _ => ?_
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      convert add_mem (𝔤.mul_mem_left (c h) (hx h)) (𝔤.mul_mem_right (D x (c h)) (𝔤.mul_mem_left (δ h) (hρ h))) using 1
      ring
    have := kill _ e w hw
    simp only [map_sum, map_mul, map_natCast] at this ⊢
    exact this

end ArtinAllFields.CyclicPatchedModules.S1.X
