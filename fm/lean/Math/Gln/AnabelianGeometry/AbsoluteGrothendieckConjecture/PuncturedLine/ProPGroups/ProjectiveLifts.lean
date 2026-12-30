import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.ProjectiveFree

namespace AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
open AbsoluteGrothendieck.SecondMomentDistributions
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem exists_locallyConstant_hom_apply_eq (hPr : Proj p F) {m : ℕ} (x : Fin m → F) (χ : Fin m → F →* Multiplicative (ZMod p))
    (hχ : ∀ i, IsLocallyConstant (χ i))
    (hd : ∀ i j, χ i (x j) = Multiplicative.ofAdd (if j = i then 1 else 0)) :
    ∀ (n : ℕ) (P : Type) [Group P] [Finite P], Nat.card P = p ^ n → ∀ α : Fin m → P,
      ∃ t : F →* P, IsLocallyConstant t ∧ ∀ i, t (x i) = α i
  | 0, P, _, _, hP, α => by
    have := (Nat.card_eq_one_iff_unique.1 hP).1
    exact ⟨1, IsLocallyConstant.const 1, fun _ => Subsingleton.elim _ _⟩
  | n + 1, P, _, _, hP, α => by
    have hp := (Fact.out : p.Prime)
    have hPp : IsPGroup p P := IsPGroup.of_card hP
    have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.1 (hP ▸ Nat.one_lt_pow (by omega) hp.one_lt)
    have := hPp.center_nontrivial
    obtain ⟨n', hn0, hn⟩ := (hPp.to_subgroup (Subgroup.center P)).nontrivial_iff_card.1 this
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center P) p (hn ▸ dvd_pow_self p hn0.ne')
    have hc' : orderOf (c : P) = p := by rw [Subgroup.orderOf_coe, hc]
    let K : Subgroup P := Subgroup.zpowers (c : P)
    have hle : K ≤ Subgroup.center P := Subgroup.zpowers_le.2 c.2
    have hKn : K.Normal := ⟨fun x hx g => by rwa [Subgroup.mem_center_iff.1 (hle hx) g, mul_inv_cancel_right]⟩
    have hKc : Nat.card K = p := by rw [Nat.card_zpowers, hc']
    have hQ : Nat.card (P ⧸ K) = p ^ n := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup K
      rw [hP, hKc, pow_succ] at this
      exact (Nat.eq_of_mul_eq_mul_right hp.pos this).symm
    obtain ⟨t, ht, htx⟩ := exists_locallyConstant_hom_apply_eq hPr x χ hχ hd n (P ⧸ K) hQ fun i => QuotientGroup.mk' K (α i)
    have descentField1 : Cen p (QuotientGroup.mk' K) :=
      ⟨inferInstance, hPp, QuotientGroup.mk'_surjective K, by rw [QuotientGroup.ker_mk']; exact hle,
        by rw [QuotientGroup.ker_mk']; exact hKc⟩
    obtain ⟨s, hs, hst⟩ := hPr P (P ⧸ K) (QuotientGroup.mk' K) descentField1 t ht
    have hcp : (c : P) ^ p = 1 := hc' ▸ pow_orderOf_eq_one (c : P)
    let z : Multiplicative (ZMod p) →* P :=
      { toFun := fun a => (c : P) ^ (Multiplicative.toAdd a).val
        map_one' := by
          show (c : P) ^ (0 : ZMod p).val = 1
          rw [ZMod.val_zero, pow_zero]
        map_mul' := fun a b => by
          show (c : P) ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val = _
          rw [ZMod.val_add, ← pow_add]
          exact (pow_eq_pow_mod _ hcp).symm }
    have zc : ∀ u y, z u * y = y * z u := fun u y =>
      (Subgroup.mem_center_iff.1 ((Subgroup.center P).pow_mem c.2 _) y).symm
    have zK : ∀ k ∈ K, ∃ a, z a = k := by
      intro k hk
      obtain ⟨j, rfl⟩ := (mem_powers_iff_mem_zpowers.2 hk : k ∈ Submonoid.powers (c : P))
      refine ⟨Multiplicative.ofAdd (j : ZMod p), ?_⟩
      show (c : P) ^ (j : ZMod p).val = (c : P) ^ j
      rw [ZMod.val_natCast]
      conv_lhs => rw [← hc']
      exact pow_mod_orderOf _ _
    have hmem : ∀ i, (α i)⁻¹ * s (x i) ∈ K := fun i =>
      QuotientGroup.eq.1 (show (α i : P ⧸ K) = (s (x i) : P ⧸ K) from ((hst (x i)).trans (htx i)).symm)
    choose a ha using fun i => zK _ (hmem i)
    let ψ : F →* Multiplicative (ZMod p) := ∏ j, χ j ^ (Multiplicative.toAdd (a j)).val
    have hψ : IsLocallyConstant ψ := by
      refine Finset.prod_induction _ (fun φ : F →* Multiplicative (ZMod p) => IsLocallyConstant φ)
        (fun f g hf hg => ?_) ?_ (fun j _ => ?_)
      · exact (show IsLocallyConstant fun y => f y * g y from hf.mul hg)
      · exact IsLocallyConstant.const 1
      · have := (hχ j).comp fun u : Multiplicative (ZMod p) => u ^ (Multiplicative.toAdd (a j)).val
        convert this using 1
        funext y
        simp [MonoidHom.pow_apply]
    have hψx : ∀ i, ψ (x i) = a i := by
      intro i
      rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single i]
      · rw [MonoidHom.pow_apply, hd, if_pos rfl, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      · intro j _ hji
        rw [MonoidHom.pow_apply, hd, if_neg (Ne.symm hji), ofAdd_zero, one_pow]
      · intro h
        exact absurd (Finset.mem_univ i) h
    let s' : F →* P :=
      { toFun := fun y => s y * z (ψ y)⁻¹
        map_one' := by simp
        map_mul' := fun u v => by
          show s (u * v) * z (ψ (u * v))⁻¹ = s u * z (ψ u)⁻¹ * (s v * z (ψ v)⁻¹)
          rw [map_mul s, map_mul ψ, mul_inv, map_mul z]
          simp only [mul_assoc]
          rw [← mul_assoc (z _) (s v), zc (ψ u)⁻¹ (s v), mul_assoc] }
    refine ⟨s', hs.mul (hψ.comp fun u => z u⁻¹), fun i => ?_⟩
    show s (x i) * z (ψ (x i))⁻¹ = α i
    rw [hψx i, map_inv, ha i]
    group

end

theorem projective_freeness_holds : FreenessStatement p := by
  intro F _ _ _ m x hPr hG hdual
  choose χ hχ hd using hdual
  intro P _ _ hP α
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hP
  obtain ⟨t, ht, htx⟩ := exists_locallyConstant_hom_apply_eq p hPr x χ hχ (fun i j => hd i j) k P hk α
  refine ⟨t.comp (⊤ : Subgroup F).subtype, ⟨ht.comp_continuous continuous_subtype_val, fun i => htx i⟩, ?_⟩
  rintro t' ⟨ht', hx'⟩
  have e := locallyConstant_hom_ext_generators₃ p x hG P hP (t'.comp (Subgroup.topEquiv : (⊤ : Subgroup F) ≃* F).symm.toMonoidHom) t
    (lc_top t' ht') ht fun i => (hx' i).trans (htx i).symm
  ext y
  rw [← e]
  rfl

end AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
