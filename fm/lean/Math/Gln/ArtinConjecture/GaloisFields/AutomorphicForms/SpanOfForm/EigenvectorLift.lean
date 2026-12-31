import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.SmoothVectorsInSpan
set_option autoImplicit false
open NumberField DworkFamily.St

namespace ArtinGaloisProofs.B3span

section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def stab (v : RamanujanSelberg.Pl K) (f : RamanujanSelberg.G K n → ℂ) : Subgroup (GL (Fin n) (v.adicCompletion K)) where
  carrier := {x | ∀ g, f (g * RamanujanSelberg.finitePlaceEmbedding v x) = f g}
  one_mem' := by intro g; simp
  mul_mem' := by
    intro a b ha hb g
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, ← mul_assoc, hb, ha]
  inv_mem' := by
    intro a ha g
    simp only [Set.mem_ofPred_eq] at *
    rw [← ha (g * RamanujanSelberg.finitePlaceEmbedding v a⁻¹), mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem stab_comb_open {v : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ} (hφ : IsOpen (stab v φ : Set (GL (Fin n) (v.adicCompletion K))))
    (s : Finset (GL (Fin n) (v.adicCompletion K))) (c : GL (Fin n) (v.adicCompletion K) → ℂ) :
    IsOpen (stab v (fun x => ∑ g ∈ s, c g * φ (x * RamanujanSelberg.finitePlaceEmbedding v g)) : Set (GL (Fin n) (v.adicCompletion K))) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hU : IsOpen (⋂ g ∈ s, (fun x => g⁻¹ * x * g) ⁻¹' (stab v φ : Set (GL (Fin n) (v.adicCompletion K)))) :=
    isOpen_biInter_finset fun g _ => hφ.preimage (by fun_prop)
  refine Filter.mem_of_superset (hU.mem_nhds ?_) ?_
  · simp only [Set.mem_iInter, Set.mem_preimage]
    intro g _
    simp
  · intro x hx
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe] at hx
    intro z
    show ∑ g ∈ s, c g * φ (z * RamanujanSelberg.finitePlaceEmbedding v x * RamanujanSelberg.finitePlaceEmbedding v g) = ∑ g ∈ s, c g * φ (z * RamanujanSelberg.finitePlaceEmbedding v g)
    refine Finset.sum_congr rfl fun g hg => ?_
    have hm := hx g hg
    have e : RamanujanSelberg.finitePlaceEmbedding v x * RamanujanSelberg.finitePlaceEmbedding v g = RamanujanSelberg.finitePlaceEmbedding v g * RamanujanSelberg.finitePlaceEmbedding v (g⁻¹ * x * g) := by
      rw [← map_mul, ← map_mul]; congr 1; group
    rw [mul_assoc, e, ← mul_assoc]
    exact congrArg (c g * ·) (hm (z * RamanujanSelberg.finitePlaceEmbedding v g))

theorem ann_comb {v : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {y : ρ.Y}
    (hA : RamanujanSelberg.Ann φ v ρ y) (s : Finset (AutomorphicComparison.GLv (Fin n) v)) (c : AutomorphicComparison.GLv (Fin n) v → ℂ) :
    RamanujanSelberg.Ann (fun x => ∑ g ∈ s, c g * φ (x * RamanujanSelberg.finitePlaceEmbedding v g)) v ρ (∑ g ∈ s, c g • ρ.π g y) := by
  intro ι _ d h hz
  have key := hA (ι × s) (fun p => d p.1 * c p.2) (fun p => h p.1 * p.2) (by
    intro x
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ (hz x)
    refine Fintype.sum_congr _ _ fun i => ?_
    show _ = d i * ∑ g ∈ s, c g * φ (x * RamanujanSelberg.finitePlaceEmbedding v (h i) * RamanujanSelberg.finitePlaceEmbedding v g)
    rw [Finset.mul_sum, ← Finset.sum_coe_sort s]
    refine Fintype.sum_congr _ _ fun g => ?_
    rw [map_mul, mul_assoc x, mul_assoc (d i)])
  rw [Fintype.sum_prod_type] at key
  refine Eq.trans ?_ key
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [map_sum, Finset.smul_sum, ← Finset.sum_coe_sort s]
  refine Fintype.sum_congr _ _ fun g => ?_
  rw [map_smul, smul_smul, map_mul, Module.End.mul_apply]

def vectorStabilizer₄ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) (y : V) : Subgroup G where
  carrier := {h | π h y = y}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end gen

section lift
variable {k : Fld} [NumberField k] {n : ℕ}

theorem inSpan_of_fintype {φ φ' : RamanujanSelberg.G k n → ℂ} {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → RamanujanSelberg.G k n)
    (h : ∀ x, φ' x = ∑ i, c i * φ (x * a i)) : ArtinGalois.FieldTowers.InSpan φ φ' := by
  classical
  refine ⟨Finset.univ.image a, fun g => ∑ i ∈ Finset.univ.filter (fun i => a i = g), c i, ?_⟩
  funext x
  rw [h x, ← Finset.sum_fiberwise_of_maps_to (g := a) (t := Finset.univ.image a)
    (fun i _ => Finset.mem_image_of_mem a (Finset.mem_univ i)) (fun i => c i * φ (x * a i))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

theorem lift {v : RamanujanSelberg.Pl k} {φ : RamanujanSelberg.G k n → ℂ}
    (hφ : IsOpen (stab v φ : Set (GL (Fin n) (v.adicCompletion k))))
    {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} (hρ : ρ.Good) {y : ρ.Y} (hy : y ≠ 0) (hA : RamanujanSelberg.Ann φ v ρ y)
    (H : Subgroup (GL (Fin n) (v.adicCompletion k))) (hHc : IsCompact (H : Set (GL (Fin n) (v.adicCompletion k))))
    (χ : GL (Fin n) (v.adicCompletion k) → ℂ) {y' : ρ.Y} (hy' : y' ≠ 0) (he : ∀ h ∈ H, ρ.π h y' = χ h • y') :
    ∃ φ', ArtinGalois.FieldTowers.InSpan φ φ' ∧ φ' ≠ 0 ∧ ∀ h ∈ H, ∀ g, φ' (g * RamanujanSelberg.finitePlaceEmbedding v h) = χ h * φ' g := by
  classical
  have hspan : y' ∈ Submodule.span ℂ (Set.range fun g => ρ.π g y) := by
    have hW : Submodule.span ℂ (Set.range fun g => ρ.π g y) = ⊤ := by
      have hinv : ∀ h, ∀ ξ ∈ Submodule.span ℂ (Set.range fun g => ρ.π g y),
          ρ.π h ξ ∈ Submodule.span ℂ (Set.range fun g => ρ.π g y) := by
        intro h ξ hξ
        refine Submodule.span_induction (p := fun ξ _ => ρ.π h ξ ∈ Submodule.span ℂ (Set.range fun g => ρ.π g y))
          ?_ ?_ ?_ ?_ hξ
        · rintro _ ⟨g, rfl⟩
          exact Submodule.subset_span ⟨h * g, by simp only [map_mul, Module.End.mul_apply]⟩
        · simp
        · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
        · intro a b _ hb; rw [map_smul]; exact Submodule.smul_mem _ a hb
      rcases hρ.2.2 (Submodule.span ℂ (Set.range fun g => ρ.π g y)) hinv with h | h
      · exfalso; apply hy
        have hm : y ∈ Submodule.span ℂ (Set.range fun g => ρ.π g y) := Submodule.subset_span ⟨1, by simp⟩
        rw [h] at hm; exact (Submodule.mem_bot ℂ).1 hm
      · exact h
    exact hW ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hspan
  set w₀ : RamanujanSelberg.G k n → ℂ := fun x => ∑ g ∈ c.support, c g * φ (x * RamanujanSelberg.finitePlaceEmbedding v g) with hw₀
  have hA₀ : RamanujanSelberg.Ann w₀ v ρ y' := by
    have : y' = ∑ g ∈ c.support, c g • ρ.π g y := hc.symm
    rw [this]; exact ann_comb hA c.support c
  have hSw : IsOpen (stab v w₀ : Set (GL (Fin n) (v.adicCompletion k))) := stab_comb_open hφ c.support c
  have hSy : IsOpen (vectorStabilizer₄ ρ.π y' : Set (GL (Fin n) (v.adicCompletion k))) := hρ.1 y'
  have hχmul : ∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a * χ b := by
    intro a ha b hb
    have h1 := he (a * b) (H.mul_mem ha hb)
    rw [map_mul, Module.End.mul_apply, he b hb, map_smul, he a ha, smul_smul] at h1
    rw [← smul_left_injective ℂ hy' h1, mul_comm]
  have hχ1 : ∀ a ∈ H, a ∈ vectorStabilizer₄ ρ.π y' → χ a = 1 := by
    intro a ha h
    have h2 : χ a • y' = (1 : ℂ) • y' := by rw [one_smul, ← he a ha]; exact h
    exact smul_left_injective ℂ hy' h2
  have hχne : ∀ a ∈ H, χ a ≠ 0 := by
    intro a ha h0
    have h3 := he a ha
    rw [h0, zero_smul] at h3
    apply hy'
    have h4 := congrArg (ρ.π a⁻¹) h3
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_zero] at h4
  set H₁ : Subgroup H := (stab v w₀ ⊓ vectorStabilizer₄ ρ.π y').subgroupOf H with hH₁
  have hH₁o : IsOpen (H₁ : Set H) := Subgroup.subgroupOf_isOpen _ _ (by rw [Subgroup.coe_inf]; exact hSw.inter hSy)
  have : CompactSpace H := isCompact_iff_compactSpace.mp hHc
  have : Finite (H ⧸ H₁) := Subgroup.quotient_finite_of_isOpen H₁ hH₁o
  let : Fintype (H ⧸ H₁) := Fintype.ofFinite _
  refine ⟨fun x => ∑ q : H ⧸ H₁, (χ (q.out : GL (Fin n) (v.adicCompletion k)))⁻¹ * w₀ (x * RamanujanSelberg.finitePlaceEmbedding v q.out), ?_, ?_, ?_⟩
  · refine inSpan_of_fintype (ι := (H ⧸ H₁) × c.support)
      (fun p => (χ (p.1.out : GL (Fin n) (v.adicCompletion k)))⁻¹ * c p.2)
      (fun p => RamanujanSelberg.finitePlaceEmbedding v ((p.1.out : GL (Fin n) (v.adicCompletion k)) * p.2)) fun x => ?_
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun q => ?_
    show _ * ∑ g ∈ c.support, c g * φ (x * RamanujanSelberg.finitePlaceEmbedding v _ * RamanujanSelberg.finitePlaceEmbedding v g) = _
    rw [Finset.mul_sum, ← Finset.sum_coe_sort c.support]
    refine Fintype.sum_congr _ _ fun g => ?_
    simp only [map_mul, mul_assoc]
  · intro h0
    have key := hA₀ (H ⧸ H₁) (fun q => (χ (q.out : GL (Fin n) (v.adicCompletion k)))⁻¹)
      (fun q => (q.out : GL (Fin n) (v.adicCompletion k))) (fun x => congrFun h0 x)
    have hterm : ∀ q : H ⧸ H₁, (χ (q.out : GL (Fin n) (v.adicCompletion k)))⁻¹ •
        ρ.π (q.out : GL (Fin n) (v.adicCompletion k)) y' = y' := by
      intro q
      rw [he _ q.out.2, smul_smul, inv_mul_cancel₀ (hχne _ q.out.2), one_smul]
    rw [Finset.sum_congr rfl (fun q _ => hterm q), Finset.sum_const, Finset.card_univ] at key
    have hcard : (Fintype.card (H ⧸ H₁) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at key
    exact key.elim hcard hy'
  · intro h hh x
    set hH : H := ⟨h, hh⟩
    show ∑ q : H ⧸ H₁, _ = χ h * ∑ q : H ⧸ H₁, _
    conv_rhs => rw [← Equiv.sum_comp (MulAction.toPerm hH : Equiv.Perm (H ⧸ H₁))]
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun q => ?_
    simp only [MulAction.toPerm_apply]
    have hq : (QuotientGroup.mk (hH * q.out) : H ⧸ H₁) = QuotientGroup.mk (hH • q).out := by
      rw [QuotientGroup.out_eq']
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have hu := QuotientGroup.eq.1 hq
    set u : H := (hH * q.out)⁻¹ * (hH • q).out with hu_def
    have hout : (hH • q).out = hH * q.out * u := by rw [hu_def, mul_inv_cancel_left]
    rw [hH₁, Subgroup.mem_subgroupOf, Subgroup.mem_inf] at hu
    have hχu : χ (u : GL (Fin n) (v.adicCompletion k)) = 1 := hχ1 _ u.2 hu.2
    have hw : w₀ (x * RamanujanSelberg.finitePlaceEmbedding v ((hH • q).out : GL (Fin n) (v.adicCompletion k))) =
        w₀ (x * RamanujanSelberg.finitePlaceEmbedding v h * RamanujanSelberg.finitePlaceEmbedding v (q.out : GL (Fin n) (v.adicCompletion k))) := by
      rw [hout, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, ← mul_assoc, hu.1, map_mul, mul_assoc x]
    have hc : χ ((hH • q).out : GL (Fin n) (v.adicCompletion k)) = χ h * χ (q.out : GL (Fin n) (v.adicCompletion k)) := by
      rw [hout, Subgroup.coe_mul, Subgroup.coe_mul, hχmul _ (H.mul_mem hh q.out.2) _ u.2, hχu, mul_one,
        hχmul _ hh _ q.out.2]
    rw [hw, hc, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hχne h hh), one_mul]

end lift
end ArtinGaloisProofs.B3span
