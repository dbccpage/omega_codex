import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension Function
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P]
def standardCusp (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) (i : Fin r) : Cusp₂ S := ⟨fun t => S.c i (ofAdd t), i, 1, fun t => by simp⟩
theorem generator_top_standardCusp (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) (i : Fin r) : gn ⊤ (standardCusp S i) = S.c i (ofAdd 1) := by
  simp [gn, standardCusp]
theorem l0_rel {D : Type} [Group D] (u v : Fin 0 → D) (w : Fin r → D) : rel u v w = (List.ofFn w).prod := by
  simp [rel]
theorem l0_map {D : Type} [Group D] (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) (t : P →* D) :
    (List.ofFn fun i => t (S.c i (ofAdd 1))).prod = 1 := by
  have h := congrArg t S.one
  rw [l0_rel, map_list_prod, List.map_ofFn, t.map_one] at h
  exact h
theorem l0_sep (S : CuspidalExtension.ProPSurfaceGroup p 0 (r + 3) P) (i j : Fin (r + 3)) (h : SameCuspClass ⊤ (standardCusp S i) (standardCusp S j)) : i = j := by
  by_contra hij
  obtain ⟨k, hk⟩ : ∃ k : Fin (r + 3), k ∉ ({i, j} : Finset _) := by
    by_contra hc
    push Not at hc
    have h1 := Finset.card_le_card (fun x (_ : x ∈ Finset.univ) => hc x)
    have h2 := Finset.card_le_two (a := i) (b := j)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hP : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  obtain ⟨t, ⟨-, -, -, ht⟩, -⟩ := S.univ (Multiplicative (ZMod p)) hP 1 1
    (fun x => ofAdd ((if x = i then 1 else 0) - if x = k then 1 else 0)) (by
      rw [l0_rel, List.prod_ofFn, ← ofAdd_sum]
      simp [Finset.sum_sub_distrib])
  obtain ⟨y, -, hy⟩ := h
  have h1 : S.c i (ofAdd 1) = y * S.c j (ofAdd 1) * y⁻¹ := congrFun (congrArg Subtype.val hy) 1
  have h2 := congrArg t h1
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, ht, ht] at h2
  simp [Ne.symm hij, Ne.symm hk.1, Ne.symm hk.2] at h2
theorem l0_inj (S : CuspidalExtension.ProPSurfaceGroup p 0 (r + 3) P) : Injective (standardCusp S) :=
  fun i j h => l0_sep S i j ⟨1, trivial, by rw [one_smul, h]⟩
theorem isCuspTransversal_standardCusp (S : CuspidalExtension.ProPSurfaceGroup p 0 (r + 3) P) : IsCuspTransversal ⊤ (Finset.univ.image (standardCusp S)) := by
  intro a
  obtain ⟨i, q, h⟩ := a.2
  have ha : a = q • standardCusp S i := Subtype.ext (funext h)
  refine ⟨standardCusp S i, ⟨by simp, q, trivial, ha⟩, ?_⟩
  rintro b ⟨hb, y, -, hy⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  rw [l0_sep S j i ⟨y⁻¹ * q, trivial, by rw [mul_smul, ← ha, hy, inv_smul_smul]⟩]
theorem isFreeProPOn_standardCusp_erase (S : CuspidalExtension.ProPSurfaceGroup p 0 (r + 3) P) :
    IsFreeProPOn p ⊤ (fun b : (Finset.univ.image (standardCusp S)).erase (standardCusp S 0) => gn ⊤ b.1) := by
  refine ⟨fun _ => trivial, fun D _ _ hD v => ?_⟩
  have hm : ∀ j : Fin (r + 2), standardCusp S j.succ ∈ (Finset.univ.image (standardCusp S)).erase (standardCusp S 0) := fun j =>
    Finset.mem_erase.2 ⟨fun h => Fin.succ_ne_zero j (l0_inj S h), by simp⟩
  obtain ⟨t, ⟨hc, -, -, ht⟩, hu⟩ := S.univ D hD 1 1
    (Fin.cons (List.ofFn fun j => v ⟨_, hm j⟩).prod⁻¹ fun j => v ⟨_, hm j⟩) (by
      rw [l0_rel, List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ, inv_mul_cancel])
  refine ⟨t.comp (⊤ : Subgroup P).subtype, ⟨hc.comp_continuous continuous_subtype_val, ?_⟩, ?_⟩
  · rintro ⟨b, hb⟩ y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hb).2
    obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
    · exact absurd rfl (Finset.mem_erase.1 hb).1
    · show t y = _
      rw [hy]
      show t (gn ⊤ (standardCusp S j.succ)) = _
      rw [generator_top_standardCusp, ht, Fin.cons_succ]
  · rintro s ⟨hs, hv⟩
    let s' : P →* D := s.comp Subgroup.topEquiv.symm.toMonoidHom
    have h1 : ∀ j : Fin (r + 2), s' (S.c j.succ (ofAdd 1)) = v ⟨_, hm j⟩ := fun j =>
      hv ⟨_, hm j⟩ _ (generator_top_standardCusp S _).symm
    have h2 : s' = t := by
      refine hu s' ⟨hs.comp_continuous (f := fun x : P => (⟨x, trivial⟩ : (⊤ : Subgroup P))) (continuous_id.subtype_mk _),
        fun i => i.elim0, fun i => i.elim0, fun i => ?_⟩
      obtain rfl | ⟨j, rfl⟩ := i.eq_zero_or_eq_succ
      · have h := l0_map S s'
        rw [List.ofFn_succ, List.prod_cons] at h
        simp only [h1] at h
        rw [Fin.cons_zero]
        exact eq_inv_of_mul_eq_one_left h
      · rw [h1, Fin.cons_succ]
    rw [← h2]
    ext x
    rfl
theorem l0_sum (S : CuspidalExtension.ProPSurfaceGroup p 0 (r + 3) P) (e : Cusp₂ S → ℤ_[p]) (ψ : P → ℤ_[p]) (h : IsCuspCharacter ⊤ e ψ) :
    ∑ b ∈ Finset.univ.image (standardCusp S), e b = 0 := by
  rw [Finset.sum_image fun i _ j _ hij => l0_inj S hij]
  let t : P →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun x => ofAdd (ψ x)) fun x y => by
    rw [h.2.1 x trivial y trivial, ofAdd_add]
  have h1 := l0_map S t
  rw [List.prod_ofFn] at h1
  have h2 : ∀ i, t (S.c i (ofAdd 1)) = ofAdd (e (standardCusp S i)) := fun i => by
    rw [← h.2.2, generator_top_standardCusp]; rfl
  simp only [h2] at h1
  rw [← ofAdd_sum] at h1
  exact h1
end
theorem l0_holds : L0 := fun _ _ n _ _ _ _ S =>
  ⟨by simp, _, standardCusp S 0, isCuspTransversal_standardCusp S, by
    rw [Finset.card_image_of_injective _ (l0_inj S), Finset.card_univ, Fintype.card_fin]; omega,
    by simp, isFreeProPOn_standardCusp_erase S, l0_sum S⟩
theorem l0_of (_fp : FreeMapsToProP) : L0 := l0_holds
end ProPGrothendieck.AbsoluteGenusZero
