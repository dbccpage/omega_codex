import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.AcyclicModules.PrimeCyclicQuotient

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.NakayamaRimLemma

open Finsupp
open scoped Classical

variable {F : Type} [Group F] [Fintype F] {A : Type} [AddCommGroup A]

noncomputable def kerRep (ρ : Representation ℤ F A) :
    Representation ℤ F (LinearMap.ker (eps ρ)) where
  toFun g := (ind F A g).restrict (fun x (hx : x ∈ LinearMap.ker (eps ρ)) => by
    simp only [LinearMap.mem_ker] at hx ⊢
    rw [eps_ind, hx, map_zero])
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' g g' := LinearMap.ext fun x => Subtype.ext (by simp [map_mul])

noncomputable def retr (ρ : Representation ℤ F A) : (F → A) →ₗ[ℤ] LinearMap.ker (eps ρ) :=
  (LinearMap.id - LinearMap.single ℤ (fun _ : F => A) 1 ∘ₗ eps ρ).codRestrict _ fun x => by
    simp [eps_single ρ, -LinearMap.coe_single]

theorem good_step {H Q : Subgroup F} {t : F} {p : ℕ} (hQH : Q ≤ H) (htH : t ∈ H)
    (htp : t ^ p ∈ Q) (ht : ∀ q, q ∈ Q ↔ t * q * t⁻¹ ∈ Q)
    (hdec : ∀ g ∈ H, ∃ q ∈ Q, ∃ j : ℕ, g = q * t ^ j)
    (hsum : ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ F M) (x : M),
      SubgroupNormMap ρ H x = SubgroupNormMap ρ Q (PowerSumMap ρ t p x))
    (ρ : Representation ℤ F A) (hex1 : ExactInDegreeOne (ρ.comp Q.subtype))
    (hex2 : ExactInDegreeTwo (ρ.comp H.subtype)) (ih : Good ρ Q) : Good ρ H := by
  obtain ⟨σ0, hσ0⟩ := tr_ind (A := A) H
  obtain ⟨σq, hσq⟩ := tr_ind (A := A) Q
  obtain ⟨σ1, hσ1⟩ := tr_ind (A := LinearMap.ker (eps ρ)) H
  let i := (LinearMap.ker (eps ρ)).subtype
  let s := LinearMap.single ℤ (fun _ : F => A) 1
  let e1 : (F → LinearMap.ker (eps ρ)) →ₗ[ℤ] (F → A) := i ∘ₗ eps (kerRep ρ)
  have hi : ∀ g x, i (kerRep ρ g x) = ind F A g (i x) := fun g x => rfl
  have hs : ∀ a, eps ρ (s a) = a := eps_single ρ
  have he1 : ∀ g (y : F → LinearMap.ker (eps ρ)),
      e1 (ind F (LinearMap.ker (eps ρ)) g y) = ind F A g (e1 y) := fun g y => by
    simp only [e1, LinearMap.comp_apply, eps_ind, hi]
  have hrange : ∀ x, eps ρ x = 0 → ∃ y, e1 y = x := fun x hx =>
    ⟨LinearMap.single ℤ (fun _ : F => LinearMap.ker (eps ρ)) 1 ⟨x, LinearMap.mem_ker.2 hx⟩, by
      rw [LinearMap.comp_apply, eps_single]
      rfl⟩
  have hee : ∀ y, eps ρ (e1 y) = 0 := fun y => LinearMap.mem_ker.1 (eps (kerRep ρ) y).2
  have hexK : ExactInDegreeOne ((kerRep ρ).comp H.subtype) :=
    exactInDegreeOne_ker (ρA := ρ.comp H.subtype) (ρB := (ind F A).comp H.subtype)
      (exactInDegreeOne_of_induced hσ0) hex2 (eps ρ) (fun g x => eps_ind ρ g x) s hs i (fun g x => hi g x) (retr ρ)
      (fun k => LinearMap.mem_ker.1 k.2)
      (fun k => Subtype.ext (by simp [i, retr, LinearMap.mem_ker.1 k.2]))
      (fun b hb => by simp [i, retr, hb])
  refine step hQH htH htp ht hdec hsum (eps ρ) (eps_ind ρ) (fun a => ⟨s a, hs a⟩) e1 he1 hrange
    hee σ0 hσ0 σ1 hσ1 ?_ ?_ ih
  · intro x hx hex
    obtain ⟨y, rfl⟩ := aug_le_range _ _ (mem_augmentation_of_subgroupNorm_eq_zero hσq hx)
    refine boundary_mem_of_map_eq_zero (ρA := ρ.comp Q.subtype) hex1 (eps ρ) (fun g z => eps_ind ρ g z) s hs
      (Submodule.map e1 (LinearMap.ker (SubgroupNormMap (ind F (LinearMap.ker (eps ρ))) Q))) ?_ y hex
    intro g z hz
    obtain ⟨w, rfl⟩ := hrange z hz
    exact ⟨ind F (LinearMap.ker (eps ρ)) g w - w, by simp [nm_smul _ g.2], by rw [map_sub, he1]; rfl⟩
  · intro L x hx hex hL
    obtain ⟨y, rfl⟩ := aug_le_range _ _ (mem_augmentation_of_subgroupNorm_eq_zero hσ1 hx)
    refine boundary_mem_of_map_eq_zero (ρA := (kerRep ρ).comp H.subtype) hexK (eps (kerRep ρ))
      (fun g z => eps_ind (kerRep ρ) g z) _ (eps_single (kerRep ρ)) L ?_ y (Subtype.ext hex)
    intro g z hz
    exact hL g g.2 z (by simp [e1, i, hz])

theorem good_pgroup {p : ℕ} [Fact p.Prime] (ρ : Representation ℤ F A)
    (hex1 : ∀ H : Subgroup F, ExactInDegreeOne (ρ.comp H.subtype))
    (hex2 : ∀ H : Subgroup F, ExactInDegreeTwo (ρ.comp H.subtype)) :
    ∀ (n : ℕ) (H : Subgroup F), Nat.card H = p ^ n → Good ρ H := by
  intro n
  induction n with
  | zero =>
    intro H hH a ha
    rw [pow_zero, Subgroup.card_eq_one] at hH
    subst hH
    have : a = 0 := by
      rw [← ha, subgroupNorm_apply]
      symm
      refine (Finset.sum_eq_single (1 : (⊥ : Subgroup F)) ?_ ?_).trans (by simp)
      · intro x _ hx
        exact absurd (Subsingleton.elim x 1) hx
      · intro h
        exact (h (@Finset.mem_univ _ (_) _)).elim
    rw [this]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro H hH
    have hp : p.Prime := Fact.out
    obtain ⟨Q', hQ'⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) p (n := n)
      (by rw [hH]; exact pow_dvd_pow p n.le_succ)
    have hindex : Q'.index = p := by
      have h := Q'.card_mul_index
      rw [hQ', hH, pow_succ] at h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos n) h
    haveI : Q'.Normal := Subgroup.normal_of_index_eq_minFac_card (by
      rw [hindex, hH, Nat.pow_minFac n.succ_ne_zero, hp.minFac_eq])
    obtain ⟨t, htQ⟩ : ∃ t : H, t ∉ Q' := by
      by_contra! hall
      have : Q' = ⊤ := eq_top_iff.2 fun x _ => hall x
      rw [this, Subgroup.index_top] at hindex
      exact hp.one_lt.ne hindex
    have hord : orderOf (t : H ⧸ Q') = p := orderOf_eq_prime
      (by rw [← hindex, Subgroup.index_eq_card]; exact pow_card_eq_one')
      (fun h => htQ ((QuotientGroup.eq_one_iff t).1 h))
    let E : Fin p × Q' → H := fun x => (x.2 : H) * t ^ (x.1 : ℕ)
    have hE : Function.Bijective E := by
      refine (Fintype.bijective_iff_injective_and_card E).2 ⟨?_, ?_⟩
      · intro x y hxy
        have h : (t : H ⧸ Q') ^ (x.1 : ℕ) = (t : H ⧸ Q') ^ (y.1 : ℕ) := by
          have := congrArg (QuotientGroup.mk' Q') hxy
          simpa [E, (QuotientGroup.eq_one_iff _).2 x.2.2, (QuotientGroup.eq_one_iff _).2 y.2.2]
            using this
        have h1 : x.1 = y.1 := Fin.ext (pow_injOn_Iio_orderOf
          (show (x.1 : ℕ) ∈ Set.Iio (orderOf (t : H ⧸ Q')) by rw [hord]; exact x.1.2)
          (show (y.1 : ℕ) ∈ Set.Iio (orderOf (t : H ⧸ Q')) by rw [hord]; exact y.1.2) h)
        simp only [E, h1] at hxy
        exact Prod.ext h1 (Subtype.ext (mul_right_cancel hxy))
      · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fin,
          hQ', hH, pow_succ']
    let Q : Subgroup F := Q'.map H.subtype
    have hmem : ∀ x : H, (x : F) ∈ Q ↔ x ∈ Q' := fun x =>
      Subgroup.mem_map_iff_mem H.subtype_injective
    have hQH : Q ≤ H := Subgroup.map_subtype_le Q'
    refine good_step (t := (t : F)) (p := p) hQH t.2 ?_ ?_ ?_ ?_ ρ (hex1 Q) (hex2 H) (ih Q ?_)
    · rw [← SubgroupClass.coe_pow, hmem, ← hindex]
      exact Subgroup.pow_index_mem Q' t
    · intro q
      constructor
      · intro hq
        rw [show q = ((⟨q, hQH hq⟩ : H) : F) from rfl] at hq ⊢
        exact (hmem (t * ⟨q, hQH hq⟩ * t⁻¹)).2
          (Subgroup.Normal.conj_mem inferInstance _ ((hmem _).1 hq) t)
      · intro hq
        have h := Subgroup.Normal.conj_mem inferInstance _ ((hmem ⟨_, hQH hq⟩).1 hq) t⁻¹
        have h2 := (hmem _).2 h
        simpa [mul_assoc] using h2
    · intro g hg
      obtain ⟨x, hx⟩ := hE.2 ⟨g, hg⟩
      exact ⟨_, (hmem _).2 x.2.2, x.1, by simpa [E] using (congrArg Subtype.val hx).symm⟩
    · intro M _ τ x
      rw [subgroupNorm_apply, ← hE.sum_comp (fun h : H => τ (h : F) x), Fintype.sum_prod_type, PowerSumMap,
        LinearMap.sum_apply, map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [subgroupNorm_apply]
      refine Fintype.sum_equiv (Q'.equivMapOfInjective _ H.subtype_injective).toEquiv _ _
        fun q => ?_
      simp [E, map_mul]
    · rw [← hQ']
      exact (Nat.card_congr (Q'.equivMapOfInjective _ H.subtype_injective).toEquiv).symm

theorem index_smul_mem {ρ : Representation ℤ F A} {H : Subgroup F} (hH : Good ρ H) {a : A}
    (ha : ∑ g : F, ρ g a = 0) : H.index • a ∈ Aug ρ ⊤ := by
  have h0 : SubgroupNormMap ρ H (∑ q : F ⧸ H, ρ q.out⁻¹ a) = 0 := by
    rw [← ha, subgroupNorm_apply, sum_eq_sum_cosets H, Finset.sum_comm]
    simp [map_sum, map_mul]
  have h1 := aug_mono ρ (le_top : H ≤ ⊤) (hH _ h0)
  have h2 : ∑ q : F ⧸ H, (ρ q.out⁻¹ a - a) ∈ Aug ρ ⊤ :=
    Submodule.sum_mem _ fun q _ => sub_mem_aug ρ (Subgroup.mem_top _) a
  have h3 := Submodule.sub_mem _ h1 h2
  rw [Finset.sum_sub_distrib, sub_sub_cancel, Finset.sum_const, Finset.card_univ] at h3
  rwa [Subgroup.index_eq_card, Nat.card_eq_fintype_card]

theorem mem_aug (ρ : Representation ℤ F A)
    (hv : ∀ H : Subgroup F, ArtinAllFieldsProofs.Dim.Vanishes (ρ.comp H.subtype) 0) {a : A}
    (ha : ∑ g : F, ρ g a = 0) : a ∈ Aug ρ ⊤ := by
  set d := addOrderOf (Submodule.Quotient.mk a : A ⧸ Aug ρ ⊤)
  have hd : ∀ p : ℕ, p.Prime → ¬ p ∣ d := by
    intro p hp hpd
    haveI := Fact.mk hp
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p F))
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 P.2
    have hgood := good_pgroup ρ (fun H => exactInDegreeOne_of_vanishes _ (hv H))
      (fun H => exactInDegreeTwo_of_vanishes _ (hv H)) n (P : Subgroup F) hn
    refine P.not_dvd_index (hpd.trans (addOrderOf_dvd_of_nsmul_eq_zero ?_))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact index_smul_mem hgood ha
  have hd1 : d = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 hd
  exact (Submodule.Quotient.mk_eq_zero _).1 (AddMonoid.addOrderOf_eq_one_iff.1 hd1)

end ArtinAllFieldsLemmas.NakayamaRimLemma

theorem ArtinAllFieldsProofs.Dim.nakayamaRim_holds : ArtinAllFieldsProofs.Dim.NakayamaRim := by
  unfold ArtinAllFieldsProofs.Dim.NakayamaRim
  intro F _ _ A _ ρ hv a ha
  refine Submodule.span_mono ?_ (ArtinAllFieldsLemmas.NakayamaRimLemma.mem_aug ρ hv ha)
  rintro _ ⟨g, _, x, rfl⟩
  exact ⟨g, x, rfl⟩
