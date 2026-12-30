import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.GradedEquivalence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.DataEquivalence

noncomputable section

namespace PadicSections
namespace G
namespace FiniteClassesByCode

open LabelledGroupData GradedDefinability

variable {Q : Type} [Group Q]

abbrev Code (Q : Type) (K R c : ℕ) : Type :=
  (Fin c → Fin c → Fin c) × (Fin K → Set (Set (Fin c))) × Set (Fin c → Q) ×
    (Fin K → Set (Fin c)) × (Set (Fin c) → Fin (R + 1))

def code (K R : ℕ) {c : ℕ} (D : Dat Q) (e : D.Gp ≃ Fin c) : Code Q K R c :=
  (fun a b => e (e.symm a * e.symm b),
   fun i => {T | ∃ H ∈ D.stab i, T = e '' (H : Set D.Gp)},
   {φ | ∃ q : Q, φ = fun a => q * D.nu (e.symm a) * q⁻¹},
   fun i => e '' D.can i,
   fun T => ⟨min R (D.rk (Subgroup.closure (e.symm '' T))),
     Nat.lt_succ_of_le (min_le_left _ _)⟩)

lemma code_transport (K R : ℕ) {c : ℕ} {D D' : Dat Q} (φ : D.Gp ≃* D'.Gp) (hφ : Keeps D D' φ)
    (e : D.Gp ≃ Fin c) : code K R D' (φ.symm.toEquiv.trans e) = code K R D e := by
  obtain ⟨hst, ⟨q0, hq0⟩, hcan, hrk⟩ := hφ
  have himg : ∀ s : Set D.Gp, (φ.symm.toEquiv.trans e) '' (φ '' s) = e '' s := by
    intro s; ext y; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨φ x, ⟨x, hx, rfl⟩, by simp⟩
  simp only [code, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext a b; simp
  · funext i; ext T; constructor
    · rintro ⟨H', hH', rfl⟩
      refine ⟨H'.map φ.symm.toMonoidHom, ?_, ?_⟩
      · rw [hst]
        convert hH'
        ext x; simp
      · ext y; simp [← Equiv.eq_symm_apply]
    · rintro ⟨H, hH, rfl⟩
      refine ⟨H.map φ.toMonoidHom, (hst i H).1 hH, ?_⟩
      rw [Subgroup.coe_map]
      exact (himg _).symm
  · ext ψ; constructor
    · rintro ⟨q, rfl⟩
      refine ⟨q * q0, ?_⟩
      funext a; simp [hq0, mul_assoc]
    · rintro ⟨q, rfl⟩
      refine ⟨q * q0⁻¹, ?_⟩
      funext a; simp [hq0, mul_assoc]
  · funext i
    have : D'.can i = φ '' D.can i := by
      ext y; constructor
      · intro hy; exact ⟨φ.symm y, by rw [hcan]; simpa using hy, by simp⟩
      · rintro ⟨x, hx, rfl⟩; exact (hcan i x).1 hx
    rw [this, himg]
  · funext T
    apply Fin.ext
    simp only
    congr 1
    have : (φ.symm.toEquiv.trans e).symm '' T = φ '' (e.symm '' T) := by
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp⟩
    rw [this, ← hrk, MonoidHom.map_closure]
    rfl

lemma same_of_code (K R : ℕ) {c : ℕ} {D D' : Dat Q} (e : D.Gp ≃ Fin c) (e' : D'.Gp ≃ Fin c)
    (hR : ∀ H, D.rk H ≤ R) (hR' : ∀ H, D'.rk H ≤ R)
    (hst : ∀ i, K ≤ i → D.stab i = ∅) (hst' : ∀ i, K ≤ i → D'.stab i = ∅)
    (hc : ∀ i, K ≤ i → D.can i = ∅) (hc' : ∀ i, K ≤ i → D'.can i = ∅)
    (h : code K R D e = code K R D' e') : Same D D' := by
  simp only [code, Prod.mk.injEq] at h
  obtain ⟨hm, hs, hn, hcn, hr⟩ := h
  let ψ : D.Gp ≃* D'.Gp :=
    { e.trans e'.symm with
      map_mul' := fun x y => by
        have := congrFun (congrFun hm (e x)) (e y)
        simp only [Equiv.symm_apply_apply] at this
        simp only [Equiv.toFun_as_coe, Equiv.trans_apply]
        rw [this]; simp }
  have hψ : ∀ x, ψ x = e'.symm (e x) := fun _ => rfl
  have himg : ∀ s : Set D.Gp, ψ '' s = e'.symm '' (e '' s) := by
    intro s; rw [Set.image_image]; rfl
  have himg' : ∀ s : Set D.Gp, e' '' (ψ '' s) = e '' s := by
    intro s; rw [himg, Set.image_image]; simp
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro i H
    by_cases hi : i < K
    · have hsi := congrFun hs ⟨i, hi⟩
      constructor
      · intro hH
        have : e '' (H : Set D.Gp) ∈ {T | ∃ H ∈ D.stab i, T = e '' (H : Set D.Gp)} := ⟨H, hH, rfl⟩
        rw [hsi] at this
        obtain ⟨H', hH', hT⟩ := this
        have : H.map ψ.toMonoidHom = H' := by
          apply SetLike.coe_injective
          rw [Subgroup.coe_map]
          apply (Set.image_injective.mpr e'.injective)
          rw [← hT]; exact himg' _
        rw [this]; exact hH'
      · intro hH
        have : e' '' ((H.map ψ.toMonoidHom : Subgroup D'.Gp) : Set D'.Gp) ∈
            {T | ∃ H ∈ D'.stab i, T = e' '' (H : Set D'.Gp)} := ⟨_, hH, rfl⟩
        rw [← hsi] at this
        obtain ⟨H0, hH0, hT⟩ := this
        have : H = H0 := by
          apply SetLike.coe_injective
          apply (Set.image_injective.mpr e.injective)
          rw [← hT, Subgroup.coe_map]; exact (himg' _).symm
        rw [this]; exact hH0
    · rw [hst i (not_lt.mp hi), hst' i (not_lt.mp hi)]; simp
  · have : (fun a => D.nu (e.symm a)) ∈ {φ | ∃ q : Q, φ = fun a => q * D.nu (e.symm a) * q⁻¹} :=
      ⟨1, by simp⟩
    rw [hn] at this
    obtain ⟨q, hq⟩ := this
    refine ⟨q⁻¹, fun x => ?_⟩
    have := congrFun hq (e x)
    simp only [Equiv.symm_apply_apply] at this
    rw [this, hψ]; group
  · intro i x
    by_cases hi : i < K
    · have hci := congrFun hcn ⟨i, hi⟩
      simp only at hci
      constructor
      · intro hx
        have : e x ∈ e '' D.can i := ⟨x, hx, rfl⟩
        rw [hci] at this
        obtain ⟨y, hy, hxy⟩ := this
        rw [hψ, ← hxy]; simpa using hy
      · intro hx
        have : e' (ψ x) ∈ e' '' D'.can i := ⟨_, hx, rfl⟩
        rw [← hci, hψ] at this
        simp only [Equiv.apply_symm_apply] at this
        obtain ⟨y, hy, hxy⟩ := this
        rw [← e.injective hxy]; exact hy
    · rw [hc i (not_lt.mp hi), hc' i (not_lt.mp hi)]; simp
  · intro H
    have := congrFun hr (e '' (H : Set D.Gp))
    rw [Fin.mk.injEq] at this
    have h1 : Subgroup.closure (e.symm '' (e '' (H : Set D.Gp))) = H := by
      rw [Set.image_image]; simp
    have h2 : Subgroup.closure (e'.symm '' (e '' (H : Set D.Gp))) = H.map ψ.toMonoidHom := by
      have h3 : (ψ '' (H : Set D.Gp)) = ((H.map ψ.toMonoidHom : Subgroup D'.Gp) : Set D'.Gp) := by
        rw [Subgroup.coe_map]; rfl
      rw [← himg, h3, Subgroup.closure_eq]
    rw [h1, h2, min_eq_right (hR H), min_eq_right (hR' _)] at this
    exact this.symm

theorem finCl {O : Type} [Finite Q] (K R N : ℕ) (D : O → Dat Q) (P : O → Prop)
    (hfin : ∀ o, P o → Finite (D o).Gp) (hN : ∀ o, P o → Nat.card (D o).Gp ≤ N)
    (hR : ∀ o, P o → ∀ H, (D o).rk H ≤ R)
    (hst : ∀ o, P o → ∀ i, K ≤ i → (D o).stab i = ∅)
    (hc : ∀ o, P o → ∀ i, K ≤ i → (D o).can i = ∅) :
    FinClOn P (fun o o' => Same (D o) (D o')) := by
  refine ⟨(c : Fin (N + 1)) → Set (Code Q K R c), inferInstance,
    fun o c => {x | ∃ e : (D o).Gp ≃ Fin c, code K R (D o) e = x}, ?_⟩
  intro o o' ho ho'
  constructor
  · intro hs
    funext c; ext x
    constructor
    · rintro ⟨e, rfl⟩
      obtain ⟨φ, hφ⟩ := hs
      exact ⟨φ.symm.toEquiv.trans e, code_transport K R φ hφ e⟩
    · rintro ⟨e, rfl⟩
      obtain ⟨φ, hφ⟩ := (SameDataEquivalence.same_equiv D).symm hs
      exact ⟨φ.symm.toEquiv.trans e, code_transport K R φ hφ e⟩
  · intro h
    have := hfin o ho
    let c : Fin (N + 1) := ⟨Nat.card (D o).Gp, Nat.lt_succ_of_le (hN o ho)⟩
    let e : (D o).Gp ≃ Fin c := Finite.equivFin _
    have hx : code K R (D o) e ∈ {x | ∃ e : (D o').Gp ≃ Fin c, code K R (D o') e = x} := by
      have h' := congrFun h c
      dsimp only at h'
      rw [← h']; exact ⟨e, rfl⟩
    obtain ⟨e', he'⟩ := hx
    exact same_of_code K R e e' (hR o ho) (hR o' ho') (hst o ho) (hst o' ho') (hc o ho)
      (hc o' ho') he'.symm

end FiniteClassesByCode
end G
end PadicSections
