import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.LiftToQuotient

noncomputable section

namespace PadicSections
namespace G
namespace CocyclesIntoPrimaryModule

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

omit [TopologicalSpace D] [IsTopologicalGroup D] in
theorem rinv {k N : Type} [CommRing k] [AddCommGroup N] [Module k N] (ρ : Representation k D N)
    (g : D) (v : N) : ρ g⁻¹ (ρ g v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

omit [TopologicalSpace D] [IsTopologicalGroup D] in
theorem rinv' {k N : Type} [CommRing k] [AddCommGroup N] [Module k N] (ρ : Representation k D N)
    (g : D) (v : N) : ρ g (ρ g⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem uniq {k N : Type} [CommRing k] [AddCommGroup N] [Module k N] (ρ : Representation k D N)
    {d : ℕ} (x : Fin d → D) (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (z w : D → N) (hz : ∀ g h, z (g * h) = z g + ρ g (z h))
    (hw : ∀ g h, w (g * h) = w g + ρ g (w h))
    (V : Subgroup D) (hV : IsOpen (V : Set D)) (hVz : ∀ v ∈ V, z v = w v)
    (hzx : ∀ i, z (x i) = w (x i)) : z = w := by
  set e : D → N := fun g => z g - w g with he
  have he' : ∀ g h, e (g * h) = e g + ρ g (e h) := by
    intro g h
    simp only [he, hz, hw, map_sub]
    abel
  have e1 : e 1 = 0 := by
    have h := he' 1 1
    rw [mul_one, map_one, Module.End.one_apply] at h
    have h2 : e 1 + e 1 = e 1 + 0 := by rw [← h, add_zero]
    exact add_left_cancel h2
  let S : Subgroup D :=
    { carrier := {g | e g = 0}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [he' a b, ha, hb, map_zero, add_zero]
      one_mem' := e1
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have h1 := he' a a⁻¹
        rw [mul_inv_cancel, e1, ha, zero_add] at h1
        calc e a⁻¹ = ρ a⁻¹ (ρ a (e a⁻¹)) := (rinv ρ a _).symm
          _ = 0 := by rw [← h1, map_zero] }
  have hVS : V ≤ S := by
    intro v hv
    show e v = 0
    simp only [he, hVz v hv, sub_self]
  have hSo : IsOpen (S : Set D) := Subgroup.isOpen_mono hVS hV
  have hSc : IsClosed (S : Set D) := Subgroup.isClosed_of_isOpen S hSo
  have hcs : Subgroup.closure (Set.range x) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    show e (x i) = 0
    simp only [he, hzx i, sub_self]
  funext g
  have hg : e g = 0 := closure_minimal hcs hSc (hx g)
  exact sub_eq_zero.mp hg

def act {k N : Type} [CommRing k] [AddCommGroup N] [Module k N] (ρ : Representation k D N) :
    D →* MulAut (Multiplicative N) where
  toFun g :=
    { toFun := fun n => Multiplicative.ofAdd (ρ g n.toAdd)
      invFun := fun n => Multiplicative.ofAdd (ρ g⁻¹ n.toAdd)
      left_inv := fun n => by simp only [toAdd_ofAdd, rinv]; rfl
      right_inv := fun n => by simp only [toAdd_ofAdd, rinv']; rfl
      map_mul' := fun a b => by simp only [toAdd_mul, map_add, ofAdd_add] }
  map_one' := by ext n; simp
  map_mul' g h := by ext n; simp [Module.End.mul_apply]

theorem exist {l : ℕ} (hl : l.Prime) (hD : CgProL l D) {d : ℕ} {x : Fin d → D}
    (hx : CgFreeOn l x) {k N : Type} [CommRing k] [AddCommGroup N] [Module k N] [Finite N]
    (hN : ∀ m : N, ∃ a : ℕ, l ^ a • m = 0)
    (ρ : Representation k D N) (U : Subgroup D) (hU : IsOpen (U : Set D))
    (hUρ : ∀ u ∈ U, ρ u = 1) (m : Fin d → N) :
    ∃ z : D → N, (∀ g h, z (g * h) = z g + ρ g (z h)) ∧
      (∃ V : Subgroup D, IsOpen (V : Set D) ∧ ∀ v ∈ V, z v = 0) ∧ ∀ i, z (x i) = m i := by
  classical
  set K : Subgroup D := (act ρ).ker with hKdef
  have hUK : U ≤ K := by
    intro u hu
    rw [hKdef, MonoidHom.mem_ker]
    ext n
    simp [act, hUρ u hu]
  have hKo : IsOpen (K : Set D) := Subgroup.isOpen_mono hUK hU
  obtain ⟨a, ha⟩ := hD K inferInstance hKo
  have hcard : Nat.card (D ⧸ K) = l ^ a := ha
  have hQf : Finite (D ⧸ K) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hl.ne_zero)
  have hQp : IsPGroup l (D ⧸ K) := IsPGroup.of_card hcard
  let φQ : D ⧸ K →* MulAut (Multiplicative N) := QuotientGroup.kerLift (act ρ)
  have hPf : Finite (Multiplicative N ⋊[φQ] (D ⧸ K)) :=
    Finite.of_injective (fun p : Multiplicative N ⋊[φQ] (D ⧸ K) => (p.left, p.right))
      (fun p q h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hNp : IsPGroup l (Multiplicative N) := fun n => by
    obtain ⟨b, hb⟩ := hN n.toAdd
    exact ⟨b, Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one]; exact hb)⟩
  have hPp : IsPGroup l (Multiplicative N ⋊[φQ] (D ⧸ K)) := by
    intro p
    obtain ⟨b, hb⟩ := hQp p.right
    have h1 : p ^ (l ^ b) ∈ (SemidirectProduct.inl : Multiplicative N →* _ ⋊[φQ] _).range := by
      rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow,
        SemidirectProduct.rightHom_eq_right, hb]
    obtain ⟨n, hn⟩ := h1
    obtain ⟨e, he⟩ := hNp n
    exact ⟨b + e, by rw [pow_add, pow_mul, ← hn, ← map_pow, he, map_one]⟩
  obtain ⟨φ, hφo, hφx⟩ := hx.2 (Multiplicative N ⋊[φQ] (D ⧸ K)) hPp
    (fun i => ⟨Multiplicative.ofAdd (m i), ((x i : D) : D ⧸ K)⟩)
  have hR : (SemidirectProduct.rightHom : _ ⋊[φQ] _ →* D ⧸ K).comp φ = QuotientGroup.mk' K := by
    apply monoidHom_ext_of_isOpen_ker_of_dense x hx.1
    · apply Subgroup.isOpen_mono _ hφo
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      rw [MonoidHom.comp_apply, hg, map_one]
    · rw [QuotientGroup.ker_mk']; exact hKo
    · intro i
      rw [MonoidHom.comp_apply, hφx i]
      rfl
  have hright : ∀ g, (φ g).right = (g : D ⧸ K) := fun g => by
    have := DFunLike.congr_fun hR g
    rw [MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right] at this
    exact this
  refine ⟨fun g => (φ g).left.toAdd, ?_, ⟨φ.ker, hφo, ?_⟩, ?_⟩
  · intro g h
    simp only [map_mul, SemidirectProduct.mul_left, toAdd_mul, hright]
    rfl
  · intro v hv
    rw [MonoidHom.mem_ker] at hv
    simp only [hv, SemidirectProduct.one_left, toAdd_one]
  · intro i
    simp only [hφx i, toAdd_ofAdd]

end CocyclesIntoPrimaryModule
end G
end PadicSections
