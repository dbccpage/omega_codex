import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscIdempotents.LinearCombination
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q

section A2
variable {Pk Ph WK : Type} [CommRing Pk] [Field Ph] [CommRing WK] (π : Pk →+* Ph) (c : Pk →+* WK) (e : Pk)

theorem coeffCombination_transport_idempotent {I : Type} [Fintype I] (g : I → WK) (Wk : Subring WK) (hsW : ∀ v, CoeffCombination c g v ∈ Wk)
    (γ γi : WK) (hγW : γ ∈ Wk) (hγiW : γi ∈ Wk) (heW : c e ∈ Wk) (hγ : γ * γi = 1)
    (Za Zb : WK → Prop) (hT : ∀ s, Zb s ↔ Za (γ * s)) (hεa : ∀ s, Za s → Za (c e * s)) (hεb : ∀ s, Zb s → Zb (c e * s))
    (hoa : ∀ s ∈ Wk, Za s → ∃ v, s = CoeffCombination c g v) (hob : ∀ s ∈ Wk, Zb s → ∃ v, s = CoeffCombination c g v) :
    (∀ v, Za (CoeffCombination c g v) → ∃ v', Zb (CoeffCombination c g v') ∧ CoeffCombination c g v' = c e * γi * CoeffCombination c g v) ∧
    (∀ v, Zb (CoeffCombination c g v) → ∃ v', Za (CoeffCombination c g v') ∧ CoeffCombination c g v' = c e * γ * CoeffCombination c g v) := by
  constructor
  · intro v hv
    have hZ : Zb (c e * (γi * CoeffCombination c g v)) :=
      hεb _ ((hT _).2 (by rw [← mul_assoc, hγ, one_mul]; exact hv))
    have hm : c e * γi * CoeffCombination c g v ∈ Wk := Wk.mul_mem (Wk.mul_mem heW hγiW) (hsW v)
    obtain ⟨v', hv'⟩ := hob _ hm (by rw [mul_assoc]; exact hZ)
    refine ⟨v', ?_, hv'.symm⟩
    rw [← hv', mul_assoc]; exact hZ
  · intro v hv
    have hZ : Za (c e * (γ * CoeffCombination c g v)) := hεa _ ((hT _).1 hv)
    have hm : c e * γ * CoeffCombination c g v ∈ Wk := Wk.mul_mem (Wk.mul_mem heW hγW) (hsW v)
    obtain ⟨v', hv'⟩ := hoa _ hm (by rw [mul_assoc]; exact hZ)
    refine ⟨v', ?_, hv'.symm⟩
    rw [← hv', mul_assoc]; exact hZ

theorem proj_bilinear_eq_iff_idempotent_mul_eq (hπe : ∀ x, π x = 0 ↔ e * x = 0) {I Im I' I'' : Type} [Fintype I] [Fintype Im] [Fintype I'] [Fintype I'']
    (g : I → WK) (gm : Im → WK) (g' : I' → WK) (g'' : I'' → WK) (hinj'' : ∀ v, CoeffCombination c g'' v = 0 → v = 0)
    (μ : Im → I → I'' → Pk) (μ' : I → I' → I'' → Pk)
    (hμ : ∀ a b, gm a * g b = CoeffCombination c g'' (μ a b)) (hμ' : ∀ a b, g a * g' b = CoeffCombination c g'' (μ' a b))
    (X : Im → Pk) (Y Z : I → Pk) (X' : I' → Pk) :
    (∀ cc, ∑ a, ∑ b, π (μ a b cc) * π (X a) * π (Y b) = ∑ a, ∑ b, π (μ' a b cc) * π (Z a) * π (X' b)) ↔
      c e * (CoeffCombination c gm X * CoeffCombination c g Y) = c e * (CoeffCombination c g Z * CoeffCombination c g' X') := by
  rw [← coeffCombination_structure_constants c gm g g'' μ hμ X Y, ← coeffCombination_structure_constants c g g' g'' μ' hμ' Z X', ← proj_eq_iff_idempotent_mul_coeffCombination_eq π c e hπe g'' hinj'', funext_iff]
  simp only [map_sum, map_mul]

theorem LtL_SyN_A_main (hs : Function.Surjective π) (hπe : ∀ x, π x = 0 ↔ e * x = 0) (he1 : π e = 1) (hee : e * e = e)
    {I Im I' I'' : Type} [Fintype I] [Fintype Im] [Fintype I'] [Fintype I'']
    (g : I → WK) (gm : Im → WK) (g' : I' → WK) (g'' : I'' → WK)
    (hinj : ∀ v, CoeffCombination c g v = 0 → v = 0) (hinj'' : ∀ v, CoeffCombination c g'' v = 0 → v = 0)
    (Wk : Subring WK) (hsW : ∀ v, CoeffCombination c g v ∈ Wk) (γ γi : WK) (hγW : γ ∈ Wk) (hγiW : γi ∈ Wk) (heW : c e ∈ Wk) (hγ : γ * γi = 1)
    (Z1 Z2 Z1' Z2' : WK → Prop) (hT : ∀ s, Z2 s ↔ Z1 (γ * s)) (hT' : ∀ s, Z2' s ↔ Z1' (γ * s))
    (hε1 : ∀ s, Z1 s → Z1 (c e * s)) (hε2 : ∀ s, Z2 s → Z2 (c e * s))
    (hε1' : ∀ s, Z1' s → Z1' (c e * s)) (hε2' : ∀ s, Z2' s → Z2' (c e * s))
    (ho1 : ∀ s ∈ Wk, Z1 s → ∃ v, s = CoeffCombination c g v) (ho2 : ∀ s ∈ Wk, Z2 s → ∃ v, s = CoeffCombination c g v)
    (ho1' : ∀ s ∈ Wk, Z1' s → ∃ v, s = CoeffCombination c g v) (ho2' : ∀ s ∈ Wk, Z2' s → ∃ v, s = CoeffCombination c g v)
    (E1 E2 E1' E2' : Set (I → Pk))
    (hE1 : ∀ v, (∀ r0 ∈ E1, ∑ p, r0 p * v p = 0) ↔ Z1 (CoeffCombination c g v))
    (hE2 : ∀ v, (∀ r0 ∈ E2, ∑ p, r0 p * v p = 0) ↔ Z2 (CoeffCombination c g v))
    (hE1' : ∀ v, (∀ r0 ∈ E1', ∑ p, r0 p * v p = 0) ↔ Z1' (CoeffCombination c g v))
    (hE2' : ∀ v, (∀ r0 ∈ E2', ∑ p, r0 p * v p = 0) ↔ Z2' (CoeffCombination c g v))
    (Em : Set (Im → Pk)) (μ : Im → I → I'' → Pk) (μ' : I → I' → I'' → Pk)
    (hμ : ∀ a b, gm a * g b = CoeffCombination c g'' (μ a b)) (hμ' : ∀ a b, g a * g' b = CoeffCombination c g'' (μ' a b))
    (s₁ : I → Pk) (hs₁ : (fun p => π (s₁ p)) ≠ 0) (hK : SystemKernel₂ π E1 = {w | ∃ a : Ph, w = a • fun p => π (s₁ p)}) :
    ∃ y' v₁ : I → Pk, (fun p => π (y' p)) ≠ 0 ∧ SystemKernel₂ π E2 = {w | ∃ a : Ph, w = a • fun p => π (y' p)} ∧
      KernelTransporter π Em E1' μ μ' (fun p => π (s₁ p)) = KernelTransporter π Em E2' μ μ' (fun p => π (y' p)) ∧
      c e * CoeffCombination c g v₁ = c e * CoeffCombination c g s₁ ∧ CoeffCombination c g y' = c e * γi * CoeffCombination c g v₁ := by
  have hP := proj_eq_iff_idempotent_mul_coeffCombination_eq π c e hπe g hinj
  have hεε : c e * c e = c e := by rw [← map_mul, hee]
  have hγi : γi * γ = 1 := by rw [mul_comm]; exact hγ
  obtain ⟨T12, T21⟩ := coeffCombination_transport_idempotent c e g Wk hsW γ γi hγW hγiW heW hγ Z1 Z2 hT hε1 hε2 ho1 ho2
  obtain ⟨T12', T21'⟩ := coeffCombination_transport_idempotent c e g Wk hsW γ γi hγW hγiW heW hγ Z1' Z2' hT' hε1' hε2' ho1' ho2'
  have hw1 : (fun p => π (s₁ p)) ∈ SystemKernel₂ π E1 := by rw [hK]; exact ⟨1, (one_smul _ _).symm⟩
  obtain ⟨v₁, hv₁K, hv₁π⟩ := exists_lift_of_mem_systemKernel π e hs hπe he1 E1 _ hw1
  have hv₁e : c e * CoeffCombination c g v₁ = c e * CoeffCombination c g s₁ := (hP v₁ s₁).1 (funext hv₁π)
  obtain ⟨y', hy'Z, hy'⟩ := T12 v₁ ((hE1 v₁).1 hv₁K)
  have hεy : c e * CoeffCombination c g y' = CoeffCombination c g y' := by
    rw [hy']; calc c e * (c e * γi * CoeffCombination c g v₁) = (c e * c e) * γi * CoeffCombination c g v₁ := by ring
      _ = _ := by rw [hεε]
  have h0 : ∀ v : I → Pk, c e * CoeffCombination c g v = 0 → (fun p => π (v p)) = 0 := by
    intro v hv
    have := (hP v (fun _ => 0)).2 (by rw [hv, coeffCombination_zero, mul_zero])
    rw [this]; funext p; simp
  refine ⟨y', v₁, ?_, ?_, ?_, hv₁e, hy'⟩
  · intro hz
    apply hs₁; apply h0
    have h1 : c e * CoeffCombination c g y' = 0 := by
      have := (hP y' (fun _ => 0)).1 (by rw [hz]; funext p; simp)
      rw [this, coeffCombination_zero, mul_zero]
    rw [← hv₁e]
    calc c e * CoeffCombination c g v₁ = γ * (c e * CoeffCombination c g y') := by
          rw [hy']; calc c e * CoeffCombination c g v₁ = (γ * γi) * ((c e * c e) * CoeffCombination c g v₁) := by rw [hγ, hεε, one_mul]
            _ = _ := by ring
      _ = 0 := by rw [h1, mul_zero]
  · ext w; constructor
    · intro hw
      obtain ⟨v', hv'K, hv'π⟩ := exists_lift_of_mem_systemKernel π e hs hπe he1 E2 w hw
      obtain ⟨v'', hv''Z, hv''⟩ := T21 v' ((hE2 v').1 hv'K)
      have h1 : (fun p => π (v'' p)) ∈ SystemKernel₂ π E1 := proj_mem_systemKernel π E1 v'' ((hE1 v'').2 hv''Z)
      rw [hK] at h1
      obtain ⟨a, ha⟩ := h1
      obtain ⟨â, hâ⟩ := hs a
      refine ⟨a, ?_⟩
      have h2 : c e * CoeffCombination c g v'' = c e * CoeffCombination c g (fun p => â * s₁ p) :=
        (hP _ _).1 (by rw [ha]; funext p; simp [hâ])
      have h3 : c e * CoeffCombination c g v' = c e * CoeffCombination c g (fun p => â * y' p) := by
        calc c e * CoeffCombination c g v' = c e * γi * (c e * CoeffCombination c g v'') := by
              rw [hv'']
              calc c e * CoeffCombination c g v' = (c e * c e * c e) * (γi * γ) * CoeffCombination c g v' := by rw [hεε, hεε, hγi, mul_one]
                _ = _ := by ring
          _ = c e * γi * (c e * CoeffCombination c g (fun p => â * s₁ p)) := by rw [h2]
          _ = c â * γi * (c e * c e) * (c e * CoeffCombination c g s₁) := by rw [coeffCombination_mul, hεε]; ring
          _ = c â * γi * (c e * c e) * (c e * CoeffCombination c g v₁) := by rw [hv₁e]
          _ = c e * CoeffCombination c g (fun p => â * y' p) := by
            rw [coeffCombination_mul, hy']; linear_combination (c â * γi * CoeffCombination c g v₁ * c e) * hεε
      have h4 := (hP v' (fun p => â * y' p)).2 h3
      funext p
      rw [← hv'π p, congrFun h4 p]
      simp [hâ]
    · rintro ⟨a, rfl⟩
      exact smul_mem_systemKernel_proj π E2 _ a (proj_mem_systemKernel π E2 y' ((hE2 y').2 hy'Z))
  · have hM := proj_bilinear_eq_iff_idempotent_mul_eq π c e hπe g gm g' g'' hinj'' μ μ' hμ hμ'
    ext x
    simp only [KernelTransporter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxm, hx⟩
      refine ⟨hxm, fun s' hs' => ?_⟩
      obtain ⟨v'₂, hK2, hπ2⟩ := exists_lift_of_mem_systemKernel π e hs hπe he1 E2' s' hs'
      obtain ⟨v'₁, hZ1, hv'₁⟩ := T21' v'₂ ((hE2' _).1 hK2)
      obtain ⟨x', hx'⟩ := hx _ (proj_mem_systemKernel π E1' v'₁ ((hE1' _).2 hZ1))
      refine ⟨x', ?_⟩
      choose X hX using fun a => hs (x a)
      choose X' hX' using fun b => hs (x' b)
      obtain rfl : x = fun a => π (X a) := funext fun a => (hX a).symm
      obtain rfl : x' = fun b => π (X' b) := funext fun b => (hX' b).symm
      obtain rfl : s' = fun b => π (v'₂ b) := funext fun b => (hπ2 b).symm
      have hM1 := (hM X v'₁ s₁ X').1 hx'
      refine (hM X v'₂ y' X').2 ?_
      calc c e * (CoeffCombination c gm X * CoeffCombination c g v'₂)
          = γi * γ * (c e * c e * (CoeffCombination c gm X * CoeffCombination c g v'₂)) := by rw [hγi, hεε, one_mul]
        _ = γi * (c e * (CoeffCombination c gm X * (c e * γ * CoeffCombination c g v'₂))) := by ring
        _ = γi * (c e * (CoeffCombination c g s₁ * CoeffCombination c g' X')) := by rw [← hv'₁, hM1]
        _ = γi * ((c e * CoeffCombination c g v₁) * CoeffCombination c g' X') := by rw [hv₁e]; ring
        _ = (c e * c e) * γi * CoeffCombination c g v₁ * CoeffCombination c g' X' := by rw [hεε]; ring
        _ = c e * (CoeffCombination c g y' * CoeffCombination c g' X') := by rw [hy']; ring
    · rintro ⟨hxm, hx⟩
      refine ⟨hxm, fun s' hs' => ?_⟩
      obtain ⟨v'₁, hK1, hπ1⟩ := exists_lift_of_mem_systemKernel π e hs hπe he1 E1' s' hs'
      obtain ⟨v'₂, hZ2, hv'₂⟩ := T12' v'₁ ((hE1' _).1 hK1)
      obtain ⟨x', hx'⟩ := hx _ (proj_mem_systemKernel π E2' v'₂ ((hE2' _).2 hZ2))
      refine ⟨x', ?_⟩
      choose X hX using fun a => hs (x a)
      choose X' hX' using fun b => hs (x' b)
      obtain rfl : x = fun a => π (X a) := funext fun a => (hX a).symm
      obtain rfl : x' = fun b => π (X' b) := funext fun b => (hX' b).symm
      obtain rfl : s' = fun b => π (v'₁ b) := funext fun b => (hπ1 b).symm
      have hM2 := (hM X v'₂ y' X').1 hx'
      refine (hM X v'₁ s₁ X').2 ?_
      calc c e * (CoeffCombination c gm X * CoeffCombination c g v'₁)
          = γ * γi * (c e * c e * (CoeffCombination c gm X * CoeffCombination c g v'₁)) := by rw [hγ, hεε, one_mul]
        _ = γ * (c e * (CoeffCombination c gm X * (c e * γi * CoeffCombination c g v'₁))) := by ring
        _ = γ * (c e * (CoeffCombination c g y' * CoeffCombination c g' X')) := by rw [← hv'₂, hM2]
        _ = γ * ((c e * c e) * γi * CoeffCombination c g v₁ * CoeffCombination c g' X') := by rw [hy']; ring
        _ = (γ * γi) * ((c e * CoeffCombination c g v₁) * CoeffCombination c g' X') := by rw [hεε]; ring
        _ = c e * (CoeffCombination c g s₁ * CoeffCombination c g' X') := by rw [hv₁e, hγ]; ring

theorem exists_ne_zero_mem_systemKernel_transport (hs : Function.Surjective π) (hπe : ∀ x, π x = 0 ↔ e * x = 0) (he1 : π e = 1) (hee : e * e = e)
    {I : Type} [Fintype I] (g : I → WK) (hinj : ∀ v, CoeffCombination c g v = 0 → v = 0)
    (Wk : Subring WK) (hsW : ∀ v, CoeffCombination c g v ∈ Wk) (γ γi : WK) (hγW : γ ∈ Wk) (hγiW : γi ∈ Wk) (heW : c e ∈ Wk) (hγ : γ * γi = 1)
    (Z1 Z2 : WK → Prop) (hT : ∀ s, Z2 s ↔ Z1 (γ * s)) (hε1 : ∀ s, Z1 s → Z1 (c e * s)) (hε2 : ∀ s, Z2 s → Z2 (c e * s))
    (ho1 : ∀ s ∈ Wk, Z1 s → ∃ v, s = CoeffCombination c g v) (ho2 : ∀ s ∈ Wk, Z2 s → ∃ v, s = CoeffCombination c g v)
    (E1 E2 : Set (I → Pk))
    (hE1 : ∀ v, (∀ r0 ∈ E1, ∑ p, r0 p * v p = 0) ↔ Z1 (CoeffCombination c g v))
    (hE2 : ∀ v, (∀ r0 ∈ E2, ∑ p, r0 p * v p = 0) ↔ Z2 (CoeffCombination c g v))
    (hw : ∃ w ∈ SystemKernel₂ π E2, w ≠ 0) : ∃ w ∈ SystemKernel₂ π E1, w ≠ 0 := by
  obtain ⟨w, hw, hw0⟩ := hw
  have hP := proj_eq_iff_idempotent_mul_coeffCombination_eq π c e hπe g hinj
  have hεε : c e * c e = c e := by rw [← map_mul, hee]
  obtain ⟨-, T21⟩ := coeffCombination_transport_idempotent c e g Wk hsW γ γi hγW hγiW heW hγ Z1 Z2 hT hε1 hε2 ho1 ho2
  obtain ⟨v', hv'K, hv'π⟩ := exists_lift_of_mem_systemKernel π e hs hπe he1 E2 w hw
  obtain ⟨v'', hv''Z, hv''⟩ := T21 v' ((hE2 v').1 hv'K)
  refine ⟨_, proj_mem_systemKernel π E1 v'' ((hE1 v'').2 hv''Z), fun hz => hw0 ?_⟩
  have h1 : c e * CoeffCombination c g v'' = c e * CoeffCombination c g (fun _ => 0) :=
    (hP _ _).1 (by rw [hz]; funext p; simp)
  rw [coeffCombination_zero, mul_zero] at h1
  have h2 : c e * CoeffCombination c g v' = c e * CoeffCombination c g (fun _ => 0) := by
    rw [coeffCombination_zero, mul_zero]
    calc c e * CoeffCombination c g v' = γi * (c e * CoeffCombination c g v'') := by
          rw [hv'']; linear_combination (-(c e * CoeffCombination c g v')) * hγ + (-(γ * γi * CoeffCombination c g v')) * hεε
      _ = 0 := by rw [h1, mul_zero]
  have h3 := (hP v' (fun _ => 0)).2 h2
  funext p; rw [← hv'π p, congrFun h3 p]; simp

end A2
end PadicSections.G.LocalCurveModels.Q
