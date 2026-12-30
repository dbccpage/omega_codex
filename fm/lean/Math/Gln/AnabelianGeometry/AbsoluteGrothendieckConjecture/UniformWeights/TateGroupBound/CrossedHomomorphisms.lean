import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.LocallyConstantFunctions

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound
open Classical Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
variable {X Y Z : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]
  [AddCommGroup Z] [Module (ZMod p) Z]

def isLocConstCrossedHom (s : Representation (ZMod p) Γ Y) (c : Γ → Y) : Prop :=
  IsLocallyConstant c ∧ ∀ y z, c (y * z) = c y + s y (c z)

def firstCohomologyVanishes (s : Representation (ZMod p) Γ Y) : Prop :=
  ∀ c, isLocConstCrossedHom s c → ∃ m, ∀ u, c u = s u m - m

def secondCohomologyVanishes {d : ℕ} (ρ : Fin d → MonoidAlgebra (ZMod p) Γ) (s : Representation (ZMod p) Γ Y) : Prop :=
  ∀ m, ∃ v : Fin d → Y, ∑ i : Fin d, s.asAlgebraHom (ρ i) (v i) = m

def foxSecondClause {d : ℕ} (a : Fin d → Γ) (ρ : Fin d → MonoidAlgebra (ZMod p) Γ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module (ZMod p) M] (r : Representation (ZMod p) Γ M), HasOpenStabilizers p r →
      ∀ m : Fin d → M, ∑ i : Fin d, r.asAlgebraHom (ρ i) (m i) = 0 ↔
        ∃ c : Γ → M, IsLocallyConstant c ∧ (∀ y z : Γ, c (y * z) = c y + r y (c z)) ∧ ∀ i : Fin d, c (a i) = m i

theorem map_asAlgebraHom_of_equivariant (sX : Representation (ZMod p) Γ X) (sY : Representation (ZMod p) Γ Y) (f : X →ₗ[ZMod p] Y)
    (hf : ∀ g v, f (sX g v) = sY g (f v)) (a : MonoidAlgebra (ZMod p) Γ) (v : X) :
    f (sX.asAlgebraHom a v) = sY.asAlgebraHom a (f v) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simp [Representation.asAlgebraHom_of, hf]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]

theorem moduleCrossedHom_one (s : Representation (ZMod p) Γ Y) (c : Γ → Y) (hc : isLocConstCrossedHom s c) : c 1 = 0 := by
  have := hc.2 1 1; simp at this; exact this

theorem moduleCrossedHom_ext_of_dense {d : ℕ} (a : Fin d → Γ) (hD : (Subgroup.closure (Set.range a)).topologicalClosure = ⊤)
    (s : Representation (ZMod p) Γ Y) (c c' : Γ → Y) (hc : isLocConstCrossedHom s c) (hc' : isLocConstCrossedHom s c')
    (h : ∀ i, c (a i) = c' (a i)) (u : Γ) : c u = c' u := by
  let D : Γ → Y := fun u => c u - c' u
  have hDc : IsLocallyConstant D := hc.1.sub hc'.1
  have hD1 : ∀ y z, D (y * z) = D y + s y (D z) := fun y z => by
    simp only [D, hc.2, hc'.2, map_sub]; abel
  let K : Subgroup Γ :=
    { carrier := {u | D u = 0}
      mul_mem' := fun {y z} hy hz => by simp only [Set.mem_setOf_eq] at *; rw [hD1, hy, hz, map_zero, add_zero]
      one_mem' := by show c 1 - c' 1 = 0; rw [moduleCrossedHom_one s c hc, moduleCrossedHom_one s c' hc', sub_zero]
      inv_mem' := fun {y} hy => by
        simp only [Set.mem_setOf_eq] at *
        have e := hD1 y y⁻¹
        rw [mul_inv_cancel, hy, zero_add] at e
        have e1 : D 1 = 0 := by show c 1 - c' 1 = 0; rw [moduleCrossedHom_one s c hc, moduleCrossedHom_one s c' hc', sub_zero]
        rw [e1] at e
        have := congrArg (s y⁻¹) e
        rw [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this
        exact this.symm }
  have hK : IsClosed (K : Set Γ) := hDc.isClosed_fiber 0
  have h1 : Subgroup.closure (Set.range a) ≤ K := by
    rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; show c (a i) - c' (a i) = 0; rw [h i, sub_self]
  have h2 : (⊤ : Subgroup Γ) ≤ K := hD ▸ Subgroup.topologicalClosure_minimal _ h1 hK
  have : D u = 0 := h2 (Subgroup.mem_top u)
  exact sub_eq_zero.1 this

theorem moduleCrossedHom_principal (s : Representation (ZMod p) Γ Y) (hs : HasOpenStabilizers p s) (m : Y) : isLocConstCrossedHom s (fun u => s u m - m) := by
  refine ⟨isLocallyConstant_of_mul_right_invariant₂ _ _ (hs m) (by simp) fun y w hw => ?_, fun y z => ?_⟩
  · simp only [map_mul, Module.End.mul_apply]; rw [show s w m = m from hw]
  · simp only [map_mul, Module.End.mul_apply, map_sub]; abel

theorem fixed_of_fixed_by_generators {d : ℕ} (a : Fin d → Γ) (hD : (Subgroup.closure (Set.range a)).topologicalClosure = ⊤)
    (s : Representation (ZMod p) Γ Y) (hs : HasOpenStabilizers p s) (m : Y) (h : ∀ i, s (a i) m = m) (u : Γ) : s u m = m := by
  have := moduleCrossedHom_ext_of_dense a hD s _ (fun _ => 0) (moduleCrossedHom_principal s hs m)
    ⟨IsLocallyConstant.const 0, fun y z => by simp⟩ (fun i => by simp [h i]) u
  exact sub_eq_zero.1 this

variable {d : ℕ} {a : Fin d → Γ} {ρ : Fin d → MonoidAlgebra (ZMod p) Γ}

theorem H2_quot (sX : Representation (ZMod p) Γ X) (sY : Representation (ZMod p) Γ Y) (π : X →ₗ[ZMod p] Y)
    (hπ : ∀ g v, π (sX g v) = sY g (π v)) (hs : Function.Surjective π) (h : secondCohomologyVanishes ρ sX) : secondCohomologyVanishes ρ sY := by
  intro m
  obtain ⟨b, rfl⟩ := hs m
  obtain ⟨v, hv⟩ := h b
  exact ⟨fun i => π (v i), by rw [← hv, map_sum]; simp only [map_asAlgebraHom_of_equivariant sX sY π hπ]⟩

theorem firstCohomologyVanishes_quotient (hD : (Subgroup.closure (Set.range a)).topologicalClosure = ⊤) (hF : foxSecondClause (p := p) a ρ)
    (sX : Representation (ZMod p) Γ X) (sY : Representation (ZMod p) Γ Y) (sZ : Representation (ZMod p) Γ Z)
    (hX : HasOpenStabilizers p sX) (hY : HasOpenStabilizers p sY) (hZ : HasOpenStabilizers p sZ)
    (i : X →ₗ[ZMod p] Y) (π : Y →ₗ[ZMod p] Z) (hi : ∀ g v, i (sX g v) = sY g (i v))
    (hπ : ∀ g v, π (sY g v) = sZ g (π v)) (hs : Function.Surjective π) (hex : Function.Exact i π)
    (h1 : firstCohomologyVanishes sY) (h2 : secondCohomologyVanishes ρ sX) : firstCohomologyVanishes sZ := by
  intro c hc
  have hc0 : ∑ j : Fin d, sZ.asAlgebraHom (ρ j) (c (a j)) = 0 :=
    (hF Z sZ hZ (fun j => c (a j))).2 ⟨c, hc.1, hc.2, fun _ => rfl⟩
  let w : Fin d → Y := fun j => Function.surjInv hs (c (a j))
  have hw : ∀ j, π (w j) = c (a j) := fun j => Function.surjInv_eq hs _
  have e1 : π (∑ j : Fin d, sY.asAlgebraHom (ρ j) (w j)) = 0 := by
    rw [map_sum]; simp only [map_asAlgebraHom_of_equivariant sY sZ π hπ, hw]; exact hc0
  obtain ⟨α, hα⟩ := (hex _).1 e1
  obtain ⟨β, hβ⟩ := h2 α
  have e2 : ∑ j : Fin d, sY.asAlgebraHom (ρ j) (w j - i (β j)) = 0 := by
    simp only [map_sub, Finset.sum_sub_distrib, ← map_asAlgebraHom_of_equivariant sX sY i hi, ← map_sum, hβ, hα, sub_self]
  obtain ⟨c', hc'1, hc'2, hc'3⟩ := (hF Y sY hY _).1 e2
  obtain ⟨b, hb⟩ := h1 c' ⟨hc'1, hc'2⟩
  refine ⟨π b, fun u => ?_⟩
  have hpi : isLocConstCrossedHom sZ (fun u => π (c' u)) :=
    ⟨hc'1.comp π, fun y z => by simp only [hc'2, map_add, hπ]⟩
  have := moduleCrossedHom_ext_of_dense a hD sZ c _ hc hpi (fun j => by
    simp only [hc'3, map_sub, hw]
    rw [(hex _).2 ⟨β j, rfl⟩, sub_zero]) u
  rw [this, hb, map_sub, hπ]

theorem exists_invariant_lift_of_firstCohomologyVanishes (sX : Representation (ZMod p) Γ X) (sY : Representation (ZMod p) Γ Y)
    (sZ : Representation (ZMod p) Γ Z) (hY : HasOpenStabilizers p sY)
    (i : X →ₗ[ZMod p] Y) (π : Y →ₗ[ZMod p] Z) (hi : ∀ g v, i (sX g v) = sY g (i v))
    (hπ : ∀ g v, π (sY g v) = sZ g (π v)) (hinj : Function.Injective i) (hs : Function.Surjective π)
    (hex : Function.Exact i π) (h1 : firstCohomologyVanishes sX) (z : Z) (hz : ∀ u, sZ u z = z) :
    ∃ y, (∀ u, sY u y = y) ∧ π y = z := by
  obtain ⟨b, rfl⟩ := hs z
  have hk : ∀ u, ∃ v, i v = sY u b - b := fun u => (hex _).1 (by rw [map_sub, hπ, hz, sub_self])
  choose D hD using hk
  have hCH : isLocConstCrossedHom sX D := by
    refine ⟨?_, fun y z => hinj ?_⟩
    · have : IsLocallyConstant (fun u => sY u b - b) := (moduleCrossedHom_principal sY hY b).1
      have e : D = (fun v => if h : ∃ w, i w = v then h.choose else 0) ∘ (fun u => sY u b - b) := by
        funext u; simp only [Function.comp, dif_pos (⟨D u, hD u⟩ : ∃ w, i w = sY u b - b)]
        exact hinj (by rw [(⟨D u, hD u⟩ : ∃ w, i w = sY u b - b).choose_spec, hD])
      rw [e]; exact this.comp _
    · rw [map_add, hi, hD, hD, hD, map_mul, Module.End.mul_apply, map_sub]; abel
  obtain ⟨m, hm⟩ := h1 D hCH
  refine ⟨b - i m, fun u => ?_, ?_⟩
  · rw [map_sub, ← hi, ← sub_eq_zero]
    have : i (sX u m) = i (D u) + i m := by rw [hm, map_sub]; abel
    rw [this, hD]; abel
  · rw [map_sub, (hex _).2 ⟨m, rfl⟩, sub_zero]

end
end AbsoluteGrothendieck.UniformWeights.TateGroupBound
