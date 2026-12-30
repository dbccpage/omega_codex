import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.QuotientGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.CuspData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.KummerTheory.Main

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {m : ℕ} {y : Fin (m + 2) → K} {ε : ℕ+ → Ω}
  {O : Fin (m + 2) → ValuationSubring Ω} {ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω)} {OI : ValuationSubring Ω}
  {νI : Ω ≃ₐ[RatFunc K] Ω}

omit [Field K] [CharZero K] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
  [IsAlgClosure (RatFunc K) Ω] in
theorem character_one_eq_zero {E : Type} [Group E] [TopologicalSpace E] {F : Subgroup E} {M : ℕ+} {l : E → ZMod M}
    (hl : IsCharacterModOn F M l) : l 1 = 0 := by
  have h := hl.2 1 F.one_mem 1 F.one_mem
  rw [one_mul] at h
  have h2 : l 1 + l 1 = l 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

omit [Field K] [CharZero K] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
  [IsAlgClosure (RatFunc K) Ω] in
theorem isLocallyConstant_comp_subgroup_map {G E Z : Type} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E] (π : G →* E)
    (hπ : Continuous π) (A : Subgroup G) (F : Subgroup E) (hAF : ∀ a ∈ A, π a ∈ F) (l : E → Z)
    (hl : IsLocallyConstant (fun u : F => l u)) : IsLocallyConstant (fun a : A => l (π a)) := by
  let g : A → F := fun a => ⟨π a, hAF a a.2⟩
  have hc : Continuous g := (hπ.comp continuous_subtype_val).subtype_mk _
  exact hl.comp_continuous hc

def nv (ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω)) (νI : Ω ≃ₐ[RatFunc K] Ω) : Fin (m + 3) → (Ω ≃ₐ[RatFunc K] Ω) :=
  Fin.lastCases νI ν

def xx (y : Fin (m + 2) → K) (ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω)) (νI : Ω ≃ₐ[RatFunc K] Ω) :
    Fin (m + 3) → PuncturedLineQuotientGroup (Ω := Ω) y := fun c => ((nv ν νI c : Ω ≃ₐ[RatFunc K] Ω) : PuncturedLineQuotientGroup (Ω := Ω) y)

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] [Algebra K Ω] in
theorem nv_castSucc (c : Fin (m + 2)) : nv ν νI c.castSucc = ν c := Fin.lastCases_castSucc _

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] [Algebra K Ω] in
theorem nv_apply_last : nv ν νI (Fin.last (m + 2)) = νI := Fin.lastCases_last

theorem nv_mem_geo (h : LineCuspData y ε O ν OI νI) (c : Fin (m + 3)) : nv ν νI c ∈ Geo K Ω := by
  induction c using Fin.lastCases with
  | last => rw [nv_apply_last]; exact h.inertiaAtInfty.1
  | cast c => rw [nv_castSucc]; exact (h.ine c).1

theorem kernel_character_eq_kummerCharacter (h : LineCuspData y ε O ν OI νI) {M : ℕ+} {r : Fin (m + 2) → Ω}
    (hr : ∀ c, r c ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c))
    {l : PuncturedLineQuotientGroup (Ω := Ω) y → ZMod M} (hl : IsCharacterModOn (gp y).ker M l) : ∀ γ ∈ Geo K Ω,
      γ (∏ c, r c ^ (l ((ν c : Ω ≃ₐ[RatFunc K] Ω) : PuncturedLineQuotientGroup (Ω := Ω) y)).val) =
        ε M ^ (l (γ : PuncturedLineQuotientGroup (Ω := Ω) y)).val * ∏ c, r c ^ (l ((ν c : Ω ≃ₐ[RatFunc K] Ω) : PuncturedLineQuotientGroup (Ω := Ω) y)).val := by
  have hχ : IsCharacterModOn (Geo K Ω) M (fun γ => l (γ : PuncturedLineQuotientGroup (Ω := Ω) y)) := by
    refine ⟨?_, fun u hu v hv => ?_⟩
    · exact isLocallyConstant_comp_subgroup_map (QuotientGroup.mk' (N0 (Ω := Ω) y)) QuotientGroup.continuous_mk (Geo K Ω) (gp y).ker
        (fun a ha => (mem_ker_lineQuotientProjection y a).2 ha) l hl.1
    · show l ((u * v : Ω ≃ₐ[RatFunc K] Ω) : PuncturedLineQuotientGroup (Ω := Ω) y) = l (u : PuncturedLineQuotientGroup (Ω := Ω) y) + l (v : PuncturedLineQuotientGroup (Ω := Ω) y)
      rw [QuotientGroup.mk_mul]; exact hl.2 _ ((mem_ker_lineQuotientProjection y u).2 hu) _ ((mem_ker_lineQuotientProjection y v).2 hv)
  exact AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory.character_eq_kummer_of_unramified K Ω (m + 2) y M (ε M) (fun γ => l (γ : PuncturedLineQuotientGroup (Ω := Ω) y)) r ν O h.inj (h.prim M) hχ
    (fun O' a hA hne γ hγ => by
      show l (γ : PuncturedLineQuotientGroup (Ω := Ω) y) = 0
      rw [mk_eq_one_of_mem_outsideInertia y ⟨O', a, hA, hne, hγ⟩]; exact character_one_eq_zero hl)
    (fun c => ⟨h.pt c, h.ine c, hr c, h.act c M (r c) (hr c)⟩)

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
