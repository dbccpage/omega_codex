import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupCusps.ProcyclicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupCusps.DoubleCosetRepresentatives
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem cuspData_cyc_conj_eq_inf {n m : ℕ} (x : Fin n → F) (V : Subgroup F) (hV : IsOpen (V : Set F))
    (cu : Fin (m + 1) → Fin n) (τ : Fin (m + 1) → F) (μ : Fin (m + 1) → ℕ) (y : Fin (m + 1) → V)
    (hC : CuspData x V cu τ μ y) (e : Fin (m + 1)) (v : F) (hv : v ∈ V) :
    Cyc (v * y e * v⁻¹) = Cyc (v * τ e * x (cu e) * (v * τ e)⁻¹) ⊓ V := by
  obtain ⟨hy, _, hμ⟩ := hC.1 e
  have h1 : ∀ a : ℕ, (v * τ e * x (cu e) * (v * τ e)⁻¹) ^ a = v * (τ e * x (cu e) ^ a * (τ e)⁻¹) * v⁻¹ := by
    intro a; rw [conj_pow]; group
  have h2 := cyc_pow_eq_cyc_inf₂ V hV (v * τ e * x (cu e) * (v * τ e)⁻¹) (μ e) (by
    intro a
    rw [h1, ← hμ a, V.mul_mem_cancel_right (V.inv_mem hv), V.mul_mem_cancel_left hv])
  rw [← h2, h1, hy]

theorem cuspData_sum_isHom_eq_zero {g n m : ℕ} (α β : Fin g → F) (x : Fin n → F) (hrel : rel α β x = 1)
    (V : Subgroup F) [V.FiniteIndex]
    (cu : Fin (m + 1) → Fin n) (τ : Fin (m + 1) → F) (μ : Fin (m + 1) → ℕ) (y : Fin (m + 1) → V)
    (hC : CuspData x V cu τ μ y) (l : F → ℤ_[p]) (hl : IsHom p V l) : ∑ e, l (y e) = 0 := by
  classical
  have hl1 : l 1 = 0 := by
    have := hl.2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    exact left_eq_add.1 this
  let ϕ : V →* Multiplicative ℤ_[p] :=
    { toFun := fun v => Multiplicative.ofAdd (l v)
      map_one' := by simp [hl1]
      map_mul' := fun a b => by
        rw [← ofAdd_add]; congr 1; exact hl.2 a a.2 b b.2 }
  have hT : ∀ c, MonoidHom.transfer ϕ (x c) = ∏ e : {e // cu e = c}, ϕ (y e) := by
    intro c
    refine transfer_eq_prod_double_coset_reps V ϕ (x c) (fun e : {e // cu e = c} => τ e) (fun e => μ e) (fun e => y e)
      ?_ ?_ ?_ ?_
    · rintro ⟨e, rfl⟩; exact (hC.1 e).1
    · rintro ⟨e, rfl⟩; exact (hC.1 e).2.1
    · rintro ⟨e, rfl⟩; exact (hC.1 e).2.2
    · intro t
      obtain ⟨e, ⟨he, h⟩, hu⟩ := hC.2.2 c t
      refine ⟨⟨e, he⟩, h, ?_⟩
      rintro ⟨e', he'⟩ h'
      exact Subtype.ext (hu e' ⟨he', h'⟩)
  have h1 : MonoidHom.transfer ϕ (rel α β x) = ∏ c, MonoidHom.transfer ϕ (x c) := by
    unfold rel
    rw [map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, List.prod_ofFn,
      List.prod_ofFn]
    have : ∀ i, ((MonoidHom.transfer ϕ) ∘ fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹) i = 1 := by
      intro i
      simp only [Function.comp, map_mul, map_inv]
      rw [mul_comm (MonoidHom.transfer ϕ (α i)), mul_inv_cancel_right, mul_inv_cancel]
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_const_one, one_mul]
    rfl
  rw [hrel, map_one] at h1
  have h2 : ∏ c, MonoidHom.transfer ϕ (x c) = ∏ e, ϕ (y e) := by
    rw [Finset.prod_congr rfl (fun c _ => hT c)]
    exact Fintype.prod_fiberwise cu (fun e => ϕ (y e))
  rw [h2] at h1
  have h3 : ∏ e, ϕ (y e) = Multiplicative.ofAdd (∑ e, l (y e)) := (ofAdd_sum _ _).symm
  rw [h3] at h1
  exact ofAdd_eq_one.1 h1.symm

theorem cuspLogarithm_holds₂ : CuspProperty p := by
  intro F _ _ _ _ _ _ g n α β x _ hM V hV
  have hfin : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨fun c1 => exists_cuspData_last_eq x V c1, ?_⟩
  intro m cu τ μ y hC
  refine ⟨⟨?_, ?_⟩, ?_, fun l hl => cuspData_sum_isHom_eq_zero p α β x hM.2.2.1 V cu τ μ y hC l hl⟩
  · intro e
    refine ⟨cu e, τ e, ?_⟩
    have := cuspData_cyc_conj_eq_inf x V hV cu τ μ y hC e 1 V.one_mem
    simpa using this
  · intro c t
    obtain ⟨e, ⟨rfl, v, hv, a, rfl⟩, _⟩ := hC.2.2 c t
    refine ⟨e, v, hv, ?_⟩
    rw [cuspData_cyc_conj_eq_inf x V hV cu τ μ y hC e v hv]
    congr 2
    group
  · have := cuspData_cyc_conj_eq_inf x V hV cu τ μ y hC (Fin.last m) 1 V.one_mem
    rw [hC.2.1] at this
    simpa using this

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
