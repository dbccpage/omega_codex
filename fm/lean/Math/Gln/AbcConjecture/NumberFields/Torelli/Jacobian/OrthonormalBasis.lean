import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

private theorem exists_orthonormal_of_form {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : V → V → ℂ) (hsymm : ∀ x y, conj (B x y) = B y x)
    (hpos : ∀ x, 0 ≤ (B x x).re) (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (r : ℂ) x y, B (r • x) y = r * B x y) (hdef : ∀ x, B x x = 0 → x = 0) :
    ∃ e : Fin (Module.finrank ℂ V) → V, (∀ i j, B (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ x, ∃ v : Fin (Module.finrank ℂ V) → ℂ, x = ∑ j, v j • e j := by
  let cd : InnerProductSpace.Core ℂ V :=
    { inner := fun x y => B y x
      conj_inner_symm := fun x y => hsymm x y
      re_inner_nonneg := fun x => hpos x
      add_left := fun x y z => by
        rw [← hsymm (x + y) z, hadd, map_add, hsymm, hsymm]
      smul_left := fun x y r => by
        rw [← hsymm (r • x) y, hsmul, map_mul, hsymm]
      definite := fun x h => hdef x h }
  let _ : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  let b := stdOrthonormalBasis ℂ V
  refine ⟨fun i => b i, fun i j => ?_, fun x => ⟨b.repr x, (b.sum_repr x).symm⟩⟩
  have h := orthonormal_iff_ite.mp b.orthonormal j i
  change B (b i) (b j) = _ at h
  rw [h]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

private theorem eq_zero_of_holAt_of_eventuallyEq {S : Surf} {a : S.C → ℂ}
    (ha : ∀ P, S.HolAt 1 a P) (h0 : a =ᶠ[cofinite] 0) : a = 0 := by
  funext P
  have htop : S.ord 1 a P = ⊤ := Surf.ord_eq_top_iff.mpr (Surf.nhdsNE_le_cofinite P h0)
  exact (ha P).ord_pos_iff.mp (by rw [htop]; exact WithTop.coe_lt_top 0)

private def holForms (S : Surf) : Submodule ℂ (S.C → ℂ) where
  carrier := {a | ∀ P, S.HolAt 1 a P}
  zero_mem' := fun _ => Surf.HolAt.zero
  add_mem' := fun ha hb P => (ha P).add (hb P)
  smul_mem' := fun r _ ha P => (ha P).const_mul r

private theorem intble_mul_conj {S : Surf} {a b : S.C → ℂ} (ha : ∀ P, S.HolAt 1 a P)
    (hb : ∀ P, S.HolAt 1 b P) : S.AreaIntegrable fun P => a P * conj (b P) := by
  refine Surf.areaIntegrable_of_surfaceContDiffAt fun P => ?_
  have h := ((ha P).smoothAt.surfaceContDiffAt_of_smoothAt 0).mul ((hb P).smoothAt.surfaceContDiffAt_of_smoothAt 0).conj
  rwa [add_zero, zero_add] at h

private theorem finiteDimensional_holForms [UptoEnergy] (S : Surf) :
    FiniteDimensional ℂ (holForms S) := by
  by_cases h : ∃ a₀ : S.C → ℂ, (∀ P, S.HolAt 1 a₀ P) ∧ a₀ ≠ 0
  swap
  · push Not at h
    have hbot : holForms S = ⊥ := by
      ext a
      rw [Submodule.mem_bot]
      exact ⟨fun ha => h a ha, fun ha => ha ▸ (holForms S).zero_mem⟩
    rw [hbot]
    infer_instance
  obtain ⟨a₀, ha₀, hne⟩ := h
  obtain ⟨K, hK⟩ : ∃ K, S.IsDiv 1 a₀ K := by
    rcases (show S.IsMeromorphicTensor 1 a₀ from fun P => (ha₀ P).merAt).zero_or_div with h | h
    · exact absurd (eq_zero_of_holAt_of_eventuallyEq ha₀ h) hne
    · exact h
  obtain ⟨Φ⟩ := S.exists_functionField₂
  have := Φ.V.finite_L K
  have uniq : ∀ {b : S.C → ℂ} {f g : Φ.F}, (b =ᶠ[cofinite] fun P => Φ.r f P * a₀ P) →
      (b =ᶠ[cofinite] fun P => Φ.r g P * a₀ P) → f = g := by
    intro b f g hf hg
    apply Φ.eq_of_r
    filter_upwards [hf, hg, hK.eventually_ne] with P e₁ e₂ hP
    exact mul_right_cancel₀ hP (e₁.symm.trans e₂)
  have ex : ∀ b : holForms S, ∃ f, (b : S.C → ℂ) =ᶠ[cofinite] fun P => Φ.r f P * a₀ P :=
    fun b => Φ.exists_ratio hK fun P => (b.2 P).merAt
  choose c hc using ex
  have mem : ∀ b, c b ∈ Φ.V.L K := fun b => by
    have h := (Φ.mem_L_iff (D := 0) hK (hc b)).mpr fun P => by
      simpa using (b.2 P).ord_nonneg
    rwa [add_zero] at h
  let ρ : holForms S →ₗ[ℂ] Φ.V.L K :=
    { toFun := fun b => ⟨c b, mem b⟩
      map_add' := fun x y => by
        refine Subtype.ext (uniq (hc (x + y)) ?_)
        filter_upwards [hc x, hc y, Φ.add (c x) (c y)] with P ex ey e
        simp only [Submodule.coe_add, Pi.add_apply] at e ⊢
        rw [e, ex, ey]
        ring
      map_smul' := fun t x => by
        refine Subtype.ext (uniq (hc (t • x)) ?_)
        filter_upwards [hc x, Φ.r_smul t (c x)] with P ex e
        simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul] at e ⊢
        rw [e, ex]
        ring }
  refine Module.Finite.of_injective ρ (LinearMap.ker_eq_bot.mp ?_)
  refine LinearMap.ker_eq_bot'.mpr fun b hb => Subtype.ext ?_
  have h0 : c b = 0 := congrArg Subtype.val hb
  have hb0 := hc b
  rw [h0, Φ.r_zero] at hb0
  have hb1 : (b : S.C → ℂ) =ᶠ[cofinite] 0 := by
    filter_upwards [hb0] with P e
    simpa using e
  exact eq_zero_of_holAt_of_eventuallyEq b.2 hb1

theorem Abel.basisExists_proof [UptoEnergy] : BasisExists := by
  intro S
  have := finiteDimensional_holForms S
  obtain ⟨e, he, hall⟩ := exists_orthonormal_of_form (V := holForms S)
    (fun x y => S.int fun P => (x : S.C → ℂ) P * conj ((y : S.C → ℂ) P))
    (fun x y => by
      rw [← Surf.int_conj]
      congr 1
      funext P
      simp [mul_comm])
    (fun x => by
      rw [Surf.int_mul_conj]
      simpa using Surf.formNormSq_nonneg (S := S) x)
    (fun x y z => by
      simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      exact Surf.int_add (intble_mul_conj x.2 z.2) (intble_mul_conj y.2 z.2))
    (fun r x y => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact Surf.int_const_mul (h := fun P => (x : S.C → ℂ) P * conj ((y : S.C → ℂ) P)) r)
    (fun x h => by
      rw [Surf.int_mul_conj] at h
      exact Subtype.ext (Surf.eq_zero_of_formNormSq_eq_zero (fun P => (x.2 P).smoothAt.surfaceContDiffAt_of_smoothAt 0)
        (by exact_mod_cast h)))
  have hg : S.genus = Module.finrank ℂ (holForms S) := by
    show Module.finrank ℂ (Submodule.span ℂ {a | ∀ P, S.HolAt 1 a P}) = _
    rw [show Submodule.span ℂ {a | ∀ P, S.HolAt 1 a P} = holForms S from
      Submodule.span_eq (holForms S)]
  rw [hg]
  refine ⟨fun j => (e j : S.C → ℂ), ⟨fun j P => (e j).2 P, fun i j => he i j, fun a ha => ?_⟩⟩
  obtain ⟨v, hv⟩ := hall ⟨a, ha⟩
  refine ⟨v, ?_⟩
  have h := congrArg Subtype.val hv
  simpa [Submodule.coe_sum] using h

end AbcNumberFields.Torelli
