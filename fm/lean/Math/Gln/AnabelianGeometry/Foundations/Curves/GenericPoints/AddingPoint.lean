import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.OneDimensionalSections

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [IsAlgClosed ka] [Field K] [Algebra ka K]

theorem finrank_sections_add_point_eq_one (hF : B.IsFunField ka K) {g : ℕ} (hg : B.IsGenus ka K (g : ℤ)) (KK : B.HDiv ka K)
    (hRR : ∀ D : B.HDiv ka K, (Module.finrank ka (B.LSp D) : ℤ) - Module.finrank ka (B.LSp (KK - D)) =
      B.HDiv.deg D + 1 - g)
    (m : ℕ) (hm : m + 1 ≤ g) (u : Fin m → B.HPlace ka K)
    (hu1 : Module.finrank ka (B.LSp (∑ i, Finsupp.single (u i) (1 : ℤ))) = 1) (x : B.HPlace ka K) (ω : K)
    (hω : ω ∈ B.LSp (KK - ∑ i, Finsupp.single (u i) (1 : ℤ))) (hω0 : ω ≠ 0)
    (hxv : (dvF ka ω + (KK - ∑ i, Finsupp.single (u i) (1 : ℤ))) x = 0) :
    Module.finrank ka (B.LSp (Finsupp.single x 1 + ∑ i, Finsupp.single (u i) (1 : ℤ))) = 1 := by
  obtain ⟨-, hu, hd, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base ka K hF
  set D : B.HDiv ka K := ∑ i, Finsupp.single (u i) (1 : ℤ) with hD
  have hsd : ∀ s : Finset (Fin m),
      B.HDiv.deg (∑ i ∈ s, Finsupp.single (u i) (1 : ℤ) : B.HDiv ka K) = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [deg_eq_sum_of_forall_deg_eq_one hdeg]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, deg_add_of_forall_deg_eq_one hdeg, deg_single_of_forall_deg_eq_one₂ hdeg, ih,
        Finset.card_insert_of_notMem ha]
      push_cast; ring
  have hDdeg : D.deg = m := by
    rw [hD, hsd, Finset.card_univ, Fintype.card_fin]
  have r1 := hRR D
  rw [hu1, hDdeg] at r1
  have hnot : ω ∉ B.LSp (KK - (Finsupp.single x 1 + D)) := by
    intro h
    have h2 := (mem_riemannRochSpace_iff_functionDivisor_add_nonneg hu hd hω0 _).1 h x
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.single_eq_same] at h2 hxv
    omega
  have hfin := (hg.1 (KK - D)).1
  have hlt : Module.finrank ka (B.LSp (KK - (Finsupp.single x 1 + D))) <
      Module.finrank ka (B.LSp (KK - D)) := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (riemannRochSpace_mono₄ ?_) (fun heq => hnot (heq ▸ hω))
    intro V
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply]
    rw [Finsupp.single_apply]
    split_ifs <;> omega
  have r2 := hRR (Finsupp.single x 1 + D)
  rw [deg_add_of_forall_deg_eq_one hdeg, deg_single_of_forall_deg_eq_one₂ hdeg, hDdeg] at r2
  have hfin2 := (hg.1 (Finsupp.single x 1 + D)).1
  have hge : 1 ≤ Module.finrank ka (B.LSp (Finsupp.single x 1 + D)) := by
    have hle : B.LSp D ≤ B.LSp (Finsupp.single x 1 + D) :=
      riemannRochSpace_mono₄ (le_add_of_nonneg_left (Finsupp.single_nonneg.2 zero_le_one))
    have := Submodule.finrank_mono hle
    omega
  push_cast at r1 r2
  have h3 : (Module.finrank ka (B.LSp (KK - (Finsupp.single x 1 + D))) : ℤ) <
      Module.finrank ka (B.LSp (KK - D)) := by exact_mod_cast hlt
  have h4 : (1 : ℤ) ≤ Module.finrank ka (B.LSp (Finsupp.single x 1 + D)) := by exact_mod_cast hge
  have h5 : (Module.finrank ka (B.LSp (Finsupp.single x 1 + D)) : ℤ) = 1 := by linarith
  exact_mod_cast h5

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
