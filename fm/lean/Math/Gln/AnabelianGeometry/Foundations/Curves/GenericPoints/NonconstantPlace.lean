import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.RiemannRochDimension

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

theorem exists_section_not_vanishing_at_nonconstant_place (hF : IsConstantCompositum k L κ F) (up : B.HPlace k L → B.HPlace κ F)
    (hup : ∀ y, (up y).1.comap (algebraMap L F) = y.1)
    (hdiv : ∀ f : L, f ≠ 0 → dvF κ (algebraMap L F f) = Finsupp.mapDomain up (dvF k f))
    {g : ℕ} (hgL : B.IsGenus k L (g : ℤ)) (hgF : B.IsGenus κ F (g : ℤ)) (KK : B.HDiv κ F)
    (hRR : ∀ D : B.HDiv κ F, (Module.finrank κ (B.LSp D) : ℤ) - Module.finrank κ (B.LSp (KK - D)) =
      B.HDiv.deg D + 1 - g)
    (i : ℕ) (hi : i < g) (y : Fin i → B.HPlace k L) (P : B.HPlace κ F) (hP : ∀ z, P ≠ up z) :
    ∃ ω : F, ω ≠ 0 ∧ ω ∈ B.LSp (KK - ∑ j : Fin i, Finsupp.single (up (y j)) (1 : ℤ)) ∧
      (dvF κ ω + (KK - ∑ j : Fin i, Finsupp.single (up (y j)) (1 : ℤ))) P = 0 := by
  obtain ⟨-, hu, hd, h00, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k L hF.1
  obtain ⟨-, huF, hdF, -, -, hdegF, -⟩ := PadicSections.V.CBaseT_base κ F hF.2.1
  obtain ⟨K1, hRR1⟩ := PadicSections.K.riemannRoch_algClosed k L hF.1 g hgL
  set D1 : B.HDiv k L := ∑ j : Fin i, Finsupp.single (y j) (1 : ℤ) with hD1
  have hDmap : Finsupp.mapDomain up D1 = ∑ j : Fin i, Finsupp.single (up (y j)) (1 : ℤ) := by
    rw [hD1]
    change Finsupp.mapDomain.addMonoidHom up (∑ j : Fin i, Finsupp.single (y j) (1 : ℤ)) = _
    rw [map_sum]
    simp [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  have hsd : ∀ s : Finset (Fin i),
      B.HDiv.deg (∑ j ∈ s, Finsupp.single (y j) (1 : ℤ) : B.HDiv k L) = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [deg_eq_sum_of_forall_deg_eq_one hdeg]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, deg_add_of_forall_deg_eq_one hdeg, deg_single_of_forall_deg_eq_one₂ hdeg, ih,
        Finset.card_insert_of_notMem ha]
      push_cast; ring
  have hD1deg : D1.deg = i := by
    rw [hD1, hsd, Finset.card_univ, Fintype.card_fin]
  have r0 := hRR1 0
  have rK := hRR1 K1
  have rD := hRR1 D1
  rw [sub_zero] at r0
  rw [sub_self] at rK
  rw [h00] at r0 rK
  have hd0 : (0 : B.HDiv k L).deg = 0 := by simp [deg_eq_sum_of_forall_deg_eq_one hdeg]
  rw [hd0] at r0
  rw [hD1deg] at rD
  push_cast at r0 rK rD
  have hK1 : Module.finrank k (B.LSp K1) = g := by
    have : (Module.finrank k (B.LSp K1) : ℤ) = g := by linarith
    exact_mod_cast this
  have hK1d : K1.deg = 2 * (g : ℤ) - 2 := by linarith
  have hE : Module.finrank κ (B.LSp (Finsupp.mapDomain up K1)) = g := by
    rw [finrank_riemannRochSpace_mapDomain hF up hup K1 (hgL.1 K1).1, hK1]
  have hEd : B.HDiv.deg (Finsupp.mapDomain up K1 : B.HDiv κ F) = 2 * (g : ℤ) - 2 := by
    rw [deg_mapDomain_of_forall_deg_eq_one hdeg hdegF up K1, hK1d]
  obtain ⟨h, hh0, hdh⟩ := exists_functionDivisor_eq_sub_canonical hF.2.1 hgF KK hRR _ hE hEd
  have hD1nonneg : 0 ≤ D1 := Finset.sum_nonneg (fun j _ => Finsupp.single_nonneg.2 zero_le_one)
  have hge : 1 ≤ Module.finrank k (B.LSp D1) := by
    have hle : B.LSp (0 : B.HDiv k L) ≤ B.LSp D1 := riemannRochSpace_mono₄ hD1nonneg
    haveI := (hgL.1 D1).1
    have := Submodule.finrank_mono hle
    omega
  have hpos : 0 < Module.finrank k (B.LSp (K1 - D1)) := by
    have h2 : (1 : ℤ) ≤ Module.finrank k (B.LSp D1) := by exact_mod_cast hge
    have h3 : (0 : ℤ) < Module.finrank k (B.LSp (K1 - D1)) := by
      have : (i : ℤ) < g := by exact_mod_cast hi
      linarith
    exact_mod_cast h3
  haveI := (hgL.1 (K1 - D1)).1
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hx0 : (x : L) ≠ 0 := fun hh => hx (Subtype.ext hh)
  have hxm := (mem_riemannRochSpace_iff_functionDivisor_add_nonneg hu hd hx0 _).1 x.2
  have hω0 : algebraMap L F (x : L) * h ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hx0) hh0
  have key : dvF κ (algebraMap L F (x : L) * h) + (KK - ∑ j : Fin i, Finsupp.single (up (y j)) (1 : ℤ)) =
      Finsupp.mapDomain up (dvF k (x : L) + (K1 - D1)) := by
    rw [dvF_mul hF.2.1 ((map_ne_zero _).2 hx0) hh0, hdiv _ hx0, hdh, ← hDmap,
      Finsupp.mapDomain_add, Finsupp.mapDomain_sub]
    abel
  refine ⟨algebraMap L F (x : L) * h, hω0, ?_, ?_⟩
  · rw [mem_riemannRochSpace_iff_functionDivisor_add_nonneg huF hdF hω0, key]
    exact finsupp_mapDomain_nonneg up _ hxm
  · rw [key]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨z, hz⟩; exact hP z hz.symm)

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
