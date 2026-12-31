import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusStatement
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.Main
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.RiemannRochHypothesis
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.TorsionBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G
namespace LimitPicardCountAE

open B UltralimitFunctionField LimitDivisorLift LiftedDivisorDegree PicZeroUltraproduct₂ PicZeroUltraproduct

theorem riemannRoch_and_degree_le_sum_abs (K F : Type) [Field K] [Field F] [Algebra K F] (hK : IsAlgClosed K)
    (hF : IsFunField K F) :
    (∀ V : HPlace K F, V.deg = 1) ∧ Nonempty (HPlace K F) ∧ (∀ V : HPlace K F, ∃ t : F, IsUnif V t) ∧
    (∀ f : F, f ≠ 0 → ∃ D, IsDivOf K F f D) ∧ Prin K F ≤ DegreeZeroDivisors K F ∧
    (∀ (f : F) (r : ℕ) (Q : Fin r → HPlace K F) (n : Fin r → ℤ), f ≠ 0 →
      IsDivOf K F f (∑ j, Finsupp.single (Q j) (n j)) → (functionDegree₂ K F f : ℤ) ≤ ∑ j, |n j|) := by
  have := hK
  obtain ⟨gi, hgi⟩ := PadicSections.K.exists_isGenus_of_isFunField K F hF
  exact PadicSections.G.UltralimitFunctionField.riemann_roch_input_of_genus (gi : ℤ) K F hK hF hgi


variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]
  {S : IntermediateField (UP U k) (UP U L)} {pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) S}

theorem Phi_surj_ae {g : ℤ} (hs : Function.Surjective pl)
    (hm : ∀ i (D : HDiv (UP U k) S), D ∈ DegreeZeroDivisors (UP U k) S → liftDivisor hs D i ∈ DegreeZeroDivisors (k i) (L i))
    (h3 : A3 S pl) (hgen : ∀ᶠ i in (U : Filter ℕ), IsGenus (k i) (L i) g)
    (hdegL : ∀ i (V : HPlace (k i) (L i)), V.deg = 1) (hdegS : ∀ W : HPlace (UP U k) S, W.deg = 1)
    (hunif : ∀ i (V : HPlace (k i) (L i)), ∃ t, IsUnif V t)
    (hdiv : ∀ i (f : L i), f ≠ 0 → ∃ D, IsDivOf (k i) (L i) f D)
    (hprin : ∀ i, Prin (k i) (L i) ≤ DegreeZeroDivisors (k i) (L i)) (hne : ∀ i, Nonempty (HPlace (k i) (L i))) :
    Function.Surjective (Phi hs hm) := by
  classical
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  let P0 : ∀ i, HPlace (k i) (L i) := fun i => Classical.choice (hne i)
  have hr : ∀ i, ∃ Q : Fin g.toNat → HPlace (k i) (L i), ∃ h : Finsupp.single (P0 i) (-(g.toNat : ℤ)) +
      ∑ j, Finsupp.single (Q j) (1 : ℤ) ∈ DegreeZeroDivisors (k i) (L i),
      IsGenus (k i) (L i) g → (QuotientAddGroup.mk ⟨_, h⟩ : PicardZero (k i) (L i)) = x i := by
    intro i
    by_cases hg : IsGenus (k i) (L i) g
    · obtain ⟨Q, h, e⟩ := repr g hg (hdegL i) (hunif i) (hdiv i) (hprin i) (P0 i) (x i)
      exact ⟨Q, h, fun _ => e⟩
    · have h0 : Finsupp.single (P0 i) (-(g.toNat : ℤ)) +
          ∑ _j : Fin g.toNat, Finsupp.single (P0 i) (1 : ℤ) = 0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single,
          ← Finsupp.single_add]
        simp
      exact ⟨fun _ => P0 i, h0 ▸ (DegreeZeroDivisors (k i) (L i)).zero_mem, fun h => absurd h hg⟩
  choose Q hQm hQe using hr
  let P' : Fin (g.toNat + 1) → ∀ i, HPlace (k i) (L i) := Fin.cons P0 (fun j i => Q i j)
  let n' : Fin (g.toNat + 1) → ℤ := Fin.cons (-(g.toNat : ℤ)) (fun _ => 1)
  have hX : ∀ i, divAt P' n' i =
      Finsupp.single (P0 i) (-(g.toNat : ℤ)) + ∑ j, Finsupp.single (Q i j) (1 : ℤ) := by
    intro i
    simp only [divAt, Fin.sum_univ_succ, P', n', Fin.cons_zero, Fin.cons_succ]
  have hag := eventually_liftDivisor_divLim_eq_divAt hs h3 P' n'
  have hmem : divLim pl P' n' ∈ DegreeZeroDivisors (UP U k) S := by
    obtain ⟨i, hi⟩ := hag.exists
    apply AddMonoidHom.mem_ker.2
    show HDiv.deg _ = 0
    rw [← deg_liftDivisor hs hdegL hdegS _ i, hi, hX i]
    exact AddMonoidHom.mem_ker.1 (hQm i)
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [Phi_apply, AbelianGroupUltraproduct.mk_eq_iff]
  filter_upwards [hag, hgen] with i hi hgi
  rw [← hQe i hgi]
  congr 1
  apply Subtype.ext
  show liftDivisor hs (divLim pl P' n') i = _
  rw [hi, hX i]

theorem aeU5 (g : ℤ) : AeU5 (k := k) (L := L) U g := by
  intro hstd S pl hS h3 h4 N _
  have R := fun i => riemannRoch_and_degree_le_sum_abs (k i) (L i) (hstd.1 i).1 (hstd.1 i).2
  have hs := h3.2.1
  have hdegL : ∀ i (V : HPlace (k i) (L i)), V.deg = 1 := fun i => (R i).1
  have hdegS := deg_limit_place_eq_one hdegL h3
  have hm : ∀ i (D : HDiv (UP U k) S), D ∈ DegreeZeroDivisors (UP U k) S → liftDivisor hs D i ∈ DegreeZeroDivisors (k i) (L i) := by
    intro i D hD
    apply AddMonoidHom.mem_ker.2
    show HDiv.deg _ = 0
    rw [deg_liftDivisor hs hdegL hdegS]
    exact AddMonoidHom.mem_ker.1 hD
  have hker := Phi_ker hs hm hS h4 (fun i => (R i).2.2.2.2.2)
  have hsurj := Phi_surj_ae hs hm h3 hstd.2 hdegL hdegS (fun i => (R i).2.2.1)
    (fun i => (R i).2.2.2.1) (fun i => (R i).2.2.2.2.1) (fun i => (R i).2.1)
  let e : PicardZero (UP U k) S ≃+ AbelianGroupUltraproduct.AddGroupUltraproduct U (PicardZeroFamily k L) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj)
  refine ⟨Iff.trans ?_ (AbelianGroupUltraproduct.div_iff (U := U) (G := PicardZeroFamily k L) N), fun c hc => ?_⟩
  · constructor
    · intro h z
      obtain ⟨y, hy⟩ := h (e.symm z)
      exact ⟨e y, by rw [← map_nsmul, hy, AddEquiv.apply_symm_apply]⟩
    · intro h x
      obtain ⟨w, hw⟩ := h (e x)
      exact ⟨e.symm w, by rw [← map_nsmul, hw, AddEquiv.symm_apply_apply]⟩
  · have h1 : Nat.card (Pic0Tors (UP U k) S N) =
        Nat.card {z : AbelianGroupUltraproduct.AddGroupUltraproduct U (PicardZeroFamily k L) // N • z = 0} :=
      Nat.card_congr (e.toEquiv.subtypeEquiv fun a => by
        show N • a = 0 ↔ N • e a = 0
        rw [← map_nsmul, AddEquiv.map_eq_zero_iff])
    rw [h1]
    apply AbelianGroupUltraproduct.card_eq
    filter_upwards [hc] with i hi
    rw [← hi]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)

theorem eventualGenusPlaceStatement_holds (g : ℤ) : EventualGenusPlaceStatement (k := k) (L := L) U g := by
  intro hstd S pl hS hA3 hA4 hk
  have H := aeU5 (k := k) (L := L) g hstd S pl hS hA3 hA4
  refine ⟨fun N hN => (H N hN).1.2 ?_, fun N hN => ?_⟩
  · filter_upwards [hk] with i hki
    have := (hstd.1 i).1
    exact picZero_divisible (k i) (L i) hki (hstd.1 i).2 N hN
  · have hb : ∀ᶠ i in (U : Filter ℕ), Nat.card (Pic0Tors (k i) (L i) N) ∈
        Finset.Icc 1 (N ^ (2 * g.toNat)) := by
      filter_upwards [hk, hstd.2] with i hki hgi
      obtain ⟨hf, hc⟩ := torsionCount_U5b g (k i) (L i) (hstd.1 i).1 hki (hstd.1 i).2 hgi N hN
      have : 0 < Nat.card (Pic0Tors (k i) (L i) N) := Nat.card_pos (α := Pic0Tors (k i) (L i) N)
      exact Finset.mem_Icc.2 ⟨this, hc⟩
    have hU : (⋃ c ∈ (Finset.Icc 1 (N ^ (2 * g.toNat)) : Set ℕ),
        {i | Nat.card (Pic0Tors (k i) (L i) N) = c}) ∈ U := by
      refine Filter.mem_of_superset hb fun i hi => ?_
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨_, hi, rfl⟩
    obtain ⟨c, hc, hcU⟩ := (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).1 hU
    have hc1 : 1 ≤ c := (Finset.mem_Icc.1 hc).1
    have hcard := (H N hN).2 c hcU
    exact Nat.finite_of_card_ne_zero (by omega)

end LimitPicardCountAE
end G
end PadicSections
