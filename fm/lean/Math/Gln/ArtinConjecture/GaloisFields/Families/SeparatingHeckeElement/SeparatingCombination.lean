import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.PointsOverOrigin
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.JointCharacterSeparation
open ArtinGalois.Fam ArtinGaloisProofs.f7_72
open DworkFamily.St (Ql AbsGaloisRat)

theorem sep_core [CanP] (hUp : Up) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hR : ApiRec)
    {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    (hor : 𝓕.χ0.IsOrigin) (u : RamanujanSelberg.Pl D.F) :
    ∃ l : List (ℤ × RamanujanSelberg.Pl D.K × ℕ), (∀ e ∈ l, (B.p : 𝓞 D.K) ∉ e.2.1.asIdeal ∧ ¬ PlaceLiesAbove e.2.1 u) ∧
      ArtinGalois.Fam.F12_three.SeparatesAboveOrigin 𝓕 l := by
  obtain ⟨H, C, rfl, hH, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  have hold : IsOldFormLimitPoint 𝓕.χ0 (𝓕.x0.comp 𝓕.π) φ0 := 𝓕.hx0.1
  have hμ0 : IsOfFinOrder 𝓕.χ0.μ := hor.1 ▸ IsOfFinOrder.one
  have hov0 : LiesOverCharacter 𝓕.χ0 (𝓕.x0.comp 𝓕.π) := ArtinGaloisProofs.f2_21xa.overS_of_isOldFormLimitPoint hS hold hμ0
  have hocc0 : C.OccursInDegree D.β (𝓕.x0.comp 𝓕.π) := (hR B D c C.loci φ0 𝓕).1 𝓕.χ0 _ _ hμ0 hold.2
  obtain ⟨f0, hf0⟩ := exists_f0 hor.2 hov0
  obtain ⟨gs, -, hgs⟩ := char_of_pt hH hor hf0 hov0 hocc0
  let Df : (AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p) → Prop := fun g => ∃ w : PlaceOutsideLevel D 0, (B.p : 𝓞 D.K) ∉ w.1.asIdeal ∧ ¬ PlaceLiesAbove w.1 u ∧
    ∃ j, 0 < j ∧ j ≤ D.N ∧ g (T D c 0 w j) ≠ gs (T D c 0 w j)
  let G' : Set (AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p) := {g | jointGenEigenspace (fun t => Phi C f0 D.β t) g ≠ ⊥ ∧ Df g}
  have hG'fin : G'.Finite := (fin_chars (Phi C f0 D.β)).subset fun g hg => hg.1
  have hch : ∀ g : G', ∃ wj : PlaceOutsideLevel D 0 × ℕ, (B.p : 𝓞 D.K) ∉ wj.1.1.asIdeal ∧ ¬ PlaceLiesAbove wj.1.1 u ∧ 0 < wj.2 ∧
      wj.2 ≤ D.N ∧ g.1 (T D c 0 wj.1 wj.2) ≠ gs (T D c 0 wj.1 wj.2) := fun g => by
    obtain ⟨-, w, h1, h2, j, h3, h4, h5⟩ := g.2
    exact ⟨(w, j), h1, h2, h3, h4, h5⟩
  choose WJ hWJ using hch
  haveI : Fintype G' := hG'fin.fintype
  let m := Fintype.card G'
  let en : G' ≃ Fin m := Fintype.equivFin G'
  have hκ : ∀ k : Fin m, ∃ κ : Ql B.p, κ ≠ 0 ∧ ∀ ψ : bT D c →+* Ql B.p,
      ψ ((LimitHeckePolynomial₂ D c fun _ => (WJ (en.symm k)).1.1).coeff (WJ (en.symm k)).2) =
        κ * ψ (heckeOperatorFamily (WJ (en.symm k)).1.1 (WJ (en.symm k)).2) := fun k =>
    coeff_heckePolynomial_eq_mul_heckeOperator hO _ (hWJ _).1 (hWJ _).2.2.1 (hWJ _).2.2.2.1
  choose κ hκ0 hκ using hκ
  let d : (AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p) → ℕ → Ql B.p := fun g k => if h : k < m then
    κ ⟨k, h⟩ * (g (T D c 0 (WJ (en.symm ⟨k, h⟩)).1 (WJ (en.symm ⟨k, h⟩)).2) -
      gs (T D c 0 (WJ (en.symm ⟨k, h⟩)).1 (WJ (en.symm ⟨k, h⟩)).2)) else 0
  obtain ⟨N, hN⟩ := exists_nat_sep G' hG'fin m d fun g hg => ⟨en ⟨g, hg⟩, (en ⟨g, hg⟩).2, by
    simp only [d, dif_pos (en ⟨g, hg⟩).2, Fin.eta, Equiv.symm_apply_apply]
    exact mul_ne_zero (hκ0 _) (sub_ne_zero.2 (hWJ ⟨g, hg⟩).2.2.2.2)⟩
  let l : List (ℤ × RamanujanSelberg.Pl D.K × ℕ) :=
    List.ofFn fun k : Fin m => ((N : ℤ) ^ (k : ℕ), (WJ (en.symm k)).1.1, (WJ (en.symm k)).2)
  have hval : ∀ ψ : bT D c →+* Ql B.p, ψ (ArtinGalois.Fam.F12_three.tB l) =
      ∑ k : Fin m, (N : Ql B.p) ^ (k : ℕ) * (κ k * ψ (heckeOperatorFamily (WJ (en.symm k)).1.1 (WJ (en.symm k)).2)) := fun ψ => by
    simp only [ArtinGalois.Fam.F12_three.tB, l, List.map_ofFn, List.sum_ofFn, map_sum, Function.comp_apply, map_mul,
      map_intCast, hκ]
    push_cast
    rfl
  refine ⟨l, fun e he => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 he
    exact ⟨(hWJ _).1, (hWJ _).2.1⟩
  · intro χ y hχ hy hocc heq
    obtain rfl : χ = 𝓕.χ0 := (hS B D c).2.2.2.2.1 χ 𝓕.χ0 (hχ.1.trans hor.1.symm) (hχ.2.trans hor.2.symm)
    obtain ⟨g, hg0, hgT⟩ := char_of_pt hH hχ hf0 hy hocc
    by_cases hD : Df g
    · exfalso
      refine hN g ⟨hg0, hD⟩ ?_
      rw [← Fin.sum_univ_eq_sum_range (fun k => d g k * (N : Ql B.p) ^ k) m]
      have h1 := hval y
      have h2 := hval (𝓕.x0.comp 𝓕.π)
      have e : ∀ k : Fin m, d g k * (N : Ql B.p) ^ (k : ℕ) =
          (N : Ql B.p) ^ (k : ℕ) * (κ k * y (heckeOperatorFamily (WJ (en.symm k)).1.1 (WJ (en.symm k)).2)) -
          (N : Ql B.p) ^ (k : ℕ) * (κ k * (𝓕.x0.comp 𝓕.π) (heckeOperatorFamily (WJ (en.symm k)).1.1 (WJ (en.symm k)).2)) := fun k => by
        simp only [d, dif_pos k.2, Fin.eta]
        rw [show y (heckeOperatorFamily (WJ (en.symm k)).1.1 (WJ (en.symm k)).2) = g (T D c 0 (WJ (en.symm k)).1 (WJ (en.symm k)).2)
            from (hgT _ _).symm,
          show (𝓕.x0.comp 𝓕.π) (heckeOperatorFamily (WJ (en.symm k)).1.1 (WJ (en.symm k)).2) =
            gs (T D c 0 (WJ (en.symm k)).1 (WJ (en.symm k)).2) from (hgs _ _).symm]
        ring
      rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, ← h1, ← h2, heq, RingHom.comp_apply, sub_self]
    · refine eq_seed hUp hH hχ hold hy hocc ?_
      filter_upwards [ev_good (D := D) u] with w ⟨hw0, hwp, hwu⟩ j hj0 hjN
      rw [show eigensystemAtPoint y w j = g (T D c 0 ⟨w, hw0⟩ j) from (hgT ⟨w, hw0⟩ j).symm,
        show eigensystemAtPoint (𝓕.x0.comp 𝓕.π) w j = gs (T D c 0 ⟨w, hw0⟩ j) from (hgs ⟨w, hw0⟩ j).symm]
      by_contra hne
      exact hD ⟨⟨w, hw0⟩, hwp, hwu, j, hj0, hjN, hne⟩

end ArtinGaloisProofs.JointCharacterSeparation
