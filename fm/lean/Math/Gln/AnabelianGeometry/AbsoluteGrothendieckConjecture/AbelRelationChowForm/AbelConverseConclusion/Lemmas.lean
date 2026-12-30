import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lr_prop_map {H C : Type} [Field H] [Field C] (f : H →+* C) {n : ℕ} (a b : Fin n → H) (ha : a ≠ 0)
    (hb : b ≠ 0) : areProportional a b ↔ ∃ c : C, (fun l => f (a l)) = c • fun l => f (b l) := by
  refine ⟨fun ⟨c, _, h⟩ => ⟨f c, funext fun l => by rw [h, map_mul]; rfl⟩, fun ⟨c, h⟩ => ?_⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hb
  have hk' : f (b k) ≠ 0 := (map_ne_zero f).2 hk
  have h1 : ∀ l, a l = a k / b k * b l := fun l => f.injective (by
    have e1 : f (a l) = c * f (b l) := congrFun h l
    have e2 : f (a k) = c * f (b k) := congrFun h k
    rw [map_mul, map_div₀, e1, e2, mul_div_cancel_right₀ _ hk'])
  exact ⟨_, fun h0 => ha (funext fun l => by rw [h1, h0, zero_mul]; rfl), h1⟩

theorem rationalFunction_image_mem_subfield (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) {C : Type} [Field C]
    (g : MvRationalFunctionField K d →+* C) (S : Subfield C) (hc : ∀ c, g (algebraMap K (MvRationalFunctionField K d) c) ∈ S)
    (hX : ∀ l, g (algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) (MvPolynomial.X l)) ∈ S) :
    ∀ r, g r ∈ S := by
  have h : ∀ P : MvPolynomial (Fin (d + 1)) K, g (algebraMap _ (MvRationalFunctionField K d) P) ∈ S := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => exact hc a
    | add P Q h1 h2 => rw [map_add, map_add]; exact S.add_mem h1 h2
    | mul_X P l h1 => rw [map_mul, map_mul]; exact S.mul_mem h1 (hX l)
  intro r
  obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (d + 1)) K) r
  rw [map_div₀]
  exact S.div_mem (h P) (h Q)

theorem lr_trdeg_le {K H C : Type} [Field K] [Field H] [Field C] [Algebra K H] [Algebra ℂ_[p] C]
    (iK : K →+* ℂ_[p]) (f : H →+* C) (hf : ∀ c, f (algebraMap K H c) = algebraMap ℂ_[p] C (iK c)) {n : ℕ}
    (u : Fin (n + 1) → H) (hu : u 0 = 1)
    (ht : Algebra.trdeg K (IntermediateField.adjoin K (Set.range u)) = 1) :
    Algebra.trdeg ℂ_[p] (L0.Rat p (fun l => f (u l))) ≤ 1 := by
  set E := IntermediateField.adjoin K (Set.range u) with hE
  set R := L0.Rat p (fun l => f (u l)) with hR
  have hm : ∀ e : E, f e ∈ R := fun e => by
    have : E.toSubfield ≤ R.toSubfield.comap f := Subfield.closure_le.2 (by
      rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
      · change f _ ∈ R
        rw [hf]; exact R.algebraMap_mem _
      · exact IntermediateField.subset_adjoin _ _ ⟨j, 0, by simp [hu]⟩)
    exact this e.2
  let g : E →+* R := (f.comp E.val.toRingHom).codRestrict R hm
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K E
  have hS : ∀ x : Algebra.adjoin K (Set.range (Subtype.val : s → E)), g x ∈ Algebra.adjoin ℂ_[p] (g '' s) := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨y, rfl⟩ := hx; exact Algebra.subset_adjoin ⟨y, y.2, rfl⟩
    | algebraMap r =>
      have : g (algebraMap K E r) = algebraMap ℂ_[p] R (iK r) := Subtype.ext (hf r)
      exact this ▸ Subalgebra.algebraMap_mem _ _
    | add x y _ _ h1 h2 => exact map_add g x y ▸ add_mem h1 h2
    | mul x y _ _ h1 h2 => exact map_mul g x y ▸ mul_mem h1 h2
  have hg : ∀ e : E, IsAlgebraic (Algebra.adjoin ℂ_[p] (g '' s)) (g e) := fun e =>
    (hs.isAlgebraic.isAlgebraic e).ringHom_of_comp_eq
      ((g.comp (Subalgebra.val _).toRingHom).codRestrict (Algebra.adjoin ℂ_[p] (g '' s)) hS) g
      (fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h))) rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ_[p] (g '' s)) R := ⟨fun ⟨x, hx⟩ => by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, k, rfl⟩ := hx
      have := hg (⟨u j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ / ⟨u k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩)
      rw [map_div₀] at this
      exact this
    | algebraMap r => exact isAlgebraic_algebraMap (algebraMap ℂ_[p] (Algebra.adjoin ℂ_[p] (g '' s)) r)
    | add x y _ _ h1 h2 => exact h1.add h2
    | inv x _ h1 => exact h1.inv
    | mul x y _ _ h1 h2 => exact h1.mul h2⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ_[p] (g '' s)).trans
    (Cardinal.mk_image_le.trans (hs.cardinalMk_eq_trdeg.trans ht).le)

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
