import Gln.AnabelianGeometry.SectionConjecture.GoodReduction.OrdersAndDegrees

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.AlmostAllGoodReduction
open scoped IntermediateField Classical
open Filter Polynomial Module

theorem exists_const {Ω κ L : Type} [Field Ω] [Field κ] [Field L] [Algebra Ω L] (ρ : Red Ω κ) (hρ : Function.Surjective ρ.r)
    (hL : IsCurve Ω L) {t : L} (ht : Transcendental Ω t) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra κ L') (R : Red L L') (t' : L'), R.Const ρ t t' := by
  let 𝔭 : Ideal ρ.W[X] := RingHom.ker (mapRingHom ρ.r)
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  let f₀ : ρ.W[X] →+* L := eval₂RingHom ((algebraMap Ω L).comp ρ.W.subtype) t
  have hu : ∀ p : 𝔭.primeCompl, IsUnit (f₀ p) := by
    rintro ⟨p, hp⟩
    refine Ne.isUnit fun h => ht ⟨p.map ρ.W.subtype, fun h0 => hp ?_, ?_⟩
    · rw [(Polynomial.map_eq_zero_iff Subtype.val_injective).mp h0]
      exact 𝔭.zero_mem
    · rw [aeval_def, eval₂_map]
      exact h
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime 𝔭) hu)
  have hm : ∀ p, f₀ p ∈ W := fun p => by
    have := hW (algebraMap _ _ p)
    rwa [IsLocalization.lift_eq] at this
  let g₀ : ρ.W[X] →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp (f₀.codRestrict W hm)
  have hg : ∀ p, g₀ p = 0 ↔ p.map ρ.r = 0 := fun p => by
    have h1 : f₀.codRestrict W hm p = (IsLocalization.lift (S := Localization.AtPrime 𝔭) hu).codRestrict W.toSubring hW
        (algebraMap _ _ p) := Subtype.ext (IsLocalization.lift_eq hu p).symm
    have h2 : IsUnit (f₀.codRestrict W hm p) ↔ p ∈ 𝔭.primeCompl := by
      rw [h1, ← IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔭)]
      exact isUnit_map_iff _ _
    rw [← not_iff_not]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).trans h2
  let j : κ →+* IsLocalRing.ResidueField W := ρ.r.liftOfSurjective hρ ⟨g₀.comp C, fun a ha => (hg (C a)).mpr (by
    rw [map_C, RingHom.mem_ker.mp ha, map_zero])⟩
  have hj : ∀ a, j (ρ.r a) = g₀ (C a) := fun a => RingHom.liftOfRightInverse_comp_apply _ _ _ _ a
  let R : Red L (IsLocalRing.ResidueField W) := ⟨W, IsLocalRing.residue W, fun x => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.coe_mem_nonunits_iff]⟩
  have hR : ∀ p, R.Sends (f₀ p) (g₀ p) := fun p => ⟨hm p, rfl⟩
  have hC : ∀ a : ρ.W, f₀ (C a) = algebraMap Ω L a := fun a => eval₂_C _ _
  letI := j.toAlgebra
  refine ⟨_, inferInstance, inferInstance, R, g₀ X, hρ, IsLocalRing.residue_surjective, ⟨?_, ?_⟩, hL, ?_, ?_⟩
  · ext a
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h'
      have h1 := (ρ.W.mem_or_inv_mem a).resolve_left h'
      have h2 : ρ.r ⟨_, h1⟩ = 0 := (ρ.ker _).mpr (ρ.W.inv_mem_nonunits_iff.mpr (.inr h'))
      have h3 : f₀ (C ⟨_, h1⟩) ∈ W.nonunits := (R.ker ⟨_, hm _⟩).mp ((hg _).mpr (by rw [map_C, h2, map_zero]))
      rw [hC, map_inv₀, ValuationSubring.inv_mem_nonunits_iff, map_eq_zero] at h3
      rcases h3 with rfl | h3
      · exact h' (zero_mem _)
      · exact h3 h
    · have := hm (C ⟨a, h⟩)
      rwa [hC] at this
  · rintro a _ ⟨h, rfl⟩
    have := hR (C ⟨a, h⟩)
    rwa [hC, ← hj] at this
  · have := hR X
    rwa [show f₀ X = t from eval₂_X _ _] at this
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective ρ.r hρ p
    refine hp ((hg q).mp ?_)
    rw [← h, aeval_def, eval₂_map]
    have : (algebraMap κ (IsLocalRing.ResidueField W)).comp ρ.r = g₀.comp C := RingHom.ext hj
    rw [this, ← hom_eval₂, eval₂_C_X]

theorem trdeg_one {k F : Type} [Field k] [Field F] [Algebra k F] (hF : IsCurve k F) : Algebra.trdeg k F = 1 := by
  obtain ⟨t, ht, _⟩ := hF.finite
  have h1 : AlgebraicIndependent k (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.mpr ht
  have h2 : IsTranscendenceBasis k (fun _ : Unit => t) := by
    rw [h1.isTranscendenceBasis_iff_isAlgebraic, Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using h2.cardinalMk_eq_trdeg.symm

section
variable {k F Ω F₁ : Type} [Field k] [Field F] [Algebra k F] [Field Ω] [Field F₁] [Algebra k Ω] [Algebra Ω F₁] {i : F →+* F₁}

theorem integral_map (hi : IsConstExt k F Ω F₁ i) {s x : F} (h : IsIntegral (Algebra.adjoin k {s}) x) :
    IsIntegral (Algebra.adjoin Ω {i s}) (i x) := by
  have hA : Approx k (⊤ : Filter Unit) (fun _ => Ω) (E := fun _ => F₁) (fun _ x => i x) :=
    ⟨by simp, by simp, by simp, by simp [hi.comm]⟩
  exact integral_of_places (eventually_top.mp (hA.integral h) ())

theorem genus_eq [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] (hRR : RiemannRochStatement) (hB : Basics) (hC : ConstExt) (hF : IsCurve k F)
    (hi : IsConstExt k F Ω F₁ i) : genus Ω F₁ = genus k F := by
  obtain ⟨h1, h2, h3⟩ := hC.curve k F Ω F₁ i hF hi
  refine le_antisymm ?_ h2
  obtain ⟨t, ht, -⟩ := hF.finite
  obtain ⟨g, hg, -⟩ := (hRR k F hF).riemannRoch
  obtain ⟨g₁, hg₁, -⟩ := (hRR Ω F₁ h1).riemannRoch
  obtain ⟨a1, a2, -⟩ := hB.dimV k F t g hF ht hg
  obtain ⟨b1, b2, -⟩ := hB.dimV Ω F₁ (i t) g₁ h1 (h3 t ht).1 hg₁
  obtain ⟨m, a2, b2⟩ := (a2.and b2).exists
  have hm : ∀ x ∈ V k t m, i x ∈ V Ω (i t) m := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨integral_map hi hx.1, by
        have := integral_map hi hx.2
        rwa [map_inv₀, map_div₀, map_pow] at this⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [Algebra.smul_def, map_mul, hi.comm, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hx
  let b := finBasis k (V k t m)
  have h4 := (hC.disjoint k F Ω F₁ i (trdeg_one hF) hF.const hi).1 _ _
    (b.linearIndependent.map' (V k t m).subtype (Submodule.ker_subtype _))
  have h5 : LinearIndependent Ω fun j => (⟨_, hm _ (b j).2⟩ : V Ω (i t) m) := .of_comp (V Ω (i t) m).subtype h4
  have h6 := h5.fintype_card_le_finrank
  rw [Fintype.card_fin] at h6
  rw [(h3 t ht).2] at b2
  rw [hg, hg₁]
  exact_mod_cast (by omega : g₁ ≤ g)
end

theorem top_of_coprime {κ E : Type} [Field κ] [Field E] [Algebra κ E] {t y : E} {N : ℕ} (ht : finrank κ⟮t⟯ E = N)
    (hy : finrank κ⟮y⟯ E = N + 1) : κ⟮t, y⟯ = ⊤ := by
  have h1 := IntermediateField.finrank_dvd_of_le_left (IntermediateField.adjoin.mono κ {t} {t, y} (by simp))
  have h2 := IntermediateField.finrank_dvd_of_le_left (IntermediateField.adjoin.mono κ {y} {t, y} (by simp))
  rw [ht] at h1
  rw [hy] at h2
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2))

theorem good_reduction_almost_all_valuations (hRR : RiemannRochStatement) (hB : Basics) (h0 : I0) (h1 : I1) (hC : ConstExt) : G := by
  intro k F _ _ _ _ _ hF
  have rr := hRR k F hF
  obtain ⟨g, hg, -⟩ := rr.riemannRoch
  obtain ⟨_, hP⟩ := hB.onePole k F hF
  obtain ⟨P⟩ : Nonempty (Place k F) := inferInstance
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hP P)
  obtain ⟨t, ht, ht'⟩ := hn (n + 1) (by omega)
  obtain ⟨y, hy, hy'⟩ := hn (n + 1 + 1) (by omega)
  have trt : Transcendental k t := transcendental_of_pole hF P (by rw [mem_iff (rr.isDiscreteValuationRingPlace P)]; omega)
  have trY : Transcendental k y := transcendental_of_pole hF P (by rw [mem_iff (rr.isDiscreteValuationRingPlace P)]; omega)
  obtain ⟨A, hA⟩ := spread hF rr g hg P (n + 1) n.succ_pos ht ht' hy hy'
  refine ⟨t, y, A.erase 0, by simp, fun Ω κ F₁ _ _ _ _ _ _ _ i ρ hi hρ hu => ?_⟩
  have hg₁ := genus_eq hRR hB hC hF hi
  refine ⟨hg₁, ?_⟩
  obtain ⟨hF₁, -, h3⟩ := hC.curve k F Ω F₁ i hF hi
  obtain ⟨E, _, _, R, t', hR⟩ := exists_const ρ hρ hF₁ (h3 t trt).1
  have I := fun s s' hs (h : R.Const ρ s s') => h0 Ω κ F₁ ρ s 1 (fun _ => E) (fun _ => R) (fun _ => s') hF₁ hs (fun _ => h)
    (Function.injective_of_subsingleton _)
  have It := I _ _ (h3 t trt).1 hR
  have hE := (It.curve 0).1
  obtain ⟨hm, rfl⟩ := hR.sends
  let R₀ : Red F E := ⟨R.W.comap i, R.r.comp ((i.domRestrict _).codRestrict R.W fun x => x.2), fun x => by
    refine (R.ker _).trans ?_
    change i x ∈ _ ↔ _
    rw [← inv_inv x.1, map_inv₀, ValuationSubring.inv_mem_nonunits_iff, ValuationSubring.inv_mem_nonunits_iff, map_eq_zero]
    rfl⟩
  let j : Idx k t := ⟨κ, E, R₀, hE, hRR κ E hE, hm, hR.transcendental, fun a h => by
    have h4 : algebraMap k Ω a ∈ ρ.W := by
      rw [← hR.above.1, ValuationSubring.mem_comap, ← hi.comm]; exact h
    obtain ⟨h5, h6⟩ := hR.above.2 _ _ ⟨h4, rfl⟩
    exact ⟨_, h6.symm.trans (congrArg R.r (Subtype.ext (hi.comm a).symm))⟩⟩
  obtain ⟨c0, c⟩ := hA j fun a ha => by
    by_cases h : a = 0
    · simp [h]
    obtain ⟨b, -, hb⟩ := hu a (Finset.mem_erase.mpr ⟨h, ha⟩)
    have := (hR.above.2 _ _ hb).1
    rwa [← hi.comm] at this
  rw [show red j t = R.r ⟨i t, hm⟩ from dite_eq_left j.mem, show red j y = R.r ⟨i y, c0⟩ from dite_eq_left c0] at c
  obtain ⟨c1, c2, c3, c4⟩ : Transcendental κ (R.r ⟨i y, c0⟩) ∧ n + 1 ≤ finrank κ⟮R.r ⟨i t, hm⟩⟯ E ∧
    n + 1 + 1 ≤ finrank κ⟮R.r ⟨i y, c0⟩⟯ E ∧ (κ⟮R.r ⟨i t, hm⟩, R.r ⟨i y, c0⟩⟯ = ⊤ → g ≤ genus κ E) := c
  have d1 := (h3 t trt).2.trans (finrank_of_one_pole rr trt P _ ht ht')
  have d2 := (h3 y trY).2.trans (finrank_of_one_pole rr trY P _ hy hy')
  have e1 := It.le
  have e2 := (I _ _ (h3 y trY).1 ⟨hρ, hR.onto, hR.above, hF₁, ⟨c0, rfl⟩, c1⟩).le
  rw [Fin.sum_univ_one] at e1 e2
  have f1 := le_antisymm (e1.trans d1.le) c2
  have htop := top_of_coprime f1 (le_antisymm (e2.trans d2.le) c3)
  refine ⟨E, _, _, R, _, _, ⟨hR, f1.trans d1.symm, ?_⟩, ⟨c0, rfl⟩, htop⟩
  obtain ⟨g', hg', -⟩ := (hRR κ E hE).riemannRoch
  have e3 := (h1.main Ω κ F₁ ρ (i t) 1 (fun _ => E) (fun _ => R) (fun _ => _) g (fun _ => g') hF₁ (h3 t trt).1 (fun _ => hR)
    (Function.injective_of_subsingleton _) (by rw [Fin.sum_univ_one]; exact f1.trans d1.symm) (hg₁.trans hg) fun _ => hg').le
  rw [Fin.sum_univ_one] at e3
  rw [hg₁, hg]
  refine le_antisymm ?_ (c4 htop)
  rw [hg']
  exact_mod_cast (by omega : g' ≤ g)


end SectionsAndComplements.FunctionField₂.AlmostAllGoodReduction
