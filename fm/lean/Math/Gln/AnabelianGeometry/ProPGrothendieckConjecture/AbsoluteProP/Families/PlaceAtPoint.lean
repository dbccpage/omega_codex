import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.LineExample
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.OpenCurveFreeGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField Polynomial
section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
def frP (u : F) (o : Option k) (V : ValuationSubring F) : Prop := (∀ c, algebraMap k F c ∈ V) ∧ (o.elim u⁻¹ (u - algebraMap k F ·))⁻¹ ∉ V
theorem existsUnique_place_at_point₂ {t : F} (n : Transcendental k t) {M : IntermediateField k F} (e : M = k⟮t⟯) {u : M} (h : u = t) (o : Option k) : ∃! V, frP u o V := by
  subst e
  have m : ¬ IsAlgebraic k u := fun a => n (h ▸ isAlgebraic_iff.1 a)
  have s : ⊤ ≤ k⟮u⟯ := (lift_injective _ (by simp [h])).le
  cases o with
  | none => exact existsUnique_place_at_zero (mt IsAlgebraic.inv_iff.1 m) (top_unique (s.trans (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k u⁻¹)))))
  | some c => exact existsUnique_place_at_zero (fun a => m (by simpa using a.add (isAlgebraic_algebraMap c))) (top_unique (s.trans
      (adjoin_simple_le_iff.2 (by simpa using add_mem (mem_adjoin_simple_self k (u - algebraMap k _ c)) (IntermediateField.algebraMap_mem _ c)))))
variable {u : F} {V : ValuationSubring F}
theorem fr_in {c : k} (h : frP u (some c) V) : u ∈ V := by simpa using add_mem ((V.mem_or_inv_mem _).resolve_right h.2) (h.1 c)
theorem point_eq_of_place_at_point {o o' : Option k} (h : frP u o V) (h' : frP u o' V) : o = o' := by
  rcases o with _ | a <;> rcases o' with _ | b
  · rfl
  · exact (h.2 (by simpa using fr_in h')).elim
  · exact (h'.2 (by simpa using fr_in h)).elim
  have := V.valuation.map_sub_lt ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr h'.2)) ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr h.2))
  simp only [Option.elim_some] at this
  rw [sub_sub_sub_cancel_left, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_sub, ← map_inv₀, map_eq_zero, sub_eq_zero] at this
  exact congrArg some (this.resolve_right (· (h.1 _)))
theorem fr_eq (B : Finset k) (n : Transcendental k u) (h : ∀ c, algebraMap k F c ∈ V) : (V.valuation (aeval u (pb B)) ≠ 1 → ∃ o ∈ B.insertNone, frP u o V) ∧
    (B.Nonempty → ∀ o ∈ B.insertNone, frP u o V → V.valuation (aeval u (pb B)) ≠ 1) := by
  simp only [pb, map_prod, map_sub, aeval_X, aeval_C]
  have l : u ∈ V → ∀ b ∈ B, V.valuation (u - algebraMap k F b) ≤ 1 := fun m b _ => (V.valuation_le_one_iff _).2 (sub_mem m (h b))
  refine ⟨fun a => by_contra fun q => a (Finset.prod_eq_one fun b m => ?_), fun ⟨b, m⟩ o i a q => ?_⟩
  · exact (l (by_contra fun z => q ⟨none, by simp, h, by simpa using z⟩) b m).eq_of_not_lt fun z => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 z).elim
      (fun z => n (sub_eq_zero.1 z ▸ isAlgebraic_algebraMap b)) fun z => q ⟨some b, by simpa using m, h, z⟩
  cases o with
  | none =>
    have g : ∀ b, 1 < V.valuation (u - algebraMap k F b) := fun b => not_le.1 fun z => a.2 (by simpa using add_mem ((V.valuation_le_one_iff _).1 z) (h b))
    exact (g b).ne' ((Finset.prod_eq_one_iff_of_one_le' fun b _ => (g b).le).1 q b m)
  | some c => exact ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr a.2)).ne ((Finset.prod_eq_one_iff_of_le_one' (l (fr_in a))).1 q c (by simpa using i))
end
theorem fr_nu {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {C D : Set (ValuationSubring L)} {p : ℕ}
    (h : ∀ W, IsPlaceTrivialOnConstants K W → W.comap (algebraMap L Ω) ∈ D → W.comap (algebraMap L Ω) ∈ C) : MaxProPUnramifiedKernel L C p ≤ MaxProPUnramifiedKernel L D p :=
  sInf_le_sInf fun _ a => ⟨a.1, a.2.1, a.2.2.1, fun W b c => a.2.2.2 W b (mt (h W b) c)⟩
theorem fr_of (_ : NormalClosedSubgroupCover) : PuncturedLineFreeProP := by
  intro p hp K Ω _ _ _ _ _ t B _ ⟨ι⟩ n _
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨ι, -⟩ := emb_ext (algebraMap K (algebraicClosure K Ω)).injective ι ι.injective
  obtain ⟨a, b, c, d, -⟩ := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t n
  let D := ⋃ o ∈ B.insertNone, {V | frP (AdjoinSimple.gen K t) o V}
  have cv : Cv K⟮t⟯ D := ⟨a, b, c, d, B.insertNone.finite_toSet.biUnion fun o _ => Set.Subsingleton.finite fun _ u _ => (existsUnique_place_at_point₂ n rfl rfl o).unique u⟩
  obtain ⟨⟨m, hm⟩, -, -, -, -, S, -, -, -, s, -⟩ := geometricGroup_comparison p K Ω _ _ cv
  choose V v1 v2 using existsUnique_place_at_point₂ n.algebraicClosure (constantExtension_adjoin_eq_adjoin_algebraicClosure {t}) (u := CurvesBelowTowersStatements.geometricFunctionFieldInclusion K⟮t⟯ (AdjoinSimple.gen K t)) rfl
  have w : ∀ (o : Option K) (W : ValuationSubring (CurvesBelowTowersStatements.GeometricFunctionField K⟮t⟯)), (∀ c, algebraMap (algebraicClosure K Ω) _ c ∈ W) →
      (frP (AdjoinSimple.gen K t) o (W.comap (CurvesBelowTowersStatements.geometricFunctionFieldInclusion _)) ↔ frP (CurvesBelowTowersStatements.geometricFunctionFieldInclusion K⟮t⟯ (AdjoinSimple.gen K t)) (o.map (algebraMap K (algebraicClosure K Ω))) W) := fun o W h =>
    and_congr (iff_of_true (fun c => h (algebraMap K _ c)) h) (by cases o <;> exact .rfl)
  have e : S.card = B.card + 1 := (Finset.card_bij (s := B.insertNone) (fun o _ => ⟨V (o.map (algebraMap K _)), (v1 _).1, fun z => (v1 _).2 (z.ge trivial)⟩)
    (fun o i => (s _).2 (Set.mem_iUnion₂.2 ⟨o, i, by exact (w o _ (v1 _).1).2 (v1 _)⟩)) (fun a _ b _ z => Option.map_injective (algebraMap K _).injective (point_eq_of_place_at_point (v1 _) ((show V _ = V _ from congrArg Subtype.val z) ▸ v1 _)))
    fun W z => let ⟨o, i, u⟩ := Set.mem_iUnion₂.1 ((s W).1 z); ⟨o, i, Subtype.ext (v2 _ _ ((w o _ W.2.1).1 u)).symm⟩).symm.trans (Finset.card_insertNone B)
  obtain rfl : m = 0 := ((gn_holds₂ _ (RatFunc _) _ 0 ⟨_, inferInstance, inferInstance, FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero⟩).1 (.refl _) ((RatFunc.algEquivOfTranscendental t n.algebraicClosure).trans
    (equivOfEq (constantExtension_adjoin_eq_adjoin_algebraicClosure {t}).symm)).toRingEquiv (AlgEquiv.commutes _) m).1 hm
  obtain ⟨Q, _, _, _, _, y, i, f, i1, i2, k⟩ := ProSigmaFreeGroups.openCurveProPFree_holds K Ω _ _ cv p {p} 0 B.card S ⟨ι⟩ hm s (Finset.card_pos.1 (by omega)) (by omega)
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out] at k
  have q := fun (W : ValuationSubring Ω) (h : IsPlaceTrivialOnConstants K W) => fr_eq (u := AdjoinSimple.gen K t) (V := W.comap (algebraMap K⟮t⟯ Ω)) B (fun a => n (isAlgebraic_iff.1 a)) fun c => h.2 _ (isAlgebraic_algebraMap c)
  choose x hx using fun j => i2 (y j)
  rw [show (PuncturedLineProPKernel p t (pb B)).subgroupOf _ = _ from Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) _]
  refine ⟨x ∘ B.equivFin, fun P _ _ hP α => ?_⟩
  obtain ⟨r, ⟨r1, r2⟩, r3⟩ := f P (fun l a b => (hP.exists_card_eq).elim fun j z => (Nat.prime_dvd_prime_iff_eq a hp.out).1 (a.dvd_of_dvd_pow (z ▸ b))) (α ∘ B.equivFin.symm)
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain rfl | z := B.eq_empty_or_nonempty
    · exact ⟨1, IsLocallyConstant.const _, fun _ _ => rfl, Subsingleton.elim _ _⟩
    · refine ⟨r.comp i, r1.comp_continuous i1, fun g u => ?_, funext fun b => (congrArg r (hx _)).trans (by simpa using congrFun r2 (B.equivFin b))⟩
      refine (congrArg r (k.ge (fr_nu (fun W a j => ?_) u))).trans r.map_one
      obtain ⟨o, j, l⟩ := Set.mem_iUnion₂.1 j
      exact (q W a).2 z o j l
  suffices ∀ h, _ → h = r.comp i from fun h h' a b => (this h a).trans (this h' b).symm
  intro h ⟨h1, h2, h3⟩
  let _ : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  have := compactSpace_Ge K⟮t⟯
  obtain ⟨l, l1, l2⟩ := CurveSurfaceGroup.as_lift i h i1 i2 h1.continuous fun g u => h2 (fr_nu (C := D) (fun W a j =>
    let ⟨o, j, l⟩ := (q W a).1 j; Set.mem_iUnion₂.2 ⟨o, j, l⟩) (k.le u))
  rw [← r3 l ⟨(IsLocallyConstant.iff_continuous _).2 l1, funext fun j => by simp [← hx, l2, ← h3]⟩]
  exact MonoidHom.ext fun g => (l2 g).symm
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
