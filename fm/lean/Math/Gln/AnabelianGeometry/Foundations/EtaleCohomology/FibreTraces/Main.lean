import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.FibreTraces.MatrixTrace
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands
open SpecializationOpenStabilizer SpecializationCoordinateChart PlaceResidueUniqueness PlaceFrobeniusPoints FibreSum₂ MatrixTrace LocalSystemEquidistribution HE
theorem LocalSystemEquidistribution.TM_of_TM_of_T2 (h5 : ProductFormulaTraceTheory.TM) (h2 : ProductFormulaTraceTheory.T2) : PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.TM := by
  intro ka kb _ _ _ l _ A B _ _ _ _ _ _ _ _ b R e h hA m c hc hsp n u g T hn hg hT
  obtain ⟨hB, hfA, hN, he, htr, hpr, hR⟩ := h
  let := hA.toField
  have := hB.1
  have := hB.2.1.isAlgClosed
  have := hB.2.1.isAlgebraic
  have := hN.2.1
  obtain ⟨p, f, hp, _, hq⟩ := PtsA.chr (ka := ka)
  have := finite_of_finite_type_of_isJacobsonRing ka A
  have : Finite A := Module.finite_of_finite ka
  have : CharP A p := charP_of_injective_ringHom (algebraMap ka A).injective p
  have : CharP (FractionRing B) p := charP_of_injective_ringHom (algebraMap A _).injective p
  have := Algebra.FiniteType.of_restrictScalars_finiteType ka A B
  let := u.toRingHom.toAlgebra
  have : IsScalarTower ka A kb := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  have hu0 : Algebra.IsAlgebraic A kb := Algebra.IsAlgebraic.tower_top (K := ka) A
  have := isAlgClosure_of_isAlgebraic hu0
  have := isAlgClosure_of_isAlgebraic (L := A) (M := FractionFieldClosure A) isAlgebraic_fractionField_closure
  let j : kb ≃ₐ[A] FractionFieldClosure A := IsAlgClosure.equiv A _ _
  let := (e.comp j.toRingEquiv.toRingHom).toAlgebra
  have hε : ∀ c, algebraMap kb (FractionFieldClosure B) c = e (j c) := fun _ => rfl
  have hu : ∀ x, algebraMap kb (FractionFieldClosure B) (u x) = algebraMap B _ (algebraMap A B x) := fun x => (congrArg e (j.commutes x)).trans (he x)
  have ht : Algebra.trdeg kb (FractionFieldClosure B) = 1 := (td (algebraMap A kb).injective inj hu0 isAlgebraic_fractionField_closure hu).trans htr
  have hks : ∀ x, x ∈ kSet (K := FractionRing B) p ↔ ∃ c, algebraMap kb (FractionFieldClosure B) c = x := fun x =>
    ⟨fun ⟨a, a1, a2⟩ => GenericValuationFilter.const_of _ x fun V _ => mem V (Nat.one_lt_pow (by omega) hp.one_lt) a2, by
      rintro ⟨c, rfl⟩; exact (pw (ka := ka) p c).imp fun a ha => ⟨ha.1, by rw [← map_pow, ha.2]⟩⟩
  have hk : ∀ (s : ValuationSubring (FractionFieldClosure B)) c, algebraMap kb (FractionFieldClosure B) c ∈ s := fun s c => by
    obtain ⟨a, a1, a2⟩ := (hks _).2 ⟨c, rfl⟩; exact mem s (Nat.one_lt_pow (by omega) hp.one_lt) a2
  have hst : ∀ (g : FractionFieldGaloisGroup B) c, ∃ c', g (algebraMap kb (FractionFieldClosure B) c) = algebraMap kb _ c' := fun g c =>
    ((hks _).1 (((hks _).2 ⟨c, rfl⟩).imp fun a ha => ⟨ha.1, by rw [← map_pow, ha.2]⟩)).imp fun _ => Eq.symm
  have hpr' : ∀ τ : kb →+* kb, (∀ x, τ (u x) = u x) → ∃ g : FractionFieldGaloisGroup B, ∀ c, ∃ c', g (algebraMap kb (FractionFieldClosure B) c) = algebraMap kb _ c' ∧ τ c' = c := fun τ hτ => by
    let σ : kb ≃ₐ[A] kb := AlgEquiv.ofBijective ⟨τ, hτ⟩ (Algebra.IsAlgebraic.algHom_bijective _)
    obtain ⟨s, hs⟩ := up (B := A) (L := A) (fun y => ⟨y, rfl⟩) (j.symm.trans (σ.symm.trans j))
    obtain ⟨g, hg⟩ := hpr s
    exact ⟨g, fun c => ⟨σ.symm c, by rw [hε, hε, hg, hs]; simp, σ.apply_symm_apply c⟩⟩
  have hF : PadicSections.B.IsFunField A (FractionRing B) := ff htr fun a ha => by
    obtain ⟨c, hc⟩ : algebraMap _ (FractionFieldClosure B) a ∈ Set.range (algebraMap kb (FractionFieldClosure B)) := by
      have := IntermediateField.adjoin.finiteDimensional ha.isIntegral
      obtain ⟨i, a1, a2⟩ := pw (ka := A) p (IntermediateField.AdjoinSimple.gen A a)
      exact (hks _).1 ⟨i, a1, by rw [← map_pow]; exact congrArg _ (congrArg Subtype.val a2)⟩
    obtain ⟨x, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := A) c).2 fun τ => by
      obtain ⟨g, hg⟩ := hpr' τ τ.commutes
      obtain ⟨c', a1, a2⟩ := hg c
      rw [hc, g.commutes, ← hc] at a1
      rwa [← (algebraMap kb (FractionFieldClosure B)).injective a1] at a2
    exact ⟨x, (algebraMap _ (FractionFieldClosure B)).injective (by
      rw [← hc, IsScalarTower.algebraMap_apply A B (FractionRing B), ← IsScalarTower.algebraMap_apply B]; exact (hu x).symm)⟩
  have hBs : ProductFormulaTraceTheory.IsFunctionFieldCharPrimeToEll l p A (FractionRing B) := ⟨hp, by rintro rfl; exact hB.2.2 (CharP.cast_eq_zero ka l), inferInstance, inferInstance, hF⟩
  have hbar : barPart p (⊤ : Subgroup (FractionFieldGaloisGroup B)) = ImageFixingElements e := Set.ext fun g => ⟨fun h x => h.2 _ ((hks _).2 ⟨j.symm x, by simp [hε]⟩), fun h => ⟨trivial, fun x hx => by
    obtain ⟨c, rfl⟩ := (hks x).1 hx; exact h _⟩⟩
  have hRc : ProductFormulaTraceTheory.IsEllAdicRepUnramifiedOff ⊤ (PlacesOffChart b) fun g => (R.ρ g).val := ⟨⟨by simp, fun g _ h _ => by simp⟩, (continuous_pi fun i => continuous_pi (R.cont i)).continuousOn,
    R.fin.imp fun E h => ⟨h.1, fun g _ => h.2 g⟩, fun g _ ⟨s, a1, a2⟩ => by simp [unr hR ((below_notMem_Zb_iff hN.1 s).1 a1.2) a2]⟩
  have hZ : ∃ V ∈ PlacesOffChart b, V ≠ ⊤ := by
    obtain ⟨x, hx⟩ := exists_not_mem_range_constants ht
    by_contra h
    push Not at h
    refine hx (GenericValuationFilter.const_of _ _ fun V _ => ((below_notMem_Zb_iff hN.1 V).1 fun h' => ?_).1 x)
    rw [h _ h'] at h'; exact h' ⟨fun _ => trivial, trivial⟩
  have hf : 1 ≤ f * n := Nat.mul_pos (Nat.pos_of_ne_zero (by rintro rfl; have := Finite.one_lt_card (α := ka); simp [hq] at this)) hn
  have hg' : ∀ x ∈ kSet (K := FractionRing B) p, g x = x ^ p ^ (f * n) := fun x hx => by
    obtain ⟨c, rfl⟩ := (hks x).1 hx; rw [pow_mul, ← hq]; exact hg _
  obtain ⟨r, hr, hr'⟩ := card_constants_aux p _ hks g (Nat.one_lt_pow (by omega) hp.one_lt) hg'
  obtain ⟨T', t1, t2⟩ := (h5 l p A _ hBs ⊤ (PlacesOffChart b) _ _ isOpen_univ (placesOffChart_finite hF b) hZ hRc).2 g trivial _ r hf hg' hr'
  rw [(h2 l p A _ hBs ⊤ ⊤ (PlacesOffChart b) _ _ g (f * n) ⟨isOpen_univ, le_rfl, fun _ _ _ _ => trivial, fun _ _ => trivial, placesOffChart_finite hF b, hRc, trivial, hf, hg'⟩).2 r hr', mul_assoc] at t2
  rw [FibreSum₂.sum hk ht hB hN R hR p (fun g => ⟨fun h c => (mem_fixingSubgroup_iff _).1 h.2 _ ((hks _).2 ⟨c, rfl⟩), fun h => ⟨trivial, (mem_fixingSubgroup_iff _).2 fun x hx => by
    obtain ⟨c, rfl⟩ := (hks x).1 hx; exact h c⟩⟩) hst u hu hpr' n g (fun c => hg _), mul_left_cancel₀ (Nat.cast_ne_zero.2 hr) t2, hq, Nat.cast_pow, ← pow_mul,
    trc hc _ ?_ T' T (cj R g) (fun z => funext fun x => by rw [t1, ProductFormulaTraceTheory.du, mulVec_transpose]; rfl) hT, ProductFormulaTraceTheory.du, trace_transpose]
  rw [← Submodule.span_eq (Submodule.span _ (Set.range c)), hsp, ProductFormulaTraceTheory.GeometricCocycles₂, hbar]
  congr 1
  ext z
  simp only [ProductFormulaTraceTheory.du, mulVec_transpose]
  refine ⟨fun h => ⟨h.1, h.2.2.2, ?_⟩, fun h => ⟨h.1, fun x hx => h.2.2 x (Or.inr hx), fun x ⟨s, a1, a2⟩ => h.2.2 x (Or.inl
    ⟨s, le_top, (below_notMem_Zb_iff hN.1 s).1 a1.2, eq_top_iff.2 fun y _ => by simpa [hε] using hk s (j.symm y), a2⟩), h.2.1⟩⟩
  rintro x (⟨s, -, a1, -, a2⟩ | hx)
  · by_cases hs : s = ⊤
    · subst hs
      obtain rfl : x = 1 := AlgEquiv.ext fun y => sub_eq_zero.1 (((SpecializationValuationComparison.lt_iff _ _).1 (a2.2 y trivial)).resolve_right fun h => h trivial)
      simpa using h.2.2.2 1 (fun _ => rfl) 1 fun _ => rfl
    · exact h.2.2.1 x ⟨s, ⟨hs, (below_notMem_Zb_iff hN.1 s).2 a1⟩, a2⟩
  · exact h.2.1 x hx
end PadicSections.G.FunctionFieldLanglands
