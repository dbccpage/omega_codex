import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.PurelyTranscendentalSources
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.NonabelianProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedModelStatement

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ IntermediateField
def HomHypothesesSatisfiable : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), p ≠ 2 → ¬ ∀ (K Ω Ω' E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra K Ω']
    [IsAlgClosed Ω'] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') C' (A : Finset Ω)
    (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E), IsSubPadic p K → L = IntermediateField.adjoin K A → Cv L' C' → Continuous j →
    Function.Surjective j → j.ker = (MaxProPUnramifiedKernel L' C' p).map (Ge L').subtype → (∃ x ∈ Ge L', ∃ y ∈ Ge L', j (x * y) ≠ j (y * x)) → Continuous φ →
    IsOpen (φ.range : Set E) → (∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω,
      (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) →
    (∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)) →
    Algebra.trdeg K L ≠ 1 + n
theorem mvN {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q} (h : IsProPSurfaceGroup p a b) : ∃ x y : Q, x * y ≠ y * x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.1
  have := grp_heis_finite p
  obtain ⟨t, ⟨-, u, -⟩, -⟩ := h.2.2 _ (grp_heis_pgroup p) (Fin.cons ⟨1, 0, 0⟩ fun _ => ⟨0, 1, 0⟩) 1 (by simp [rel])
  refine ⟨a 0, a 1, fun e => ?_⟩
  have v := congrArg (fun x => (t x).c) e
  simp [show t (a 0) = _ from congrFun u 0, show t (a 1) = _ from congrFun u 1, grp_heis_mul] at v
theorem mvQ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G} (n : N.Normal) (c : IsClosed (N : Set G)) : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E)
    (_ : IsTopologicalGroup E) (_ : T2Space E) (j : G →* E), Continuous j ∧ Function.Surjective j ∧ j.ker = N :=
  ⟨G ⧸ N, _, _, inferInstance, inferInstance, QuotientGroup.mk' N, continuous_quot_mk, QuotientGroup.mk'_surjective N, QuotientGroup.ker_mk' N⟩
theorem mv_of (ms : SubPadicHypothesesMetProperly) (mh : ThreePuncturedLineNonabelianQuotient) : HomHypothesesSatisfiable := fun q hp n p2 z => ms q 2 hp.1 p2 le_rfl (by
  classical
  rintro p _ K Θ Q _ _ _ _ _ M C _ _ _ _ _ a b h - cv sf qt rfl - sp -
  obtain ⟨nm, cl, -⟩ := mh p K Θ M C cv
  have ⟨⟨S, m⟩, d, _, _, fc⟩ := cv
  choose c hc using fun W : ValuationSubring M => show ∃ c, c ∈ W → W = ⊤ from (em (W = ⊤)).elim (fun e => ⟨0, fun _ => e⟩) fun e =>
    (not_forall.1 fun o => e (top_unique fun x _ => o x)).imp fun _ o => (absurd · o)
  obtain ⟨Ω, _, _, t, _, tb⟩ := mvX Θ n
  let := ((algebraMap Θ Ω).comp (algebraMap K Θ)).toAlgebra
  have : IsScalarTower K Θ Ω := .of_algebraMap_eq fun _ => rfl
  let T := S ∪ fc.toFinset.image fun W => (c W).1
  obtain ⟨_, ρ, r0, r1, r2, r3⟩ := mvS tb (S := T) (M := M) (le_antisymm (adjoin_le_iff.2 fun x o => (Finset.mem_union.1 o).elim (fun o => m.le (subset_adjoin _ _ o))
    fun o => let ⟨W, _, e⟩ := Finset.mem_image.1 o; e ▸ (c W).2) (m.ge.trans (adjoin.mono _ _ _ Finset.subset_union_left))) rfl
  obtain ⟨e, he⟩ := mvE (K := K) (Θ := Θ) (Ω := Ω)
  obtain ⟨E, _, _, _, _, j, j1, j2, k⟩ := mvQ nm cl
  obtain ⟨x, y, o⟩ := qt.2.1.exists₂.1 (mvN sf)
  refine (z K Ω Θ E _ M C (T.image (algebraMap Θ Ω) ∪ Finset.univ.image t) e (j.comp ρ) j sp (by simp) cv j1 j2 k ⟨x, x.2, y, y.2, fun u => o ?_⟩
    (j1.comp r1) (by rw [(j.comp ρ).range_eq_top.2 (j2.comp r2)]; exact isOpen_univ) (fun V v1 v2 s v3 => ?_) (fun s t u x y v => ?_) (d ▸ r0)).elim
  · rw [← map_mul, ← map_mul]
    exact h.eq_iff.2 (qt.2.2.1 ((Subgroup.mem_map_iff_mem Subtype.val_injective).1 (k.le (j.eq_iff.1 u))))
  · have i : ∀ x ∈ V.comap (algebraMap Θ Ω), (V.comap (algebraMap Θ Ω)).valuation (ρ s x - x) < 1 := fun x w => by
      have := v3 _ w
      rw [← r3, ← map_sub, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀] at this
      rwa [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
    have f : ∀ x ∈ V.comap (algebraMap Θ Ω), (ρ s x - x)⁻¹ ∈ V.comap (algebraMap Θ Ω) → ρ s x = x := fun x w u => sub_eq_zero.1
      (((ValuationSubring.mem_nonunits_iff_or _).1 ((ValuationSubring.mem_nonunits_iff _).2 (i x w))).resolve_right (· u))
    have al : ∀ x, IsAlgebraic K x → x ∈ V.comap (algebraMap Θ Ω) := fun x w => mem_valuationSubring_of_isIntegral_base (V.comap (algebraMap Θ Ω)) v1 w.isIntegral
    by_cases w : V.comap (algebraMap Θ Ω) = ⊤
    · rw [MonoidHom.comp_apply, show ρ s = 1 from AlgEquiv.ext fun x => f x (w.ge trivial) (w.ge trivial), map_one]
    refine k.ge ⟨⟨ρ s, fun x => f x (al _ x.2) (al _ ((IsAlgebraic.algHom ((ρ s).restrictScalars K).toAlgHom x.2).sub x.2).inv)⟩, Subgroup.mem_sInf.2 fun U u => u.2.2.2 _ ⟨w, al⟩ (fun q => w
      (top_unique fun x _ => mem_valuationSubring_of_isIntegral_base (K := M) (V.comap (algebraMap Θ Ω)) (fun y => (hc ((V.comap (algebraMap Θ Ω)).comap (algebraMap M Θ)) (v2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (fc.mem_toFinset.2 q))))))).ge (ValuationSubring.mem_top y)) (Algebra.IsIntegral.isIntegral x))) _ i, rfl⟩
  obtain ⟨γ, -, w⟩ := k.le (j.eq_iff.1 u)
  rw [he, he, ← r3, v]
  exact congrArg _ (t.symm_apply_eq.1 ((DFunLike.congr_fun w x.1).symm.trans (γ.2 ⟨x, mem_algebraicClosure_iff.1 x.2⟩))).symm)
end ProPGrothendieck
