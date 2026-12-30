import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Main

noncomputable section
namespace ProPGrothendieck
open IntermediateField
def ProSigmaHomHypothesesSatisfiable : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (n : ℕ), p ≠ 2 → ¬ ∀ (K Ω Ω' E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') [Algebra.IsAlgebraic L' Ω']
    (C' : Set (ValuationSubring L')) (A : Finset Ω) (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E), IsSubPadic p K → L = IntermediateField.adjoin K A →
    L'.FG → Algebra.trdeg K L' = 1 → C'.Finite → Continuous j → Function.Surjective j → j.ker = (NuS L' C' P).map (Ge L').subtype →
    (∃ x y : Ge L', x * y * x⁻¹ * y⁻¹ ∉ NuS L' C' {p}) → Continuous φ → IsOpen (φ.range : Set E) →
    (∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) →
    (∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)) →
    Algebra.trdeg K L ≠ 1 + n
theorem homHypothesesSatisfiable_of_homLevels (ms : SubPadicHypothesesMetProperly) (kl : ProSigmaHomLevels) : ProSigmaHomHypothesesSatisfiable := fun q hp P n p2 z => ms q 2 hp.1 p2 le_rfl (by
  classical
  rintro p _ K Θ Q _ _ _ _ _ M C _ _ _ _ _ a b h - cv sf qt rfl - sp -
  have ⟨⟨S, m⟩, d, _, _, fc⟩ := cv
  obtain ⟨-, nm, cl, -⟩ := kl p P K Θ M M le_rfl C _ cv.1 cv.1 d fc rfl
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
  refine (z K Ω Θ E _ M C (T.image (algebraMap Θ Ω) ∪ Finset.univ.image t) e (j.comp ρ) j sp (by simp) cv.1 d fc j1 j2 k ⟨x, y, fun u => o ?_⟩
    (j1.comp r1) (by rw [(j.comp ρ).range_eq_top.2 (j2.comp r2)]; exact isOpen_univ) (fun V v1 v2 s v3 => ?_) (fun s t u x y v => ?_) (d ▸ r0)).elim
  · rw [klE, ← klP] at u
    simpa [mul_inv_eq_iff_eq_mul] using show h (x * y * x⁻¹ * y⁻¹) = 1 from qt.2.2.1 u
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
theorem proSigmaHomHypothesesSatisfiable_holds : ProSigmaHomHypothesesSatisfiable := homHypothesesSatisfiable_of_homLevels (doubleCoverCyclotomicAction_of_padicConstants inQ) kl_main
end ProPGrothendieck
