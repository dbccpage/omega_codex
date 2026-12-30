import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Determinant

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem ev_and {P Q : Au p → Prop} (a : HoldsOnOpenSubgroup₂ P) (b : HoldsOnOpenSubgroup₂ Q) : HoldsOnOpenSubgroup₂ fun σ => P σ ∧ Q σ := by
  obtain ⟨k, a⟩ := a
  obtain ⟨k', b⟩ := b
  obtain ⟨l, -, h⟩ := exists_common_extension_field k ![k, k']
  exact ⟨l, fun σ g => ⟨a σ (gk_of_field_le (h 0) g), b σ (gk_of_field_le (h 1) g)⟩⟩
theorem ev_all {I : Type} {P : I → Au p → Prop} (s : Finset I) (a : ∀ i, HoldsOnOpenSubgroup₂ (P i)) : HoldsOnOpenSubgroup₂ fun σ => ∀ i ∈ s, P i σ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨⊥, inferInstance⟩, fun _ _ _ n => by simp at n⟩
  | insert i s _ h => exact (ev_and (a i) h).imp fun _ o σ g => (Finset.forall_mem_insert _ _ _).2 (o σ g)
theorem galoisAction_mono_of_isCurveGroupOver {κ L : Type} [Field κ] [Field L] [Algebra (Qb p) L] {b : ConstantFieldWithResidueMap p (Qb p) κ} {k k' : FinitePadicSubfield p} {τ : Au p → ConstantPreservingAut₃ (Qb p) L} (a : Ac b.j k τ) (h : ∀ σ, IsIsometryFixingField k' σ → IsIsometryFixingField k σ) : Ac b.j k' τ :=
  ⟨⟨a.ff.1, a.ff.2.1, fun c n => (b.ok.2.2.2 c).2 (have := k'.2; isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨c, n⟩ : k'.1)))⟩, fun σ σ' g g' => a.mul σ σ' (h _ g) (h _ g'), fun σ g => a.cst σ (h _ g), a.smooth₅⟩
theorem exists_gs_and_valuation_artinSchreier_lt_one {κ F : Type} [Field κ] [Field F] [Algebra (Qb p) F] {b : ConstantFieldWithResidueMap p (Qb p) κ} (bj : b.j = algebraMap _ _) {C : IntermediateField (Qb p) F} (ff : IsFunField (Qb p) C) {x w : C} (xt : Transcendental (Qb p) x)
    (s : ℕ → ConstantPreservingAut₃ (Qb p) C) (s1 : ∀ a, OnK (s a) 1 ∧ (s a).σ x = x) (h : ∀ U : ValuationSubring F, (∀ c : Qb p, (algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (x - algebraMap _ F c) = 1)) →
      (∃ a, ((s a).σ w).1 ∈ U) ∧ (w.1 ∈ U → U.valuation (w ^ p - w - x ^ 2) < 1)) : (∃ U, LiesOverGaussPoint₂ b x U ∧ w ∈ U) ∧ ∀ U, LiesOverGaussPoint₂ b x U → w ∈ U → U.valuation (w ^ p - w - x ^ 2) < 1 := by
  have n : ∀ c, c ∈ b.O ↔ ‖c‖ ≤ 1 := fun c => (b.ok.2.2.1 c).trans (by rw [bj, ← PadicComplex.coe_eq, PadicComplex.norm_extends])
  have v1 : ∀ {K L : Type} [Field K] [Field L] (f : K →+* L) (U : ValuationSubring L) z, (U.comap f).valuation z = 1 ↔ U.valuation (f z) = 1 := fun f U z => by
    simp only [le_antisymm_iff, ← not_lt (a := U.valuation _), ← not_lt (a := (U.comap f).valuation _), FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ValuationSubring.valuation_le_one_iff, map_eq_zero, ValuationSubring.mem_comap, map_inv₀]
  have k : ∀ U, LiesOverGaussPoint₂ b x U → (∃ a, (s a).σ w ∈ U) ∧ (w ∈ U → U.valuation (w ^ p - w - x ^ 2) < 1) := fun U g => by
    obtain ⟨U, rfl⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension (algebraMap C F) U
    obtain ⟨a, e⟩ := h U fun c => ⟨(g.1 c).trans (n c), fun l => (v1 _ U _).1 (g.2 c ((n c).2 l))⟩
    exact ⟨a, fun o => (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 (e o)).imp Subtype.ext id)⟩
  refine ⟨?_, fun U g => (k U g).2⟩
  obtain ⟨M, rfl, m⟩ := ((Pf.hM0 p (Qb p) C).2 κ b).2.2 x ff xt
  have g := (M.ff.2.2.2 _).2 ⟨⟨0, m⟩, rfl⟩
  obtain ⟨a, e⟩ := (k _ g).1
  exact ⟨(M.V ⟨0, m⟩).comap (s a).σ.toRingHom, ⟨fun c => (Iff.of_eq (congrArg (· ∈ M.V _) ((s1 a).1 c))).trans (g.1 c), fun c l => (v1 _ _ _).2
    ((congrArg _ (((s a).σ.map_sub _ _).trans (congrArg₂ _ (s1 a).2 ((s1 a).1 c)))).trans (g.2 c l))⟩, e⟩
set_option maxHeartbeats 1600000 in
theorem nodalCurveReduction_of_kummerMapNaturality (ge : GermsNatural) (xt : CurveAutomorphismExtensionFacts) (v0 : V0) (ka : CurveKummerClassStatement) (kb : KummerMapNaturality) (kc : AutomorphismSumsCorrespondences) (kd : ConstantsAndNormalCovering) (lq : CurveActionMainStatement) : ArtinSchreierDiscRankConsequence := by
  classical
  intro p _ F _ _ _ k u y π d m V _ _ ι g h ⟨j1, j2, j3⟩ N rk ⟨x, w, xu, wm, ⟨c, c1, c2⟩, tu, γ, hγ⟩
  have hC := h.2.2.1
  have := h.2.1
  have := h.alg
  have ff := (ka p F _ hC).1
  obtain ⟨κ, _, b, i, bj, i1, i2⟩ := (kd p F _ hC).1
  have := b.ok.1.2.1
  obtain ⟨a, ε, ss⟩ := Pf.hE4 p κ Fact.out h.1 ((Pf.hM0 p (Qb p) F).2 κ b).1
  obtain ⟨T, e, _, -, -, -, nt⟩ := germ_map_cyclotomic_twist_equivariant hC ge ka kb kc
  replace nt := fun a s o v => (nt a s o v).2
  choose s hs using fun γ => exists_restrict_aut_of_mapsTo (h.sa γ) (fun _ => h.keep γ) fun _ => h.keep γ⁻¹
  replace hs : ∀ (γ : GaloisGroupOverLine k u) (z : (Qb p)⟮u, y⟯), γ z = (s γ).σ z := hs
  have oj : ∀ {L : Type} [Field L] [Algebra (Qb p) L] (s : ConstantPreservingAut₃ (Qb p) L) (σ : padicAbsGaloisGroup p), AutLiesOver b s (i σ) ↔ OnK s σ.toRingEquiv := fun s σ =>
    ⟨fun ⟨f, o, q⟩ c => (o c).trans (congrArg _ (b.j.injective ((q c).trans (bj ▸ galois_apply_algebraMap_const i1 σ c)))), fun o => ⟨_, o, fun c => bj ▸ (galois_apply_algebraMap_const i1 σ c).symm⟩⟩
  have ii : Injective i := fun σ σ' o => AlgEquiv.ext fun c => (algebraMap _ ℂ_[p]).injective (by rw [← galois_apply_algebraMap_const i1, ← galois_apply_algebraMap_const i1, o])
  have se : ∀ γ γ', π γ = π γ' → γ y = γ' y → s γ = s γ' := fun γ γ' o q => lq_ext (RingEquiv.ext fun z => Subtype.ext (by rw [← hs, ← hs, apply_eq_of_proj_eq_of_mem_adjoin h o q z.2]))
  have sm : ∀ γ γ', (s (γ * γ')).σ = (s γ).σ * (s γ').σ := fun γ γ' => RingEquiv.ext fun z => Subtype.ext (by rw [← hs, RingAut.mul_apply, ← hs, ← hs]; rfl)
  let r : GaloisGroupOverLine k u →* _ := .mk' (fun γ => (s γ).σ) sm
  have pd := h.2.2.2.2.1
  have p1 : ∀ n : ℕ, π (d ^ n) = 1 := fun n => by rw [map_pow, pd, one_pow]
  obtain ⟨ζ, z1, z2⟩ := h.2.2.2.2.2.2.2
  have dy : ∀ γ : GaloisGroupOverLine k u, (γ * d) y = (d * γ) y := fun γ => by
    obtain ⟨-, -, c, o⟩ := h.pw γ
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, z2, o, map_mul, map_mul, coveringGroup_apply_algebraMap, z2, o, show γ (algebraMap k F ζ) = algebraMap k F ζ from coveringGroup_apply_algebraMap γ ζ, mul_left_comm]
  have dn : ∀ n : ℕ, (d ^ n) y = algebraMap k F (ζ ^ n) * y := fun n => by
    induction n with
    | zero => simp
    | succ n o => rw [pow_succ', AlgEquiv.mul_apply, o, map_mul, show d (algebraMap k F _) = algebraMap k F _ from coveringGroup_apply_algebraMap d _, z2, pow_succ, map_mul, mul_assoc]
  have : ∀ σ : Au p, ∃ γ : GaloisGroupOverLine k u, (∃ γ : GaloisGroupOverLine k u, i (π γ) = σ ∧ γ y = y) → i (π γ) = σ ∧ γ y = y := fun σ => (em _).elim (fun o => o.imp fun _ a _ => a) fun o => ⟨1, fun n => (o n).elim⟩
  choose f hf using this
  have sf : ∀ γ : GaloisGroupOverLine k u, γ y = y → s γ = s (f (i (π γ))) := fun γ o => se _ _ (ii (hf _ ⟨γ, rfl, o⟩).1.symm) (o.trans (hf _ ⟨γ, rfl, o⟩).2.symm)
  obtain ⟨k₀, h0⟩ := eventually_exists_lift_mem_fixing h i1 i2 v0 Filter.univ_mem
  have ac0 : Ac b.j k₀ (s ∘ f) := ⟨⟨inferInstance, ff, fun c n => (b.ok.2.2.2 c).2 (have := k₀.2; isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨c, n⟩ : k₀.1)))⟩, fun σ σ' o o' => by
      obtain ⟨γ, -, rfl, q⟩ := h0 σ o
      obtain ⟨γ', -, rfl, q'⟩ := h0 σ' o'
      rw [← map_mul, ← map_mul, comp_apply, comp_apply, comp_apply, ← sf _ q, ← sf _ q', ← sf _ (by rw [AlgEquiv.mul_apply, q', q]), sm], fun σ o c => by
      obtain ⟨γ, -, rfl, q⟩ := h0 σ o
      exact ⟨π γ c, by rw [comp_apply, ← sf _ q]; exact onConstants_of_restrict_eq (a := h.sa γ) (hs γ) c, bj ▸ (galois_apply_algebraMap_const i1 _ c).symm⟩, fun z => (eventually_exists_lift_mem_fixing h i1 i2 v0 (eventually_algEquiv_apply_eq₂ (1 : GaloisGroupOverLine k u) z.1)).imp fun _ o σ n => by
      obtain ⟨γ, l, rfl, q⟩ := o σ n
      rw [comp_apply, ← sf _ q]; exact Subtype.ext ((hs γ z).symm.trans l)⟩
  let χ : GaloisGroupOverLine k u → ℚ_[p] := fun γ => cq (π γ).toRingEquiv
  have x1 : ∀ γ, π γ = 1 → χ γ = 1 := fun γ o => (congrArg (fun σ : padicAbsGaloisGroup p => cq σ.toRingEquiv) o).trans isRationalCorrespondence₂_one
  have xm : ∀ γ γ', χ (γ * γ') = χ γ * χ γ' := fun γ γ' => (congrArg (fun σ : padicAbsGaloisGroup p => cq σ.toRingEquiv) (π.map_mul γ γ')).trans (padicCyclotomicCharacter_mul _ _)
  obtain ⟨V', hV⟩ : ∃ V', V' = (ms T (s (d ^ p ^ m)) - 1).range := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : V' ≃ₗ[ℚ_[p]] V, ∀ v, ι (φ v) = (e v.1).1 := by
    let J := (PadicH1OfSubfield p (Qb p)⟮u, y⟯).subtype ∘ₗ e.toLinearMap ∘ₗ V'.subtype
    have ji : Injective J := Subtype.val_injective.comp (e.injective.comp Subtype.val_injective)
    have mv := fun v v' => (nt (h.sa (d ^ p ^ m)) _ (hs _) v v').trans (show χ _ • v' = _ ↔ _ by rw [x1 _ (p1 _), one_smul])
    have : J.range = ι.range := Submodule.ext fun l => Iff.trans ⟨fun ⟨v, o⟩ => let ⟨v₀, q⟩ := hV.le v.2; ⟨e v₀, e _, (mv _ _).2 rfl, o.symm.trans (congrArg Subtype.val ((congrArg e q.symm).trans (e.map_sub _ _)))⟩,
      fun ⟨l₀, l₁, o, q⟩ => by
        obtain ⟨l₀, rfl⟩ := e.surjective l₀
        obtain ⟨l₁, rfl⟩ := e.surjective l₁
        obtain rfl := (mv _ _).1 o
        exact ⟨⟨_, hV.ge ⟨l₀, rfl⟩⟩, (congrArg Subtype.val (e.map_sub _ _)).trans q.symm⟩⟩ (j3 l).symm
    exact ⟨(LinearEquiv.ofInjective J ji).trans ((LinearEquiv.ofEq _ _ this).trans (LinearEquiv.ofInjective ι j1).symm), fun v => congrArg Subtype.val ((LinearEquiv.ofInjective ι j1).apply_symm_apply _)⟩
  let cj := φ.symm.conjAlgEquiv ℚ_[p]
  let g' : GaloisGroupOverLine k u →* End ℚ_[p] V' := ⟨⟨fun γ => χ γ • cj (g γ), by rw [x1 _ π.map_one, map_one, map_one, one_smul]⟩, fun γ γ' => by simp only [xm, map_mul, smul_mul_smul_comm]⟩
  have gd : g' d = cj (g d) := (congrArg (· • cj (g d)) (x1 d pd)).trans (one_smul _ _)
  have g1 : ∀ γ v, φ (g' γ v) = χ γ • g γ (φ v) := fun γ v => (map_smul φ _ _).trans (congrArg _ (φ.apply_symm_apply _))
  have g2 : ∀ γ v, (g' γ v).1 = ms T (s γ) v := fun γ v => (nt (h.sa γ) _ (hs γ) v.1 (cj (g γ) v).1).1 (by rw [← hφ, ← hφ]; exact (φ.apply_symm_apply (g γ (φ v))).symm ▸ j2 γ _)
  have g3 : ∀ γ γ', π γ = π γ' → s γ = s γ' → g γ = g γ' := fun γ γ' o q => cj.injective (smul_right_injective _ (padicCyclotomicCharacter_ne_zero (π γ).toRingEquiv)
    ((LinearMap.ext fun v => Subtype.ext (by rw [g2, g2, q]) : g' γ = g' γ').trans (congrArg (fun σ : padicAbsGaloisGroup p => cq σ.toRingEquiv • cj (g γ')) o.symm)))
  have um : (Qb p)⟮u⟯ ≤ (Qb p)⟮u, y⟯ := adjoin.mono _ _ _ (by simp)
  have xm' := xu.le (mem_adjoin_simple_self _ x)
  have fu : ∀ n : ℕ, (d ^ n) x = x := fun n => (adjoin_le_iff (T := ((d ^ n).toRingEquiv.toRingHom.eqLocusField (RingHom.id F)).toIntermediateField fun c => (h.2.2.2.1 _ c).trans (by rw [p1]; rfl))).2
    (Set.singleton_subset_iff.2 (coveringGroup_apply_coordinate _)) xm'
  have tr : ∀ z : (Qb p)⟮u, y⟯, u ∈ (Qb p)⟮z.1⟯ → Transcendental (Qb p) z := fun z o n => by
    have := adjoin.finiteDimensional (isAlgebraic_iff.1 n).isIntegral
    exact h.tr (isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨u, o⟩ : (Qb p)⟮z.1⟯)))
  have xt' := tr ⟨x, um xm'⟩ (xu.ge (mem_adjoin_simple_self _ u))
  have key := fun (k₁ : FinitePadicSubfield p) (k1 : ∀ σ, IsIsometryFixingField k₁ σ → IsIsometryFixingField k₀ σ) => lq p _ κ _ b a ε k₁ (s ∘ f) T h.1 ss (galoisAction_mono_of_isCurveGroupOver ac0 k1) _ (i.comp π) s (fl k) d m N ⟨u, um (mem_adjoin_simple_self _ u)⟩ ⟨x, um xm'⟩ ⟨w, wm⟩ V' g' (InertiaSetOfConstants π)
    (Set.ext fun γ => (inertial_iff_mem_inertiaSetOfConstants h i1 i2 γ).symm) (tr _ (mem_adjoin_simple_self _ u)) (fun γ => ⟨(oj _ _).2 (onConstants_of_restrict_eq (a := h.sa γ) (hs γ)), Subtype.ext ((hs _ _).symm.trans (coveringGroup_apply_coordinate γ)), sm γ,
      (sm γ d).symm.trans ((congrArg _ (se _ _ (by rw [map_mul, map_mul, pd, mul_one, one_mul]) (dy γ))).trans (sm d γ)), g2 γ⟩) ((congrArg i pd).trans i.map_one)
    ((r.map_pow d _).symm.trans ((congrArg ConstantPreservingAut₃.σ (se _ 1 ((p1 _).trans π.map_one.symm) (by rw [dn, z1.pow_eq_one, map_one, one_mul]; rfl))).trans r.map_one))
    (fun σ o => let ⟨γ, _, q, n⟩ := h0 σ (k1 σ o); ⟨γ, q, q ▸ sf γ n⟩) hV (φ.finrank_eq.trans_le rk)
    ⟨xt', Subtype.ext ((hs _ _).symm.trans (fu _)), ⟨c, by rwa [bj, ← PadicComplex.coe_eq, PadicComplex.norm_extends], Subtype.ext ((hs _ _).symm.trans c2)⟩, exists_gs_and_valuation_artinSchreier_lt_one bj ff xt' (fun n => s (d ^ n))
      (fun n => ⟨fun c => (onConstants_of_restrict_eq (a := h.sa (d ^ n)) (hs _) c).trans (congrArg (fun σ : padicAbsGaloisGroup p => algebraMap _ _ (σ c)) (p1 n)), Subtype.ext ((hs _ _).symm.trans (fu _))⟩)
      fun U o => ⟨(tu U o).1.imp fun n q => hs (d ^ n) ⟨w, wm⟩ ▸ q, (tu U o).2⟩⟩
    ⟨γ, fun l l' n => let ⟨σ, q, a, o, t⟩ := hγ l l' n; ⟨σ, q, a, o, fun e δ z => ⟨Subtype.ext ((hs _ _).symm.trans (t e δ z).1), Subtype.ext ((hs _ _).symm.trans (t e δ z).2)⟩⟩⟩
  have dp : ∀ {N : Set (GaloisGroupOverLine k u)}, N ∈ nhds 1 → HoldsOnOpenSubgroup₂ fun σ => IsIsometryFixingField k₀ σ ∧ ∀ γ, i (π γ) = σ → s γ = s (f σ) → ∃ γ' ∈ N, π γ' = π γ ∧ g γ' = g γ := fun n =>
    ev_and ⟨k₀, fun _ o => o⟩ ((eventually_exists_lift_mem_fixing h i1 i2 v0 n).imp fun _ o σ q γ e t => let ⟨γ', a, b, c⟩ := o σ q; ⟨γ', a, ii (b.trans e.symm), g3 _ _ (ii (b.trans e.symm)) ((sf _ c).trans (b ▸ t.symm))⟩)
  obtain ⟨r1, r2, -⟩ := key k₀ fun _ o => o
  refine ⟨φ.finrank_eq.symm.trans r1, fun W o => (r2 (W.comap φ.toLinearMap) fun γ v n => show φ _ ∈ W from g1 γ v ▸ W.smul_mem _ (o γ _ n)).imp
    (fun q => Submodule.comap_injective_of_surjective φ.surjective (q.trans φ.ker.symm)) fun q => Submodule.comap_injective_of_surjective φ.surjective q, fun U o => ?_, ?_⟩
  · obtain ⟨k₁, h1⟩ := dp (U.isOpen'.mem_nhds U.one_mem')
    have cd : ∀ γ, Commute (g γ) (g d) := fun γ => (map_mul g _ _).symm.trans ((g3 _ _ (by rw [map_mul, map_mul, pd, mul_one, one_mul]) (se _ _ (by rw [map_mul, map_mul, pd, mul_one, one_mul]) (dy γ))).trans (map_mul g _ _))
    have := (key k₁ fun σ o => (h1 σ o).1).2.2.1 ((Ce d g U.toSubgroup).map cj.toAlgHom) (MulEquiv.isField o (cj.subalgebraMap _).symm.toMulEquiv) ⟨g d, by rintro _ ⟨γ, -, rfl⟩; exact cd γ, gd.symm⟩ (by
      rintro _ ⟨A, n, rfl⟩ γ
      refine ⟨⟨g γ * A * g γ⁻¹, ?_, ?_⟩, fun q t => ?_⟩
      · rintro _ ⟨δ, l, rfl⟩
        have : Commute (g (γ⁻¹ * δ * γ)) A := by
          obtain rfl | l := l
          · rw [map_mul, map_mul, (cd γ⁻¹).eq, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]; exact n _ ⟨_, .inl rfl, rfl⟩
          · exact n _ ⟨_, .inr (U.isNormal'.conj_mem' _ l γ), rfl⟩
        simpa only [← mul_assoc, ← map_mul, mul_inv_cancel, one_mul, mul_assoc _ (g _) (g _), mul_inv_cancel_right] using congrArg (g γ * · * g γ⁻¹) this.eq
      · show cj _ = χ γ • cj _ * cj A * χ γ⁻¹ • cj _
        rw [smul_mul_assoc, smul_mul_smul_comm, ← xm, mul_inv_cancel, x1 _ π.map_one, one_smul, map_mul, map_mul]
      · obtain ⟨γ', l, -, e⟩ := (h1 _ q).2 γ rfl t
        exact ((show Commute (g γ) A from e ▸ n _ ⟨γ', .inr l, rfl⟩).symm.map cj).smul_right _)
    intro A n
    have := this ⟨A, n, rfl⟩
    rw [gd] at this
    obtain ⟨A', a, e⟩ := (cj.toAlgHom.map_adjoin_singleton (g d)).ge this
    exact cj.injective e ▸ a
  intro Ω' _ _ _ n Ψ ⟨n0, ⟨X₀, c0, m0⟩, hΨ, hA⟩
  obtain ⟨X, t, le, cX, tt, hX⟩ := (kd p Ω' X₀ c0).2 k inferInstance
  obtain ⟨T', _, Θ, t1, t2, t3, t4⟩ := germ_map_cyclotomic_twist_equivariant cX ge ka kb kc
  replace t4 := fun a s o v => (t4 a s o v).1
  obtain ⟨⟨a1, am⟩, -, nx⟩ := ge p Ω' X₀ c0
  have lx : GermSpanOfClasses p X₀ ≤ Θ.range := t2 ▸ Submodule.span_mono fun x ⟨l, o⟩ => let ⟨⟨l', q⟩, z, _⟩ := nx X 1 cX le l x o; ⟨l', by simpa only [a1, End.one_apply] using (z l').1 q⟩
  obtain ⟨Θ', ti⟩ := Θ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 t1)
  have ti : ∀ x ∈ Θ.range, Θ (Θ' x) = x := by rintro _ ⟨v, rfl⟩; exact congrArg Θ (LinearMap.congr_fun ti v)
  let u₁ : (V →ₗ[ℚ_[p]] Fin n → Fin T'.w → ℚ_[p]) →ₗ[ℚ_[p]] V →ₗ[ℚ_[p]] Fin n → PadicGermSpace p (Qb p) Ω' := LinearMap.llcomp _ _ _ _ (Θ.compLeft (Fin n))
  let u₂ : (V' →ₗ[ℚ_[p]] Fin n → Fin T'.w → ℚ_[p]) →ₗ[ℚ_[p]] V →ₗ[ℚ_[p]] Fin n → Fin T'.w → ℚ_[p] := LinearMap.lcomp _ _ φ.symm.toLinearMap
  let up := u₁ ∘ₗ u₂
  have u1 : ∀ ψ v l, up ψ (φ v) l = Θ (ψ v l) := fun ψ v l => congrArg (fun v => Θ (ψ v l)) (φ.symm_apply_apply v)
  have lift : ∀ ψ ∈ Ψ, ∃ ψ', up ψ' = ψ := fun ψ o => ⟨Θ'.compLeft _ ∘ₗ ψ ∘ₗ φ.toLinearMap, LinearMap.ext (φ.surjective.forall.2 fun v => funext fun l => (u1 _ v l).trans (ti _ (lx (m0 ψ o _ l))))⟩
  obtain ⟨k₂, τ', ac'⟩ := Pf.hA0 p _ κ X b (ka p Ω' X cX).1
  have one : ∀ ψ : Ψ.comap up, HoldsOnOpenSubgroup₂ fun σ => ∀ γ, i (π γ) = σ → s γ = s (f σ) → ∀ v l, ψ.1 (g' γ v) l = ms T' (τ' σ) (ψ.1 v l) := fun ψ => by
    obtain ⟨J, J', hJ⟩ := (hΨ _ ψ.2).2
    obtain ⟨J'', h''⟩ := (xt p Ω' X cX).1 J'
    refine (ev_and (ev_and ⟨k₂, fun _ o => o⟩ (ev_all J'' ac'.smooth₅)) (dp ((Filter.eventually_all_finset J).2 fun z _ => eventually_algEquiv_apply_eq₂ (1 : GaloisGroupOverLine k u) z))).imp ?_
    rintro _ o _ q γ rfl t v l
    obtain ⟨⟨o1, o2⟩, -, o3⟩ := o _ q
    obtain ⟨γ', e1, e2, e3⟩ := o3 γ rfl t
    obtain ⟨a, e4, e5⟩ := exists_extend_aut_of_onConstants cX (τ' (i (π γ))) (g := (π γ).toRingEquiv) fun c => let ⟨c', z, z'⟩ := ac'.cst _ o1 c; z.trans (congrArg _ (b.j.injective (z'.trans (bj ▸ galois_apply_algebraMap_const i1 _ c))))
    obtain ⟨z, e6⟩ := h'' a.1.1 fun z n => (e5 z).trans (congrArg _ (o2 z n))
    let a' : ConstantPreservingAutomorphisms (Qb p) Ω' := ⟨(z.1.toRingEquiv, 1), fun c => z.1.commutes (algebraMap _ X c)⟩ * a
    have e7 : a'.1.2 = (π γ).toRingEquiv := (one_mul _).trans e4
    refine t1 ?_
    rw [t4 a' _ fun y => (congrArg z.1 (e5 y)).trans (z.1.commutes _), ← u1, ← u1, g1, map_smul, Pi.smul_apply, e7, ← e3,
      hJ (h.sa γ') (fun c => h.fix γ') a' ((congrArg AlgEquiv.toRingEquiv e2).trans e7.symm) e1 e6 _ _ (j2 γ' _)]
  let B := Module.finBasis ℚ_[p] (Ψ.comap up)
  obtain ⟨k₁, h1⟩ := ev_and (ev_and ⟨k₀, fun _ o => o⟩ ⟨k₂, fun _ o => o⟩) (ev_all Finset.univ fun l => one (B l))
  obtain ⟨ψ, q1, q0, q2⟩ := (key k₁ fun σ o => (h1 σ o).1.1).2.2.2 X τ' T' t n (Ψ.comap up) (galoisAction_mono_of_isCurveGroupOver ac' fun σ o => (h1 σ o).1.2) tt (fun o => n0 (eq_bot_iff.2 fun ψ q => by
      obtain ⟨ψ, rfl⟩ := lift ψ q
      rw [show ψ = 0 from o.le q, map_zero]; exact zero_mem _))
    (fun ψ o => ⟨show up _ ∈ Ψ from Set.mem_of_eq_of_mem (show up (ψ ∘ₗ g' d) = up ψ ∘ₗ g d from LinearMap.ext (φ.surjective.forall.2 fun v => funext fun l => (u1 (ψ ∘ₗ g' d) v l).trans ((u1 ψ (g' d v) l).symm.trans (show _ = up ψ (g d (φ v)) l by rw [g1, x1 d pd, one_smul])))) (hΨ _ o).1, fun γ q z v l => by
      rw [show ψ = _ from (congrArg Subtype.val (B.sum_repr ⟨ψ, o⟩)).symm]
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, (h1 _ q).2 _ (Finset.mem_univ _) γ rfl z]⟩) fun γ o => by
      obtain ⟨A, e1, e2⟩ := hA X cX γ o
      obtain ⟨a, s', e3, e4, e5⟩ := hX (π γ).toRingEquiv fun c => h.fix γ
      have ai : ∀ x, ac p a (ac p a⁻¹ x) = x := fun x => by rw [← End.mul_apply, ← am, mul_inv_cancel, a1]; rfl
      have wl : ⨆ ψ ∈ Ψ, ψ.range ≤ (⨆ ψ ∈ Ψ.comap up, LinearMap.range ψ).map (Θ.compLeft _) := iSup₂_le fun ψ o => by
        obtain ⟨ψ, rfl⟩ := lift ψ o
        rintro _ ⟨v, rfl⟩
        exact ⟨_, Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem o ⟨_, rfl⟩), rfl⟩
      have w1 := fun v j => wl (e2 (Θ v) (t2.le ⟨v, rfl⟩) j)
      have w2 : ∀ l j v, Θ (Θ' (ac p a⁻¹ ((A l j).1 (Θ v)))) = ac p a⁻¹ ((A l j).1 (Θ v)) := fun l j v => ti _ (by
        obtain ⟨z, -, q⟩ := w1 v j
        refine ⟨(cq a⁻¹.1.2)⁻¹ • ms T' s'.inv (z l), ?_⟩
        rw [map_smul, t4 a⁻¹ _ fun y => a.1.1.symm_apply_eq.2 ((e5 _).trans (congrArg _ (s'.σ.apply_symm_apply y))).symm, inv_smul_smul₀ (padicCyclotomicCharacter_ne_zero _), ← congrFun q l]; rfl)
      have w3 : ∀ l j v, Θ (ms T' s' (Θ' (ac p a⁻¹ ((A l j).1 (Θ v))))) = χ γ • (A l j).1 (Θ v) := fun l j v => by rw [t4 a _ e5, w2, ai, e3]
      refine ⟨s', fun l j => Θ' ∘ₗ ac p a⁻¹ ∘ₗ (A l j).1 ∘ₗ Θ, (oj _ _).2 (e3 ▸ onConstants_of_restrict_eq e5), e4, fun l j => t3 (ac p a⁻¹ * (A l j).1) ?_ _ (w2 l j), fun ψ q v l => t1 ?_, fun v j => ?_⟩
      · refine Submodule.span_induction (p := fun x _ => ac p a⁻¹ * x ∈ RationalSpanOfAutomorphismsOver p id) ?_ (by simp) (fun _ _ _ _ a b => by rw [mul_add]; exact add_mem a b)
          (fun c _ _ a => by rw [Subfield.smul_def, mul_smul_comm]; exact Submodule.smul_mem _ c a) (A l j).2
        rintro _ ⟨a', q, rfl⟩
        exact Submodule.subset_span ⟨a⁻¹ * a', funext fun c => a.1.2.symm_apply_eq.2 ((congrFun q c).trans (DFunLike.congr_fun e3 c).symm), am _ _⟩
      · rw [← u1, g1, map_smul, Pi.smul_apply, e1 _ q, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [u1]; exact (w3 l j _).symm
      · obtain ⟨z, q, q'⟩ := w1 v j
        exact Set.mem_of_eq_of_mem (funext fun l => t1 ((w3 l j v).trans ((congrArg _ (congrFun q' l).symm).trans (map_smul Θ _ _).symm))) (Submodule.smul_mem _ (χ γ) q)
  choose co nn n1 cr hc using q2
  choose J J' hJ using fun l => Pf.hCJ _ _ _ _ ff (ka p Ω' X cX).1 (cr l)
  obtain ⟨G, rfl⟩ := cX.1
  refine ⟨_, q1, fun o => q0 (LinearMap.ext fun v => funext fun l => t1 ((u1 _ v l).symm.trans (by rw [o]; exact Θ.map_zero.symm))), {u, y} ∪ (Finset.univ.biUnion J).image Subtype.val,
    G ∪ (Finset.univ.biUnion J').image Subtype.val, fun a _ a' e1 e2 e3 => φ.surjective.forall₂.2 fun v v' mv l => ?_⟩
  obtain ⟨σ, e4⟩ := exists_restrict_aut_adjoin_of_fixed (B := {u, y}) a fun z o => e2 z (Finset.mem_union_left _ (by simpa using o))
  obtain ⟨σ', e5⟩ := exists_restrict_aut_adjoin_of_fixed (B := G) a' fun z o => e3 z (Finset.mem_union_left _ o)
  have q := hJ l _ σ σ' (onConstants_of_restrict_eq e4) (e1 ▸ onConstants_of_restrict_eq e5) (fun z o => Subtype.ext ((e4 z).symm.trans (e2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, o⟩))))))
    fun z o => Subtype.ext ((e5 z).symm.trans (e3 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, o⟩)))))
  rw [hφ, hφ, nt a σ e4] at mv
  have : (nn l : ℚ_[p]) • cq a.1.2 • ψ v' l = (nn l : ℚ_[p]) • ms T' σ' (ψ v l) := tb_eq_of_forall_smul_eq T' fun c => by
    have := q (T.b (c • v).1)
    rw [PadicSections.G.EquivariantMatrixRingMap.spec, hc, PadicSections.G.EquivariantMatrixRingMap.spec, Submodule.coe_smul, map_smul, ← mv, ← Submodule.coe_smul, ← Submodule.coe_smul, hc] at this
    simpa only [map_smul, Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℚ_[p], smul_comm c] using this
  refine smul_right_injective _ (padicCyclotomicCharacter_ne_zero a.1.2) ?_
  simp only [u1]
  rw [← map_smul, smul_right_injective _ (Int.cast_ne_zero.2 (n1 l)) this, t4 a' _ e5, e1]
end ProPGrothendieck.AbsoluteGenusZero.N
