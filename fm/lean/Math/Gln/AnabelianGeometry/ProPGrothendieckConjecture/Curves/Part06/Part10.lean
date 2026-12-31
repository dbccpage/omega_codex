import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part08.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {C : IntermediateField (Qb p) F}
theorem exists_kAut_restrict_of_fix_generators {B : Finset F} (e : adjoin (Qb p) (B : Set F) = C) (a : ConstantPreservingAutomorphisms (Qb p) F) (h : ∀ z ∈ B, a.1.1 z = z) : ∃ s : ConstantPreservingAut₃ (Qb p) C, ∀ z : C, a.1.1 z = s.σ z := e ▸ exists_restrict_aut_adjoin_of_fixed a h
theorem Gs_comap_of_valuation_sub_eq_one {κ : Type} [Field κ] {b : ConstantFieldWithResidueMap p (Qb p) κ} (bj : b.j = algebraMap _ _) {x : C} {U : ValuationSubring F}
    (h : ∀ c : Qb p, (algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (x - algebraMap _ F c) = 1)) : LiesOverGaussPoint₂ b x (U.comap (algebraMap C F)) := by
  have n : ∀ c, c ∈ b.O ↔ ‖c‖ ≤ 1 := fun c => (b.ok.2.2.1 c).trans (by rw [bj, ← PadicComplex.coe_eq, PadicComplex.norm_extends])
  have v1 : ∀ {K L : Type} [Field K] [Field L] (f : K →+* L) (U : ValuationSubring L) z, (U.comap f).valuation z = 1 ↔ U.valuation (f z) = 1 := fun f U z => by
    simp only [le_antisymm_iff, ← not_lt (a := U.valuation _), ← not_lt (a := (U.comap f).valuation _), FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ValuationSubring.valuation_le_one_iff, map_eq_zero, ValuationSubring.mem_comap, map_inv₀]
  exact ⟨fun c => (h c).1.trans (n c).symm, fun c l => (v1 _ U _).2 ((h c).2 ((n c).1 l))⟩
theorem exists_hasFrobeniusDegree_of_norm_pow_sub_lt {i : padicAbsGaloisGroup p →* Au p} (i1 : ∀ σ c, i σ c = σ • c) (i2 : ∀ σ, Iso σ ↔ σ ∈ i.range) {k : IntermediateField ℚ_[p] (Qb p)} [FiniteDimensional ℚ_[p] k] {σ : padicAbsGaloisGroup p} (f : ∀ c ∈ k, σ c = c)
    (h : ∃ n : ℕ, ∀ c, ‖c‖ ≤ 1 → ‖σ c ^ p ^ n - c‖ < 1) : ∃ n, HasFrobeniusDegree₂ (fl k) (i σ) n := by
  obtain ⟨N, o⟩ := h
  have n : ∀ c : Qb p, ‖algebraMap _ ℂ_[p] c‖ = ‖c‖ := fun c => PadicComplex.norm_extends p c
  have sb : ∀ a b : ℂ_[p], ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)
  have pw : ∀ a b : ℂ_[p], ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a - b‖ < 1 → ∀ j : ℕ, ‖a ^ j - b ^ j‖ < 1 := fun a b x y z j => by
    induction j with
    | zero => simp
    | succ j q =>
      rw [show a ^ (j + 1) - b ^ (j + 1) = (a ^ j - b ^ j) * a + (a - b) * b ^ j by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
      exacts [mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) q x, mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) z (norm_pow b j ▸ pow_le_one₀ (norm_nonneg _) y)]
  have g := (gk_iff_fixes_intermediateField i1 i2 k σ).2 f
  refine ⟨N, g, fun c l => ?_⟩
  obtain ⟨c', e⟩ := (UniformSpace.Completion.denseRange_coe (α := Qb p)).exists_dist_lt c one_pos
  replace e : ‖c - algebraMap _ ℂ_[p] c'‖ < 1 := (dist_eq_norm _ _).symm.trans_lt e
  have l' : ‖c'‖ ≤ 1 := by
    rw [← n, ← sub_sub_cancel c (algebraMap _ _ c')]
    exact (sb _ _).trans (max_le l e.le)
  rw [Int.toNat_natCast, Int.toNat_neg_natCast, pow_zero, pow_one, show i σ c ^ p ^ N - c = (i σ c ^ p ^ N - i σ (algebraMap _ _ c') ^ p ^ N) + algebraMap _ _ (σ c' ^ p ^ N - c') - (c - algebraMap _ _ c') by
    rw [map_sub, map_pow, galois_apply_algebraMap_const i1]; ring]
  exact (sb _ _).trans_lt (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (pw _ _ ((g.1 _).trans_le l) ((g.1 _).trans_le ((n _).trans_le l')) (by rw [← map_sub]; exact (g.1 _).trans_lt e) _)
    ((n _).trans_lt (o c' l')))) e)
end
set_option maxHeartbeats 1600000 in
theorem LG_of_LQ (ge : AbsoluteGenusZero.N.GermsNatural) (xt : AbsoluteGenusZero.N.CurveAutomorphismExtensionFacts) (ka : AbsoluteGenusZero.N.CurveKummerClassStatement) (kb : AbsoluteGenusZero.N.KummerMapNaturality) (kc : AbsoluteGenusZero.N.AutomorphismSumsCorrespondences) (kd : AbsoluteGenusZero.N.ConstantsAndNormalCovering) (v0 : N.V0) (lq : L.WeightSecondStatement) : N.RepresentationAuxiliaryStatement := by
  classical
  intro p _ F _ _ _ L C π d m h V _ _ ι g ⟨j1, j2, j3⟩ N _ rk ⟨x, xm', w, wm, P, tu, wP, t1, dx, t2, t3, γ, hγ⟩
  obtain ⟨-, ⟨k, _, hk⟩, vJ⟩ := v0 p F L C π d m h
  obtain ⟨-, -, hC, hπ, pd, y, y0, eC, ym, ζ, z1, z2⟩ := id h
  have sC : insert y (L : Set F) ⊆ C := eC ▸ subset_adjoin _ _
  have fx : ∀ (γ : (F ≃ₐ[L] F)) c, c ∈ L → γ c = c := fun γ c o => γ.commutes ⟨c, o⟩
  have hf' : ∀ (γ : (F ≃ₐ[L] F)) c, c ∈ k → π γ c = c := fun γ c o => (algebraMap (Qb p) F).injective ((hπ γ c).symm.trans (fx γ _ ((hk c).1 o)))
  let sa : (F ≃ₐ[L] F) → ConstantPreservingAutomorphisms (Qb p) F := fun γ => ⟨(γ.toRingEquiv, (π γ).toRingEquiv), hπ γ⟩
  have ly : ∀ {γ γ' : (F ≃ₐ[L] F)}, π γ = π γ' → γ y = γ' y → ∀ {z}, z ∈ C → γ z = γ' z := fun {γ γ'} e o z n => (eC.le.trans ((adjoin_le_iff (T := (γ.toRingEquiv.toRingHom.eqLocusField γ'.toRingEquiv.toRingHom).toIntermediateField
    fun c => (hπ γ c).trans (e ▸ (hπ γ' c).symm))).2 (Set.insert_subset o fun c n => (fx γ c n).trans (fx γ' c n).symm))) n
  have kp : ∀ (γ : (F ≃ₐ[L] F)) z, z ∈ C → γ z ∈ C := fun γ _ => ProPGrothendieck.CurveTowers.N.v0_keep h γ
  have ff := (ka p F _ hC).1
  obtain ⟨κ, _, b, i, bj, i1, i2⟩ := (kd p F _ hC).1
  have := b.ok.1.2.1
  obtain ⟨a, ε, ss⟩ := Pf.hE4 p κ Fact.out h.1 ((Pf.hM0 p (Qb p) F).2 κ b).1
  obtain ⟨T, e, _, -, -, -, nt⟩ := germ_map_cyclotomic_twist_equivariant hC ge ka kb kc
  replace nt := fun a s o v => (nt a s o v).2
  choose s hs using fun γ => exists_restrict_aut_of_mapsTo (sa γ) (kp γ) (kp γ⁻¹)
  replace hs : ∀ (γ : (F ≃ₐ[L] F)) (z : C), γ z = (s γ).σ z := hs
  have oj : ∀ {L : Type} [Field L] [Algebra (Qb p) L] (s : ConstantPreservingAut₃ (Qb p) L) (σ : padicAbsGaloisGroup p), AutLiesOver b s (i σ) ↔ OnK s σ.toRingEquiv := fun s σ =>
    ⟨fun ⟨f, o, q⟩ c => (o c).trans (congrArg _ (b.j.injective ((q c).trans (bj ▸ galois_apply_algebraMap_const i1 σ c)))), fun o => ⟨_, o, fun c => bj ▸ (galois_apply_algebraMap_const i1 σ c).symm⟩⟩
  have ii : Injective i := fun σ σ' o => AlgEquiv.ext fun c => (algebraMap _ ℂ_[p]).injective (by rw [← galois_apply_algebraMap_const i1, ← galois_apply_algebraMap_const i1, o])
  have se : ∀ γ γ', π γ = π γ' → γ y = γ' y → s γ = s γ' := fun γ γ' o q => lq_ext (RingEquiv.ext fun z => Subtype.ext (by rw [← hs, ← hs, ly o q z.2]))
  have sm : ∀ γ γ', (s (γ * γ')).σ = (s γ).σ * (s γ').σ := fun γ γ' => RingEquiv.ext fun z => Subtype.ext (by rw [← hs, RingAut.mul_apply, ← hs, ← hs]; rfl)
  let r : (F ≃ₐ[L] F) →* _ := .mk' (fun γ => (s γ).σ) sm
  have p1 : ∀ n : ℕ, π (d ^ n) = 1 := fun n => by rw [map_pow, pd, one_pow]
  have dy : ∀ γ : (F ≃ₐ[L] F), (γ * d) y = (d * γ) y := fun γ => by
    have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    obtain ⟨a, -, o⟩ := (z1.map_of_injective L.subtype.injective).eq_pow_of_pow_eq_one (ξ := γ y / y) (by rw [div_pow, ← map_pow, fx γ _ ym]; exact div_self (pow_ne_zero _ y0))
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, z2, map_mul, fx γ _ ζ.2, ← div_mul_cancel₀ (γ y) y0, map_mul, fx d _ (o ▸ pow_mem ζ.2 a), z2, mul_left_comm]
  have dn : ∀ n : ℕ, (d ^ n) y = (ζ ^ n : L) * y := fun n => by
    induction n with
    | zero => simp
    | succ n o => rw [pow_succ', AlgEquiv.mul_apply, o, map_mul, fx d _ (ζ ^ n).2, z2, pow_succ, Subfield.coe_mul, mul_assoc]
  have ev : ∀ J : Finset F, HoldsOnOpenSubgroup₂ fun σ => ∃ γ : (F ≃ₐ[L] F), (∀ z ∈ J, γ z = z) ∧ i (π γ) = σ ∧ γ y = y := fun J => by
    obtain ⟨k', _, o⟩ := vJ (insert y J)
    refine ⟨fl k', fun σ q => ?_⟩
    obtain ⟨σ, rfl⟩ := (i2 σ).1 q.1
    obtain ⟨γ, rfl, a⟩ := o σ ((gk_iff_fixes_intermediateField i1 i2 k' σ).1 q)
    exact ⟨γ, fun z n => a z (Finset.mem_insert_of_mem n), rfl, a y (Finset.mem_insert_self _ _)⟩
  have : ∀ σ : Au p, ∃ γ : (F ≃ₐ[L] F), (∃ γ : (F ≃ₐ[L] F), i (π γ) = σ ∧ γ y = y) → i (π γ) = σ ∧ γ y = y := fun σ => (em _).elim (fun o => o.imp fun _ a _ => a) fun o => ⟨1, fun n => (o n).elim⟩
  choose f hf using this
  have sf : ∀ γ : (F ≃ₐ[L] F), γ y = y → s γ = s (f (i (π γ))) := fun γ o => se _ _ (ii (hf _ ⟨γ, rfl, o⟩).1.symm) (o.trans (hf _ ⟨γ, rfl, o⟩).2.symm)
  obtain ⟨k₀, h0⟩ := ev ∅
  have ac0 : Ac b.j k₀ (s ∘ f) := ⟨⟨inferInstance, ff, fun c n => (b.ok.2.2.2 c).2 (have := k₀.2; isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨c, n⟩ : k₀.1)))⟩, fun σ σ' o o' => by
      obtain ⟨γ, -, rfl, q⟩ := h0 σ o
      obtain ⟨γ', -, rfl, q'⟩ := h0 σ' o'
      rw [← map_mul, ← map_mul, comp_apply, comp_apply, comp_apply, ← sf _ q, ← sf _ q', ← sf _ (by rw [AlgEquiv.mul_apply, q', q]), sm], fun σ o c => by
      obtain ⟨γ, -, rfl, q⟩ := h0 σ o
      exact ⟨π γ c, by rw [comp_apply, ← sf _ q]; exact onConstants_of_restrict_eq (a := sa γ) (hs γ) c, bj ▸ (galois_apply_algebraMap_const i1 _ c).symm⟩, fun z => (ev {z.1}).imp fun _ o σ n => by
      obtain ⟨γ, l, rfl, q⟩ := o σ n
      rw [comp_apply, ← sf _ q]; exact Subtype.ext ((hs γ z).symm.trans (l _ (Finset.mem_singleton_self _)))⟩
  let χ : (F ≃ₐ[L] F) → ℚ_[p] := fun γ => cq (π γ).toRingEquiv
  have x1 : ∀ γ, π γ = 1 → χ γ = 1 := fun γ o => (congrArg (fun σ : padicAbsGaloisGroup p => cq σ.toRingEquiv) o).trans isRationalCorrespondence₂_one
  have xm : ∀ γ γ', χ (γ * γ') = χ γ * χ γ' := fun γ γ' => (congrArg (fun σ : padicAbsGaloisGroup p => cq σ.toRingEquiv) (π.map_mul γ γ')).trans (padicCyclotomicCharacter_mul _ _)
  obtain ⟨V', hV⟩ : ∃ V', V' = (ms T (s (d ^ p ^ m)) - 1).range := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : V' ≃ₗ[ℚ_[p]] V, ∀ v, ι (φ v) = (e v.1).1 := by
    let J := (PadicH1OfSubfield p C).subtype ∘ₗ e.toLinearMap ∘ₗ V'.subtype
    have ji : Injective J := Subtype.val_injective.comp (e.injective.comp Subtype.val_injective)
    have mv := fun v v' => (nt (sa (d ^ p ^ m)) _ (hs _) v v').trans (show χ _ • v' = _ ↔ _ by rw [x1 _ (p1 _), one_smul])
    have : J.range = ι.range := Submodule.ext fun l => Iff.trans ⟨fun ⟨v, o⟩ => let ⟨v₀, q⟩ := hV.le v.2; ⟨e v₀, e _, (mv _ _).2 rfl, o.symm.trans (congrArg Subtype.val ((congrArg e q.symm).trans (e.map_sub _ _)))⟩,
      fun ⟨l₀, l₁, o, q⟩ => by
        obtain ⟨l₀, rfl⟩ := e.surjective l₀
        obtain ⟨l₁, rfl⟩ := e.surjective l₁
        obtain rfl := (mv _ _).1 o
        exact ⟨⟨_, hV.ge ⟨l₀, rfl⟩⟩, (congrArg Subtype.val (e.map_sub _ _)).trans q.symm⟩⟩ (j3 l).symm
    exact ⟨(LinearEquiv.ofInjective J ji).trans ((LinearEquiv.ofEq _ _ this).trans (LinearEquiv.ofInjective ι j1).symm), fun v => congrArg Subtype.val ((LinearEquiv.ofInjective ι j1).apply_symm_apply _)⟩
  let cj := φ.symm.conjAlgEquiv ℚ_[p]
  let g' : (F ≃ₐ[L] F) →* End ℚ_[p] V' := ⟨⟨fun γ => χ γ • cj (g γ), by rw [x1 _ π.map_one, map_one, map_one, one_smul]⟩, fun γ γ' => by simp only [xm, map_mul, smul_mul_smul_comm]⟩
  have gd : g' d = cj (g d) := (congrArg (· • cj (g d)) (x1 d pd)).trans (one_smul _ _)
  have g1 : ∀ γ v, φ (g' γ v) = χ γ • g γ (φ v) := fun γ v => (map_smul φ _ _).trans (congrArg _ (φ.apply_symm_apply _))
  have g2 : ∀ γ v, (g' γ v).1 = ms T (s γ) v := fun γ v => (nt (sa γ) _ (hs γ) v.1 (cj (g γ) v).1).1 (by rw [← hφ, ← hφ]; exact (φ.apply_symm_apply (g γ (φ v))).symm ▸ j2 γ _)
  have g3 : ∀ γ γ', π γ = π γ' → s γ = s γ' → g γ = g γ' := fun γ γ' o q => cj.injective (smul_right_injective _ (padicCyclotomicCharacter_ne_zero (π γ).toRingEquiv)
    ((LinearMap.ext fun v => Subtype.ext (by rw [g2, g2, q]) : g' γ = g' γ').trans (congrArg (fun σ : padicAbsGaloisGroup p => cq σ.toRingEquiv • cj (g γ')) o.symm)))
  obtain ⟨u, um, tr⟩ : ∃ u : C, u.1 ∈ L ∧ Transcendental (Qb p) u := by
    by_contra! n
    have al : ∀ z ∈ L, IsAlgebraic (Qb p) z := fun z o => isAlgebraic_iff.1 (not_not.1 (n ⟨z, sC (.inr o)⟩ o))
    obtain ⟨z, o, -⟩ := ff.2.1
    exact o (isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 ((eC.le.trans (adjoin_le_iff.2 (Set.insert_subset (mem_algebraicClosure_iff.2 (.of_pow (pow_pos (Fact.out : p.Prime).pos _) (al _ ym)))
      fun c n => mem_algebraicClosure_iff.2 (al c n)))) z.2)))
  let ra := MulSemiringAction.toRingAut (F ≃ₐ[L] F) F
  have pw : ∀ (n : ℕ) z, (d.toRingEquiv ^ n) z = (d ^ n) z := fun n z => (DFunLike.congr_fun (ra.map_pow d n) z).symm
  have lt : ∀ z : C, P.valuation z < 1 → (P.comap (algebraMap C F)).valuation z < 1 := fun z o => (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 o).imp Subtype.ext id)
  choose γ' g1' g2' using fun e => (γ e).2
  have key := fun (k₁ : FinitePadicSubfield p) (k1 : ∀ σ, IsIsometryFixingField k₁ σ → IsIsometryFixingField k₀ σ) => lq p _ κ _ b a ε k₁ (s ∘ f) T h.1 ss (galoisAction_mono_of_isCurveGroupOver ac0 k1) _ (i.comp π) s (fl k) d m N u ⟨x, xm'⟩ ⟨w, wm⟩ (P.comap (algebraMap C F)) V' g' _ rfl tr (fun γ => ⟨(oj _ _).2 (onConstants_of_restrict_eq (a := sa γ) (hs γ)), Subtype.ext ((hs _ _).symm.trans (fx γ _ um)), sm γ,
      (sm γ d).symm.trans ((congrArg _ (se _ _ (by rw [map_mul, map_mul, pd, mul_one, one_mul]) (dy γ))).trans (sm d γ)), g2 γ⟩) ((congrArg i pd).trans i.map_one)
    ((r.map_pow d _).symm.trans ((congrArg ConstantPreservingAut₃.σ (se _ 1 ((p1 _).trans π.map_one.symm) (by rw [dn, z1.pow_eq_one, Subfield.coe_one, one_mul]; rfl))).trans r.map_one))
    (fun σ o => let ⟨γ, _, q, n⟩ := h0 σ (k1 σ o); ⟨γ, q, q ▸ sf γ n⟩) hV (φ.finrank_eq.trans_le rk)
    ⟨Gs_comap_of_valuation_sub_eq_one bj tu, wP, lt _ t1, Subtype.ext ((hs _ _).symm.trans (MulAction.mem_stabilizer_iff.1 (pow_mem (show d ∈ MulAction.stabilizer (F ≃ₐ[L] F) x from dx) _))),
      lt _ (show P.valuation (((s (d ^ p ^ m)).σ ⟨w, wm⟩).1 - w - 1) < 1 by rw [← hs, ← pw]; exact t2), fun a o => show ((s (d ^ p ^ m)).σ a).1 ∈ P by rw [← hs, ← pw]; exact (t3 a a.2 o).1⟩
    ⟨fun e => ⟨γ' e, exists_hasFrobeniusDegree_of_norm_pow_sub_lt i1 i2 (hf' _) (g2' e)⟩, fun l l' n => by
      obtain ⟨_, ⟨σ, rfl, q⟩, a, o, t⟩ := hγ l l' n
      refine ⟨σ, exists_hasFrobeniusDegree_of_norm_pow_sub_lt i1 i2 (hf' _) q, a, o, fun e z n => lt _ (show P.valuation (((s (d ^ a e * (γ' e * σ * (γ' e)⁻¹))).σ z).1 - z) < 1 from ?_)⟩
      have := t e z z.2 n
      rw [g1', RingAut.mul_apply, pw] at this
      rw [← hs]; exact this⟩
  have dp : ∀ J : Finset F, HoldsOnOpenSubgroup₂ fun σ => IsIsometryFixingField k₀ σ ∧ ∀ γ, i (π γ) = σ → s γ = s (f σ) → ∃ γ' : (F ≃ₐ[L] F), (∀ z ∈ J, γ' z = z) ∧ π γ' = π γ ∧ g γ' = g γ := fun n =>
    ev_and ⟨k₀, fun _ o => o⟩ ((ev n).imp fun _ o σ q γ e t => let ⟨γ', a, b, c⟩ := o σ q; ⟨γ', a, ii (b.trans e.symm), g3 _ _ (ii (b.trans e.symm)) ((sf _ c).trans (b ▸ t.symm))⟩)
  obtain ⟨r2, r3, -⟩ := key k₀ fun _ o => o
  refine ⟨⟨fun W o => (r2 (W.comap φ.toLinearMap) fun γ v n => show φ _ ∈ W from g1 γ v ▸ W.smul_mem _ (o γ _ n)).imp
    (fun q => Submodule.comap_injective_of_surjective φ.surjective (q.trans φ.ker.symm)) fun q => Submodule.comap_injective_of_surjective φ.surjective q, fun A n => ?_⟩, ?_⟩
  · have := r3 (cj A) fun γ => ((n γ).map cj).smul_right _
    rw [gd] at this
    obtain ⟨A', a, e⟩ := (cj.toAlgHom.map_adjoin_singleton (g d)).ge this
    exact cj.injective e ▸ a
  intro Ω' _ _ _ n Ψ ⟨n0, ⟨X₀, c0, m0⟩, hΨ, hA⟩
  have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap (Qb p) Ω').injective
  obtain ⟨X, t, le, cX, tt, hX⟩ := (kd p Ω' X₀ c0).2 k inferInstance
  obtain ⟨T', _, Θ, t1, t2, t3, t4⟩ := germ_map_cyclotomic_twist_equivariant cX ge ka kb kc
  replace t4 := fun a s o v => (t4 a s o v).1
  obtain ⟨⟨a1, am⟩, -, nx⟩ := ge p Ω' X₀ c0
  have lx : AbsoluteGenusZero.N.GermSpanOfClasses p X₀ ≤ Θ.range := t2 ▸ Submodule.span_mono fun x ⟨l, o⟩ => let ⟨⟨l', q⟩, z, _⟩ := nx X 1 cX le l x o; ⟨l', by simpa only [a1, End.one_apply] using (z l').1 q⟩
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
    refine (ev_and (ev_and ⟨k₂, fun _ o => o⟩ (ev_all J'' ac'.smooth₅)) (dp J)).imp ?_
    rintro _ o _ q γ rfl t v l
    obtain ⟨⟨o1, o2⟩, -, o3⟩ := o _ q
    obtain ⟨γ', e1, e2, e3⟩ := o3 γ rfl t
    obtain ⟨a, e4, e5⟩ := exists_extend_aut_of_onConstants cX (τ' (i (π γ))) (g := (π γ).toRingEquiv) fun c => let ⟨c', z, z'⟩ := ac'.cst _ o1 c; z.trans (congrArg _ (b.j.injective (z'.trans (bj ▸ galois_apply_algebraMap_const i1 _ c))))
    obtain ⟨z, e6⟩ := h'' a.1.1 fun z n => (e5 z).trans (congrArg _ (o2 z n))
    let a' : ConstantPreservingAutomorphisms (Qb p) Ω' := ⟨(z.1.toRingEquiv, 1), fun c => z.1.commutes (algebraMap _ X c)⟩ * a
    have e7 : a'.1.2 = (π γ).toRingEquiv := (one_mul _).trans e4
    refine t1 ?_
    rw [t4 a' _ fun y => (congrArg z.1 (e5 y)).trans (z.1.commutes _), ← u1, ← u1, g1, map_smul, Pi.smul_apply, e7, ← e3,
      hJ (sa γ') (fx γ') a' ((congrArg AlgEquiv.toRingEquiv e2).trans e7.symm) e1 e6 _ _ (j2 γ' _)]
  let B := Module.finBasis ℚ_[p] (Ψ.comap up)
  obtain ⟨k₁, h1⟩ := ev_and (ev_and ⟨k₀, fun _ o => o⟩ ⟨k₂, fun _ o => o⟩) (ev_all Finset.univ fun l => one (B l))
  obtain ⟨ψ, q1, q0, q2⟩ := (key k₁ fun σ o => (h1 σ o).1.1).2.2 X τ' T' t n (Ψ.comap up) (galoisAction_mono_of_isCurveGroupOver ac' fun σ o => (h1 σ o).1.2) tt (fun o => n0 (eq_bot_iff.2 fun ψ q => by
      obtain ⟨ψ, rfl⟩ := lift ψ q
      rw [show ψ = 0 from o.le q, map_zero]; exact zero_mem _))
    (fun ψ o => ⟨show up _ ∈ Ψ from Set.mem_of_eq_of_mem (show up (ψ ∘ₗ g' d) = up ψ ∘ₗ g d from LinearMap.ext (φ.surjective.forall.2 fun v => funext fun l => (u1 (ψ ∘ₗ g' d) v l).trans ((u1 ψ (g' d v) l).symm.trans (show _ = up ψ (g d (φ v)) l by rw [g1, x1 d pd, one_smul])))) (hΨ _ o).1, fun γ q z v l => by
      rw [show ψ = _ from (congrArg Subtype.val (B.sum_repr ⟨ψ, o⟩)).symm]
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, (h1 _ q).2 _ (Finset.mem_univ _) γ rfl z]⟩) fun γ o => by
      obtain ⟨A, e1, e2⟩ := hA X cX γ
      obtain ⟨a, s', e3, e4, e5⟩ := hX (π γ).toRingEquiv (hf' γ)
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
  obtain ⟨G₀, e₀⟩ := hC.1
  refine ⟨_, q1, fun o => q0 (LinearMap.ext fun v => funext fun l => t1 ((u1 _ v l).symm.trans (by rw [o]; exact Θ.map_zero.symm))), G₀ ∪ (Finset.univ.biUnion J).image Subtype.val,
    G ∪ (Finset.univ.biUnion J').image Subtype.val, fun a _ a' e1 e2 e3 => φ.surjective.forall₂.2 fun v v' mv l => ?_⟩
  obtain ⟨σ, e4⟩ := exists_kAut_restrict_of_fix_generators e₀ a fun z o => e2 z (Finset.mem_union_left _ o)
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
theorem nodalCurveReduction_of : N.V0 → L.WeightSecondStatement → N.RepresentationAuxiliaryStatement := LG_of_LQ AbsoluteGenusZero.N.ge_holds AbsoluteGenusZero.N.liftingStatement_holds (AbsoluteGenusZero.N.curveKummerClass_of_freeValues AbsoluteGenusZero.completeCurveMapsFreeValues_holds) AbsoluteGenusZero.N.kummerMapNaturality_holds (AbsoluteGenusZero.N.automorphismSumsCorrespondences_of_germsNatural AbsoluteGenusZero.N.ge_holds (AbsoluteGenusZero.N.curveKummerClass_of_freeValues AbsoluteGenusZero.completeCurveMapsFreeValues_holds)) AbsoluteGenusZero.N.constantsAndNormalCovering_holds
end ProPGrothendieck.CurveTowers.L
