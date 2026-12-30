import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part21.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
theorem n_sc {p : ℕ} [Fact p.Prime] {E V : Type} [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup V] [Module ℚ_[p] V] {G G' : Set (End ℚ_[p] E × End ℚ_[p] V)} {d} (h : MotivicMarkedExtensions.S.NoPairEquivariantMap G d) (o : ∀ a ∈ G, ∃ c ≠ (0 : ℚ_[p]), c • a ∈ G') : MotivicMarkedExtensions.S.NoPairEquivariantMap G' d :=
  fun n W j q => h n W j fun w m => ⟨(q w m).1, fun a u => let ⟨c, c0, e⟩ := o a u; ⟨(W.smul_mem_iff c0).1 ((q w m).2 _ e).1, smul_right_injective _ c0 ((j.map_smul c _).symm.trans ((q w m).2 _ e).2)⟩⟩
theorem isCurveGroupOver_conj {l : ℕ} [Fact l.Prime] {k₀ k : FinitePadicSubfield l} (n : FieldPairCondition k₀ k) {γ σ : Au l} (g : IsIsometryFixingField k₀ γ) (i : IsIsometryFixingField k σ) : IsIsometryFixingField k (γ * σ * γ⁻¹) :=
  have e : ∀ c, γ (γ⁻¹ c) = c := γ.apply_symm_apply
  ⟨fun c => (g.1 _).trans ((i.1 _).trans ((g.1 _).symm.trans (congrArg _ (e c)))), fun c m => (congrArg γ (i.2 _ ((n.2 γ g _).1 ((e c).symm ▸ m)))).trans (e c)⟩
def nP {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module ℚ_[p] E] (C : Cy p (Au p) E) (i : padicAbsGaloisGroup p →* Au p) (h : ∀ σ ∈ C.H, σ ∈ i.range) : MotivicMarkedExtensions.S.BoundedHomSpace₂ p where
  E := E
  t σ := (cq σ.toRingEquiv)⁻¹ • C.t (i σ)
  H := i ⁻¹' C.H
  rb M _ _ _ g n j a := by
    choose! f e using h
    refine C.rb M (fun σ => cq (f σ).toRingEquiv • g (f σ)) n j fun σ m => ?_
    obtain ⟨b, c⟩ := a (f σ) (show i _ ∈ C.H from (e σ m).symm ▸ m)
    exact ⟨(LinearEquiv.smulOfNeZero ℚ_[p] M _ (padicCyclotomicCharacter_ne_zero (f σ).toRingEquiv)).bijective.comp b, fun l => by rw [LinearMap.comp_smul, c, LinearMap.smul_comp, smul_inv_smul₀ (padicCyclotomicCharacter_ne_zero _), e σ m]⟩
def nS {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] (b : ConstantFieldWithResidueMap p (Qb p) κ) (a : κ) (ε : ℤˣ) (k₀ : FinitePadicSubfield p) (i : padicAbsGaloisGroup p →* Au p) (ks : FinitePadicSubfield p) : Set (MotivicMarkedExtensions.S.BoundedHomSpace₂ p) :=
  {X | ∃ k' : FinitePadicSubfield p, ks.1 ≤ k'.1 ∧ ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ_[p] E) (C : Cy p (Au p) E) (h : ∀ σ ∈ C.H, σ ∈ i.range), (∀ σ ∈ C.H, IsIsometryFixingField k' σ) ∧
    (∀ P : ∀ (E : Type) [AddCommGroup E] [Module ℚ_[p] E], Cy p (Au p) E → Prop, (∀ (Λ : Lw b a ε k') (C' : Cy p (Au p) Λ.E.toSv.Z), Λ.IsCompatibleCyclotomicDatum k₀ C' → P _ C') → P E C) ∧ nP C i h = X}
theorem n_ne {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] {b : ConstantFieldWithResidueMap p (Qb p) κ} {a : κ} {ε : ℤˣ} {k₀ ks k' : FinitePadicSubfield p} {i : padicAbsGaloisGroup p →* Au p} (i2 : ∀ σ, Iso σ ↔ σ ∈ i.range) (le : ks.1 ≤ k'.1) {E : Type} [AddCommGroup E] [Module ℚ_[p] E]
    (C : Cy p (Au p) E) (h : ∀ σ ∈ C.H, IsIsometryFixingField k' σ) (e : ∀ P : ∀ (E : Type) [AddCommGroup E] [Module ℚ_[p] E], Cy p (Au p) E → Prop, (∀ (Λ : Lw b a ε k') (C' : Cy p (Au p) Λ.E.toSv.Z), Λ.IsCompatibleCyclotomicDatum k₀ C' → P _ C') → P E C) :
    (nS b a ε k₀ i ks).Nonempty := ⟨_, k', le, E, _, _, C, fun σ m => (i2 σ).1 (h σ m).1, h, e, rfl⟩
theorem n_h {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module ℚ_[p] E] {C : Cy p (Au p) E} {i : padicAbsGaloisGroup p →* Au p} {h σ} (m : σ ∈ (nP C i h).H) : i σ ∈ C.H := m
set_option maxHeartbeats 2400000 in
theorem motivic_marked_statement_of_third_statement (t3 : MotivicMarkedExtensions.S.T3) : MotivicMarkedExtensions.S.LG' := by
  classical
  obtain ⟨ge, xt, v0, ka, kb, kc, kd⟩ : AbsoluteGenusZero.N.GermsNatural ∧ AbsoluteGenusZero.N.CurveAutomorphismExtensionFacts ∧ AbsoluteGenusZero.N.V0 ∧ AbsoluteGenusZero.N.CurveKummerClassStatement ∧ AbsoluteGenusZero.N.KummerMapNaturality ∧ AbsoluteGenusZero.N.AutomorphismSumsCorrespondences ∧ AbsoluteGenusZero.N.ConstantsAndNormalCovering := ⟨ge_holds, liftingStatement_holds, v0_holds, AbsoluteGenusZero.N.curveKummerClass_of_freeValues completeCurveMapsFreeValues_holds, kummerMapNaturality_holds, automorphismSumsCorrespondences_of_germsNatural ge_holds (AbsoluteGenusZero.N.curveKummerClass_of_freeValues completeCurveMapsFreeValues_holds), constantsAndNormalCovering_holds⟩
  intro p _ F _ _ _ k u π
  by_cases ex : ∃ y d m, IsCyclicCoveringOfLine y π d m
  swap
  · exact ⟨pure ⟨PUnit, fun _ => 0, ∅, fun M _ _ _ _ n j _ o => by cases n; exacts [Nat.zero_le _, (o.ne_zero 0 (Subsingleton.elim _ _)).elim]⟩, Filter.pure_neBot, fun U _ => Set.empty_subset U, fun y d _ m _ _ _ _ h => (ex ⟨y, d, m, h⟩).elim⟩
  obtain ⟨y₀, d₀, m₀, h₀⟩ := ex
  have := h₀.2.1
  obtain ⟨κ, _, b, i, bj, i1, i2⟩ := (kd p F _ h₀.2.2.1).1
  have := b.ok.1.2.1
  obtain ⟨a, ε, ss⟩ := Pf.hE4 p κ Fact.out h₀.1 ((Pf.hM0 p (Qb p) F).2 κ b).1
  have ii : Injective i := fun σ σ' o => AlgEquiv.ext fun c => (algebraMap _ ℂ_[p]).injective (by rw [← galois_apply_algebraMap_const i1, ← galois_apply_algebraMap_const i1, o])
  have : Nonempty (FinitePadicSubfield p) := ⟨fl k⟩
  refine ⟨⨅ ks : FinitePadicSubfield p, Filter.principal (nS b a ε (fl k) i ks), Filter.iInf_neBot_of_directed' (fun k₁ k₂ => let ⟨k₃, _, o⟩ := exists_common_extension_field k₁ ![k₁, k₂]
    ⟨k₃, Filter.principal_mono.2 (fun _ => Exists.imp fun _ => And.imp_left (o 0).trans), Filter.principal_mono.2 (fun _ => Exists.imp fun _ => And.imp_left (o 1).trans)⟩) fun ks => ?_, fun U o => ?_, ?_⟩
  · obtain ⟨T, -⟩ := germ_map_cyclotomic_twist_equivariant h₀.2.2.1 ge ka kb kc
    obtain ⟨k₂, τ, ac⟩ := Pf.hA0 p _ κ _ b (ka p F _ h₀.2.2.1).1
    obtain ⟨k', nl, le, ⟨Λ⟩⟩ := (q1_holds p _ κ _ b a ε k₂ τ T h₀.1 ss ac).1 (fl k) ks
    obtain ⟨C, is⟩ := q2_holds p _ κ _ b a ε k₂ τ T h₀.1 ss ac _ k' Λ nl
    exact Filter.principal_neBot_iff.2 (n_ne i2 le C (fun σ => (is.2.2 σ).1.1) fun P o => o Λ C is)
  · obtain ⟨L, _, o⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 o
    refine Filter.mem_iInf_of_mem (fl L) ?_
    rintro _ ⟨k', le, E, _, _, C, hh, is, -, rfl⟩ σ m
    exact o ((IntermediateField.mem_fixingSubgroup_iff _ _).2 ((gk_iff_fixes_intermediateField i1 i2 L σ).1 (gk_of_field_le le (is _ (n_h m)))))
  intro y d δ m V₁ _ _ g₁ h ⟨dI, x, w, xu, wm, ⟨c, c1, c2⟩, tu, dx, dw⟩ ⟨_, rs⟩ V _ _ ι g ⟨j1, j2, j3⟩ rk
  have hC := h.2.2.1
  have := h.alg
  have ff := (ka p F _ hC).1
  obtain ⟨T, e, _, -, -, -, nt⟩ := germ_map_cyclotomic_twist_equivariant hC ge ka kb kc
  replace nt := fun a s o v => (nt a s o v).2
  choose s hs using fun γ => exists_restrict_aut_of_mapsTo (h.sa γ) (fun _ => h.keep γ) fun _ => h.keep γ⁻¹
  replace hs : ∀ (γ : GaloisGroupOverLine k u) (z : (Qb p)⟮u, y⟯), γ z = (s γ).σ z := hs
  have oj : ∀ {L : Type} [Field L] [Algebra (Qb p) L] (s : ConstantPreservingAut₃ (Qb p) L) (σ : padicAbsGaloisGroup p), AutLiesOver b s (i σ) ↔ OnK s σ.toRingEquiv := fun s σ =>
    ⟨fun ⟨f, o, q⟩ c => (o c).trans (congrArg _ (b.j.injective ((q c).trans (bj ▸ galois_apply_algebraMap_const i1 σ c)))), fun o => ⟨_, o, fun c => bj ▸ (galois_apply_algebraMap_const i1 σ c).symm⟩⟩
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
  have key := fun (k₁ : FinitePadicSubfield p) (k1 : ∀ σ, IsIsometryFixingField k₁ σ → IsIsometryFixingField k₀ σ) => n_lq t3 p _ κ _ b a ε k₁ (s ∘ f) T h.1 ss (galoisAction_mono_of_isCurveGroupOver ac0 k1) _ (i.comp π) s (fl k) d δ m ⟨u, um (mem_adjoin_simple_self _ u)⟩ ⟨x, um xm'⟩ ⟨w, wm⟩ V' g' (InertiaSetOfConstants π) {γ | γ y = y}
    (Set.ext fun γ => (inertial_iff_mem_inertiaSetOfConstants h i1 i2 γ).symm) (tr _ (mem_adjoin_simple_self _ u)) (fun γ => ⟨(oj _ _).2 (onConstants_of_restrict_eq (a := h.sa γ) (hs γ)), Subtype.ext ((hs _ _).symm.trans (coveringGroup_apply_coordinate γ)), sm γ,
      (sm γ d).symm.trans ((congrArg _ (se _ _ (by rw [map_mul, map_mul, pd, mul_one, one_mul]) (dy γ))).trans (sm d γ)), g2 γ⟩) ((congrArg i pd).trans i.map_one)
    ((r.map_pow d _).symm.trans ((congrArg ConstantPreservingAut₃.σ (se _ 1 ((p1 _).trans π.map_one.symm) (by rw [dn, z1.pow_eq_one, map_one, one_mul]; rfl))).trans r.map_one))
    (fun σ o => let ⟨γ, _, q, n⟩ := h0 σ (k1 σ o); ⟨γ, n, q⟩) sf hV (φ.finrank_eq.trans_le (rk.trans_eq (one_mul _).symm))
    ⟨xt', Subtype.ext ((hs _ _).symm.trans (fu _)), ⟨c, by rwa [bj, ← PadicComplex.coe_eq, PadicComplex.norm_extends], Subtype.ext ((hs _ _).symm.trans c2)⟩, exists_gs_and_valuation_artinSchreier_lt_one bj ff xt' (fun n => s (d ^ n))
      (fun n => ⟨fun c => (onConstants_of_restrict_eq (a := h.sa (d ^ n)) (hs _) c).trans (congrArg (fun σ : padicAbsGaloisGroup p => algebraMap _ _ (σ c)) (p1 n)), Subtype.ext ((hs _ _).symm.trans (fu _))⟩)
      fun U o => ⟨(tu U o).1.imp fun n q => hs (d ^ n) ⟨w, wm⟩ ▸ q, (tu U o).2⟩⟩
    dI (Subtype.ext ((hs _ _).symm.trans dx)) (Subtype.ext ((hs _ _).symm.trans dw)) V₁ fun γ => χ γ • g₁ γ
  have dp : ∀ {N : Set (GaloisGroupOverLine k u)}, N ∈ nhds 1 → HoldsOnOpenSubgroup₂ fun σ => ∀ γ, i (π γ) = σ → γ y = y → ∃ γ' ∈ N, π γ' = π γ ∧ (g γ').prodMap (g₁ γ') = (g γ).prodMap (g₁ γ) := fun n =>
    (eventually_exists_lift_mem_fixing h i1 i2 v0 n).imp fun _ o σ q γ e t => let ⟨γ', a, b, c⟩ := o σ q; have z := ii (b.trans e.symm); ⟨γ', a, z, by
      rw [g3 _ _ z (se _ _ z (c.trans t.symm)), ← mul_inv_cancel_left γ γ', map_mul g₁, rs (γ⁻¹ * γ') (by rw [map_mul, map_inv, z, inv_mul_cancel]) (γ.symm_apply_eq.2 (c.trans t.symm)), mul_one]⟩
  have sc : ∀ (E : Type) [AddCommGroup E] [Module ℚ_[p] E] (C : Cy p (Au p) E) hh, MotivicMarkedExtensions.S.BoundedHomCondition y π d δ g₁ (nP C i hh) → MotivicMarkedExtensions.S.NoPairEquivariantMap {a | ∃ γ, (γ = δ ∨ γ ∈ {γ : GaloisGroupOverLine k u | γ y = y} ∧ (i.comp π) γ ∈ C.H) ∧ a = (C.t ((i.comp π) γ), χ γ • g₁ γ)} (χ d • g₁ d) := fun E _ _ C hh ng => by
    rw [x1 d pd, one_smul]
    exact n_sc ng (by rintro _ ⟨γ, o, rfl⟩; exact ⟨χ γ, padicCyclotomicCharacter_ne_zero _, γ, o, Prod.ext (smul_inv_smul₀ (padicCyclotomicCharacter_ne_zero _) _) rfl⟩)
  refine ⟨?_, fun Ω' _ _ _ n Ψ ⟨⟨X₀, c0, m0⟩, hΨ, hA⟩ n0 => ?_⟩
  · obtain ⟨ks, hk⟩ := (key k₀ fun _ o => o).1
    refine Filter.mem_iInf_of_mem ks ?_
    rintro _ ⟨k', kk, E, _, _, C, hh, -, is, rfl⟩ ng n W o ⟨v₁, v⟩ q
    obtain ⟨v, rfl⟩ := φ.surjective v
    exact is (fun E _ _ C => MotivicMarkedExtensions.S.NoPairEquivariantMap {a | ∃ γ, (γ = δ ∨ γ ∈ {γ : GaloisGroupOverLine k u | γ y = y} ∧ (i.comp π) γ ∈ C.H) ∧ a = (C.t ((i.comp π) γ), χ γ • g₁ γ)} (χ d • g₁ d) → _) (fun Λ C => hk k' Λ C kk) (sc _ C hh ng) n (W.comap (LinearMap.id.prodMap φ.toLinearMap)) (fun w q γ => Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (by exact Prod.ext rfl (g1 γ w.2)) (W.smul_mem (χ γ) (o _ q γ)))) (v₁, v) q
  obtain ⟨X, t, le, cX, tt, hX⟩ := (kd p Ω' X₀ c0).2 k inferInstance
  obtain ⟨T', _, Θ, t1, t2, t3, t4⟩ := germ_map_cyclotomic_twist_equivariant cX ge ka kb kc
  replace t4 := fun a s o v => (t4 a s o v).1
  obtain ⟨⟨a1, am⟩, -, nx⟩ := ge p Ω' X₀ c0
  have lx : GermSpanOfClasses p X₀ ≤ Θ.range := t2 ▸ Submodule.span_mono fun x ⟨l, o⟩ => let ⟨⟨l', q⟩, z, _⟩ := nx X 1 cX le l x o; ⟨l', by simpa only [a1, End.one_apply] using (z l').1 q⟩
  obtain ⟨Θ', ti⟩ := Θ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 t1)
  have ti : ∀ x ∈ Θ.range, Θ (Θ' x) = x := by rintro _ ⟨v, rfl⟩; exact congrArg Θ (LinearMap.congr_fun ti v)
  let u₁ : (V × V₁ →ₗ[ℚ_[p]] Fin n → Fin T'.w → ℚ_[p]) →ₗ[ℚ_[p]] V × V₁ →ₗ[ℚ_[p]] Fin n → PadicGermSpace p (Qb p) Ω' := LinearMap.llcomp _ _ _ _ (Θ.compLeft (Fin n))
  let Φ := φ.prodCongr (LinearEquiv.refl ℚ_[p] V₁)
  have G1 : ∀ γ v, Φ ((g' γ).prodMap (χ γ • g₁ γ) v) = χ γ • (g γ).prodMap (g₁ γ) (Φ v) := fun γ v => Prod.ext (g1 γ v.1) rfl
  let u₂ : (V' × V₁ →ₗ[ℚ_[p]] Fin n → Fin T'.w → ℚ_[p]) →ₗ[ℚ_[p]] V × V₁ →ₗ[ℚ_[p]] Fin n → Fin T'.w → ℚ_[p] := LinearMap.lcomp _ _ Φ.symm.toLinearMap
  let up := u₁ ∘ₗ u₂
  have u1 : ∀ ψ v l, up ψ (Φ v) l = Θ (ψ v l) := fun ψ v l => congrArg (fun v => Θ (ψ v l)) (Φ.symm_apply_apply v)
  have lift : ∀ ψ ∈ Ψ, ∃ ψ', up ψ' = ψ := fun ψ o => ⟨Θ'.compLeft _ ∘ₗ ψ ∘ₗ Φ.toLinearMap, LinearMap.ext (Φ.surjective.forall.2 fun v => funext fun l => (u1 _ v l).trans (ti _ (lx (m0 ψ o _ l))))⟩
  obtain ⟨k₂, τ', ac'⟩ := Pf.hA0 p _ κ X b (ka p Ω' X cX).1
  have one : ∀ ψ : Ψ.comap up, HoldsOnOpenSubgroup₂ fun σ => ∀ γ, i (π γ) = σ → γ y = y → ∀ v l, ψ.1 ((g' γ).prodMap (χ γ • g₁ γ) v) l = ms T' (τ' σ) (ψ.1 v l) := fun ψ => by
    obtain ⟨J, J', hJ⟩ := (hΨ _ ψ.2).2
    obtain ⟨J'', h''⟩ := (xt p Ω' X cX).1 J'
    refine (ev_and (ev_and ⟨k₂, fun _ o => o⟩ (ev_all J'' ac'.smooth₅)) (dp ((Filter.eventually_all_finset J).2 fun z _ => eventually_algEquiv_apply_eq₂ (1 : GaloisGroupOverLine k u) z))).imp ?_
    rintro _ o _ q γ rfl t v l
    obtain ⟨⟨o1, o2⟩, o3⟩ := o _ q
    obtain ⟨γ', e1, e2, e3⟩ := o3 γ rfl t
    obtain ⟨a, e4, e5⟩ := exists_extend_aut_of_onConstants cX (τ' (i (π γ))) (g := (π γ).toRingEquiv) fun c => let ⟨c', z, z'⟩ := ac'.cst _ o1 c; z.trans (congrArg _ (b.j.injective (z'.trans (bj ▸ galois_apply_algebraMap_const i1 _ c))))
    obtain ⟨z, e6⟩ := h'' a.1.1 fun z n => (e5 z).trans (congrArg _ (o2 z n))
    let a' : ConstantPreservingAutomorphisms (Qb p) Ω' := ⟨(z.1.toRingEquiv, 1), fun c => z.1.commutes (algebraMap _ X c)⟩ * a
    have e7 : a'.1.2 = (π γ).toRingEquiv := (one_mul _).trans e4
    refine t1 ?_
    rw [t4 a' _ fun y => (congrArg z.1 (e5 y)).trans (z.1.commutes _), ← u1, ← u1, G1, map_smul, Pi.smul_apply, e7, ← e3,
      hJ γ' a' (by rw [e7, e2]; rfl) e1 e6]
  let B := Module.finBasis ℚ_[p] (Ψ.comap up)
  obtain ⟨k₁, h1⟩ := ev_and (ev_and ⟨k₀, fun _ o => o⟩ ⟨k₂, fun _ o => o⟩) (ev_all Finset.univ fun l => one (B l))
  obtain ⟨ks, hk⟩ := (key k₁ fun σ o => (h1 σ o).1.1).2 X τ' T' t n (Ψ.comap up) (by rw [x1 _ π.map_one, map_one, one_smul]) (galoisAction_mono_of_isCurveGroupOver ac' fun σ o => (h1 σ o).1.2) tt (by
      obtain ⟨ψ, q, o⟩ := n0
      obtain ⟨ψ, rfl⟩ := lift ψ q
      exact ⟨ψ, q, fun z => o (LinearMap.ext (φ.surjective.forall.2 fun v => funext fun l => (u1 ψ (v, 0) l).trans ((congrArg (fun x => Θ (x l)) (LinearMap.congr_fun z v)).trans Θ.map_zero)))⟩)
    (fun ψ o => ⟨show up _ ∈ Ψ from Set.mem_of_eq_of_mem (by exact LinearMap.ext (Φ.surjective.forall.2 fun v => funext fun l => (u1 _ v l).trans ((u1 ψ _ l).symm.trans (congrArg (up ψ · l) ((G1 d v).trans (by rw [x1 d pd, one_smul])))))) (hΨ _ o).1, fun γ z q v l => by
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
      refine ⟨s', fun l j => Θ' ∘ₗ ac p a⁻¹ ∘ₗ (A l j).1 ∘ₗ Θ, (oj _ _).2 (e3 ▸ onConstants_of_restrict_eq e5), e4, fun l j => t3 (ac p a⁻¹ * (A l j).1) ?_ _ (w2 l j), fun ψ q v l => t1 ?_, fun v j => ?_, fun l j => ?_⟩
      · refine Submodule.span_induction (p := fun x _ => ac p a⁻¹ * x ∈ RationalSpanOfAutomorphismsOver p id) ?_ (by simp) (fun _ _ _ _ a b => by rw [mul_add]; exact add_mem a b)
          (fun c _ _ a => by rw [Subfield.smul_def, mul_smul_comm]; exact Submodule.smul_mem _ c a) (A l j).2
        rintro _ ⟨a', q, rfl⟩
        exact Submodule.subset_span ⟨a⁻¹ * a', funext fun c => a.1.2.symm_apply_eq.2 ((congrFun q c).trans (DFunLike.congr_fun e3 c).symm), am _ _⟩
      · rw [← u1, G1, map_smul, Pi.smul_apply, e1 _ q, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [u1]; exact (w3 l j _).symm
      · obtain ⟨z, q, q'⟩ := w1 v j
        exact Set.mem_of_eq_of_mem (funext fun l => t1 ((w3 l j v).trans ((congrArg _ (congrFun q' l).symm).trans (map_smul Θ _ _).symm))) (Submodule.smul_mem _ (χ γ) q)
      obtain ⟨G, hG⟩ := cX.1
      obtain ⟨J, hJ⟩ : ∃ J : Finset Ω', ∀ c c₀ : ConstantPreservingAutomorphisms (Qb p) Ω', (∀ z ∈ J, c.1.1 z = z) → (∀ z ∈ G, c₀.1.1 z = z) → (π γ).toRingEquiv * c₀.1.2 = c.1.2 * (π γ).toRingEquiv → ∀ v, ac p c ((A l j).1 (Θ v)) = (A l j).1 (ac p c₀ (Θ v)) := by
        refine Submodule.span_induction (p := fun x _ => ∃ J : Finset Ω', ∀ c c₀ : ConstantPreservingAutomorphisms (Qb p) Ω', (∀ z ∈ J, c.1.1 z = z) → (∀ z ∈ G, c₀.1.1 z = z) → (π γ).toRingEquiv * c₀.1.2 = c.1.2 * (π γ).toRingEquiv → ∀ v,
          ac p c (x (Θ v)) = x (ac p c₀ (Θ v))) ?_ ⟨∅, fun _ _ _ _ _ _ => map_zero _⟩ (fun _ _ _ _ ⟨J, a⟩ ⟨J', b⟩ => ⟨J ∪ J', fun c c₀ o q r v => (map_add _ _ _).trans (congrArg₂ _ (a c c₀ (fun z n => o z (Finset.mem_union_left _ n)) q r v)
            (b c c₀ (fun z n => o z (Finset.mem_union_right _ n)) q r v))⟩) (fun e _ _ ⟨J, a⟩ => ⟨J, fun c c₀ o q r v => (map_smul _ e.1 _).trans (congrArg _ (a c c₀ o q r v))⟩) (A l j).2
        rintro _ ⟨a', q, rfl⟩
        refine ⟨G.image a'.1.1, fun c c₀ o n r v => ?_⟩
        have q' : (a'⁻¹ * c * a').1.2 = c₀.1.2 := by rw [← show a'.1.2 = (π γ).toRingEquiv from RingEquiv.ext fun c => congrFun q c] at r; exact (mul_assoc _ _ _).trans (inv_mul_eq_of_eq_mul r.symm)
        subst hG
        obtain ⟨s₀, e⟩ := exists_restrict_aut_adjoin_of_fixed (B := G) c₀ n
        have := (t4 c₀ s₀ e v).symm.trans (t4 (a'⁻¹ * c * a') s₀ (fun z => Eq.trans ((adjoin_le_iff (T := ((a'⁻¹ * c * a').1.1.toRingHom.eqLocusField c₀.1.1.toRingHom).toIntermediateField fun x => ((a'⁻¹ * c * a').2 x).trans (q' ▸ (c₀.2 x).symm))).2
          (fun x m => (a'.1.1.symm_apply_eq.2 (o _ (Finset.mem_image_of_mem _ m))).trans (n x m).symm) z.2) (e z)) v)
        rw [q'] at this
        rw [smul_right_injective _ (padicCyclotomicCharacter_ne_zero _) this, ← End.mul_apply, ← End.mul_apply, ← am, ← am, ← mul_assoc, mul_inv_cancel_left]
      obtain ⟨J'', h''⟩ := (xt p Ω' X cX).1 J
      obtain ⟨k₃, h3⟩ := ev_and (ev_and ⟨k₂, fun _ o => o⟩ (ev_all J'' ac'.smooth₅)) (ev_all G.attach fun z => ac'.smooth₅ ⟨z, hG.le (subset_adjoin _ _ z.2)⟩)
      obtain ⟨k₄, n4, l4⟩ := exists_common_extension_field (fl k) ![k₃]
      refine ⟨k₄, fun σ q => ?_⟩
      obtain ⟨σ, rfl⟩ := (i2 σ).1 q.1
      have q' := isCurveGroupOver_conj n4 ((inertial_iff_mem_inertiaSetOfConstants h i1 i2 γ).2 o).1 q
      rw [← map_inv, ← map_mul, ← map_mul] at q'
      have ex := fun σ (q : IsIsometryFixingField k₂ (i σ)) => exists_extend_aut_of_onConstants cX (τ' (i σ)) (g := σ.toRingEquiv) fun c => let ⟨c', z, z'⟩ := ac'.cst _ q c; z.trans (congrArg _ (b.j.injective (z'.trans (bj ▸ galois_apply_algebraMap_const i1 _ c))))
      obtain ⟨⟨r1, -⟩, r2⟩ := h3 _ (gk_of_field_le (l4 0) q)
      obtain ⟨⟨r3, r4⟩, -⟩ := h3 _ (gk_of_field_le (l4 0) q')
      obtain ⟨c₀, e6, e7⟩ := ex _ r1
      obtain ⟨c, e8, e9⟩ := ex _ r3
      obtain ⟨z, r5⟩ := h'' c.1.1 fun z n => (e9 z).trans (congrArg _ (r4 z n))
      let c' : ConstantPreservingAutomorphisms (Qb p) Ω' := ⟨(z.1.toRingEquiv, 1), fun c => z.1.commutes (algebraMap _ X c)⟩ * c
      have r6 : (π γ).toRingEquiv * c₀.1.2 = c'.1.2 * (π γ).toRingEquiv := by
        rw [e6, show c'.1.2 = _ from (one_mul _).trans e8]; exact congrArg AlgEquiv.toRingEquiv (inv_mul_cancel_right (π γ * σ) (π γ)).symm
      have r7 : cq c'.1.2 = cq c₀.1.2 := mul_right_cancel₀ (padicCyclotomicCharacter_ne_zero (π γ).toRingEquiv) (by rw [← padicCyclotomicCharacter_mul, ← r6, padicCyclotomicCharacter_mul, mul_comm])
      rw [MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul]
      refine LinearMap.ext fun v => t1 ((w3 l j _).trans (Eq.trans ?_ ((t4 c' _ (fun y => (congrArg z.1 (e9 y)).trans (z.1.commutes _)) _).trans (congrArg (cq c'.1.2 • ac p c' ·) (w3 l j v))).symm))
      rw [t4 c₀ _ e7, map_smul, map_smul, r7, smul_comm, hJ c' c₀ r5 (fun y n => (e7 ⟨y, _⟩).trans (congrArg _ (r2 ⟨y, n⟩ (Finset.mem_attach _ _)))) r6]
  refine Filter.mem_iInf_of_mem ks ?_
  rintro _ ⟨k', kk, E, _, _, C, hh, -, is, rfl⟩ ng
  obtain ⟨ψ, q1, q0, q2⟩ := is (fun E _ _ C => MotivicMarkedExtensions.S.NoPairEquivariantMap {a | ∃ γ, (γ = δ ∨ γ ∈ {γ : GaloisGroupOverLine k u | γ y = y} ∧ (i.comp π) γ ∈ C.H) ∧ a = (C.t ((i.comp π) γ), χ γ • g₁ γ)} (χ d • g₁ d) → _) (fun Λ C => hk k' Λ C kk) (sc _ C hh ng)
  choose co nn n1 cr hc using q2
  let ψ' := ψ ∘ₗ LinearMap.inl ℚ_[p] V' V₁
  replace hc : ∀ l (v : V'), co l (T.b v) = T'.b (nn l • ψ' v l) := hc
  replace u1 : ∀ v l, (up ψ ∘ₗ LinearMap.inl ℚ_[p] V V₁ :) (φ v) l = Θ (ψ' v l) := fun v => u1 ψ (v, 0)
  choose J J' hJ using fun l => Pf.hCJ _ _ _ _ ff (ka p Ω' X cX).1 (cr l)
  obtain ⟨G, rfl⟩ := cX.1
  refine ⟨_, q1, fun o => q0 (LinearMap.ext fun v => funext fun l => t1 ((u1 v l).symm.trans (by rw [o]; exact Θ.map_zero.symm))), {u, y} ∪ (Finset.univ.biUnion J).image Subtype.val,
    G ∪ (Finset.univ.biUnion J').image Subtype.val, fun a _ a' e1 e2 e3 => φ.surjective.forall₂.2 fun v v' mv l => ?_⟩
  obtain ⟨σ, e4⟩ := exists_restrict_aut_adjoin_of_fixed (B := {u, y}) a fun z o => e2 z (Finset.mem_union_left _ (by simpa using o))
  obtain ⟨σ', e5⟩ := exists_restrict_aut_adjoin_of_fixed (B := G) a' fun z o => e3 z (Finset.mem_union_left _ o)
  have q := hJ l _ σ σ' (onConstants_of_restrict_eq e4) (e1 ▸ onConstants_of_restrict_eq e5) (fun z o => Subtype.ext ((e4 z).symm.trans (e2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, o⟩))))))
    fun z o => Subtype.ext ((e5 z).symm.trans (e3 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, o⟩)))))
  rw [hφ, hφ, nt a σ e4] at mv
  have : (nn l : ℚ_[p]) • cq a.1.2 • ψ' v' l = (nn l : ℚ_[p]) • ms T' σ' (ψ' v l) := tb_eq_of_forall_smul_eq T' fun c => by
    have := q (T.b (c • v).1)
    rw [PadicSections.G.EquivariantMatrixRingMap.spec, hc, PadicSections.G.EquivariantMatrixRingMap.spec, Submodule.coe_smul, map_smul, ← mv, ← Submodule.coe_smul, ← Submodule.coe_smul, hc] at this
    simpa only [map_smul, Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℚ_[p], smul_comm c] using this
  refine smul_right_injective _ (padicCyclotomicCharacter_ne_zero a.1.2) ?_
  simp only [u1]
  rw [← map_smul, smul_right_injective _ (Int.cast_ne_zero.2 (n1 l)) this, t4 a' _ e5, e1]
end ProPGrothendieck.AbsoluteGenusZero.N
