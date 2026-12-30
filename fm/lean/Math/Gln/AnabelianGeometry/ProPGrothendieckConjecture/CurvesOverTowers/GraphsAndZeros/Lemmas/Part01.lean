import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainStatements.GeometricRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.LargeGroupOfPairs.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X Y : HyperbolicCurve} {φ : X.P →* Y.P}
theorem lemmas_lemma13 (p2 : p ≠ 2) (tw : Birational₂.IsGaloisOrFiniteTower ℚ_[p] n X.L) (nc : ¬ IsAlgClosed X.L) (θ : X.Ω →+* X.Ω) (h : ∀ᶠ g in 𝓝 (1 : X.G), ∀ z ∈ X.T, g (θ z) = θ (g z)) (z : X.T) : θ z = z := by
  obtain ⟨_, kT⟩ := f_p0 X
  have := hs_gal X.F
  have : IsAlgClosed X.kb := IsAlgClosure.isAlgClosed X.L
  obtain ⟨S, H⟩ := hs_fin h
  have kk : ∀ b : X.kb, θ b ∈ X.kb := fun b => by
    obtain ⟨y, e⟩ := q4_rng X.fg X.kb.val (θ.comp X.kb.val.toRingHom) S (fun s o w b => (H s o _ (kT _ b.2)).trans (congrArg θ (w b))) b
    exact (show (y : X.Ω) = θ b from e) ▸ y.2
  obtain ⟨M, f, le, sM, _, -⟩ := n4_up X.fg S
  obtain ⟨_, _, B, sn, nb, hB⟩ := z3_im (l := p) (.mk X.L X.Ω M f (by rw [hs_tr, ← hs_tr X.F]; exact X.tr)) ℚ_[p] (.inr ⟨.refl _⟩) tw nc
  let τ : X.kb →+* X.kb := (θ.comp X.kb.val.toRingHom).codRestrict X.kb kk
  have cm : ∀ g ∈ B, ∀ x, τ (g x) = g (τ x) := fun g m x => by
    obtain ⟨s, e⟩ := hB g m
    exact Subtype.ext (((congrArg θ (e x)).trans (H (hsC (M1 := X.F) 1 le s) (fun y o => s.commutes ⟨y, sM y o⟩) _ (kT _ x.2)).symm).trans (e (τ x)).symm)
  have : IsAlgClosed (⊤ : Subfield X.kb) := .of_ringEquiv _ _ Subfield.topEquiv.symm
  obtain ⟨σ, hσ⟩ := et_of t3_holds auxiliary_statement_holds₅ p X.kb _ B sn nb X.kb ⊤ (τ.comp (Subfield.subtype _)) fun g m => ⟨g, fun x => ⟨⟨g x, trivial⟩, rfl, cm g m x⟩⟩
  replace hσ : ∀ x, σ x = τ x := fun x => hσ ⟨x, trivial⟩
  obtain rfl := Birational₂.subnormalCentralizerTrivial_holds p ℚ_[p] X.kb (.inr ⟨.refl _⟩) _ B σ sn nb fun g m => AlgEquiv.ext fun x => (hσ _).trans ((cm g m x).trans (congrArg g (hσ x).symm))
  have fx : ∀ x, IsAlgebraic X.L x → θ x = x := fun x a => (congrArg Subtype.val (hσ ⟨x, mem_algebraicClosure_iff.2 a⟩)).symm
  exact z1_core p2 (algebraicClosure_tower_embeds_padicAlgCl galois_tower_basic_holds (pt_gt p ℚ_[p] (.id _) n _ tw)) X.fg X.one X.fin (X.hyp p hp.out) (Set.mem_univ p) S.finite_toSet
    (.ofBijective θ (ModelsAndCentres.dn_bij ((hs_tr X.F).symm.trans X.one) ⟨θ, fun y => fx _ (isAlgebraic_algebraMap y)⟩)) fx (fun u o y j => H u o y (by rintro ⟨_, v, o, rfl⟩; exact j v o)) z fun u i => z.2 ⟨u, u, i, rfl⟩
theorem lemmas_lemma7 {A B C : Type} [Field A] [Field B] [Field C] [Algebra A B] [Algebra.IsAlgebraic A B] [IsAlgClosed C] (f : A →+* C) : ∃ g : B →+* C, ∀ z, g (algebraMap A B z) = f z :=
  let _ := f.toAlgebra; ⟨(IsAlgClosed.lift (R := A) (S := B) (M := C)).toRingHom, (IsAlgClosed.lift (R := A) (S := B) (M := C)).commutes⟩
theorem lemmas_lemma8 (θ : Y.T →+* X.T) : ∃ Θ : Y.Ω →+* X.Ω, ∀ z : Y.T, Θ z = θ z :=
  have : Algebra.IsAlgebraic Y.T Y.Ω := .tower_top (K := Y.F) _; lemmas_lemma7 (X.T.val.toRingHom.comp θ)
theorem lemmas_lemma2 {K K' A B : Type} [Field K] [Field K'] [Field A] [Field B] [Algebra K A] [Algebra K' B] [IsAlgClosed B] (τ : K ≃+* K') (a : Algebra.trdeg K A = 1) (b : Algebra.trdeg K' B = 1) (Θ : B →+* A)
    (h : ∀ c, Θ (algebraMap K' B (τ c)) = algebraMap K A c) : Function.Bijective Θ := by
  let _ : Algebra K K' := τ.toRingHom.toAlgebra
  let _ : Algebra K B := ((algebraMap K' B).comp τ.toRingHom).toAlgebra
  have : IsScalarTower K K' B := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic K K' := ⟨τ.surjective.forall.2 fun x => isAlgebraic_algebraMap x⟩
  have t : Algebra.trdeg K B = 1 := by rw [← trdeg_add_eq K K' (A := B), trdeg_eq_zero, zero_add, b]
  let Θ' : B →ₐ[K] A := ⟨Θ, h⟩
  have : IsAlgClosed Θ'.fieldRange := .of_ringEquiv _ _ (AlgEquiv.ofInjectiveField Θ').toRingEquiv
  have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero a Θ'.fieldRange (((AlgEquiv.ofInjectiveField Θ').trdeg_eq.symm.trans t).trans_ne one_ne_zero)
  exact ⟨Θ.injective, fun x => ((IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Θ'.fieldRange) (K := A)).2 x).elim fun z w => w ▸ z.2⟩
theorem wh_tr (X : HyperbolicCurve) : Algebra.trdeg X.kb X.Ω = 1 := by
  have := (hs_tr X.F).symm.trans X.one
  rwa [← trdeg_add_eq X.L X.kb (A := X.Ω), trdeg_eq_zero, zero_add] at this
theorem lemmas_lemma10 (o : Og φ) (U : Subgroup X.P) (u : IsOpen (U : Set X.P)) : IsOpen (U.map φ : Set Y.P) := by
  have := (f_p0 X).1
  have := (f_p0 Y).1
  have : T2Space Y.P := krullTopology_t2
  have := o.2.1.isOpenMap_subtype_val _ (isOpen_map_subgroup_of_surjective φ.rangeRestrict (o.1.subtype_mk _) φ.rangeRestrict_surjective U u)
  rwa [Subgroup.coe_map, Set.image_image] at this
theorem lemmas_lemma5 (p2 : p ≠ 2) (y : Birational₂.IsGaloisOrFiniteTower ℚ_[p] n Y.L) (nc : ¬ IsAlgClosed Y.L) (o : Og φ) {τ} (h : LiesOverNearOne φ τ) : ∃! θ : Y.T →+* X.T, ∀ g y, θ (φ g y) = g (θ y) := by
  have ⟨_, kX⟩ := f_p0 X
  have ⟨_, kY⟩ := f_p0 Y
  have := isGalois_of_isAlgClosed_of_charZero Y.F
  obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  obtain ⟨_, -, -, al, -⟩ := auxiliary_proposition_holds ℚ_[p] Y.L (AlgebraicClosure Y.L) n y
  have oE := lemmas_lemma10 o _ E.fixingSubgroup_isOpen
  obtain ⟨θ, a, b⟩ := f_p5 p2 (pt_gt p ℚ_[p] (.id _) n _ y) ((HyperbolicCurves.nonclosedMissesAlgebraic_holds p Y.L nc).2 al) τ ⟨_, E.fixingSubgroup_isOpen⟩ (φ.comp E.fixingSubgroup.subtype) (o.1.comp continuous_subtype_val)
    (by rwa [MonoidHom.range_comp, Subgroup.range_subtype]) fun g => h g.2
  have b' : ∀ᶠ g in 𝓝 (1 : X.P), ∀ y, θ (φ g y) = g (θ y) := mem_of_superset (E.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun g o => b ⟨g, o⟩
  obtain ⟨Θ, e⟩ : ∃ Θ : Y.Ω ≃+* X.Ω, ∀ z : Y.T, Θ z = θ z := (lemmas_lemma8 θ).elim fun Θ e => ⟨.ofBijective Θ (lemmas_lemma2 τ (wh_tr X) (wh_tr Y) Θ fun c => (e ⟨_, kY _ (τ c).2⟩).trans (a c _ rfl)), e⟩
  obtain ⟨r, q⟩ := exists_isSurjectiveRestrictionHom X
  obtain ⟨r', q'⟩ := exists_isSurjectiveRestrictionHom Y
  have u : ∀ θ' : Y.T →+* X.T, (∀ᶠ g in 𝓝 (1 : X.P), ∀ y, θ' (φ g y) = g (θ' y)) → θ' = θ := fun θ' c => by
    obtain ⟨Θ', e'⟩ := lemmas_lemma8 θ'
    obtain ⟨S, hS⟩ := hs_fin ((q.1.tendsto' 1 1 (map_one r)).eventually (b'.and c))
    obtain ⟨D, hD⟩ := X.fg
    refine RingHom.ext fun z => Subtype.ext ((e' z).symm.trans ((Θ.symm_apply_eq.1 (lemmas_lemma13 p2 y nc (Θ.symm.toRingHom.comp Θ') ?_ z)).trans (e z)))
    filter_upwards [(q'.1.tendsto' 1 1 (map_one r')).eventually (oE.mem_nhds (one_mem _)), (eventually_all_finite (S.finite_toSet.union D.finite_toSet)).2 fun x _ => RestrictedRamification.eventually_algEquiv_apply_eq₃ (1 : Y.G) (Θ.symm x)] with t ⟨g, m, w⟩ f z j
    replace f : ∀ x ∈ (S : Set X.Ω) ∪ D, Θ (t (Θ.symm x)) = x := fun x i => Θ.eq_symm_apply.1 (f x i)
    obtain ⟨s, hs⟩ : ∃ s : X.G, ∀ x, s (Θ x) = Θ (t x) := ⟨.ofRingEquiv (f := (Θ.symm.trans t.toRingEquiv).trans Θ) fun x => ringHom_eq_on_adjoin (f := ((Θ.symm.trans t.toRingEquiv).trans Θ).toRingHom) (g := .id _) (fun c => by
      obtain ⟨v, hv⟩ : ∃ v : Y.T, θ v = algebraMap X.F X.T (algebraMap X.L X.F c) := ⟨⟨_, kY _ (τ (algebraMap _ _ c)).2⟩, Subtype.ext (a (algebraMap _ _ c) _ rfl)⟩
      have := b ⟨g, m⟩ v
      rw [hv, AlgEquiv.commutes, ← hv] at this
      have k : Θ v = algebraMap X.L X.Ω c := (e v).trans (congrArg Subtype.val hv)
      show Θ (t (Θ.symm (algebraMap X.L X.Ω c))) = algebraMap X.L X.Ω c
      rw [← k, Θ.symm_apply_apply, (q'.2.2 t v).symm.trans (congrArg Subtype.val ((DFunLike.congr_fun w v).symm.trans (θ.injective this)))])
      (fun z i => f z (.inr i)) x (hD.ge x.2), fun x => congrArg (Θ <| t ·) (Θ.symm_apply_apply x)⟩
    lift z to Y.T using j
    obtain ⟨s1, s2⟩ := hS s fun x i => by rw [← Θ.apply_symm_apply x, hs, f x (.inl i), Θ.apply_symm_apply]
    refine Θ.eq_symm_apply.2 ((hs _).symm.trans ?_)
    rw [show t z = φ (r s) z from Θ.injective (by rw [← hs, e, e, s1, q.2.2]), e', s2, q.2.2, ← e']
    exact congrArg s (Θ.apply_symm_apply _)
  refine ⟨θ, fun g z => g.symm_apply_eq.1 (DFunLike.congr_fun (u ((g.symm.toRingEquiv.toRingHom.comp θ).comp (φ g).toRingEquiv.toRingHom) ?_) z), fun θ' c => u θ' (.of_forall c)⟩
  refine (((IsTopologicalGroup.continuous_conj g).tendsto' 1 1 (by simp)).eventually b').mono fun s c z => g.symm_apply_eq.2 ?_
  simpa using c (φ g z)
end ProPGrothendieck.CurvesOverTowers
