import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart08.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part19

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.U
open ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem u_one {p : ℕ} [Fact p.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (Y : IntermediateField Ω F) : 1 ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p fun _ : Fin 1 => Y := by
  refine ⟨0, 0, 1, ⟨⊤, Subgroup.normal_top⟩, fun u => u, fun u z => rfl, fun l => ⟨fun k o => (o (Subsingleton.elim _ _)).elim, fun u => ?_⟩⟩
  have : Subsingleton (Ge Y ⧸ (⊤ : Subgroup (Ge Y))) := QuotientGroup.subsingleton_quotient_top
  refine Eq.trans ?_ (finsum_eq_single _ 1 fun x o => (o (this.elim _ _)).elim).symm
  exact (hc_apply_conj (mem_hc_of_mem_span (l 0)) _ _).symm
theorem u_n0 : K.ForallExtensionPreservingSubgroupUnion fun l _ _ κ P E _ _ _ _ _ _ _ _ 𝓘 j π _ => SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π → ∀ (p : ℕ) [Fact p.Prime],
  ∀ (O : OpenSubgroup P) (N : Subgroup E) (Δ : Subgroup N) [Δ.Normal] (H : Submodule ℂ_[p] (O → ℂ_[p])) (ϖ : N ⧸ Δ → κ → κ) (η : N ⧸ Δ →* End ℂ_[p] H),
  (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) → (∀ e, e ∈ Δ ↔ ∃ x : O, j x = e.1) → (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ 𝓘} → (∀ e : N, ϖ e = π e) →
  (∀ (e : N) (l : H) (x y : O), j y = e * j x * e.1⁻¹ → (η e l).1 y = l.1 x) → ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F) (Y : IntermediateField κ F) (ρ : _),
    IsSmoothCurveAction (p := p) (fun _ : Fin 1 => Y) ϖ ρ ∧ ∀ e, LinearMap.trace _ _ (η e) = LinearMap.trace _ _ (ρ e) := by
  rintro l _ K Ω P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π - xt - ⟨F, _, _, _, M, C, θ, h, i, mc, ic, is, ij, iπ⟩ p _ O Γ Δ _ H ϖ η hΓ hΔ hH hϖ hη
  replace ij : ∀ s, j (h s) = i s.1 := ij
  replace iπ : ∀ s y, θ (π (i s) y) = s (θ y) := iπ
  let _ : Algebra Ω F := θ.toRingHom.toAlgebra
  have : IsScalarTower K Ω F := IsScalarTower.of_algebraMap_eq fun a => (θ.commutes a).symm
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨t, ht⟩ := mc.1.1
  obtain ⟨C', r, mc', hr⟩ := AbsoluteGenusZero.change_of_constants_adjoin (k' := Ω) mc ht
  have := mc.1.2.2.2.1
  have := mc'.1.2.2.2.1
  have := isGalois_of_isAlgebraic₂ (M := M)
  let ι : O →* P := O.toSubgroup.subtype
  have ie : Topology.IsOpenEmbedding ι := O.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨Y, le, hy, hz⟩ := exists_fixedField_of_isOpen₂ (ι.range.comap (h.comp r)) (ie.isOpen_range.preimage mc'.2.1)
  obtain ⟨cv, f, fs, hf, bij⟩ := exists_curve_layer_classes_forall_prime (p := p) mc' ie le hy
  have := cv.2.2.2.1
  obtain ⟨g, -, hg, -⟩ := exists_continuous_inclusion_geometricGroup le
  let T : H ≃ₗ[ℂ_[p]] CurveHomProduct p fun _ : Fin 1 => Y := .ofBijective (.pi fun _ => (LinearMap.funLeft _ _ f).restrict fun l m => Submodule.subset_span (bij.mapsTo (hH.le m)))
    ⟨fun l m e => Subtype.ext (fs.injective_comp_right (congrArg (fun v => (v 0).1) e)), fun v => (bij.surjOn (mem_hc_of_mem_span (v 0))).elim fun l m => ⟨⟨l, hH.ge m.1⟩, funext fun k => Subsingleton.elim 0 k ▸ Subtype.ext m.2⟩⟩
  let ρ := fun e : Γ => T.conj (η e)
  have hρ : ∀ (e : Γ) l u v, j (ι (f v)) = e * j (ι (f u)) * e.1⁻¹ → (ρ e l 0).1 v = (l 0).1 u := fun e => T.surjective.forall.2 fun l u v w => by
    rw [LinearEquiv.conj_apply_apply, T.symm_apply_apply]; exact hη e l _ _ w
  have fj : ∀ u, j (ι (f u)) = i (r (g u)).1 := fun u => (congrArg j (hf u (g u) fun z => (hg u z).symm)).trans (ij _)
  have sy : ∀ (e : Γ) s, i s = e → ∀ l (u v : Ge Y), (∀ z, v.1 (s z) = s (u.1 z)) → (ρ e l 0).1 v = (l 0).1 u := fun e s k l u v w => hρ e l u v (by
    rw [fj, fj, ← k, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg i (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => by simpa only [AlgEquiv.mul_apply, hr, hg] using w z)))
  have fx : ∀ s x, i s = j (ι x) → ∀ z ∈ Y, s z = z := fun s x k => by
    have c : ∀ c, s (algebraMap Ω F c) = algebraMap Ω F c := fun c => by
      refine (iπ s c).symm.trans ?_
      rw [k, show π (j _) = 1 from xt.2.2.2.2.ge ⟨_, rfl⟩]; rfl
    let s' : Ge (adjoin Ω (t : Set F)) := ⟨.ofRingEquiv (f := s.toRingEquiv) fun z =>
      ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv t c (fun z m => s.commutes ⟨z, ht ▸ subset_adjoin _ _ m⟩) z.1 z.2, algEquiv_mem_geometricGroup _⟩
    have : (r s').1 = s := AlgEquiv.ext (hr s')
    exact (hy s').1 ⟨x, xt.2.1 (by rw [← k, ← this]; exact (ij _).symm)⟩
  have ag : ∀ s s' (e e' : Γ), i s = e → i s' = e' → (e' : Γ ⧸ Δ) = e → ∀ z ∈ Y, s z = s' z := fun s s' e e' k k' o z m => ((hΔ _).1 (QuotientGroup.eq.1 o)).elim fun x w =>
    s'.symm_apply_eq.1 (fx (s'⁻¹ * s) x (by rw [map_mul, map_inv, k, k']; exact w.symm) z m)
  have st : ∀ s, i s ∈ Γ → ∀ z ∈ Y, s z ∈ Y := fun s k z m => hz _ fun u ⟨x, w⟩ => by
    obtain ⟨y, a⟩ := (hΓ _).1 (inv_mem k) x
    have := fx (s⁻¹ * (r u).1 * s) y (by
      rw [map_mul, map_mul, map_inv, ← ij, ← show ι x = h (r u) from w]
      exact (a.trans (by rw [inv_inv]; rfl)).symm) z m
    rw [← hr]
    exact s.symm_apply_eq.1 this
  choose a ha using is
  refine ⟨F, _, _, inferInstance, Y, fun e => ρ e.out, ⟨1, fun e _ => (a e.out).toRingEquiv, fun _ => ⟨cv, fun z m => ⟨?_, fun e e' => ag _ (a e'.out * a e.out) _ (e'.out * e.out) (ha _) (by simp [ha]) (by simp) z m⟩⟩,
    fun e k => ⟨fun c => ?_, fun z => ⟨fun m => ?_, st _ (by rw [ha]; exact e.out.2) z⟩, ?_⟩⟩, fun e => (LinearMap.trace_conj' _ T).symm.trans (by simp [ρ])⟩
  · have o : IsOpen {e | a e z = z} := (ic.isClosedMap.isQuotientMap ic fun e => ⟨_, ha e⟩).isOpen_preimage.1 (by
      convert stabilizer_isOpen_of_isIntegral (K := M) z using 1
      exact Set.ext fun s => iff_of_eq (congrArg (· = z) (s.symm_apply_eq.1 (fx (s⁻¹ * a (i s)) 1 (by simp [ha]) z m))))
    refine (QuotientGroup.isQuotientMap_mk Δ).isOpen_preimage.1 ?_
    convert o.preimage (continuous_subtype_val (p := (· ∈ Γ))) using 1
    exact Set.ext fun e => (and_iff_right rfl).trans (iff_of_eq (congrArg (· = z) (ag _ _ _ e (ha _) (ha _) (QuotientGroup.out_eq' _).symm z m)))
  · have := iπ (a e.out) c
    rw [ha] at this
    rw [← e.out_eq', hϖ, e.out_eq']
    exact this.symm
  · have := st (a e.out)⁻¹ (by rw [map_inv, ha]; exact inv_mem e.out.2) _ m
    exact (a e.out).symm_apply_apply z ▸ this
  · obtain rfl := Subsingleton.elim k 0
    exact sy _ _ (ha _)
theorem completedLayerIdempotentTraces_of_clauses : K.ForallExtensionPreservingSubgroupUnion fun l _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π _ => SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π → ∀ (p : ℕ) [Fact p.Prime] (R : (_ _ _ : Prop) → Prop), (∀ d f a : Prop, d → f → a → R d f a) → CompletedLayerIdempotentTraces R p 𝓘 j π := by
  intro l _ K Ω P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π l2 xt kp gm p _ R hR O Γ Δ _ H ϖ η a b c d e
  obtain ⟨F, _, _, _, Y, ρ, x, y⟩ := u_n0 l K Ω P E 𝓘 j π l2 xt kp gm p O Γ Δ H ϖ η a b c d e
  exact ⟨F, _, _, ‹_›, 1, _, ρ, 1, Set.univ, x, Submodule.subset_span (u_one Y), one_mul _, fun _ => .one_left _, fun e _ => by rw [one_mul, y], hR _ _ _ dense_univ ⟨1, one_ne_zero, fun _ _ _ _ _ _ _ => trivial⟩ rfl⟩
end ProPGrothendieck.MonodromyTensorLemmas.U
end
namespace ProPGrothendieck.MonodromyTensorLemmas.U
open ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.TowerLevels₃
theorem forallHyperbolicExtensions_of {S} (hS : MonotoneInFirstTwoClauses S) (lv : U.LevelsAreCurvesNearOne S) (ra : K.SecondHyperbolicReductionStatement) : ForallHyperbolicExtensions S := by
  intro l _ K κ P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π l2 x kp g n a₀ b₀ y hg pre e₀
  have rf : IsHyperbolicCurveGroup₂ l 𝓘 := e₀ ▸ ra l K κ P E 𝓘 j π l2 x kp g n a₀ b₀ y hg pre
  clear e₀
  refine ⟨fun g => Nat.infinite_setOfPred_prime.mono fun p o => have : Fact p.Prime := ⟨o⟩; ⟨this, completedLayerIdempotentTraces_of_clauses l K κ P E 𝓘 j π l2 x kp g p S hS.1⟩, fun s => ?_⟩
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  let ι := (IsAlgClosed.lift : κ →ₐ[ℚ] PadicAlgCl l).toRingHom
  obtain ⟨L, _, m⟩ := exists_finiteDimensional_padic_field_containing (K := K) ι
  have sp : IsSubPadic l K := ⟨L, _, _, IntermediateField.fg_of_noetherian _, ⟨(ι.comp (algebraMap K κ)).codRestrict L m⟩⟩
  obtain ⟨c, hc, -⟩ := k_act x
  have V := lv l K κ P E 𝓘 j π l2 x kp rf s c hc
  have ex : IsGaloisExtensionBy j π c := ⟨x.1, x.2.1, x.2.2.1, by rw [MonoidHom.range_eq_top.2 x.2.2.2.1]; exact isOpen_univ, x.2.2.2.2, hc⟩
  obtain ⟨k, κ₀, _, _, _, _, ⟨i⟩, h⟩ := rf
  have := IsAlgClosure.isAlgClosed k (K := κ₀)
  have := i.charZero
  obtain ⟨-, k₁, _, _, _, T₀, i, ty, rfl⟩ := exists_tower_placeStabilizers_eq curveTower_F0 l2 (Set.mem_univ _) ⟨i⟩ h
  obtain ⟨T, Φ, a, b, u, d⟩ := levelsBind_of_towerHasLevels (curveTower_CM fx_holds₂ gs_holds₂) (gu_of_rk curveTower_RK) (lv_of_f0 curveTower_F0) (xt_of_hm hm_holds) curveTower_LM l κ P l2 ⟨ι⟩ K E j π c sp ex _ k₁ T₀ i ty
    (fun e y o => let ⟨_, a, b⟩ := kp e y o; x.2.1 (b.trans (hc e y).symm) ▸ a) fun v _ => V v
  exact b ▸ curveTower_FN curveTower_F0 l κ P l2 ⟨ι⟩ K E j π c sp ex x.2.2.2.1 _ T Φ a u d
theorem monotoneInFirstTwoClauses_fst : MonotoneInFirstTwoClauses fun d _ _ => d := ⟨fun _ _ _ a _ _ => a, fun _ _ _ _ _ _ a _ => a⟩
theorem monotoneInFirstTwoClauses_snd : MonotoneInFirstTwoClauses fun _ f _ => f := ⟨fun _ _ _ _ a _ => a, fun _ _ _ _ _ _ _ a => a⟩
theorem hyperbolicDenseFrobeniusTraces_of (lv : ∀ S, MonotoneInFirstTwoClauses S → ForallIdempotentSurfaceExtensions S → U.LevelsAreCurvesNearOne S) (ra : K.SecondHyperbolicReductionStatement) (ze : IdempotentDenseTraces) (zg : IdempotentFrobeniusTraces) : HyperbolicDenseFrobeniusTraces := ⟨forallHyperbolicExtensions_of monotoneInFirstTwoClauses_fst (lv _ monotoneInFirstTwoClauses_fst ze) ra, forallHyperbolicExtensions_of monotoneInFirstTwoClauses_snd (lv _ monotoneInFirstTwoClauses_snd zg) ra⟩
end ProPGrothendieck.MonodromyTensorLemmas.U
