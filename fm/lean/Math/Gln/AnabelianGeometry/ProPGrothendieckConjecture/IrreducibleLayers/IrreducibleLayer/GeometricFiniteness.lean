import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Assembly.InertialAutomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InertiaFixesConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase ProPGrothendieck.OpenSubgroupCriterionFirstCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.IR.J2 Cardinal
theorem exists_inertial_not_isOfFinOrder_of_finite_on_ker (pf : FiniteOverTranscendentalClosure) (hp : RamifiedPlaceExists) {p : ℕ} [Fact p.Prime] (o : p ≠ 2) {K k E : Type} [Field K] [CharZero K] [Field k] [Algebra K k] [IsAlgClosure K k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    (pt : IsFiniteOverPurelyTranscendental₂ K) (ρ : E →* (k ≃ₐ[K] k)) (c : Continuous ρ) (fd : FiniteDimensional K (fixedField ρ.range)) (χ : E →* ℤ_[p]ˣ) (cχ : Continuous χ) (h0 : ∀ e, ρ e = 1 → IsOfFinOrder (χ e)) (e : E) (he : ¬ IsOfFinOrder (χ e)) :
    ∃ (ι : k →+* PadicAlgCl p) (e : E), FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))) ∧ (∀ y, ‖ι y‖ ≤ 1 → ‖ι (ρ e y) - ι y‖ < 1) ∧ ¬ IsOfFinOrder (χ e) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K k := IsAlgClosure.isAlgebraic
  have : IsAlgClosure (fixedField ρ.range) k := ⟨inferInstance, inferInstance⟩
  have p0 : p - 1 ≠ 0 := (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'
  obtain ⟨σ, s1, s2⟩ := exists_continuous_hom_algEquiv_of_fixes (L := fixedField ρ.range) ρ c fun e x => x.2 ⟨ρ e, e, rfl⟩
  replace s2 : ∀ e x, σ e x = ρ e x := fun e => DFunLike.congr_fun (s2 e)
  have su : Function.Surjective σ := fun s => by
    obtain ⟨e, h⟩ := (InfiniteGalois.fixingSubgroup_fixedField ⟨ρ.range, (isCompact_range c).isClosed⟩).le
      ((IntermediateField.mem_fixingSubgroup_iff _ (s.restrictScalars K)).2 fun x m => s.commutes ⟨x, m⟩)
    exact ⟨e, AlgEquiv.ext fun x => (s2 e x).trans (DFunLike.congr_fun h x)⟩
  have kr : σ.ker ≤ ((powMonoidHom (p - 1)).comp χ).ker := fun e m => by
    obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (h0 e (AlgEquiv.ext fun x => (s2 e x).symm.trans (DFunLike.congr_fun (MonoidHom.mem_ker.1 m) x)))
    exact by_contra fun h' => (FinitelyGeneratedFields.ab p ℂ _ o h').1 n n0.ne' hn
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (k ≃ₐ[fixedField ρ.range] k) →* ℤ_[p]ˣ, ∀ e, ψ (σ e) = χ e ^ (p - 1) :=
    ⟨σ.liftOfRightInverse _ (Function.rightInverse_surjInv su) ⟨_, kr⟩, fun e => σ.liftOfRightInverse_comp_apply _ _ _ e⟩
  have cψ : Continuous ψ := (s1.isClosedMap.isQuotientMap s1 su).continuous_iff.2 (by
    rw [show ψ ∘ σ = fun e => χ e ^ (p - 1) from funext hψ]; exact cχ.pow _)
  have pL := (pf K).2 pt _ fd
  obtain ⟨ι, g, a, b, d⟩ := hp p _ k ⟨ψ, cψ⟩ o pL.1 pL (σ e) fun h => he (.of_pow (hψ e ▸ h) p0)
  obtain ⟨e, rfl⟩ := su g
  refine ⟨ι, e, ?_, fun y h => s2 e y ▸ b y h, fun h => d ?_⟩
  · have le : adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c)) ≤ adjoin ℚ_[p] (Set.range fun c : fixedField ρ.range => ι (algebraMap _ _ c)) :=
      adjoin.mono _ _ _ (by rintro _ ⟨c, rfl⟩; exact ⟨algebraMap K _ c, rfl⟩)
    exact .of_injective (inclusion le).toLinearMap (inclusion le).injective
  · show IsOfFinOrder (ψ (σ e))
    rw [hψ]; exact h.pow
theorem exists_restriction_algebraicClosure_open_image {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (f : F.FG) :
    ∃ ρ : (Ω ≃ₐ[F] Ω) →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω), Continuous ρ ∧ (∀ s y, (ρ s y : Ω) = s y) ∧ FiniteDimensional K (fixedField ρ.range) := by
  classical
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have := isGalois_of_isAlgClosed_of_charZero F
  let Φ : (Ω ≃ₐ[F] Ω) →* (Ω ≃ₐ[K] Ω) := MonoidHom.mk' (fun e => e.restrictScalars K) fun u v => rfl
  let ρ := (AlgEquiv.restrictNormalHom (algebraicClosure K Ω)).comp Φ
  have h : ∀ s y, (ρ s y : Ω) = s y := fun s y => AlgEquiv.restrictNormal_commutes (Φ s) _ y
  refine ⟨ρ, continuous_of_continuousAt_one _ fun U hU => ?_, h, ?_⟩
  · rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image (↑), fun s m => hS _ fun x o => Subtype.ext ((h s x).trans (m _ (Finset.mem_image_of_mem _ o)))⟩
  have le : F ⊓ algebraicClosure K Ω ≤ F := inf_le_left
  have : Algebra.IsAlgebraic K (F ⊓ algebraicClosure K Ω :) := ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩
  have : Algebra.EssFiniteType K (extendScalars le) := essFiniteType_iff.2 f
  have : FiniteDimensional K (F ⊓ algebraicClosure K Ω :) := finite_of_isAlgebraic_of_essFiniteType K _ (extendScalars le)
  let φ : fixedField ρ.range →ₐ[K] (F ⊓ algebraicClosure K Ω :) := (((algebraicClosure K Ω).val.comp (fixedField ρ.range).val)).codRestrict (F ⊓ algebraicClosure K Ω).toSubalgebra fun x => ⟨by
    obtain ⟨w, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (x.1 : Ω)).2 fun s => (h s x).symm.trans (congrArg _ (x.2 ⟨ρ s, s, rfl⟩))
    show x.1.1 ∈ F
    exact (show (w : Ω) = x.1.1 from e) ▸ w.2, x.1.2⟩
  exact .of_injective φ.toLinearMap φ.injective
theorem exists_pow_inertial_agrees_on_constants (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (hp : p ≠ 2) : MarkedSurfaceGroups.ForallProfiniteExtension K fun Ω Q _ _ _ _ _ _ _ _ _ R _ π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
    ∀ (ι : algebraicClosure K Ω →+* PadicAlgCl p) (m : Ideal (integralClosure R Ω)), m.IsMaximal → FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))) →
      ∀ e₀, (∀ y z : algebraicClosure K Ω, (z : Ω) = π e₀ y → ‖ι y‖ ≤ 1 → ‖ι z - ι y‖ < 1) → ∃ e, (∀ y z : integralClosure R Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) ∧
        (∀ y z : algebraicClosure K Ω, (z : Ω) = π e y → ‖ι y‖ ≤ 1 → ‖ι z - ι y‖ < 1) ∧ ∃ n : ℕ, n ≠ 0 ∧ ∀ v : algebraicClosure K Ω, π e v = π (e₀ ^ n) v := by
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro ι m hm fd e₀ hc
  classical
  have : CharZero K := (ι.comp (algebraMap K _)).charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := ι.charZero
  have : T2Space Q := T2Space.of_injective_continuous ij hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj ij hπ hk
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  obtain ⟨d, t, x, n1, n2, n3, n4, n5⟩ := MarkedSurfaceGroups.xi_no K (algebraicClosure K Ω) Ω A m hm
  let Φ : E →* (Ω ≃ₐ[K] Ω) := MonoidHom.mk' (fun e => (π e).restrictScalars K) fun u v => by rw [map_mul]; rfl
  have hA : adjoin K (Set.range t ∪ A) = adjoin K (A : Set Ω) :=
    le_antisymm (adjoin_le_iff.2 (Set.union_subset (Set.range_subset_iff.2 n2) (subset_adjoin _ _))) (adjoin.mono _ _ _ Set.subset_union_right)
  let W : Ba Y E j κ :=
    { K := K, k := algebraicClosure K Ω, N := Ω, Φ := Φ, d := d, t := t, S := A, x := x, tb := n1
      fix := fun z => by
        rw [hA]
        refine ⟨fun h => ?_, fun h e => (π e).commutes ⟨z, h⟩⟩
        obtain ⟨w, rfl⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := adjoin K (A : Set Ω)) z).2 fun s => by
          obtain ⟨e, rfl⟩ := ho s
          exact h e)
        exact w.2
      opn := fun z => (isOpen_stabilizer_algEquiv _ z).preimage hπ
      trivialOnSurfaceGroup := fun q => AlgEquiv.ext fun z => by
        show π (j q) z = z
        rw [MonoidHom.mem_ker.1 (hk.ge ⟨q, rfl⟩)]
        rfl
      un := fun n hn e h => by
        obtain ⟨n', h1, h2⟩ := exists_isMaximal_sub_mem_of_ne_top n3 (π e) n hn h
        obtain ⟨e', h3, h4⟩ := hu n' h1 (π e) h2
        obtain ⟨q, hq⟩ := hk.le (show e * e'⁻¹ ∈ π.ker by simp [h3])
        obtain rfl : e = j q * e' := by rw [hq, inv_mul_cancel_right]
        refine ⟨q, MulEquiv.ext fun u => ij ?_⟩
        rw [hκ, mul_assoc (j q), h4]
        simp [mul_assoc] }
  obtain ⟨Z, V, i, y, bc⟩ := BC_of_B0 pointLifting_B0 p Y E j κ W hj ij hκ ι fd
  have := charZero_ambient_field V
  obtain ⟨b1, b2, b3, b4⟩ := bc
  have iA : ∀ z : CoordinateIntegralClosure K t, i z ∈ CoordinateIntegralClosure (Qb p) V.t := fun z => map_mem_integralElements_of_mem_range i (fun a => ⟨_, b1 a⟩) (fun n => b2.ge ⟨_, ⟨n, rfl⟩, rfl⟩) z.2
  have ic : ∀ c : algebraicClosure K Ω, i c.1 = algebraMap _ _ (ι c) := fun c => by
    obtain ⟨q, e⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ ((mem_algebraicClosure_iff.1 c.2).ringHom_of_comp_eq (ι.comp (algebraMap K _)) i (RingHom.injective _) (RingHom.ext fun c => (b1 c).symm))
    obtain ⟨z, z1, z2⟩ := n5 c
    exact e.symm.trans (congrArg _ ((y.commutes q).symm.trans ((b3 z (algebraMap _ _ q) (e.trans (congrArg i z1.symm))).trans (congrArg ι z2))))
  let s : algebraicClosure K Ω →+* algebraicClosure K Ω := ((π e₀ : Ω →+* Ω).comp (SubringClass.subtype _)).codRestrict _ fun c =>
    mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom (Φ e₀).toAlgHom)
  obtain ⟨σ, s1, s2⟩ := exists_padicInertia_extending_inertial_embedding ι (ι.comp s) fun v => hc v (s v) rfl
  have it : ∀ (n : ℕ) (v : algebraicClosure K Ω), ∃ w : algebraicClosure K Ω, π (e₀ ^ n) v = w ∧ ι w = (σ ^ n) (ι v) := fun n v => by
    induction n with
    | zero => exact ⟨v, by simp, by simp⟩
    | succ n h =>
      obtain ⟨w, w1, w2⟩ := h
      exact ⟨s w, by rw [pow_succ', map_mul, AlgEquiv.mul_apply, w1]; rfl, by rw [pow_succ', AlgEquiv.mul_apply, ← w2, s2]; rfl⟩
  have := Subgroup.quotient_finite_of_isOpen _ (decompositionGroupConj_holds p Y Z V y).1.2.2.1
  obtain ⟨n, n0, -, e, he, e2⟩ := ((V.De y).map Z.pr).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite σ
  have ine : Z.pr e ∈ padicInertiaSubgroup p := e2 ▸ pow_mem s1 n
  obtain ⟨c, a1, -⟩ := b4 e
  replace a1 : ∀ z : Ω, V.π e (i z) = i (π c z) := a1
  refine ⟨c, fun u v h => ?_, fun u v h l => ?_, n, n0.ne', fun v => ?_⟩
  · have k := (V.de y e).1 he ⟨_, iA ⟨u, (n3 _).2 u.2⟩⟩ ⟨_, iA ⟨v, (n3 _).2 v.2⟩⟩ ((congrArg i h).trans (a1 _).symm)
    replace k : ι (x ⟨v, (n3 _).2 v.2⟩) = Z.pr e (ι (x ⟨u, (n3 _).2 u.2⟩)) := (b3 _ _ rfl).symm.trans (k.trans (congrArg _ (b3 _ _ rfl)))
    rw [n4 u ⟨u, (n3 _).2 u.2⟩ rfl, n4 v ⟨v, (n3 _).2 v.2⟩ rfl, ← map_eq_zero_iff ι ι.injective, k, map_eq_zero_iff _ (Z.pr e).injective, map_eq_zero_iff ι ι.injective]
  · rw [show ι v = Z.pr e (ι u) from (algebraMap (Qb p) V.Ω).injective (by rw [← V.pr, ← ic, ← ic, a1, h])]
    exact (ProPGrothendieck.mem_padicInertiaSubgroup_iff _).1 ine _ l
  · obtain ⟨w, w1, w2⟩ := it n v
    exact i.injective ((a1 _).symm.trans (by rw [w1, ic, ic, V.pr, w2, e2]))
theorem exists_finite_set_determining_embeddings {K k : Type} [Field K] [CharZero K] [Field k] [CharZero k] [Algebra K k] [Algebra.IsAlgebraic K k] (pt : IsFiniteOverPurelyTranscendental₂ K) : #k ≤ 𝔠 ∧ ∃ (T : Set k) (G : Finset K), IsTranscendenceBasis ℚ ((↑) : T → k) ∧
    ∀ {Ω : Type} [Field Ω] (f g : k →+* Ω), (∀ z ∈ T, f z = g z) → (∀ z ∈ G, f (algebraMap K k z) = g (algebraMap K k z)) → ∀ z, f (algebraMap K k z) = g (algebraMap K k z) := by
  obtain ⟨c, T, i, fd⟩ := pt
  refine ⟨(Algebra.IsAlgebraic.cardinalMk_le_max K k).trans (max_le c aleph0_le_continuum), ?_⟩
  obtain ⟨G, hG⟩ := fg_of_noetherian (⊤ : IntermediateField (adjoin ℚ T) K)
  have tb : IsTranscendenceBasis ℚ ((↑) : T → K) := i.isTranscendenceBasis_iff_isAlgebraic.2 (by
    rw [Subtype.range_coe]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  refine ⟨_, G, (tb.algebraMap_comp (A := k)).to_subtype_range, fun f g a b z => ?_⟩
  let M := RingHom.eqLocusField (f.comp (algebraMap K k)) (g.comp (algebraMap K k))
  have l : adjoin ℚ T ≤ M.toIntermediateField fun q => SubfieldClass.ratCast_mem M q := adjoin_le_iff.2 fun x o => a _ ⟨⟨x, o⟩, rfl⟩
  exact (hG.ge.trans (adjoin_le_iff.2 b : _ ≤ M.toIntermediateField fun x => l x.2)) mem_top
theorem finite_on_geometric_infinite_on_group (ia : FiniteGeometricInfiniteFrobenius) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] (hp : p ≠ 2) (pt : IsFiniteOverPurelyTranscendental₂ K) : MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
    (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → G1 p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹} →
      (∀ e u, π e ∈ Ge F → J2.ElementActsOnSecondHomologyBy p j a b e u → IsOfFinOrder u) ∧ ∃ e, ∀ u, J2.ElementActsOnSecondHomologyBy p j a b e u → ¬ IsOfFinOrder u := by
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro g1
  classical
  obtain ⟨k, _, _, _, _, _, _, -⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra K k) (_ : Algebra k Ω) (_ : IsScalarTower K k Ω) (_ : IsAlgClosed k) (_ : Algebra.IsAlgebraic K k), True :=
    ⟨algebraicClosure K Ω, _, _, _, inferInstance, IsAlgClosure.isAlgClosed K, inferInstance, trivial⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨ck, T, G, tb, hG⟩ := exists_finite_set_determining_embeddings (k := k) pt
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  have nm := Ge_normal₃ (adjoin K (A : Set Ω))
  have : CompactSpace ((Ge (adjoin K (A : Set Ω))).comap π) := isCompact_iff_compactSpace.1 ((isClosed_Ge _).preimage hπ).isCompact
  have le : adjoin K (A : Set Ω) ≤ (adjoin k (A : Set Ω)).restrictScalars K := adjoin_le_iff.2 (subset_adjoin k _)
  have : Algebra.IsAlgebraic (adjoin k (A : Set Ω)) Ω := (hs_alg le :)
  have ak : ∀ c, IsAlgebraic K (algebraMap k Ω c) := fun c => (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
  obtain ⟨ϖ, w1, w2⟩ := exists_continuous_hom_algEquiv_of_fixes (L := adjoin k (A : Set Ω)) (π.comp ((Ge (adjoin K (A : Set Ω))).comap π).subtype) (hπ.comp continuous_subtype_val) fun e x =>
    (adjoin_le_iff (T := (RingHom.eqLocusField (π e : Ω →+* Ω) (.id Ω)).toIntermediateField fun c : k => (mem_Ge_iff_fixes_algebraic _ _).1 e.2 _ (ak c))).2 (fun z o => (π e).commutes ⟨z, subset_adjoin _ _ o⟩) x.2
  replace w2 : ∀ e x, ϖ e x = π e.1 x := fun e => DFunLike.congr_fun (w2 e)
  have dn : ∀ s : Ω ≃ₐ[adjoin k (A : Set Ω)] Ω, ∃ t ∈ Ge (adjoin K (A : Set Ω)), ∀ x, t x = s x := fun s =>
    ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le x.2⟩, (mem_Ge_iff_fixes_algebraic _ _).2 fun x m => by
      obtain ⟨c, rfl⟩ := f1_cst (k := k) x m
      exact (s.restrictScalars k).commutes c, fun _ => rfl⟩
  let i : Q →* (Ge (adjoin K (A : Set Ω))).comap π := j.codRestrict _ fun q => Subgroup.ker_le_comap _ _ (hk.ge ⟨q, rfl⟩)
  have fx : ∀ s : Ω ≃+* Ω, (∀ z ∈ A ∪ G.image (algebraMap K Ω), s z = z) → (∀ z ∈ T, s (algebraMap k Ω z) = algebraMap k Ω z) → ∃ e, ConjugatesActionBy i ϖ s (κ e) := fun s o m => by
    have c : ∀ z, s (algebraMap K Ω z) = algebraMap K Ω z := fun z => by
      rw [IsScalarTower.algebraMap_apply K k Ω]
      refine hG ((s : Ω →+* Ω).comp (algebraMap k Ω)) (algebraMap k Ω) m (fun z h => ?_) z
      have := o _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
      rwa [IsScalarTower.algebraMap_apply K k Ω] at this
    obtain ⟨e, he⟩ := ho (.ofRingEquiv (f := s) fun x => (adjoin_le_iff (T := (RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω)).toIntermediateField c)).2 (fun z h => o z (Finset.mem_union_left _ h)) x.2)
    replace he : ∀ x, π e x = s x := DFunLike.congr_fun he
    refine ⟨e, (continuous_action_of_conj_embedding hj ij hκ).comp (Continuous.prodMk_right e), fun d => ⟨⟨e * d * e⁻¹, (nm.comap π).conj_mem _ d.2 e⟩, fun z => by simp [w2, ← he], fun y y' h => Subtype.ext ?_⟩⟩
    replace h : j y' = d * j y * (d : E)⁻¹ := congrArg Subtype.val h
    show j (κ e y') = e * d * e⁻¹ * j (κ e y) * (e * d * e⁻¹)⁻¹
    rw [hκ, hκ, h]; group
  obtain ⟨f, r⟩ := ia p k T hp ck tb Ω Q _ _ A _ i ϖ rfl rfl (hj.subtype_mk _) (fun x y h => ij (congrArg Subtype.val h)) w1 (fun s => by
      obtain ⟨t, m, h⟩ := dn s
      obtain ⟨e, rfl⟩ := ho t
      exact ⟨⟨e, m⟩, AlgEquiv.ext fun x => (w2 _ x).trans (h x)⟩)
    (SetLike.ext fun e => ⟨fun h => (hk.le (show e.1 ∈ π.ker from AlgEquiv.ext fun x => (w2 e x).symm.trans (DFunLike.congr_fun (MonoidHom.mem_ker.1 h) x))).imp fun q o => Subtype.ext o, by
      rintro ⟨q, rfl⟩
      exact AlgEquiv.ext fun x => (w2 _ x).trans (DFunLike.congr_fun (MonoidHom.mem_ker.1 (hk.ge ⟨q, rfl⟩)) x)⟩) (fun n hn s h => by
      obtain ⟨t, m, o⟩ := dn s
      obtain ⟨n', h1, h2⟩ := exists_isMaximal_sub_mem_of_ne_top (fun z => (mem_integralClosure_adjoin_iff (K := K) (k := k) (A : Set Ω) z).symm) s n hn.ne_top h
      obtain ⟨e, rfl, h4⟩ := hu n' h1 t fun y z u => h2 y z (u.trans (o _))
      exact ⟨⟨e, m⟩, AlgEquiv.ext fun x => (w2 _ x).trans (o x), fun q => Subtype.ext (h4 q)⟩) g a b hs hpro
    ⟨_, fun s o m => (fx s o m).elim fun e h => ⟨_, h⟩⟩ (by
      convert g1 using 1
      exact Set.ext fun c => ⟨fun ⟨e, h⟩ => ⟨e, e.2, fun y => congrArg Subtype.val (h y)⟩, fun ⟨e, m, h⟩ => ⟨⟨e, m⟩, fun y => Subtype.ext (h y)⟩⟩)
  refine ⟨fun e u m ⟨c, h, o⟩ => f ⟨e, m⟩ u ⟨c, fun y => Subtype.ext (h y), o⟩, ?_⟩
  obtain ⟨s, o, m, h⟩ := r (A ∪ G.image (algebraMap K Ω))
  obtain ⟨e, n⟩ := fx s o m
  refine ⟨e, fun u ⟨c, x, y⟩ => h _ u n ?_⟩
  obtain rfl : c = κ e := funext fun q => ij ((x q).trans (hκ e q).symm)
  exact y
theorem singleIrreducibleLayerTheorem_of (tj : InfiniteInertiaCriterion) (pf : FiniteOverTranscendentalClosure) (_dt : LargeEigenvaluesLargeMultiplier) (ia : FiniteGeometricInfiniteFrobenius) (hp : RamifiedPlaceExists) : SingleIrreducibleLayerTheorem := by
  intro p _ K _ _ o pt Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π hF hR hj ij hπ ho hk hu g a b hs hpro g1
  obtain ⟨hf, e, he⟩ := finite_on_geometric_infinite_on_group ia p K o pt Ω Q E F A R j π hF hR hj ij hπ ho hk hu g a b hs hpro g1
  refine tj p K o Ω Q E F A R j π hF hR hj ij hπ ho hk hu g a b hs hpro ⟨hf, ?_⟩ g1
  have : T2Space Q := T2Space.of_injective_continuous ij hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj ij hπ hk
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := o, pro := hpro, sf := hs }
  let Z₀ : Ac Y := { E := E, j := j, κ := κ, pr := 1, con := ⟨hj, ij, continuous_const⟩, inn := fun e q => ⟨hκ e q, rfl⟩ }
  obtain ⟨χ, cχ, hχ⟩ := MarkedSurfaceGroups.hi_z Z₀
  replace hχ : ∀ (e : E) u, J2.ElementActsOnSecondHomologyBy p j a b e u ↔ χ e = u := fun e u => (elementActsOnSecondHomologyBy_iff Z₀ e u).trans (hχ e u)
  replace hf : ∀ c : E, (∀ v : algebraicClosure K Ω, π c v = v) → IsOfFinOrder (χ c) := fun c h =>
    hf c _ ((mem_Ge_iff_fixes_algebraic _ _).2 fun z o => h ⟨z, mem_algebraicClosure_iff.2 o⟩) ((hχ _ _).2 rfl)
  obtain ⟨ρ, r1, r2, r3⟩ := exists_restriction_algebraicClosure_open_image F ⟨A, hF.symm⟩
  obtain ⟨ι, e₀, fd, hc, iu⟩ := exists_inertial_not_isOfFinOrder_of_finite_on_ker (E := E) pf hp o pt (ρ.comp π) (r1.comp hπ) (by
    rwa [MonoidHom.range_comp, π.range_eq_top.2 ho, ← MonoidHom.range_eq_map]) χ cχ
    (fun c h => hf c fun v => (r2 _ v).symm.trans (congrArg Subtype.val (DFunLike.congr_fun h v))) e (he _ ((hχ _ _).2 rfl))
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (integralClosure R Ω)
  obtain ⟨c, c1, c2, n, n0, c3⟩ := exists_pow_inertial_agrees_on_constants p K o Ω Q E F A R j π hF hR hj ij hπ ho hk hu g a b hs hpro ι m hm fd e₀ fun y z h => by
    rw [show z = ρ.comp π e₀ y from Subtype.ext (h.trans (r2 _ y).symm)]
    exact hc y
  refine ⟨ι, m, c, χ c, hm, fd, c1, c2, (hχ _ _).2 rfl, fun h => iu (.of_pow ?_ n0)⟩
  have := h.mul (hf (c⁻¹ * e₀ ^ n) fun v => by
    rw [map_mul, map_inv, AlgEquiv.mul_apply, ← c3]
    exact (π c).symm_apply_apply _)
  rwa [← map_mul, mul_inv_cancel_left, map_pow] at this
end ProPGrothendieck.IR.SingleIrreducibleLayer
