import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open Multiplicative Function IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.NodalFibres ProPGrothendieck.SurfaceActionLimitTower
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem k0_cm {p : ℕ} {D L Q : Type} [Group D] [TopologicalSpace D] [Field L] [CharZero L] [Field Q] [Algebra L Q] [Algebra.IsAlgebraic L Q] {𝓘} {R : (Q ≃ₐ[L] Q) → (D → D) → Prop} (cm : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} 𝓘 R) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra Q F) (_ : IsAlgClosed F) (M : IntermediateField Q F) (C : _) (h : ProPGrothendieck.Ge M →* D) (B : Set F), SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C h ∧ B.Finite ∧ B ⊆ M ∧
      ∀ (γ : RingAut F) (σ : Q ≃ₐ[L] Q) c, AbsoluteGenusZero.Og γ σ → (∀ z ∈ B, γ z = z) → R σ c → ∃ q, ∀ u v : ProPGrothendieck.Ge M, (∀ z, v.1 (γ z) = γ (u.1 z)) → h v = q * c (h u) * q⁻¹ := by
  obtain ⟨F, _, _, _, M, C, θ, h, mc, H⟩ := cm
  let _ : Algebra Q F := θ.toRingHom.toAlgebra
  have : IsScalarTower L Q F := IsScalarTower.of_algebraMap_eq fun a => (θ.commutes a).symm
  obtain ⟨t, ht⟩ := mc.1.1
  obtain ⟨C', ρ, mc', hρ⟩ := AbsoluteGenusZero.change_of_constants_adjoin (k' := Q) mc ht
  refine ⟨F, _, _, inferInstance, _, C', _, t, mc', t.finite_toSet, subset_adjoin _ _, fun γ σ c o b r => ?_⟩
  let s : F ≃ₐ[M] F := { γ with
    commutes' := fun c => ringEquiv_fixes_adjoin_of_fixes_generators (F := L) γ t (fun c => by
      rw [IsScalarTower.algebraMap_apply L Q F, o]; exact congrArg _ (σ.commutes c)) b c.1 (ht ▸ c.2) }
  obtain ⟨q, hq⟩ := H s σ c (fun y => (o y).symm) r
  exact ⟨q, fun u v w => hq (ρ u) (ρ v) (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => (hρ v _).trans ((w z).trans (congrArg γ (hρ u z).symm))))⟩
theorem k0_of : K0 := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 _ ι Y
  obtain ⟨N, κ, cl, sub, op, ker, cj, k₀, fd, cm⟩ := Y.lc
  obtain ⟨F, _, _, _, M, C, h, B, mc, fB, bM, lo⟩ := k0_cm cm
  obtain ⟨x, rfl, ku, xd⟩ := k0_geo p2 Y.T mc
  refine ⟨F, _, _, ‹_›, x, h, ⟨C, mc⟩, ku, ?_, xd⟩
  let H : Subgroup (padicAbsGaloisGroup p) := N.map (MonoidHom.snd E (padicAbsGaloisGroup p))
  have oH : IsOpen (H : Set (padicAbsGaloisGroup p)) := op
  have fx : (fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen oH⟩
  have f0 : FiniteDimensional ℚ_[p] (fixedField H) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [fx]; exact oH)
  choose! R fR hR using fun z (m : z ∈ B) => AbsoluteGenusZero.exists_finite_constants_fixing_mem_adjoin (bM m)
  obtain ⟨k, fk, l0, l1, mR⟩ : ∃ k : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] k ∧ k₀ ≤ k ∧ fixedField H ≤ k ∧ (⋃ z ∈ B, R z) ⊆ k := by
    have : Finite ↥(⋃ z ∈ B, R z) := fB.biUnion fR
    have := finiteDimensional_adjoin (K := ℚ_[p]) (S := ⋃ z ∈ B, R z) fun x _ => Algebra.IsIntegral.isIntegral x
    have := finiteDimensional_sup k₀ (fixedField H)
    exact ⟨(k₀ ⊔ fixedField H) ⊔ adjoin _ _, finiteDimensional_sup _ _, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, (subset_adjoin _ _).trans (show adjoin _ _ ≤ _ from le_sup_right)⟩
  have : Algebra.IsAlgebraic (PadicAlgCl p)⟮x⟯ F := mc.1.2.2.2.1
  have := AbsoluteGenusZero.isAlgebraic_adjoin_simple_of_le_adjoin (k := k) (PadicAlgCl p)⟮x⟯ x le_rfl
  have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have inj := (algebraMap (PadicAlgCl p) F).injective
  have fk' : ∀ (γ : F ≃ₐ[k⟮x⟯] F), ∀ y ∈ k, γ (algebraMap (PadicAlgCl p) F y) = algebraMap (PadicAlgCl p) F y := fun γ y m => (γ.restrictScalars k).commutes ⟨y, m⟩
  have fx' : ∀ γ : F ≃ₐ[k⟮x⟯] F, γ x = x := fun γ => γ.commutes ⟨x, mem_adjoin_simple_self k x⟩
  choose π og using show ∀ γ : F ≃ₐ[k⟮x⟯] F, ∃ σ : padicAbsGaloisGroup p, ∀ c, γ (algebraMap (PadicAlgCl p) F c) = algebraMap (PadicAlgCl p) F (σ c) from fun γ => by
    obtain ⟨τ, e⟩ := AbsoluteGenusZero.f0_res (K := k) (algebraMap (PadicAlgCl p) F) γ.toRingEquiv fun a => fk' γ a.1 a.2
    exact ⟨τ.restrictScalars ℚ_[p], fun c => (e c).symm⟩
  have pk : ∀ γ, ∀ y ∈ k, π γ y = y := fun γ y m => inj ((og γ y).symm.trans (fk' γ y m))
  have hγ : ∀ γ : F ≃ₐ[k⟮x⟯] F, ∀ z, γ.toRingEquiv z ∈ (PadicAlgCl p)⟮x⟯ ↔ z ∈ (PadicAlgCl p)⟮x⟯ := fun γ => (xd γ.toRingEquiv (π γ).toRingEquiv (fx' γ) (og γ)).choose_spec.1.1
  have ap : ∀ γ s z, (AbsoluteGenusZero.conjByStabilizingAut _ (hγ γ) s).1 (γ.toRingEquiv z) = γ.toRingEquiv (s.1 z) := fun γ s z => by rw [AbsoluteGenusZero.conjGeometric_apply, RingEquiv.symm_apply_apply]
  choose f f1 f2 using show ∀ γ : F ≃ₐ[k⟮x⟯] F, ∃ z : N, z.1.2 = π γ ∧ ∀ s, X.j (Y.i (h (AbsoluteGenusZero.conjByStabilizingAut _ (hγ γ) s))) = z.1.1 * X.j (Y.i (h s)) * z.1.1⁻¹ from fun γ => by
    obtain ⟨z, m, e⟩ : π γ ∈ H := by
      rw [← fx]
      exact fun y => pk γ y.1 (l1 y.2)
    replace e : z.2 = π γ := e
    obtain ⟨q, hq⟩ := lo γ.toRingEquiv { (π γ).toRingEquiv with commutes' := fun a => pk γ a.1 (l0 a.2) } (κ ⟨z, m⟩) (og γ)
      (fun y o => hR y o (γ.toRingEquiv : F →+* F) (fun c i => fk' γ c (mR (Set.mem_biUnion o i))) (fx' γ)) ⟨⟨z, m⟩, trivial, funext fun y => DFunLike.congr_fun e.symm y, rfl⟩
    refine ⟨⟨(X.j (Y.i q), 1) * z, N.mul_mem ((ker _).2 ⟨q, rfl⟩).1 m⟩, (one_mul _).trans e, fun s => ?_⟩
    rw [hq s _ (ap γ s), map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, cj]
    simp only [Prod.fst_mul, mul_inv_rev, mul_assoc]
  have : CompactSpace N := isCompact_iff_compactSpace.1 cl.isCompact
  have emb : IsEmbedding fun z : N => (z.1.2, fun d => z.1.1 * X.j (Y.i d) * z.1.1⁻¹) := by
    refine (Continuous.isClosedEmbedding (by fun_prop) fun a b e => ?_).isEmbedding
    obtain ⟨u, v⟩ := Prod.mk.inj e
    obtain ⟨d, w⟩ := (ker (a.1⁻¹ * b.1)).1 ⟨(a⁻¹ * b).2, inv_mul_eq_one.2 u⟩
    have w1 : a.1.1⁻¹ * b.1.1 = X.j (Y.i d) := congrArg Prod.fst w
    have : d = 1 := AbsoluteGenusZero.em_centre AbsoluteGenusZero.layersGenusZero_holds (AbsoluteGenusZero.layerTowerIntersection_of_layersGenusZero AbsoluteGenusZero.layersGenusZero_holds AbsoluteGenusZero.tj_holds₂) (n := 0) Y.T fun q => Y.inj (X.inj (by
      have v' : a.1.1 * X.j (Y.i q) * a.1.1⁻¹ = b.1.1 * X.j (Y.i q) * b.1.1⁻¹ := congrFun v q
      rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, ← w1, mul_inv_rev, inv_inv, mul_assoc a.1.1⁻¹, mul_assoc a.1.1⁻¹, ← mul_assoc (b.1.1 * _), ← v']; group))
    rw [this, map_one, map_one] at w
    exact Subtype.ext (inv_mul_eq_one.1 w)
  have mul : ∀ a b, f (a * b) = f a * f b := fun a b => emb.injective <| Prod.ext
    (AlgEquiv.ext fun y => inj <| by
      show algebraMap _ F ((f (a * b)).1.2 y) = algebraMap _ F ((f a).1.2 ((f b).1.2 y))
      rw [f1, f1, f1, ← og, ← og, ← og]; rfl)
    (funext fun q => by
      obtain ⟨s, rfl⟩ := mc.2.2.1 q
      show (f (a * b)).1.1 * X.j (Y.i (h s)) * (f (a * b)).1.1⁻¹ = (f a).1.1 * (f b).1.1 * X.j (Y.i (h s)) * ((f a).1.1 * (f b).1.1)⁻¹
      rw [← f2, show AbsoluteGenusZero.conjByStabilizingAut _ (hγ (a * b)) s = AbsoluteGenusZero.conjByStabilizingAut _ (hγ a) (AbsoluteGenusZero.conjByStabilizingAut _ (hγ b) s) from rfl, f2, f2]
      simp only [mul_inv_rev, mul_assoc])
  have fc : Continuous f := by
    refine emb.continuous_iff.2 (Continuous.prodMk ?_ (continuous_pi fun q => ?_))
    · simp only [f1]
      exact AbsoluteGenusZero.continuous_to_galoisGroup_of_eventually_eq _ fun t z => (AbsoluteGenusZero.eventually_algEquiv_apply_eq₂ t (algebraMap _ F z)).mono fun γ e => inj ((og γ z).symm.trans (e.trans (og t z)))
    · obtain ⟨s, rfl⟩ := mc.2.2.1 q
      have : Continuous fun γ => AbsoluteGenusZero.conjByStabilizingAut _ (hγ γ) s := by
        refine Continuous.subtype_mk (AbsoluteGenusZero.continuous_to_galoisGroup_of_eventually_eq (fun γ => (AbsoluteGenusZero.conjByStabilizingAut _ (hγ γ) s).1) fun t z => ?_) _
        filter_upwards [AbsoluteGenusZero.eventually_algEquiv_apply_eq₂ t (t.symm z), AbsoluteGenusZero.eventually_algEquiv_apply_eq₂ t (s.1 (t.symm z))] with γ a b
        have : γ.symm z = t.symm z := by rw [AlgEquiv.symm_apply_eq, a, t.apply_symm_apply]
        show γ (s.1 (γ.symm z)) = t (s.1 (t.symm z))
        rw [this, b]
      exact (X.j.continuous.comp (Y.i.continuous.comp (mc.2.1.comp this))).congr fun γ => f2 γ s
  exact ⟨k, MonoidHom.mk' (fun γ => (f γ).1.1) fun a b => by rw [mul]; rfl, fk, continuous_fst.comp (continuous_subtype_val.comp fc),
    fun γ => ⟨⟨(π γ).toRingEquiv, og γ, fun y => (sub (f γ).2 y).trans (by rw [f1]; rfl)⟩, fun s => ⟨_, ap γ s, f2 γ s⟩⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
