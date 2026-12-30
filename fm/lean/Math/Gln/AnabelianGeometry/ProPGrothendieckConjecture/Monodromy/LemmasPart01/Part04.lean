import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.A
open Filter Topology Module Matrix AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.IR
theorem hs_a {C H Γ n : Type} [Field C] [IsAlgClosed C] [AddCommGroup H] [Module C H] [Monoid Γ] [Fintype n] [DecidableEq n] {b : Basis n C H} {R : Γ → End C H} {ρ : Γ → Matrix n n C} (h : ∀ e, ρ e = ((R e).toMatrix b b)ᵀ) (R1 : R 1 = 1)
    (Rm : ∀ e e', R (e * e') = R e' * R e) {S : Submodule C H} (sr : ∀ e, ∀ l ∈ S, R e l ∈ S) (sm : ∀ W ≤ S, (∀ e, ∀ v ∈ W, R e v ∈ W) → W = ⊥ ∨ W = S) :
    ∃ (m : ℕ) (σ : Γ →* Matrix (Fin m) (Fin m) C), Submodule.span C (Set.range σ) = ⊤ ∧ MatrixEntrySpan σ ≤ MatrixEntrySpan ρ ^ 1 ∧ ∀ l ∈ S, ∀ φ : Dual C H, (φ <| R · l) ∈ MatrixEntrySpan σ := by
  replace R1 : (R 1).restrict (sr 1) = 1 := by ext; simp [R1]
  replace Rm e e' : (R (e * e')).restrict (sr _) = (R e').restrict (sr _) * (R e).restrict (sr _) := by ext; simp [Rm]
  have := b.finiteDimensional_of_finite
  let Θ := (LinearMap.toMatrix (finBasis C S) (finBasis C S)).trans (transposeLinearEquiv _ _ C _)
  obtain ⟨Φ, hΦ⟩ := exists_linear_extension_restrict S
  refine ⟨_, ⟨⟨fun e => Θ ((R e).restrict (sr e)), (congrArg Θ R1).trans (by simp [Θ])⟩, fun e e' => (congrArg Θ (Rm e e')).trans (by simp [Θ, LinearMap.toMatrix_mul])⟩, ?_, Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (pow_one (MatrixEntrySpan ρ)).ge ?_), fun l m φ => ?_⟩
  · have := congrArg (Submodule.map Θ.toLinearMap) (span_eq_top_of_irreducible_monoid (S := Set.range fun e => (R e).restrict (sr e)) ⟨1, R1⟩ (by rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩; exact ⟨_, Rm e' e⟩) fun W h =>
      (sm (W.map S.subtype) (Submodule.map_subtype_le ..) (by rintro e _ ⟨v, m, rfl⟩; exact ⟨_, h _ ⟨e, rfl⟩ v m, rfl⟩)).imp (fun o => Submodule.map_injective_of_injective S.injective_subtype (by simpa)) fun o => Submodule.map_injective_of_injective S.injective_subtype (by simpa))
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this
  · convert linear_comp_mem_matrixCoeff ρ (entryLinearMap _ _ i.1 i.2 ∘ₗ Θ.toLinearMap ∘ₗ Φ ∘ₗ (toLin b b).toLinearMap ∘ₗ (transposeLinearEquiv ..).toLinearMap) using 2 with e
    simp [h, ← hΦ]
  convert linear_comp_mem_matrixCoeff _ (φ ∘ₗ S.subtype ∘ₗ LinearMap.applyₗ ⟨l, m⟩ ∘ₗ Θ.symm.toLinearMap) using 2 with e
  simp
set_option maxHeartbeats 600000 in
theorem hs_holds : B.HS := by
  intro p hp K κ P E _ _ _ _ _ _ _ _ _ _ _ j π p2 x sp sq α hα ι N U hN ψ lc si c m
  let O : OpenSubgroup P := ⟨ψ.ker.map U.toSubgroup.subtype, U.isOpen.isOpenMap_subtype_val _ (lc.isOpen_fiber 1)⟩
  obtain ⟨Δ, _, _, _, f, st, n, b, ρ, R, cf, fo, hR, ht⟩ := layer_matrices_simple_entries_weights x hα p2 sp sq O
  have cα := (continuous_action_uncurry₃ x hα).comp (cf.prodMap continuous_id)
  obtain ⟨V, hV⟩ := HyperbolicCurves.exists_openSubgroup_of_eventually_nhds_one₂ (eventually_act_mul_inv_mem_openSubgroup (α := α.comp f) cα O)
  have le := Subgroup.map_subtype_le ψ.ker
  have mo (y : U.toSubgroup) : y.1 ∈ O ↔ ψ y = 1 := Subgroup.mem_map_iff_mem Subtype.val_injective
  let k (e : V.toSubgroup) : U.toSubgroup →* U.toSubgroup := ((α (f e)).toMonoidHom.comp U.toSubgroup.subtype).codRestrict _ fun y => (mul_mem_cancel_right (inv_mem y.2)).1 (le (hV e e.2 y))
  have kψ e y : ψ (k e y) = ψ y := by simpa [mul_inv_eq_one₀ ((Group.isUnit y).map ψ).ne_zero] using (mo (k e y * y⁻¹)).1 (hV e e.2 y)
  have kz e c (m : c ∈ ContinuousTwistedCocycles ψ) : c ∘ k e ∈ ContinuousTwistedCocycles ψ := mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp ((cα.comp ((Continuous.prodMk_right e.1).comp continuous_subtype_val)).subtype_mk _), fun y z => by simp [(mem_continuousTwistedCocycles_iff₂.1 m).2, kψ]⟩
  let r : ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] additiveMapsSubmodule p (∅ : Set O) := (LinearMap.funLeft _ _ (Subgroup.inclusion le)).restrict fun c m => ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp (continuous_inclusion le), fun y z => ((mem_continuousTwistedCocycles_iff₂.1 m).2 ⟨y, le y.2⟩ ⟨z, le z.2⟩).trans (by rw [(mo _).1 y.2, one_mul]; rfl), nofun⟩
  have rk (e : V.toSubgroup) c : r ⟨_, kz e c.1 c.2⟩ = R e (r c) := Subtype.ext (funext fun y => ((hR e).1 (r c) y).symm)
  have sr (e : V.toSubgroup) : ∀ l ∈ r.range, R e l ∈ r.range := by rintro _ ⟨c, rfl⟩; exact ⟨_, rk e c⟩
  have R1 : R (1 : V.toSubgroup) = 1 := by ext l y; simp [(hR _).1]
  have Rm (e e' : V.toSubgroup) : R (e * e').1 = R e' * R e := by ext l y; simp [(hR _).1]
  have sm (W) (l : W ≤ r.range) (h : ∀ e : V.toSubgroup, ∀ v ∈ W, R e v ∈ W) : W = ⊥ ∨ W = r.range := by
    have b0 (c : ContinuousTwistedCocycles ψ) (o : c.1 ∈ TwistedCoboundaries ψ) : r c = 0 := let ⟨a, o⟩ := Submodule.mem_span_singleton.1 o; Subtype.ext (funext fun y => (congrFun o ⟨y, le y.2⟩).symm.trans (by simp [(mo ⟨y, le y.2⟩).1 y.2]))
    refine (si ⟨V.toSubgroup.map f, fo _ V.isOpen⟩ ((W.comap r).map (ContinuousTwistedCocycles ψ).subtype) (fun c o => ⟨⟨c, Submodule.span_le.2 (Set.singleton_subset_iff.2 (mem_continuousTwistedCocycles_iff₂.2 ⟨lc.continuous.sub continuous_const, fun _ _ => by simp [mul_sub]⟩)) o⟩,
      (congrArg (· ∈ W) (b0 _ o)).mpr W.zero_mem, rfl⟩) (Submodule.map_subtype_le ..) ?_).imp (fun o => bot_unique fun v m => (l m).elim fun c e => e.symm.trans (b0 c (o.le ⟨c, (congrArg (· ∈ W) e).mpr m, rfl⟩)))
      fun o => l.antisymm (Set.range_subset_iff.2 fun c => (o.ge c.2).elim fun _ w => (congrArg (r · ∈ W) (Subtype.ext w.2)).mp w.1)
    rintro _ ⟨e, o, rfl⟩ k' w _ ⟨c, m, rfl⟩
    obtain rfl : k' = k ⟨e, o⟩ := funext fun y => Subtype.ext (w y).1
    exact ⟨⟨_, kz _ _ c.2⟩, (congrArg (· ∈ W) (rk ⟨e, o⟩ c)).mpr (h _ _ m), rfl⟩
  obtain ⟨d, σ, s1, s2, s3⟩ := hs_a (fun e : V.toSubgroup => (hR e).2) R1 Rm sr sm
  by_cases! z : ∀ u : ψ.ker, c u = 0
  · exact (congrArg (· ∈ _) (funext z)).mpr (zero_mem _)
  obtain ⟨u, z⟩ := z
  let t (u : ψ.ker) : O := ⟨u, u, u.2, rfl⟩
  let Ψ : _ →ₗ[ℂ_[p]] V.toSubgroup → ℂ_[p] := .pi fun e => .proj (t u) ∘ₗ Submodule.subtype _ ∘ₗ R e
  have inj {a b} (m₁ : a ∈ r.range) (m₂ : b ∈ r.range) (o : Ψ a = Ψ b) : a = b := sub_eq_zero.1 (((sm (Ψ.ker ⊓ r.range) inf_le_right fun e v o => ⟨funext fun e' => (congrArg (fun X => (X v).1 (t u)) (Rm e e').symm).trans (congrFun o.1 (e * e')), sr e v o.2⟩).resolve_right
    fun o => z ((congrArg (fun X => (X (r ⟨c, m⟩)).1 (t u)) R1.symm).trans (congrFun (o.ge ⟨⟨c, m⟩, rfl⟩).1 1))).le ⟨LinearMap.sub_mem_ker_iff.2 o, sub_mem m₁ m₂⟩)
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  obtain ⟨L, l1, l2⟩ := exists_finite_extension_containing_values ψ (Submodule.fg_span lc.range_finite) fun e => Submodule.subset_span ⟨e, rfl⟩
  have tw (c : ContinuousTwistedCocycles ψ) : ∀ᶠ z : V.toSubgroup × padicAbsGaloisGroup p in 𝓝 1, ∃ c', (Ψ ∘ₗ r) c' = (fun e => z.2 • (Ψ ∘ₗ r) c (z.1⁻¹ * e)) ∧ ∀ y, c'.1 y = z.2 • c.1 (k z.1⁻¹ y) := (eventually_smul_eq_of_values_in_finite_extension l1 l2).mono fun z q => by
    obtain ⟨a, b⟩ := mem_continuousTwistedCocycles_iff₂.1 (kz z.1⁻¹ _ c.2)
    exact ⟨⟨fun y => z.2 • c.1 (k z.1⁻¹ y), mem_continuousTwistedCocycles_iff₂.2 ⟨(galoisExtendCompletion_continuous z.2).comp a, fun y w => (congrArg (z.2 • ·) (b y w)).trans ((smul_add z.2 ..).trans (congrArg _ ((smul_mul' z.2 ..).trans (congrArg (· * _) (q y)))))⟩⟩,
      funext fun e => ((hR e).1 _ (t u)).trans (congrArg (fun y : ℂ_[p] => z.2 • y) (.trans (congrArg c.1 (Subtype.ext (congrArg (· u.1.1) (map_mul (α.comp f) z.1.1⁻¹ e.1).symm))) ((hR (z.1⁻¹ * e).1).1 (r c) (t u)).symm)), fun _ => rfl⟩
  have fin {S : Submodule ℂ_[p] (ψ.ker → ℂ_[p])} (h : ∀ c, (Ψ ∘ₗ r) c ∈ FunctionsOfWeightAtMost ((π.comp f).comp V.toSubgroup.subtype) ι 1 → (fun u : ψ.ker => c.1 u) ∈ S) : (fun u : ψ.ker => c u) ∈ S := by
    obtain ⟨l, o, q⟩ := (Submodule.span_le (p := (S.comap (LinearMap.funLeft _ _ Subtype.val ∘ₗ (ContinuousTwistedCocycles ψ).subtype)).map (Ψ ∘ₗ r))).2 (by rintro _ ⟨q, l, rfl⟩; exact ⟨l, h l q, rfl⟩) (mem_span_weightAtMost_inter (W := (Ψ ∘ₗ r).range)
      (by rintro _ ⟨l, rfl⟩; exact (tw l).mono fun z => .imp fun _ => And.left) ⟨⟨c, m⟩, rfl⟩ (ht ι _ 1 _ σ s1 s2 (s3 _ ⟨⟨c, m⟩, rfl⟩ (.proj (t u) ∘ₗ Submodule.subtype _))))
    exact (congrArg (fun l : additiveMapsSubmodule p (∅ : Set O) => (fun u => l.1 (t u)) ∈ S) (inj ⟨_, rfl⟩ ⟨_, rfl⟩ q)).mp o
  refine fin fun l ⟨i, q⟩ => Submodule.subset_span ⟨(mem_continuousTwistedCocycles_iff₂.1 l.2).1.comp continuous_subtype_val, fun a b => (r l).2.2.1 (t a) (t b), i, i.2, mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
    ((show Prod.map (f ∘ Subtype.val) id (1 : V.toSubgroup × padicAbsGaloisGroup p) = (1 : N).1 from Prod.ext f.map_one rfl) ▸ ((fo.comp V.isOpen.isOpenMap_subtype_val).prodMap .id).image_mem_nhds ((eventually_inf_principal.1 q).and (tw l)) :)) ?_⟩
  rintro ⟨_, o⟩ ⟨z, ⟨q, l', a, b⟩, rfl⟩ v w e
  exact ((inv_smul_eq_iff₀ (pow_ne_zero _ ((padicCyclotomicChar z.2).isUnit.map (zC p)).ne_zero)).1 ((congrArg (·.1 (t w)) (inj ⟨_, rfl⟩ ⟨_, rfl⟩ (a.trans ((q (hN.le o)).trans (map_smul (Ψ ∘ₗ r) ..).symm)))).symm.trans (b w))).trans
    (congrArg (_ * z.2 • l.1 ·) (Subtype.ext ((congrArg (α (f z.1⁻¹)) e).trans (by simp))))
end ProPGrothendieck.MonodromyTensorLemmas.A
