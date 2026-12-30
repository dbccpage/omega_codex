import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Duality
import Gln.Functoriality.Statements.RealGroups.StandardModules.Radical
import Gln.Functoriality.Statements.RealGroups.StandardModules.BlockSwaps
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.OppositeUnipotent
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
section
open Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.LimitsOfGraphs
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W] [T2Space W]
theorem cont (F : Submodule ℂ V) [FiniteDimensional ℂ F] (L : V →ₗ[ℂ] W) {l : Filter ℝ} {x : ℝ → V} {y : V}
    (h : ∀ᶠ s in l, x s ∈ F) (hy : y ∈ F) (t : Tendsto x l (𝓝 y)) : Tendsto (fun s => L (x s)) l (𝓝 (L y)) := by
  have c : ContinuousOn L F := continuousOn_iff_continuous_domRestrict.2
    (LinearMap.continuous_of_finiteDimensional (L ∘ₗ F.subtype))
  exact (c y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t, h⟩)
theorem retr (F : Submodule ℂ V) : ∃ r : V →ₗ[ℂ] F, ∀ x : F, r x = x := by
  obtain ⟨r, h⟩ := F.subtype.exists_leftInverse_of_injective F.ker_subtype
  exact ⟨r, fun x => LinearMap.congr_fun h x⟩
theorem full (E : Submodule ℂ V) [FiniteDimensional ℂ E] (G : ℝ → Submodule ℂ V) {l : Filter ℝ}
    (h : ∀ y ∈ E, ∃ x : ℝ → V, (∀ᶠ s in l, x s ∈ E ∧ x s ∈ G s) ∧ Tendsto x l (𝓝 y)) : ∀ᶠ s in l, E ≤ G s := by
  classical
  obtain ⟨r, hr⟩ := retr E
  let b := Module.finBasis ℂ E
  choose x h1 h2 using fun j => h (b j).1 (b j).2
  have t : Tendsto (fun s => b.toMatrix fun j => r (x j s)) l (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have := cont E (b.coord i ∘ₗ r) ((h1 j).mono fun s a => a.1) (b j).2 (h2 j)
    simp only [LinearMap.comp_apply, hr, Module.Basis.coord_apply] at this
    rw [← b.toMatrix_self]
    exact this
  have t2 : Tendsto (fun s => (b.toMatrix fun j => r (x j s)).det) l (𝓝 1) := by
    have := (continuous_id.matrix_det.tendsto (1 : Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ)).comp t
    rw [id, Matrix.det_one] at this
    exact this
  filter_upwards [t2.eventually_ne one_ne_zero, eventually_all.2 h1] with s a c y hy
  have sp := ((b.is_basis_iff_det (v := fun j => r (x j s))).2 (by rw [Module.Basis.det_apply]; exact a.isUnit)).2
  have : (⊤ : Submodule ℂ E) ≤ (G s).comap E.subtype := by
    rw [← sp, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have := hr ⟨_, (c j).1⟩
    simp only at this
    show (r (x j s)).1 ∈ G s
    rw [this]; exact (c j).2
  exact this (Submodule.mem_top (x := ⟨y, hy⟩))
theorem exists_rescaled_ultrafilter_limit_ne_zero (U : Submodule ℂ V) [FiniteDimensional ℂ U] (𝒰 : Ultrafilter ℝ) {w : ℝ → V} (h : ∀ᶠ s in 𝒰, w s ∈ U ∧ w s ≠ 0) :
    ∃ (c : ℝ → ℂ) (y : V), y ∈ U ∧ y ≠ 0 ∧ Tendsto (fun s => c s • w s) 𝒰 (𝓝 y) := by
  obtain ⟨r, hr⟩ := retr U
  let e := (Module.finBasis ℂ U).equivFun
  let z (s) := ((‖e (r (w s))‖⁻¹ : ℝ) : ℂ) • e (r (w s))
  have m : ∀ᶠ s in 𝒰, z s ∈ Metric.sphere (0 : Fin (Module.finrank ℂ U) → ℂ) 1 := h.mono fun s a => by
    have : e (r (w s)) ≠ 0 := fun q => a.2 (congrArg Subtype.val ((hr ⟨_, a.1⟩).symm.trans (e.map_eq_zero_iff.1 q)))
    simp [z, norm_smul, this]
  obtain ⟨p, hp, t⟩ := (isCompact_sphere (0 : Fin (Module.finrank ℂ U) → ℂ) 1).ultrafilter_le_nhds (𝒰.map z)
    (le_principal_iff.2 m)
  refine ⟨fun s => ((‖e (r (w s))‖⁻¹ : ℝ) : ℂ), (e.symm p).1, (e.symm p).2, fun q => ?_, ?_⟩
  · have : p = 0 := e.symm.map_eq_zero_iff.1 (Subtype.ext q)
    simp [this] at hp
  · have := ((LinearMap.continuous_of_finiteDimensional (U.subtype ∘ₗ e.symm.toLinearMap)).tendsto p).comp
      (show Tendsto z 𝒰 (𝓝 p) from t)
    refine this.congr' (h.mono fun s a => ?_)
    have := hr ⟨_, a.1⟩
    simp only at this
    simp [z, this]
def Gam (Q' Q : Submodule ℂ V) (l : Filter ℝ) (a : ℝ → V →ₗ[ℂ] V) : Submodule ℂ (V × V) where
  carrier := {p | ∃ F' ≤ Q', ∃ F ≤ Q, FiniteDimensional ℂ F' ∧ FiniteDimensional ℂ F ∧ p.1 ∈ F' ∧ p.2 ∈ F ∧ ∃ x : ℝ → V,
    (∀ᶠ s in l, x s ∈ F' ∧ a s (x s) ∈ F) ∧ Tendsto x l (𝓝 p.1) ∧ Tendsto (fun s => a s (x s)) l (𝓝 p.2)}
  zero_mem' := ⟨⊥, bot_le, ⊥, bot_le, inferInstance, inferInstance, rfl, rfl, 0, by simp, tendsto_const_nhds,
    by simpa using tendsto_const_nhds⟩
  add_mem' := by
    rintro p q ⟨F', a1, F, a2, a3, a4, a5, a6, x, a7, a8, a9⟩ ⟨G', b1, G, b2, b3, b4, b5, b6, y, b7, b8, b9⟩
    refine ⟨F' ⊔ G', sup_le a1 b1, F ⊔ G, sup_le a2 b2, inferInstance, inferInstance, Submodule.add_mem_sup a5 b5,
      Submodule.add_mem_sup a6 b6, x + y, (a7.and b7).mono fun s c => ⟨Submodule.add_mem_sup c.1.1 c.2.1, ?_⟩, a8.add b8, ?_⟩
    · rw [Pi.add_apply, map_add]; exact Submodule.add_mem_sup c.1.2 c.2.2
    · simpa only [Pi.add_apply, map_add, Prod.snd_add] using a9.add b9
  smul_mem' := by
    rintro c p ⟨F', a1, F, a2, a3, a4, a5, a6, x, a7, a8, a9⟩
    refine ⟨F', a1, F, a2, a3, a4, F'.smul_mem c a5, F.smul_mem c a6, c • x,
      a7.mono fun s d => ⟨F'.smul_mem c d.1, ?_⟩, a8.const_smul c, ?_⟩
    · rw [Pi.smul_apply, map_smul]; exact F.smul_mem c d.2
    · simpa only [Pi.smul_apply, map_smul, Prod.smul_snd] using a9.const_smul c
variable {Q' Q : Submodule ℂ V} {l : Filter ℝ} {a : ℝ → V →ₗ[ℂ] V}
theorem gam_mem {p} (h : p ∈ Gam Q' Q l a) : p.1 ∈ Q' ∧ p.2 ∈ Q :=
  let ⟨_, a1, _, a2, _, _, a5, a6, _⟩ := h; ⟨a1 a5, a2 a6⟩
theorem aff (F : Submodule ℂ V) [FiniteDimensional ℂ F] (D M : V →ₗ[ℂ] V) {x : ℝ → V} {y : V} (h0 : Tendsto (fun s : ℝ => (s : ℂ)) l (𝓝 0))
    (h : ∀ᶠ s in l, x s ∈ F) (hy : y ∈ F) (t : Tendsto x l (𝓝 y)) : Tendsto (fun s => D (x s) + (s : ℂ) • M (x s)) l (𝓝 (D y)) := by
  simpa using (cont F D h hy t).add (h0.smul (cont F M h hy t))
theorem gam_op (h0 : Tendsto (fun s : ℝ => (s : ℂ)) l (𝓝 0)) (D' M' D M : V →ₗ[ℂ] V) (s' : ∀ v ∈ Q', D' v ∈ Q' ∧ M' v ∈ Q')
    (st : ∀ v ∈ Q, D v ∈ Q ∧ M v ∈ Q)
    (ha : ∀ᶠ s : ℝ in l, ∀ v ∈ Q', a s (D' v + (s : ℂ) • M' v) = D (a s v) + (s : ℂ) • M (a s v)) {p} (h : p ∈ Gam Q' Q l a) :
    (D' p.1, D p.2) ∈ Gam Q' Q l a := by
  obtain ⟨F', a1, F, a2, a3, a4, a5, a6, x, a7, a8, a9⟩ := h
  refine ⟨F'.map D' ⊔ F'.map M', sup_le (by rintro _ ⟨v, b, rfl⟩; exact (s' v (a1 b)).1) (by rintro _ ⟨v, b, rfl⟩; exact (s' v (a1 b)).2),
    F.map D ⊔ F.map M, sup_le (by rintro _ ⟨v, b, rfl⟩; exact (st v (a2 b)).1) (by rintro _ ⟨v, b, rfl⟩; exact (st v (a2 b)).2),
    inferInstance, inferInstance, Submodule.mem_sup_left ⟨_, a5, rfl⟩, Submodule.mem_sup_left ⟨_, a6, rfl⟩,
    fun s => D' (x s) + (s : ℂ) • M' (x s), (a7.and ha).mono fun s c => ⟨Submodule.add_mem_sup ⟨_, c.1.1, rfl⟩
      (Submodule.smul_mem _ _ ⟨_, c.1.1, rfl⟩), ?_⟩, aff F' D' M' h0 (a7.mono fun _ c => c.1) a5 a8, ?_⟩
  · rw [c.2 _ (a1 c.1.1)]; exact Submodule.add_mem_sup ⟨_, c.1.2, rfl⟩ (Submodule.smul_mem _ _ ⟨_, c.1.2, rfl⟩)
  · exact (aff F D M h0 (a7.mono fun _ c => c.2) a6 a9).congr' ((a7.and ha).mono fun s c => (c.2 _ (a1 c.1.1)).symm)
theorem gam_ne [l.NeBot] {U' U : Submodule ℂ V} [FiniteDimensional ℂ U'] [FiniteDimensional ℂ U] (π' π : V →ₗ[ℂ] V)
    (p1 : ∀ v ∈ Q', π' v ∈ U') (p2 : ∀ v ∈ U', π' v = v) (p3 : ∀ v ∈ Q, π v ∈ U) (p4 : ∀ v ∈ U, π v = v)
    (ha : ∀ᶠ s : ℝ in l, ∀ v ∈ Q', π (a s v) = a s (π' v)) {w} (hw : w ∈ U) (w0 : w ≠ 0) (h : U'.prod U ≤ Gam Q' Q l a) : False := by
  have : FiniteDimensional ℂ (U'.prod U) := by rw [LinearMap.prod_eq_sup_map]; infer_instance
  obtain ⟨s, hs⟩ := (full (l := l) (U'.prod U) (fun s => (a s).graph) fun y hy => by
    obtain ⟨F', a1, F, a2, a3, a4, a5, a6, x, a7, a8, a9⟩ := h hy
    refine ⟨fun s => (π' (x s), π (a s (x s))), (a7.and ha).mono fun s c =>
      ⟨⟨p1 _ (a1 c.1.1), p3 _ (a2 c.1.2)⟩, c.2 _ (a1 c.1.1)⟩, ?_⟩
    have b1 := cont F' π' (a7.mono fun _ c => c.1) a5 a8
    have b2 := cont F π (a7.mono fun _ c => c.2) a6 a9
    rw [p2 _ hy.1] at b1; rw [p4 _ hy.2] at b2
    exact b1.prodMk_nhds b2).exists
  have := hs (show ((0 : V), w) ∈ U'.prod U from ⟨zero_mem _, hw⟩)
  exact w0 (by simpa using this)
theorem lim (𝒰 : Ultrafilter ℝ) (h0 : Tendsto (fun s : ℝ => (s : ℂ)) 𝒰 (𝓝 0)) {ι : Type} (D M' M : ι → V →ₗ[ℂ] V)
    (s' : ∀ i, ∀ v ∈ Q', D i v ∈ Q' ∧ M' i v ∈ Q') (st : ∀ i, ∀ v ∈ Q, D i v ∈ Q ∧ M i v ∈ Q)
    (i' : ∀ N ≤ Q', (∀ i, ∀ v ∈ N, D i v ∈ N) → N = ⊥ ∨ N = Q') (ir : ∀ N ≤ Q, (∀ i, ∀ v ∈ N, D i v ∈ N) → N = ⊥ ∨ N = Q)
    {U' U : Submodule ℂ V} [FiniteDimensional ℂ U'] [FiniteDimensional ℂ U] (le' : U' ≤ Q') (le : U ≤ Q) (π' π : V →ₗ[ℂ] V)
    (p1 : ∀ v ∈ Q', π' v ∈ U') (p2 : ∀ v ∈ U', π' v = v) (p3 : ∀ v ∈ Q, π v ∈ U) (p4 : ∀ v ∈ U, π v = v)
    (ha : ∀ᶠ s : ℝ in 𝒰, ∀ v ∈ Q', a s v ∈ Q ∧ (a s v = 0 → v = 0) ∧ π (a s v) = a s (π' v) ∧
      ∀ i, a s (D i v + (s : ℂ) • M' i v) = D i (a s v) + (s : ℂ) • M i (a s v)) {v} (hv : v ∈ U') (v0 : v ≠ 0) :
    ∃ A : V →ₗ[ℂ] V, (∀ v ∈ Q', A v ∈ Q ∧ ∀ i, A (D i v) = D i (A v)) ∧ ∀ w ∈ Q, ∃ v ∈ Q', A v = w := by
  have aU : ∀ᶠ s : ℝ in 𝒰, a s v ∈ U ∧ a s v ≠ 0 := ha.mono fun s c => ⟨by
    have := (c v (le' hv)).2.2.1
    rw [p2 v hv] at this
    exact this ▸ p3 _ (c v (le' hv)).1, fun e => v0 ((c v (le' hv)).2.1 e)⟩
  obtain ⟨c, w, hw, w0, t⟩ := exists_rescaled_ultrafilter_limit_ne_zero U 𝒰 aU
  let Γ := Gam Q' Q 𝒰 fun s => c s • a s
  have m0 : (v, w) ∈ Γ := ⟨U', le', U, le, inferInstance, inferInstance, hv, hw, fun _ => v,
    aU.mono fun s e => ⟨hv, U.smul_mem _ e.1⟩, tendsto_const_nhds, t⟩
  have op (i) {p} (h : p ∈ Γ) : (D i p.1, D i p.2) ∈ Γ := gam_op h0 (D i) (M' i) (D i) (M i) (s' i) (st i)
    (ha.mono fun s e v hv => by
      simp only [LinearMap.smul_apply, (e v hv).2.2.2 i, map_smul, smul_add, smul_comm (c s) (s : ℂ)]) h
  have z : ∀ y, ((0 : V), y) ∈ Γ → y = 0 := by
    rcases ir (Γ.comap (LinearMap.inr ℂ V V)) (fun y h => (gam_mem h).2) (fun i y h => by simpa using op i h) with e | e
    · intro y h
      exact (Submodule.eq_bot_iff _).1 e y h
    exfalso
    have b (y) (hy : y ∈ Q) : ((0 : V), y) ∈ Γ := show y ∈ Γ.comap (LinearMap.inr ℂ V V) from e ▸ hy
    rcases i' (Γ.comap (LinearMap.inl ℂ V V)) (fun y h => (gam_mem h).1) (fun i y h => by simpa using op i h) with e' | e'
    · exact v0 ((Submodule.eq_bot_iff _).1 e' v (by simpa using Γ.sub_mem m0 (b w (le hw))))
    have b' (y) (hy : y ∈ Q') : (y, (0 : V)) ∈ Γ := show y ∈ Γ.comap (LinearMap.inl ℂ V V) from e' ▸ hy
    refine gam_ne (Q' := Q') (Q := Q) (l := 𝒰) (a := fun s => c s • a s) π' π p1 p2 p3 p4 (ha.mono fun s e v hv => by
      simp only [LinearMap.smul_apply, map_smul, (e v hv).2.2.1]) hw w0 fun y hy => ?_
    simpa using Γ.add_mem (b' _ (le' hy.1)) (b _ (le hy.2))
  obtain ⟨g, hg⟩ := (LinearMap.fst ℂ V V ∘ₗ Γ.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun p e => by
    have e1 : p.1.1 = 0 := e
    exact Subtype.ext (Prod.ext e1 (z _ (e1 ▸ p.2))))
  have A (p) (h : p ∈ Γ) : (LinearMap.snd ℂ V V ∘ₗ Γ.subtype ∘ₗ g) p.1 = p.2 :=
    congrArg (fun x : Γ => x.1.2) (LinearMap.congr_fun hg ⟨p, h⟩)
  have d1 : Γ.map (LinearMap.fst ℂ V V) = Q' := (i' _ (by rintro _ ⟨p, h, rfl⟩; exact (gam_mem h).1)
    (by rintro i _ ⟨p, h, rfl⟩; exact ⟨_, op i h, rfl⟩)).resolve_left fun e => v0 ((Submodule.eq_bot_iff _).1 e v ⟨_, m0, rfl⟩)
  have d2 : Γ.map (LinearMap.snd ℂ V V) = Q := (ir _ (by rintro _ ⟨p, h, rfl⟩; exact (gam_mem h).2)
    (by rintro i _ ⟨p, h, rfl⟩; exact ⟨_, op i h, rfl⟩)).resolve_left fun e => w0 ((Submodule.eq_bot_iff _).1 e w ⟨_, m0, rfl⟩)
  refine ⟨LinearMap.snd ℂ V V ∘ₗ Γ.subtype ∘ₗ g, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨p, h, rfl⟩ := d1.ge hy
    rw [LinearMap.fst_apply, A p h]
    exact ⟨(gam_mem h).2, fun i => A _ (op i h)⟩
  · obtain ⟨p, h, rfl⟩ := d2.ge hy
    exact ⟨p.1, (gam_mem h).1, A p h⟩
end InducedModule.LimitsOfGraphs
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.LimitsOfGraphs
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
open AutomorphicRepComparison.InvariantPairing (IsCompactStable compactOrbitSpan orb_st mem_orb)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def CompactTypeSubmodule (T : Submodule ℂ (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ)) : Submodule ℂ (GLFunction n 𝕜) where
  carrier := {φ | ∀ (l : GLFunction n 𝕜 →ₗ[ℂ] ℂ), ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), (fun κ : UnitaryMaximalCompact 𝕜 (Fin n) => l (rtL (κ.1 * k) φ)) ∈ T}
  zero_mem' l k _ := by simp only [map_zero]; exact T.zero_mem
  add_mem' a b l k h := by simp only [map_add]; exact T.add_mem (a l k h) (b l k h)
  smul_mem' c _ a l k h := by simp only [map_smul]; exact T.smul_mem c (a l k h)
variable {T : Submodule ℂ (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ)}
theorem isCompactStable_compactTypeSubmodule : IsCompactStable (UnitaryMaximalCompact 𝕜 (Fin n)) (CompactTypeSubmodule T) := fun k hk φ h l k' hk' => by
  have := h l (k' * k) (mul_mem hk' hk)
  refine (show _ = _ from funext fun κ => congrArg l ?_) ▸ this
  show rt _ _ = rt _ (rt _ _)
  rw [← mul_assoc, Loc.rightTranslate_mul_eq]
theorem exists_mem_compactTypeSubmodule {φ : GLFunction n 𝕜} (h : IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) φ) : ∃ T : Submodule ℂ (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ), FiniteDimensional ℂ T ∧ φ ∈ CompactTypeSubmodule T := by
  let W := compactOrbitSpan (UnitaryMaximalCompact 𝕜 (Fin n)) φ
  have : FiniteDimensional ℂ W := h
  let ρ (κ : UnitaryMaximalCompact 𝕜 (Fin n)) : W →ₗ[ℂ] W := (rtL κ.1).restrict fun f hf => orb_st _ φ κ.1 κ.2 f hf
  refine ⟨LinearMap.range (LinearMap.pi fun κ => LinearMap.applyₗ (ρ κ) : ((W →ₗ[ℂ] W) →ₗ[ℂ] ℂ) →ₗ[ℂ] (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ)),
    inferInstance, fun l k hk => ⟨l ∘ₗ W.subtype ∘ₗ LinearMap.applyₗ ⟨rt k φ, orb_st _ φ k hk φ (mem_orb _ φ)⟩,
      funext fun κ => congrArg l (Loc.rightTranslate_mul_eq κ.1 k φ).symm⟩⟩
theorem finiteDimensional_inf_compactTypeSubmodule (χ : Fin n → 𝕜 → ℂ) {P : Submodule ℂ (GLFunction n 𝕜)} (le : P ≤ PrincipalSeriesSubmodule₂ χ) (hT : FiniteDimensional ℂ T) :
    FiniteDimensional ℂ (P ⊓ CompactTypeSubmodule T : Submodule ℂ _) := by
  obtain ⟨W, a, b⟩ := ArchimedeanSimplicity.exists_finiteDimensional_of_compactType₂ χ T hT
  refine Submodule.finiteDimensional_of_le (S₂ := W) fun φ h => b φ (le h.1) fun x => ?_
  have := h.2 (LinearMap.proj x) 1 (one_mem _)
  simp only [mul_one] at this
  exact this
def Eqk (C : Submodule ℂ (GLFunction n 𝕜)) (f : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜) : Prop :=
  ∀ φ ∈ C, ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), f (rt k φ) = rt k (f φ)
variable {C : Submodule ℂ (GLFunction n 𝕜)} {f : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜}
theorem map_mem_compactTypeSubmodule (e : Eqk C f) {φ} (h : φ ∈ C) (t : φ ∈ CompactTypeSubmodule T) : f φ ∈ CompactTypeSubmodule T := fun l k hk => by
  have := t (l ∘ₗ f) k hk
  exact (show _ = _ from funext fun κ : UnitaryMaximalCompact 𝕜 (Fin n) => congrArg l (e φ h _ (mul_mem κ.2 hk))) ▸ this
theorem mem_compactTypeSubmodule_of_map_mem (s : IsCompactStable (UnitaryMaximalCompact 𝕜 (Fin n)) C) (e : Eqk C f) (i : ∀ φ ∈ C, f φ = 0 → φ = 0) {φ} (h : φ ∈ C) (t : f φ ∈ CompactTypeSubmodule T) :
    φ ∈ CompactTypeSubmodule T := fun l k hk => by
  obtain ⟨g, hg⟩ := (f ∘ₗ C.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun p z => Subtype.ext (i _ p.2 z))
  have := t (l ∘ₗ C.subtype ∘ₗ g) k hk
  refine (show _ = _ from funext fun κ => congrArg l ?_) ▸ this
  have m := mul_mem κ.2 hk
  have q := congrArg Subtype.val (LinearMap.congr_fun hg ⟨rt (κ.1 * k) φ, s _ m φ h⟩)
  refine Eq.trans ?_ q
  show (g (rt _ (f φ))).1 = (g (f (rt _ φ))).1
  rw [e φ h _ m]
theorem rigid (χ : Fin n → 𝕜 → ℂ) (le : C ≤ PrincipalSeriesSubmodule₂ χ) (s : IsCompactStable (UnitaryMaximalCompact 𝕜 (Fin n)) C) (e : Eqk C f) (d : ∀ φ ∈ C, φ ∈ CompactTypeSubmodule T → φ = 0)
    (t : ∀ φ ∈ C, f φ ∈ CompactTypeSubmodule T) : ∀ φ ∈ C, f φ = 0 := by
  obtain ⟨N, a1, a2, a3, a4⟩ := ArchimedeanSimplicity.compl χ (N := C ⊓ LinearMap.ker f) le inf_le_left s fun k hk φ h =>
    ⟨s k hk φ h.1, by
      show f _ = 0
      rw [e φ h.1 k hk, show f φ = 0 from h.2]; rfl⟩
  intro φ h
  obtain ⟨y, hy, m⟩ := a4 φ h
  have := d _ (a1 m) (mem_compactTypeSubmodule_of_map_mem a2 (fun φ h => e φ (a1 h)) (fun φ h z => a3 φ h ⟨a1 h, z⟩) m (t _ (a1 m)))
  rw [sub_eq_zero.1 this]; exact hy.2
structure Prj (T : Submodule ℂ (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ)) (P : Submodule ℂ (GLFunction n 𝕜)) (π : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜) : Prop where
  mem : ∀ v, π v ∈ P ⊓ CompactTypeSubmodule T
  fix : ∀ v ∈ P ⊓ CompactTypeSubmodule T, π v = v
  eqk : Eqk P π
theorem prj_ex (χ : Fin n → 𝕜 → ℂ) {P : Submodule ℂ (GLFunction n 𝕜)} (le : P ≤ PrincipalSeriesSubmodule₂ χ) (s : IsCompactStable (UnitaryMaximalCompact 𝕜 (Fin n)) P) (T) : ∃ π, Prj T P π := by
  have sU : IsCompactStable (UnitaryMaximalCompact 𝕜 (Fin n)) (P ⊓ CompactTypeSubmodule T) := fun k hk φ h => ⟨s k hk φ h.1, isCompactStable_compactTypeSubmodule k hk φ h.2⟩
  obtain ⟨N, a1, a2, a3, a4⟩ := ArchimedeanSimplicity.compl χ (N := P ⊓ CompactTypeSubmodule T) le inf_le_left s sU
  obtain ⟨g, hg⟩ := (N.mkQ ∘ₗ (P ⊓ CompactTypeSubmodule T).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun p z =>
    Subtype.ext (a3 _ ((Submodule.Quotient.mk_eq_zero N).1 z) p.2))
  let π := (P ⊓ CompactTypeSubmodule T).subtype ∘ₗ g ∘ₗ N.mkQ
  have fx : ∀ v ∈ P ⊓ CompactTypeSubmodule T, π v = v := fun v h => congrArg Subtype.val (LinearMap.congr_fun hg ⟨v, h⟩)
  have z (v y) (hy : y ∈ P ⊓ CompactTypeSubmodule T) (m : v - y ∈ N) : π v = y := by
    have : π (v - y) = 0 := by simp only [π, LinearMap.comp_apply, show N.mkQ (v - y) = 0 from (Submodule.Quotient.mk_eq_zero N).2 m, map_zero]
    rw [map_sub, fx y hy] at this
    exact sub_eq_zero.1 this
  refine ⟨π, fun v => (g _).2, fx, fun v h k hk => ?_⟩
  obtain ⟨y, hy, m⟩ := a4 v h
  rw [z v y hy m]
  exact z _ _ (sU k hk y hy) (a2 k hk _ m)
theorem prj_comm (χ : Fin n → 𝕜 → ℂ) {P' P : Submodule ℂ (GLFunction n 𝕜)} (le : P' ≤ PrincipalSeriesSubmodule₂ χ) (s : IsCompactStable (UnitaryMaximalCompact 𝕜 (Fin n)) P') {π' π}
    (h' : Prj T P' π') (h : Prj T P π) (m : ∀ v ∈ P', f v ∈ P) (e : Eqk P' f) {v} (hv : v ∈ P') : π (f v) = f (π' v) := by
  have u := h'.mem v
  have z := rigid (T := T) (C := P' ⊓ LinearMap.ker π') (f := π ∘ₗ f) χ (inf_le_left.trans le)
    (fun k hk φ a => ⟨s k hk φ a.1, by
      show π' _ = 0
      rw [h'.eqk φ a.1 k hk, show π' φ = 0 from a.2]; rfl⟩)
    (fun φ a k hk => by simp only [LinearMap.comp_apply, e φ a.1 k hk, h.eqk _ (m φ a.1) k hk])
    (fun φ a b => (h'.fix φ ⟨a.1, b⟩).symm.trans a.2) (fun φ _ => (h.mem _).2) (v - π' v)
    ⟨sub_mem hv u.1, by
      show π' _ = 0
      rw [map_sub, h'.fix _ u, sub_self]⟩
  rw [LinearMap.comp_apply, map_sub, map_sub, h.fix (f (π' v)) ⟨m _ u.1, map_mem_compactTypeSubmodule e u.1 u.2⟩] at z
  exact sub_eq_zero.1 z
end InducedModule.LimitsOfGraphs
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.LimitsOfGraphs
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData)
variable {n : ℕ} (c : Fin n → ℝ)
def lgF (g : GLn n ℝ) : ℂ := ∑ x, (c x : ℂ) * (Real.log (dI g x) : ℝ)
def eta (s : ℂ) (g : GLn n ℝ) : ℂ := Complex.exp (s * lgF c g)
theorem smoothG_sum {ι : Type} (S : Finset ι) {f : ι → GLFunction n ℝ} (h : ∀ i, SmoothG (f i)) : SmoothG (∑ i ∈ S, f i) :=
  Finset.sum_induction _ _ (fun _ _ => smoothG_add₂) (smoothG_const 0) fun i _ => h i
theorem smoothG_lgF : SmoothG (lgF c) := by
  have := smoothG_sum Finset.univ (f := fun x g => (c x : ℂ) * (Real.log (dI g x) : ℝ)) fun x => smoothG_mul (smoothG_const _)
    (((B.sm_fun_dI x).comp Real.contDiffOn_log fun g => (B.iwasawaDiag_pos g x).ne').comp' Complex.ofRealCLM.contDiff)
  convert this using 1
  funext g; simp [lgF]
theorem smoothG_eta (s) : SmoothG (eta c s) :=
  B.IsSmoothInEntries₂.comp' (f := lgF c) (smoothG_lgF c) (φ := fun z : ℂ => Complex.exp (s * z)) (by fun_prop)
theorem eta_K (s) (g) {k} (hk : k ∈ MaximalCompactGL ℝ n) : eta c s (g * k) = eta c s g := by simp only [eta, lgF, B.dI_mul_compact_eq g hk]
theorem eta_one (s) {k} (hk : k ∈ MaximalCompactGL ℝ n) : eta c s k = 1 := by simp [eta, lgF, B.dI_eq_one_of_mem_maximalCompact hk]
theorem eta_inv (s) : eta c (-s) * eta c s = 1 := funext fun g => by simp [eta, ← Complex.exp_add]
theorem eta_B (s) {b : GLn n ℝ} (hb : b.val.BlockTriangular id) (g) :
    eta c s (b * g) = (∏ x, ((|b.val x x| : ℝ) : ℂ) ^ (s * c x)) * eta c s g := by
  simp only [eta, lgF, L.dI_blockTriangular_mul LocalHarmonicAnalysis.Lr.ext hb, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  have h : 0 < |b.val x x| := abs_pos.2 (tri_ne hb x)
  rw [Real.norm_eq_abs, Real.log_mul h.ne' (B.iwasawaDiag_pos g x).ne', ofReal_cpow_eq_exp_log h, ← Complex.exp_add]
  congr 1; push_cast; ring
theorem lD_eta_mul (s) {f : GLFunction n ℝ} (h : SmoothG f) (X) :
    lD X (eta c s * f) = eta c s * (lD X f + s • (lD X (lgF c) * f)) := funext fun g => by
  refine (lD_eq_of_hasDerivAt ((((hasDerivAt_lD_of_smoothG (smoothG_lgF c) X g).const_mul s).cexp).mul (hasDerivAt_lD_of_smoothG h X g))).trans ?_
  simp [expG_zero, eta]; ring
variable {e e' : Fin n → ℕ} {u u' : Fin n → ℂ} {D : Set (Adj n)} {κ : Adj n → ℕ}
theorem eta_mul_mem_PD (s) (he : ∀ x, e' x % 2 = e x % 2) (hu : ∀ x, u' x = u x + s * c x) {f} (h : f ∈ PD e u D κ) :
    eta c s * f ∈ PD e' u' D κ := by
  refine ⟨⟨smoothG_mul (smoothG_eta c s) h.1.1, LocalHarmonicAnalysis.Lr.G.finiteUnder_mul_of_finiteUnder ?_ h.1.2.1, fun b g hb => ?_⟩, fun q a m y k hk => ?_⟩
  · exact B.IsRightKFiniteAlgebraValued.fin (B.IsRightKFiniteAlgebraValued.inv fun k hk => funext fun g => by simp only [rt, eta_K c s g hk])
  · rw [Pi.mul_apply, Pi.mul_apply, h.1.2.2 b g hb, eta_B c s hb, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    have z := tri_ne hb x
    rw [← mul_assoc, ch, ch, realChar_congr_mod_two (he x) (hu x) z, chR, chR, Complex.cpow_add _ _ (by simpa using z)]
    ring
  · rw [Fc_congr_on_KK (f' := f) (fun k hk => by rw [Pi.mul_apply, eta_one c s hk, one_mul]) m hk]
    exact h.2 q a m y k hk
theorem std_eta {β : SymplecticTransfer.Blocks n} {a a' : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {ε ε' : Fin β.r → ℕ} (h : Card β a) (c : Fin β.r → ℝ) (s : ℝ)
    (h1 : ∀ t, (a' t).1 = (a t).1) (h2 : ∀ t, (a' t).2 = (a t).2 + s * c t) (he : ∀ t, ε' t % 2 = ε t % 2) {f}
    (hf : f ∈ realStandardModule β a ε) : eta (fun x => c (β.blk x)) s * f ∈ realStandardModule β a' ε' := by
  rw [Flat.standardModule_eq_discreteSubmodule h] at hf
  rw [Flat.standardModule_eq_discreteSubmodule fun i => (h i).trans (by rw [h1]), show Flat.kap β a' = Flat.kap β a from funext fun p => by
    simp only [Flat.kap, h1]]
  have key (x) : (InducingCharacterData β a' ε' x).1 % 2 = (InducingCharacterData β a ε x).1 % 2 ∧ (InducingCharacterData β a' ε' x).2 = (InducingCharacterData β a ε x).2 + s * c (β.blk x) := by
    have := he (β.blk x)
    simp only [InducingCharacterData, show a' (β.blk x) = ((a (β.blk x)).1, (a (β.blk x)).2 + s * c (β.blk x)) from Prod.ext (h1 _) (h2 _)]
    rcases a (β.blk x) with ⟨r | r, y⟩
    · exact ⟨rfl, by push_cast; ring⟩
    · dsimp only
      split_ifs
      · exact ⟨by dsimp only; omega, by push_cast; ring⟩
      · exact ⟨this, by push_cast; ring⟩
  exact eta_mul_mem_PD _ s (fun x => (key x).1) (fun x => (key x).2) hf
end InducedModule.LimitsOfGraphs
end
end
section
open Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.LimitsOfGraphs
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr
variable {n : ℕ}
def smoothGLFunctions (n : ℕ) : Submodule ℂ (GLFunction n ℝ) where
  carrier := {f | SmoothG f}
  zero_mem' := smoothG_const 0
  add_mem' := smoothG_add₂
  smul_mem' c _ h := smoothG_smul c h
def leftDerivLinearMap (X : Matrix (Fin n) (Fin n) ℝ) : GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ := (ArchimedeanSimplicity.exists_linearMap_eq_leftDeriv (V := smoothGLFunctions n) (fun _ h => h) X).choose
theorem leftDerivLinearMap_eq_lD {f : GLFunction n ℝ} (h : SmoothG f) (X) : leftDerivLinearMap X f = lD X f := (ArchimedeanSimplicity.exists_linearMap_eq_leftDeriv (V := smoothGLFunctions n) (fun _ h => h) X).choose_spec f h
def opD : UnitaryMaximalCompact ℝ (Fin n) ⊕ Matrix (Fin n) (Fin n) ℝ → GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ := Sum.elim (fun k => rtL k.1) leftDerivLinearMap
def opM (c : Fin n → ℝ) : UnitaryMaximalCompact ℝ (Fin n) ⊕ Matrix (Fin n) (Fin n) ℝ → GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ :=
  Sum.elim (fun _ => 0) fun X => LinearMap.mulLeft ℂ (lD X (lgF c))
theorem rt_eta_mul (c : Fin n → ℝ) (s) (f : GLFunction n ℝ) {k} (hk : k ∈ MaximalCompactGL ℝ n) : rt k (eta c s * f) = eta c s * rt k f :=
  funext fun g => by simp only [rt, Pi.mul_apply, eta_K c s g hk]
theorem eta_op (c : Fin n → ℝ) (s) {f : GLFunction n ℝ} (h : SmoothG f) (i) :
    opD i (eta c s * f) = eta c s * (opD i f + s • opM c i f) := by
  rcases i with k | X
  · simp only [opD, opM, Sum.elim_inl, LinearMap.zero_apply, smul_zero, add_zero]
    exact rt_eta_mul c s f k.2
  · simp only [opD, opM, Sum.elim_inr, leftDerivLinearMap_eq_lD h, leftDerivLinearMap_eq_lD (smoothG_mul (smoothG_eta c s) h), LinearMap.mulLeft_apply, lD_eta_mul c s h]
theorem eta_can (c : Fin n → ℝ) (s) (f : GLFunction n ℝ) : eta c (-s) * (eta c s * f) = f := by rw [← mul_assoc, eta_inv, one_mul]
theorem eta_can' (c : Fin n → ℝ) (s) (f : GLFunction n ℝ) : eta c s * (eta c (-s) * f) = f := by
  simpa only [neg_neg] using eta_can c (-s) f
theorem op_mem {P : Submodule ℂ (GLFunction n ℝ)} (h : IsGK P) (i) {f} (hf : f ∈ P) : opD i f ∈ P := by
  rcases i with k | X
  · exact (h f hf).2.2.1 k.1 k.2
  · exact leftDerivLinearMap_eq_lD (h f hf).1 X ▸ (h f hf).2.2.2 X
theorem op_simp {P : Submodule ℂ (GLFunction n ℝ)} (h : IsGK P) (s : Simp P) : ∀ N ≤ P, (∀ i, ∀ v ∈ N, opD i v ∈ N) → N = ⊥ ∨ N = P :=
  fun N le a => s.2 N le fun f hf => ⟨(h f (le hf)).1, (h f (le hf)).2.1, fun k hk => a (.inl ⟨k, hk⟩) f hf,
    fun X => by have := a (.inr X) f hf; rwa [opD, Sum.elim_inr, leftDerivLinearMap_eq_lD (h f (le hf)).1] at this⟩
theorem op_map {P' P : Submodule ℂ (GLFunction n ℝ)} (h' : IsGK P') (h : IsGK P) {A} (g : IsGKModuleMap (.id _) P' P A) (i) {f} (hf : f ∈ P') :
    A (opD i f) = opD i (A f) := by
  rcases i with k | X
  · exact (g f hf).2.1 k.1 k.2
  · simp only [opD, Sum.elim_inr, leftDerivLinearMap_eq_lD (h' f hf).1, leftDerivLinearMap_eq_lD (h _ (g f hf).1).1]
    exact funext fun x => ((g f hf).2.2 X x).deriv.symm
section
variable {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {ε ε' : Fin β.r → ℕ} (h : Card β a) (c : Fin β.r → ℝ) (s : ℝ)
include h
theorem up (he : ∀ t, ε' t % 2 = ε t % 2) {f} (hf : f ∈ realStandardModule β a ε) :
    eta (fun x => c (β.blk x)) s * f ∈ realStandardModule β (fun t => ((a t).1, (a t).2 + s * c t)) ε' :=
  std_eta (a' := fun t => ((a t).1, (a t).2 + s * c t)) h c s (fun _ => rfl) (fun _ => rfl) he hf
theorem dn (he : ∀ t, ε' t % 2 = ε t % 2) {f} (hf : f ∈ realStandardModule β (fun t => ((a t).1, (a t).2 + s * c t)) ε) :
    eta (fun x => c (β.blk x)) (-s) * f ∈ realStandardModule β a ε' := by
  have := std_eta (a := fun t => ((a t).1, (a t).2 + s * c t)) (a' := a) h c (-s) (fun _ => rfl) (fun _ => by simp) he hf
  rwa [Complex.ofReal_neg] at this
theorem st_std (i) : ∀ v ∈ realStandardModule β a ε, opD i v ∈ realStandardModule β a ε ∧ opM (fun x => c (β.blk x)) i v ∈ realStandardModule β a ε := fun v hv => by
  have g := StandardModuleBlocks.isGK_stdR β a ε
  refine ⟨op_mem g i hv, ?_⟩
  have := dn (ε' := ε) h c 1 (fun _ => rfl) (op_mem (StandardModuleBlocks.isGK_stdR _ _ _) i (up (ε' := ε) h c 1 (fun _ => rfl) hv))
  rw [eta_op _ _ (g v hv).1, eta_can, Complex.ofReal_one, one_smul] at this
  simpa using sub_mem this (op_mem g i hv)
theorem exists_stdR_le_PR : ∃ χ, realStandardModule β a ε ≤ PrincipalSeriesSubmodule₂ χ := ⟨_, by rw [Flat.standardModule_eq_discreteSubmodule h]; exact fun f x => x.1⟩
end
end InducedModule.LimitsOfGraphs
open InducedModule.LimitsOfGraphs AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc in
theorem InducedModule.blockSwapLimit_holds : InducedModule.BlockSwapLimit := fun n β β' a ε a' c c' h h' s s' ev => by
  let 𝒰 := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have le : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have h0 : Tendsto (fun s : ℝ => (s : ℂ)) 𝒰 (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left (le.trans nhdsWithin_le_nhds)
  obtain ⟨E, A, ev⟩ : ∃ (E : ℝ → Fin β'.r → ℕ) (A : ℝ → GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ), ∀ᶠ s : ℝ in 𝒰,
      IsGKModuleMap (.id _) (realStandardModule β' (fun t => ((a' t).1, (a' t).2 + s * c' t)) (E s))
      (realStandardModule β (fun t => ((a t).1, (a t).2 + s * c t)) ε) (A s) ∧ Set.BijOn (A s) (realStandardModule β' (fun t => ((a' t).1, (a' t).2 + s * c' t)) (E s))
      (realStandardModule β (fun t => ((a t).1, (a t).2 + s * c t)) ε) := by
    obtain ⟨E, e1⟩ := (ev.filter_mono le).choice
    obtain ⟨A, e2⟩ := e1.choice
    exact ⟨E, A, e2⟩
  obtain ⟨δ, hδ⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰) (P := fun (δ : Fin β'.r → Fin 2) s => ∀ t, E s t % 2 = (δ t).val % 2)).1
    (.of_forall fun s => ⟨fun t => ⟨E s t % 2, Nat.mod_lt _ two_pos⟩, fun t => by simp⟩)
  refine ⟨fun t => δ t, ?_⟩
  have g := StandardModuleBlocks.isGK_stdR β a ε
  have g' := StandardModuleBlocks.isGK_stdR β' a' fun t => δ t
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 (s' fun t => δ t).1
  obtain ⟨T, fT, vT⟩ := exists_mem_compactTypeSubmodule (g' v hv).2.1
  obtain ⟨χ, l⟩ := exists_stdR_le_PR (ε := ε) h
  obtain ⟨χ', l'⟩ := exists_stdR_le_PR (ε := fun t => δ t) h'
  have k' : AutomorphicRepComparison.InvariantPairing.IsCompactStable (UnitaryMaximalCompact ℝ (Fin n)) (realStandardModule β' a' fun t => δ t) := fun k hk f hf => (g' f hf).2.2.1 k hk
  obtain ⟨π, p⟩ := prj_ex χ l (fun k hk f hf => (g f hf).2.2.1 k hk) T
  obtain ⟨π', p'⟩ := prj_ex χ' l' k' T
  have := finiteDimensional_inf_compactTypeSubmodule χ l fT
  have := finiteDimensional_inf_compactTypeSubmodule χ' l' fT
  let b (s : ℝ) : GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ := LinearMap.mulLeft ℂ (eta (fun x => c (β.blk x)) (-s)) ∘ₗ A s ∘ₗ
    LinearMap.mulLeft ℂ (eta (fun x => c' (β'.blk x)) s)
  have eb (s f) : b s f = eta (fun x => c (β.blk x)) (-s) * A s (eta (fun x => c' (β'.blk x)) s * f) := rfl
  obtain ⟨B, b1, b2⟩ := lim (a := b) 𝒰 h0 opD _ _ (st_std h' c') (st_std h c) (op_simp g' (s' _)) (op_simp g s)
    inf_le_left inf_le_left π' π (fun v _ => p'.mem v) p'.fix (fun v _ => p.mem v) p.fix
    ((ev.and hδ).mono fun s e => by
      have u {f} (hf : f ∈ realStandardModule β' a' fun t => δ t) := up h' c' s e.2 hf
      have m : ∀ f ∈ realStandardModule β' a' fun t => δ t, b s f ∈ realStandardModule β a ε := fun f hf => dn h c s (fun _ => rfl) (e.1.1 _ (u hf)).1
      refine fun f hf => ⟨m f hf, fun z => ?_, prj_comm χ' l' k' p' p m (fun φ x k hk => ?_) hf, fun i => ?_⟩
      · have z1 : A s (eta (fun x => c' (β'.blk x)) s * f) = A s 0 := by
          rw [map_zero, ← eta_can' (fun x => c (β.blk x)) s (A s _), ← eb, z, mul_zero]
        rw [← eta_can (fun x => c' (β'.blk x)) s f, e.1.2.injOn (u hf) (zero_mem _) z1, mul_zero]
      · rw [eb, eb, rt_eta_mul _ _ _ hk, ← rt_eta_mul _ _ _ hk, (e.1.1 _ (u x)).2.1 k hk]; rfl
      · rw [eb, ← eta_op _ _ (g' f hf).1, op_map (StandardModuleBlocks.isGK_stdR _ _ _) (StandardModuleBlocks.isGK_stdR _ _ _) e.1.1 i (u hf),
          ← eta_can' (fun x => c (β.blk x)) s (A s _), ← eb, eta_op _ _ (g _ (m f hf)).1, eta_can]) (v := v) ⟨hv, vT⟩ v0
  refine ⟨B, fun f hf => ⟨(b1 f hf).1, fun k hk => (b1 f hf).2 (.inl ⟨k, hk⟩), fun X x => ?_⟩, b2⟩
  have e := (b1 f hf).2 (.inr X)
  simp only [opD, Sum.elim_inr, leftDerivLinearMap_eq_lD (g' f hf).1, leftDerivLinearMap_eq_lD (g _ (b1 f hf).1).1] at e
  exact e ▸ hasDerivAt_lD_of_smoothG (g _ (b1 f hf).1).1 X x
end
end
