import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.LocalField
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Clauses
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
namespace CompletionIsometryTransport
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso gm pull gm_gm gm_surj gm_val)
open AutomorphicRepresentationsGL.Lc (subquotient_of_iso)
open AutomorphicComparison (Rp GLv IsSubquotientRep Quo ParabolicInducedSpace)
open AdelicSymplecticBasics (Fv)
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L} {n : ℕ}
  {c : Fv K v ≃+* Fv L w}
theorem pp {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι w)) : IsIsomorphicRep (pull c.symm (pull c ρ)) ρ :=
  ⟨.refl _ _, fun g y => by
    show ρ.π (gm c (gm c.symm g)) y = ρ.π g y
    rw [gm_gm]⟩
theorem sph_iso {ρ ρ' : Rp (GLv (Fin n) v)} (e : IsIsomorphicRep ρ ρ') (s : ρ.Sph) : ρ'.Sph := by
  obtain ⟨e, he⟩ := e
  obtain ⟨y, y0, hy⟩ := s
  exact ⟨e y, fun z => y0 (e.map_eq_zero_iff.1 z), fun k hk => by rw [← he, hy k hk]⟩
theorem sph_pull (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin n) w)} (s : ρ.Sph) : (pull c ρ).Sph := by
  obtain ⟨y, y0, hy⟩ := s
  exact ⟨y, y0, fun k hk => hy _ (h.map_mem_integralGL_iff₃.2 hk)⟩
theorem sc_iso {ρ ρ' : Rp (GLv (Fin n) v)} (e : IsIsomorphicRep ρ ρ') (s : AutomorphicRepresentationsGL.SCusp ρ) : AutomorphicRepresentationsGL.SCusp ρ' := by
  obtain ⟨e, he⟩ := e
  intro a b y
  have h := Submodule.mem_map_of_mem (f := e.toLinearMap) (s a b (e.symm y))
  rw [Submodule.map_span] at h
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨u, hu, y', rfl⟩, rfl⟩
  exact ⟨u, hu, e y', by simp [he]⟩
theorem sc_pull (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin n) w)} (g : AutomorphicRepresentationsGL.SCusp ρ) : AutomorphicRepresentationsGL.SCusp (pull c ρ) :=
  fun a b y => Submodule.span_mono (by
    rintro _ ⟨u, hu, y, rfl⟩
    obtain ⟨u, rfl⟩ := gm_surj (c := c) u
    refine ⟨u, SymplecticTransfer.mem_unipotentRadicalGL.2 fun i j l => c.injective ((SymplecticTransfer.mem_unipotentRadicalGL.1 hu i j l).trans ?_), y, rfl⟩
    simp [one_apply, apply_ite c]) (g a b y)
theorem subQ_indS_pull (h : IsNormPreservingLocalIso c) {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) w)} {z} {ρ : Rp (GLv (Fin n) w)}
    (s : IsSubquotientRep (ParabolicInducedSpace β π z) ρ) : IsSubquotientRep (ParabolicInducedSpace β (fun i => pull c (π i)) z) (pull c ρ) := by
  obtain ⟨A, hA, r, T, a, b⟩ := s
  refine ⟨A.map (LinearMap.funLeft ℂ _ (gm c)), ?_, ?_, T ∘ₗ LinearMap.funLeft ℂ _ (gm c.symm), ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact h.ind (hA hf)
  · rintro g _ ⟨f, hf, rfl⟩
    exact ⟨_, r (gm c g) f hf, funext fun u => by simp [LinearMap.funLeft_apply, SymplecticTransfer.rt]⟩
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨f, hf, rfl⟩ := a.ge (Submodule.mem_top (x := y))
    exact ⟨_, ⟨f, hf, rfl⟩, congrArg T (funext fun g => congrArg f (gm_gm g))⟩
  · rintro g _ ⟨f, hf, rfl⟩
    have e1 : ∀ f' : GLv (Fin n) w → _, (T ∘ₗ LinearMap.funLeft ℂ _ (gm c.symm)) (LinearMap.funLeft ℂ _ (gm c) f') = T f' :=
      fun f' => congrArg T (funext fun g => congrArg f' (gm_gm g))
    rw [e1 f]
    refine Eq.trans (congrArg T (funext fun u => ?_)) (b (gm c g) f hf)
    simp [LinearMap.funLeft_apply, SymplecticTransfer.rt, gm_gm]
theorem heckeEigenvalues_of_iso {ρ ρ' : Rp (GLv (Fin n) v)} {α} (e : IsIsomorphicRep ρ ρ') (s : HeckeM ρ α) : HeckeM ρ' α := by
  obtain ⟨s, z, q, a⟩ := s
  exact ⟨sph_iso e s, z, subquotient_of_iso q e, a⟩
theorem heckeEigenvalues_pullback (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin n) w)} {α} (s : HeckeM ρ α) : HeckeM (pull c ρ) α := by
  obtain ⟨s, z, q, a⟩ := s
  exact ⟨sph_pull h s, z, subQ_indS_pull h q, fun i => by rw [a, h.q]⟩
theorem gm_uni {i : ℕ} (x : Blk n i → Fv K v) : gm c (uni x) = uni fun p => c (x p) :=
  Units.ext (Matrix.ext fun a b => by
    show c ((1 + blk x) a b) = (1 + blk fun p => c (x p)) a b
    by_cases e : a.val < i ∧ i ≤ b.val <;> simp [blk, e, one_apply, apply_ite c])
theorem gm_dia_eq_dia_map (i : ℕ) (t : (Fv K v)ˣ) :
    gm c (blockScalarDiagonal i t : GL (Fin n) _) = blockScalarDiagonal i (Units.map c.toRingHom.toMonoidHom t) :=
  Units.ext (Matrix.ext fun a b => by
    show c (diagonal _ a b) = diagonal _ a b
    by_cases e : a = b
    · subst e; by_cases l : a.val < i <;> simp [l]
    · simp [e])
theorem unif_map (h : IsNormPreservingLocalIso c) {ϖ} (u : RamanujanSelberg.Unif v ϖ) : RamanujanSelberg.Unif w (Units.map c.toRingHom.toMonoidHom ϖ) := by
  have a : ∀ {K : Type} [Field K] [NumberField K] {v : Pl K} (ϖ : (Fv K v)ˣ),
      RamanujanSelberg.Unif v ϖ ↔ ‖(ϖ : Fv K v)‖ = (SymplecticTransfer.qv v)⁻¹ := fun ϖ => (GT.Loc.unif_iff' ϖ).symm.trans (GT.Loc.unif_iff ϖ)
  rw [a] at u ⊢
  show ‖c (ϖ : Fv K v)‖ = _
  rw [h.nrm, u, h.q]
theorem jacquetModuleKernel_pullback (ρ : Rp (GLv (Fin n) w)) (i : ℕ) : JacquetModuleKernel (pull c ρ) i = JacquetModuleKernel ρ i :=
  congrArg (Submodule.span ℂ) (Set.ext fun x => ⟨fun ⟨u, y, e⟩ => ⟨fun p => c (u p), y, by rw [e, ← gm_uni]; rfl⟩,
    fun ⟨u, y, e⟩ => ⟨fun p => c.symm (u p), y, by
      rw [e]; show _ = ρ.π (gm c (uni _)) y - y
      rw [gm_uni]; simp⟩⟩)
theorem map_mem_jacquetModuleKernel_of_intertwining {ρ ρ' : Rp (GLv (Fin n) v)} {i : ℕ} (e : ρ.Y ≃ₗ[ℂ] ρ'.Y) (he : ∀ g y, e (ρ.π g y) = ρ'.π g (e y))
    {y} (hy : y ∈ JacquetModuleKernel ρ i) : e y ∈ JacquetModuleKernel ρ' i := by
  have h := Submodule.mem_map_of_mem (f := e.toLinearMap) hy
  rw [JacquetModuleKernel, Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨u, y', rfl⟩, rfl⟩
  exact ⟨u, e y', by simp [he]⟩
theorem casselmanExponentBound_of_iso {ρ ρ' : Rp (GLv (Fin n) v)} (e : IsIsomorphicRep ρ ρ') (s : CasselmanExponentBound₂ ρ) : CasselmanExponentBound₂ ρ' := by
  obtain ⟨e, he⟩ := e
  have he' : ∀ g y, e.symm (ρ'.π g y) = ρ.π g (e.symm y) := fun g y => e.injective (by simp [he])
  intro i i0 i1 ϖ hϖ y a hy ha
  exact s i i0 i1 ϖ hϖ (e.symm y) a (fun z => hy (by simpa using map_mem_jacquetModuleKernel_of_intertwining e he z))
    (by simpa [he'] using map_mem_jacquetModuleKernel_of_intertwining e.symm he' ha)
theorem casselmanExponentBound_pullback (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin n) w)} (s : CasselmanExponentBound₂ ρ) : CasselmanExponentBound₂ (pull c ρ) := by
  intro i i0 i1 ϖ hϖ y a hy ha
  have := s i i0 i1 _ (unif_map h hϖ) y a (by rwa [jacquetModuleKernel_pullback] at hy) (by
    rw [jacquetModuleKernel_pullback] at ha
    rwa [← gm_dia_eq_dia_map])
  have q : RamanujanSelberg.q v = RamanujanSelberg.q w := h.q
  rwa [q]
end
end CompletionIsometryTransport
end RamanujanSelberg
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
namespace CompletionIsometryTransport
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.GaloisRepresentationBasics (conjugateEmbedding₄ embeddingParam_complex embeddingParam_conj_complex emb_cases embeddingParam_real embeddingParam_conj)
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) {n : ℕ}
theorem archimedeanParameter_transport {π : Cusp K (Fin n)} {π' : Cusp k (Fin n)} (e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)))
    (τ : K →+* ℂ) : π'.parameterAtEmbedding (τ.comp σ.toRingHom) = π.parameterAtEmbedding τ := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  let Θ := (cjE σ : GA k (Fin n) ≃ₜ* GA K (Fin n)).toMulEquiv.toMonoidHom
  have hV : ∀ φ ∈ π.1, φ ∘ Θ ∈ π'.1 := fun φ h => e.ge ⟨φ, h, rfl⟩
  have m : ∀ {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin n) 𝕜 →* GA K (Fin n)} {j' : GL (Fin n) 𝕜 →* GA k (Fin n)} {P},
      (∀ g, Θ (j' g) = j g) → Maps j P π.1 → Maps j' P π'.1 := fun h => Loc.maps_aut (MonoidHom.id _) (fun _ => rfl)
    (fun _ h => h) (fun X => ⟨X, fun _ => rfl⟩) Θ (cjE σ).surjective h hV (fun _ h => h) fun _ h => h
  have jc : ∀ w g, Θ (jC (cpE σ w) g) = jC w (GeneralLinearGroup.map (tau σ w) g) := fun w g => by
    refine Prod.ext (Prod.ext rfl (funext fun w' => ?_)) (map_one (GeneralLinearGroup.map (afH σ)))
    show GeneralLinearGroup.map (tau σ w') (Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) (cpE σ w) g (cpE σ w')) =
      Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) w _ w'
    by_cases e : w' = w
    · subst e; simp
    · simp [e]
  have C : ∀ w, π'.parameterAtEmbedding ((coE w).comp σ.toRingHom) = π.parameterAtEmbedding (coE w) := fun w => by
    have p := (((I K n π).2 w).1 _).2 rfl
    have q := ((I k n π').2 (cpE σ w)).1
    have t := complexEmbedding_transport σ w
    have j := jc w
    rcases tau_or σ w with h | h <;> rw [h] at t j
    · rw [show (coE w).comp σ.toRingHom = coE (cpE σ w) from RingHom.ext fun a => (t a).symm, embeddingParam_complex, embeddingParam_complex]
      obtain ⟨a, a1, a2, a3⟩ := p
      exact ((q _).1 ⟨a, a1, a2, m j a3⟩).symm
    · rw [show (coE w).comp σ.toRingHom = conjugateEmbedding₄ (coE (cpE σ w)) from RingHom.ext fun a => (t a).symm, embeddingParam_conj_complex, embeddingParam_complex,
        ← (q _).1 (Loc.complexParameter_conj Θ (cjE σ).surjective j hV p)]
      simp
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [embeddingParam_real π h, embeddingParam_real (τ := τ.comp σ.toRingHom) _ (rpE σ ⟨_, h⟩).2]
    obtain ⟨β, a, ε, a1, a2, a3, a4⟩ := (((I K n π).1 ⟨_, h⟩).1 _).2 rfl
    refine congrArg _ ((((I k n π').1 (rpE σ ⟨_, h⟩)).1 _).1 ⟨β, a, ε, a1, a2, a3, m (fun g => ?_) a4⟩).symm
    refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => map_one (GeneralLinearGroup.map (tau σ w'))))
      (map_one (GeneralLinearGroup.map (afH σ)))
    show Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) (rpE σ ⟨_, h⟩) g (rpE σ w') =
      Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) ⟨_, h⟩ g w'
    simp [Pi.mulSingle_apply]
  · exact C w
  · rw [embeddingParam_conj, ← C w, ← embeddingParam_conj]; rfl
theorem inf_tr {π : Cusp K (Fin n)} {π' : Cusp k (Fin n)} (e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)))
    (τ : K →+* ℂ) : π'.inf (τ.comp σ.toRingHom) = π.inf τ := by
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, archimedeanParameter_transport σ e]
theorem unit_tr {π : Cusp K (Fin n)} (hu : π.Unitary) {π' : Cusp k (Fin n)}
    (e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ))) : π'.Unitary := by
  obtain ⟨s, s0, hs⟩ := hu
  refine ⟨s, s0, fun φ hφ t g => ?_⟩
  rw [e] at hφ
  obtain ⟨f, hf, rfl⟩ := hφ
  show f (cjG σ (scA (aI t) * g)) = _ * f (cjG σ g)
  rw [adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele]
  exact hs f hf t _
end CompletionIsometryTransport
end RamanujanSelberg
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pull)
open AutomorphicRepresentationsGL.Lc (RIso.symm)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
namespace CompletionIsometryTransport
theorem both {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L} {n : ℕ}
    {c : Fv K v ≃+* Fv L w} {P : Rp (GLv (Fin n) v) → Prop} {Q : Rp (GLv (Fin n) w) → Prop}
    (iP : ∀ ρ ρ', IsIsomorphicRep ρ ρ' → P ρ → P ρ') (iQ : ∀ ρ ρ', IsIsomorphicRep ρ ρ' → Q ρ → Q ρ')
    (a : ∀ ρ, Q ρ → P (pull c ρ)) (b : ∀ ρ, P ρ → Q (pull c.symm ρ)) {ρ : Rp (GLv (Fin n) w)} {ρ' : Rp (GLv (Fin n) v)}
    (I : IsIsomorphicRep (pull c ρ) ρ') : P ρ' ↔ Q ρ :=
  ⟨fun h => iQ _ _ (pp ρ) (b _ (iP _ _ (AutomorphicRepresentationsGL.Lc.RIso.symm I) h)), fun h => iP _ _ I (a _ h)⟩
end CompletionIsometryTransport
open CompletionIsometryTransport in
theorem tr : Tr := fun k K _ _ _ _ σ => ⟨plE σ, fun v x => over_placeTransport σ v x, by
  rintro ⟨⟨n, π⟩, hn, hu⟩
  let π' : Cusp k (Fin n) := ⟨_, isCusp_map_adelicTransport σ π.2⟩
  have e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) := rfl
  refine ⟨⟨⟨n, π'⟩, hn, unit_tr σ hu e⟩, rfl, fun τ => inf_tr σ e τ, fun v => ?_⟩
  obtain ⟨c, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ n π' π (plE σ v) v ((isConj_iff σ).2 rfl) (over_placeTransport σ v)
  have tp : IsNormPreservingLocalIso c := ⟨c1.norm_map_of_map_zero (map_zero _), (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm⟩
  have I : IsIsomorphicRep (pull c (π.loc v)) (π'.loc (plE σ v)) := (LocalHarmonicAnalysis.locAll.1 k n π' (plE σ v)).2.2.1 _ c3
  refine ⟨both (fun _ _ => sph_iso) (fun _ _ => sph_iso) (fun _ => sph_pull tp) (fun _ => sph_pull tp.symm) I,
    fun _ => ?_, both (fun _ _ => sc_iso) (fun _ _ => sc_iso) (fun _ => sc_pull tp) (fun _ => sc_pull tp.symm) I,
    both (fun _ _ => casselmanExponentBound_of_iso) (fun _ _ => casselmanExponentBound_of_iso) (fun _ => casselmanExponentBound_pullback tp) (fun _ => casselmanExponentBound_pullback tp.symm) I⟩
  show Classical.epsilon _ = Classical.epsilon _
  congr 1
  funext t
  exact propext (exists_congr fun α => and_congr_left' (both (fun _ _ => heckeEigenvalues_of_iso) (fun _ _ => heckeEigenvalues_of_iso)
    (fun _ => heckeEigenvalues_pullback tp) (fun _ => heckeEigenvalues_pullback tp.symm) I))⟩
end RamanujanSelberg
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso gm pull)
open AutomorphicRepresentationsGL.Lc (RIso.symm)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
namespace JacquetUnitarityTransport
open CompletionIsometryTransport
theorem hasUnitaryJacquetExponents_of_iso {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {ρ ρ' : Rp (GLv (Fin n) v)}
    (e : IsIsomorphicRep ρ ρ') (s : HasUnitaryJacquetExponents ρ) : HasUnitaryJacquetExponents ρ' := by
  obtain ⟨e, he⟩ := e
  have he' : ∀ g y, e.symm (ρ'.π g y) = ρ.π g (e.symm y) := fun g y => e.injective (by simp [he])
  obtain ⟨ϖ, hϖ, s⟩ := s
  exact ⟨ϖ, hϖ, fun i i0 i1 y a hy ha => s i i0 i1 (e.symm y) a (fun z => hy (by simpa using map_mem_jacquetModuleKernel_of_intertwining e he z))
    (by simpa [he'] using map_mem_jacquetModuleKernel_of_intertwining e.symm he' ha)⟩
theorem hasUnitaryJacquetExponents_pullback {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L} {n : ℕ}
    {c : Fv K v ≃+* Fv L w} (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin n) w)} (s : HasUnitaryJacquetExponents ρ) : HasUnitaryJacquetExponents (pull c ρ) := by
  obtain ⟨ϖ, hϖ, s⟩ := s
  have e : Units.map c.toRingHom.toMonoidHom (Units.map c.symm.toRingHom.toMonoidHom ϖ) = ϖ :=
    Units.ext (c.apply_symm_apply _)
  refine ⟨Units.map c.symm.toRingHom.toMonoidHom ϖ, unif_map h.symm hϖ, fun i i0 i1 y a hy ha => ?_⟩
  have t := s i i0 i1 y a (by rwa [jacquetModuleKernel_pullback] at hy) (by
    rw [jacquetModuleKernel_pullback] at ha
    have ha' : ρ.π (gm c (blockScalarDiagonal i (Units.map c.symm.toRingHom.toMonoidHom ϖ))) y - a • y ∈ JacquetModuleKernel ρ i := ha
    rwa [gm_dia_eq_dia_map, e] at ha')
  have q : RamanujanSelberg.q v = RamanujanSelberg.q w := h.q
  rwa [q]
theorem rel {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) (y : UC K) :
    ∃ x : UC k, ClauseTransportFieldIso.Rel σ (plE σ) x y ∧ ∀ v, HasUnitaryJacquetExponents (x.1.2.loc (plE σ v)) ↔ HasUnitaryJacquetExponents (y.1.2.loc v) := by
  obtain ⟨⟨n, π⟩, hn, hu⟩ := y
  let π' : Cusp k (Fin n) := ⟨_, isCusp_map_adelicTransport σ π.2⟩
  have e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) := rfl
  have key : ∀ v, (sph (⟨⟨n, π'⟩, hn, unit_tr σ hu e⟩ : UC k) (plE σ v) ↔ sph (⟨⟨n, π⟩, hn, hu⟩ : UC K) v) ∧
      (sph (⟨⟨n, π⟩, hn, hu⟩ : UC K) v → sat (⟨⟨n, π'⟩, hn, unit_tr σ hu e⟩ : UC k) (plE σ v) = sat (⟨⟨n, π⟩, hn, hu⟩ : UC K) v) ∧
      (AutomorphicRepresentationsGL.SCusp (π'.loc (plE σ v)) ↔ AutomorphicRepresentationsGL.SCusp (π.loc v)) ∧ (CasselmanExponentBound₂ (π'.loc (plE σ v)) ↔ CasselmanExponentBound₂ (π.loc v)) ∧
      (HasUnitaryJacquetExponents (π'.loc (plE σ v)) ↔ HasUnitaryJacquetExponents (π.loc v)) := fun v => by
    obtain ⟨c, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ n π' π (plE σ v) v ((isConj_iff σ).2 rfl) (over_placeTransport σ v)
    have tp : IsNormPreservingLocalIso c := ⟨c1.norm_map_of_map_zero (map_zero _), (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm⟩
    have I : IsIsomorphicRep (pull c (π.loc v)) (π'.loc (plE σ v)) := (LocalHarmonicAnalysis.locAll.1 k n π' (plE σ v)).2.2.1 _ c3
    refine ⟨both (fun _ _ => sph_iso) (fun _ _ => sph_iso) (fun _ => sph_pull tp) (fun _ => sph_pull tp.symm) I,
      fun _ => ?_, both (fun _ _ => sc_iso) (fun _ _ => sc_iso) (fun _ => sc_pull tp) (fun _ => sc_pull tp.symm) I,
      both (fun _ _ => casselmanExponentBound_of_iso) (fun _ _ => casselmanExponentBound_of_iso) (fun _ => casselmanExponentBound_pullback tp) (fun _ => casselmanExponentBound_pullback tp.symm) I,
      both (fun _ _ => hasUnitaryJacquetExponents_of_iso) (fun _ _ => hasUnitaryJacquetExponents_of_iso) (fun _ => hasUnitaryJacquetExponents_pullback tp) (fun _ => hasUnitaryJacquetExponents_pullback tp.symm) I⟩
    show Classical.epsilon _ = Classical.epsilon _
    congr 1
    funext t
    exact propext (exists_congr fun α => and_congr_left' (both (fun _ _ => heckeEigenvalues_of_iso) (fun _ _ => heckeEigenvalues_of_iso)
      (fun _ => heckeEigenvalues_pullback tp) (fun _ => heckeEigenvalues_pullback tp.symm) I))
  exact ⟨⟨⟨n, π'⟩, hn, unit_tr σ hu e⟩, ⟨rfl, fun τ => inf_tr σ e τ, fun v => (key v).1, fun v => (key v).2.1,
    fun v => (key v).2.2.1, fun v => (key v).2.2.2.1⟩, fun v => (key v).2.2.2.2⟩
end JacquetUnitarityTransport
theorem t3u : T3u := fun k K _ _ _ _ σ H y ⟨v, hv⟩ => by
  obtain ⟨x, r, h⟩ := JacquetUnitarityTransport.rel σ y
  exact ClauseTransportFieldIso.temperedCondition_of_rel r (H x ⟨plE σ v, (h v).2 hv⟩)
end RamanujanSelberg
end
end
