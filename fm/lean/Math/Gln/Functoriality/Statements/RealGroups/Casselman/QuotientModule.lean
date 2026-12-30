import Gln.Functoriality.Statements.RealGroups.Casselman.CentralTraces
import Gln.Functoriality.Statements.RealGroups.Casselman.MatrixCoefficients
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasselmanStatements
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.CasselmanWordLemma
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F InducedModule
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ χ' : Fin n → 𝕜 → ℂ} {N Q : Submodule ℂ (GLFunction n 𝕜)}
def spK (f : GLFunction n 𝕜) : Submodule ℂ (GLFunction n 𝕜) := Submodule.span ℂ ((fun k => rt k f) '' UnitaryMaximalCompact 𝕜 (Fin n))
theorem self_mem_compactTranslateSpan (f : GLFunction n 𝕜) : f ∈ spK f := Submodule.subset_span ⟨1, one_mem _, funext fun g => by simp [rt]⟩
theorem rightTranslate_mem_compactTranslateSpan (f : GLFunction n 𝕜) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : ∀ y ∈ spK f, rt k y ∈ spK f :=
  (Submodule.span_le (p := (spK f).comap (LinearMap.funLeft ℂ ℂ (· * k)))).2 (by
    rintro _ ⟨l, hl, rfl⟩
    exact Submodule.subset_span ⟨k * l, mul_mem hk hl, funext fun g => by simp [rt, LinearMap.funLeft, mul_assoc]⟩)
theorem compactTranslateSpan_le {P : Submodule ℂ (GLFunction n 𝕜)} {f} (h : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), rt k f ∈ P) : spK f ≤ P :=
  Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
theorem lieDeriv_skew_mem_compactTranslateSpan {f : GLFunction n 𝕜} (fd : IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) f) {Y : Mx 𝕜 n} (hY : Yᴴ = -Y) {y} (hy : y ∈ spK f) (s : SmoothG y) :
    lD Y y ∈ spK f := by
  have : FiniteDimensional ℂ (spK f) := fd
  have cl : IsClosed (spK f : Set (GLFunction n 𝕜)) := (spK f).closed_of_finiteDimensional
  have t : Tendsto (fun t : ℝ => t⁻¹ • (rt (matrixExpGL Y (0 + t)) y - rt (matrixExpGL Y 0) y)) (𝓝[≠] (0 : ℝ)) (𝓝 (lD Y y)) :=
    tendsto_pi_nhds.2 fun g => by
      have := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_lD_of_smoothG s Y g)
      simpa only [Pi.smul_apply, Pi.sub_apply, rt] using this
  have m : ∀ t, rt (matrixExpGL Y t) y ∈ spK f := fun t => rightTranslate_mem_compactTranslateSpan f (C.sk_K hY t) y hy
  exact cl.mem_of_tendsto t (.of_forall fun t => (spK f).smul_of_tower_mem _ (sub_mem (m _) (m _)))
def SubmoduleLieAction (gk : IsGK Q) : Mx 𝕜 n →ₗ[ℝ] Module.End ℂ Q where
  toFun X := opM gk (.inr X)
  map_add' X Y := LinearMap.ext fun f => Subtype.ext ((lX (gk _ f.2).1).map_add X Y)
  map_smul' c X := LinearMap.ext fun f => Subtype.ext ((lX (gk _ f.2).1).map_smul c X)
theorem DQ_val₂ (gk : IsGK Q) (X f) : (SubmoduleLieAction gk X f).1 = lD X f.1 := rfl
def CompactActionOnModule (gk : IsGK Q) (k : GL (Fin n) 𝕜) : Module.End ℂ Q := if h : k ∈ UnitaryMaximalCompact 𝕜 (Fin n) then opM gk (.inl ⟨k, h⟩) else 0
theorem RQ_val (gk : IsGK Q) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (f) : (CompactActionOnModule gk k f).1 = rt k f.1 := by
  rw [CompactActionOnModule, dif_pos hk]; rfl
theorem RQ_DQ_eq_DQ_Ad_RQ (gk : IsGK Q) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (Y v) : CompactActionOnModule gk k (SubmoduleLieAction gk Y v) = SubmoduleLieAction gk (Ad k Y) (CompactActionOnModule gk k v) :=
  Subtype.ext (by rw [RQ_val gk hk, DQ_val₂, DQ_val₂, RQ_val gk hk, rt_lD_eq_lD_conj]; rfl)
theorem loc_abs {V A ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (R : ι → V →ₗ[ℂ] V) (T : V →ₗ[ℂ] V) (hT : ∀ k v, R k (T v) = T (R k v)) (f : V) (i : A →ₗ[ℂ] V) (e : V →ₗ[ℂ] ℂ)
    (h1 : ∀ k, ∃ a, i a = R k f) (h2 : ∀ v, (∀ k, e (R k v) = 0) → v = 0) :
    ∃ L : Submodule ℂ V, FiniteDimensional ℂ L ∧ f ∈ L ∧ ∀ x ∈ L, T x ∈ L := by
  let S : Submodule ℂ (V →ₗ[ℂ] V) :=
    { carrier := {T | ∀ k v, R k (T v) = T (R k v)}
      zero_mem' := by simp
      add_mem' := fun a b k v => by simp [a k v, b k v]
      smul_mem' := fun c _ a k v => by simp [a k v] }
  let ψ : S →ₗ[ℂ] (A →ₗ[ℂ] ℂ) :=
    { toFun := fun T => e ∘ₗ T.1 ∘ₗ i
      map_add' := fun _ _ => LinearMap.ext fun a => by simp
      map_smul' := fun _ _ => LinearMap.ext fun a => by simp }
  let ε : S →ₗ[ℂ] V := LinearMap.applyₗ f ∘ₗ S.subtype
  refine ⟨LinearMap.range ε, fd_of_ker ψ ε fun s hs => h2 _ fun k => ?_, ⟨⟨LinearMap.id, fun _ _ => rfl⟩, rfl⟩, ?_⟩
  · obtain ⟨a, ha⟩ := h1 k
    have x : e (s.1 (i a)) = 0 := LinearMap.congr_fun hs a
    rw [ha, ← s.2 k] at x
    exact x
  · rintro _ ⟨s, rfl⟩
    exact ⟨⟨T ∘ₗ s.1, fun k v => by rw [LinearMap.comp_apply, hT k, s.2 k]; rfl⟩, rfl⟩
theorem loc_fin (le : Q ≤ PrincipalSeriesSubmodule₂ χ) (gk : IsGK Q) (T : Module.End ℂ Q)
    (hT : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ v, CompactActionOnModule gk k (T v) = T (CompactActionOnModule gk k v)) (f : Q) :
    ∃ L : Submodule ℂ Q, FiniteDimensional ℂ L ∧ f ∈ L ∧ ∀ x ∈ L, T x ∈ L := by
  have l : spK f.1 ≤ Q := compactTranslateSpan_le (gk _ f.2).2.2.1
  have : FiniteDimensional ℂ (spK f.1) := (gk _ f.2).2.1
  refine loc_abs (fun k : UnitaryMaximalCompact 𝕜 (Fin n) => CompactActionOnModule gk k.1) T (fun k => hT k k.2) f (Submodule.inclusion l)
    (LinearMap.proj 1 ∘ₗ Q.subtype) (fun k => ⟨⟨(CompactActionOnModule gk k.1 f).1, by rw [RQ_val gk k.2]; exact rightTranslate_mem_compactTranslateSpan _ k.2 _ (self_mem_compactTranslateSpan _)⟩, rfl⟩)
    fun v hv => zero_K (⟨le, gk⟩ : F.Gd χ Q) v fun k hk => ?_
  have a : (CompactActionOnModule gk k v).1 1 = 0 := hv ⟨k, hk⟩
  rw [RQ_val gk hk, rt, one_mul] at a
  exact a
abbrev RelativeSubmodule₂ (N Q : Submodule ℂ (GLFunction n 𝕜)) : Submodule ℂ Q := N.comap Q.subtype
abbrev SubquotientModule₃ (N Q : Submodule ℂ (GLFunction n 𝕜)) := Q ⧸ RelativeSubmodule₂ N Q
variable (I : IsIrreducibleArchimedeanSubquotient N Q)
def QuotientLieAction : Mx 𝕜 n →ₗ[ℝ] Module.End ℂ (SubquotientModule₃ N Q) where
  toFun X := (RelativeSubmodule₂ N Q).mapQ (RelativeSubmodule₂ N Q) (SubmoduleLieAction I.2.1 X) fun f hf => (I.1 _ hf).2.2.2 X
  map_add' X Y := Submodule.linearMap_qext _ (LinearMap.ext fun f => by simp; rfl)
  map_smul' c X := Submodule.linearMap_qext _ (LinearMap.ext fun f => by simp; rfl)
theorem quotientLieAction_mkQ (X f) : QuotientLieAction I X ((RelativeSubmodule₂ N Q).mkQ f) = (RelativeSubmodule₂ N Q).mkQ (SubmoduleLieAction I.2.1 X f) := rfl
def CompactActionOnQuotient (k : GL (Fin n) 𝕜) : Module.End ℂ (SubquotientModule₃ N Q) := (RelativeSubmodule₂ N Q).mapQ (RelativeSubmodule₂ N Q) (CompactActionOnModule I.2.1 k) fun f hf => by
  by_cases hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)
  · show (CompactActionOnModule I.2.1 k f).1 ∈ N
    rw [RQ_val _ hk]; exact (I.1 _ hf).2.2.1 k hk
  · simp [CompactActionOnModule, hk]
theorem Rq_mkQ (X f) : CompactActionOnQuotient I X ((RelativeSubmodule₂ N Q).mkQ f) = (RelativeSubmodule₂ N Q).mkQ (CompactActionOnModule I.2.1 X f) := rfl
def quotientAbstractModule (f : Q) (hf : f.1 ∉ N) : AbMod 𝕜 n (SubquotientModule₃ N Q) where
  D := QuotientLieAction I
  br X Y := LinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := (RelativeSubmodule₂ N Q).mkQ_surjective v
    simp only [Module.End.mul_apply, LinearMap.add_apply, quotientLieAction_mkQ, ← map_add]
    exact congrArg _ (Subtype.ext (F.lD_lD_eq_commutator_add (I.2.1 _ v.2).1 X Y))
  ρ := CompactActionOnQuotient I
  DK k hk Y v := by
    obtain ⟨v, rfl⟩ := (RelativeSubmodule₂ N Q).mkQ_surjective v
    simp only [quotientLieAction_mkQ, Rq_mkQ, RQ_DQ_eq_DQ_Ad_RQ _ hk]
  W := ((spK f.1).comap Q.subtype).map (RelativeSubmodule₂ N Q).mkQ
  fd := by
    have : FiniteDimensional ℂ (spK f.1) := (I.2.1 _ f.2).2.1
    have : FiniteDimensional ℂ ((spK f.1).comap Q.subtype) :=
      (Submodule.comapSubtypeEquivOfLe (compactTranslateSpan_le (I.2.1 _ f.2).2.2.1)).symm.finiteDimensional
    infer_instance
  W0 := (Submodule.ne_bot_iff _).2 ⟨_, ⟨f, self_mem_compactTranslateSpan _, rfl⟩, fun e => hf ((Submodule.Quotient.mk_eq_zero (RelativeSubmodule₂ N Q)).1 e)⟩
  StableUnitary k hk := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨CompactActionOnModule I.2.1 k v, show (CompactActionOnModule I.2.1 k v).1 ∈ spK f.1 from RQ_val I.2.1 hk v ▸ rightTranslate_mem_compactTranslateSpan _ hk _ hv, rfl⟩
  StableSkewHermitian Y hY := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨SubmoduleLieAction I.2.1 Y v, lieDeriv_skew_mem_compactTranslateSpan (I.2.1 _ f.2).2.1 hY hv (I.2.1 _ v.2).1, rfl⟩
  irr P h1 h2 h0 := by
    rcases I.2.2.2 ((P.comap (RelativeSubmodule₂ N Q).mkQ).map Q.subtype) (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨(I.2.1 _ v.2).1, (I.2.1 _ v.2).2.1, fun k hk => ⟨CompactActionOnModule I.2.1 k v, h1 k hk _ hv, RQ_val _ hk v⟩,
        fun X => ⟨SubmoduleLieAction I.2.1 X v, h2 X _ hv, rfl⟩⟩)
      (fun y hy => ⟨⟨y, I.2.2.1.le hy⟩, show (RelativeSubmodule₂ N Q).mkQ _ ∈ P from
        (show (RelativeSubmodule₂ N Q).mkQ ⟨y, I.2.2.1.le hy⟩ = 0 from (Submodule.Quotient.mk_eq_zero (RelativeSubmodule₂ N Q)).2 hy) ▸ P.zero_mem, rfl⟩)
      (Submodule.map_subtype_le _ _) with e | e
    · refine (h0 (eq_bot_iff.2 fun v hv => ?_)).elim
      obtain ⟨v, rfl⟩ := (RelativeSubmodule₂ N Q).mkQ_surjective v
      exact (Submodule.Quotient.mk_eq_zero (RelativeSubmodule₂ N Q)).2 (e.le ⟨v, hv, rfl⟩)
    · refine eq_top_iff.2 fun v _ => ?_
      obtain ⟨v, rfl⟩ := (RelativeSubmodule₂ N Q).mkQ_surjective v
      obtain ⟨w, hw, e⟩ := e.ge v.2
      obtain rfl : w = v := Subtype.ext e
      exact hw
theorem quotientAbstractModule_tracePower_scalar (le : Q ≤ PrincipalSeriesSubmodule₂ χ) (f : Q) (hf : f.1 ∉ N) (k) : ∃ c : ℂ, ∀ v, (quotientAbstractModule I f hf).PP k 1 v = c • v := by
  obtain ⟨L, fd, h1, h2⟩ := loc_fin le I.2.1 (PPd (SubmoduleLieAction I.2.1) k 1) (fun g hg v => map_PPd_one_comm_of_Ad _ _ g (RQ_DQ_eq_DQ_Ad_RQ _ hg) k v) f
  refine sc_of _ k (L.map (RelativeSubmodule₂ N Q).mkQ)
    ((Submodule.ne_bot_iff _).2 ⟨_, ⟨f, h1, rfl⟩, fun e => hf ((Submodule.Quotient.mk_eq_zero (RelativeSubmodule₂ N Q)).1 e)⟩) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨_, h2 v hv, map_tracePower_of_intertwine (SubmoduleLieAction I.2.1) (QuotientLieAction I) _ (fun _ _ => rfl) k 1 v⟩
end AutomorphicRepComparison.CasselmanWordLemma
end
