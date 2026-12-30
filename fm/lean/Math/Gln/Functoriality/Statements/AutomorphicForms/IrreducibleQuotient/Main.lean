import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.LocalToGlobal
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Projection
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.LocalRelations
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.FinitelyGenerated
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
open AutomorphicRepComparison (Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem extendByZero_translate_of_mem {Kc : Subgroup (GK K n)} {f : GK K n → ℂ} (a : GK K n) {h : GK K n} (hh : h ∈ Kc) :
    extendByZero₇ Kc (fun κ : Kc => f (a * κ.1)) h = f (a * h) := by simp [extendByZero₇, hh]
theorem w_fd (hP : PlaceStructureHolds) {M : Submodule ℂ (GK K n → ℂ)} {𝔞 : Place K → Set (GK K n →₀ ℂ)} {S : Finset (Pl K)}
    (hfa : Facts M 𝔞 S) (hMfin : ∀ φ ∈ M, Fin' φ)
    (hAdm : ∀ T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ), FiniteDimensional ℂ T → ∃ U : Submodule ℂ (GK K n → ℂ),
      FiniteDimensional ℂ U ∧ ∀ f ∈ M, (∀ a, (fun κ : StandardMaximalCompactAdelic K n => f (a * κ.1)) ∈ T) → f ∈ U) :
    FiniteDimensional ℂ (M ⊓ ⨅ u, TyS (𝔞 u) (PlaceCompactSubgroup u) : Submodule ℂ (GK K n → ℂ)) := by
  let Sall : Finset (Place K) := Finset.univ.image Sum.inl ∪ S.image Sum.inr
  have hb : ∀ u ∈ Sall, u.isLeft ∨ ∃ v ∈ S, u = .inr v := by
    intro u hu
    rcases Finset.mem_union.1 hu with h | h
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h; exact Or.inl rfl
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h; exact Or.inr ⟨v, hv, rfl⟩
  let Fg : Place K → Finset (GK K n) := fun u =>
    if h : u ∈ Sall then Classical.choose (hfa.rel u (hb u h)) else ∅
  let cg : Place K → GK K n → GK K n → ℂ := fun u =>
    if h : u ∈ Sall then Classical.choose (Classical.choose_spec (hfa.rel u (hb u h))).2 else 0
  have hFg : ∀ u ∈ Sall, ∀ p ∈ Fg u, p ∈ PlaceCompactSubgroup (n := n) u := fun u h => by
    simp only [Fg, dif_pos h]; exact (Classical.choose_spec (hfa.rel u (hb u h))).1
  have hrel : ∀ u ∈ Sall, ∀ f ∈ LocalTypeFunctions (𝔞 u) (PlaceCompactSubgroup u), ∀ g, ∀ k ∈ PlaceCompactSubgroup (n := n) u,
      f (g * k) = ∑ p ∈ Fg u, cg u k p * f (g * p) := fun u h => by
    simp only [Fg, cg, dif_pos h]; exact Classical.choose_spec (Classical.choose_spec (hfa.rel u (hb u h))).2
  have hpl := fun u : Place K => placeCompactSubgroup_decomp_properties (K := K) (n := n) hP u
  have hT := finiteDimensional_localRelationSpace (Kc := StandardMaximalCompactAdelic K n) (Kl := PlaceCompactSubgroup) (Rk := PlaceProjectionKernel) (S := Sall) (F := Fg) (c := cg)
    (fun u _ κ hκ => let ⟨k0, h1, h2, _⟩ := (hpl u).1 κ hκ; ⟨k0, h1, h2⟩) (fun u u' h => cross h)
    (fun u _ => (hpl u).2.1) (fun u _ => (hpl u).2.2) hFg
  obtain ⟨U, hU, hfU⟩ := hAdm _ hT
  have := hU
  refine Submodule.finiteDimensional_of_le (fun f hf => hfU f hf.1 fun a => ⟨?_, ?_⟩)
  all_goals have hTy : ∀ u, f ∈ LocalTypeFunctions (𝔞 u) (PlaceCompactSubgroup u) := fun u => (Submodule.mem_iInf _).1 hf.2 u
  · intro a' ha' d hd hR
    rw [extendByZero_translate_of_mem a ((StandardMaximalCompactAdelic K n).mul_mem ha' hd), extendByZero_translate_of_mem a ha']
    have d1 : d.1 = 1 := Prod.ext
      (funext fun w => MonoidHom.mem_ker.1 (hR (.inl (.inl w)) (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
      (funext fun w => MonoidHom.mem_ker.1 (hR (.inl (.inr w)) (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
    have e1 : d = ((1, d.2) : GK K n) := Prod.ext d1 rfl
    rw [e1, ← mul_assoc]
    exact invariant_of_forall_local_invariant (hMfin f hf.1) S (fun v hv k hk => hfa.good v hv f (hTy _) k hk) d.2
      ((LocalHarmonicAnalysis.NumberFieldFlath.mem_KA').1 hd).2 (fun v hv => MonoidHom.mem_ker.1 (hR (.inr v) (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hv)))) (a * a')
  · intro a' ha' u hu k hk
    rw [extendByZero_translate_of_mem a ((StandardMaximalCompactAdelic K n).mul_mem ha' ((hpl u).2.2 hk)), ← mul_assoc, hrel u hu f (hTy u) (a * a') k hk]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [extendByZero_translate_of_mem a ((StandardMaximalCompactAdelic K n).mul_mem ha' ((hpl u).2.2 (hFg u hu p hp))), mul_assoc]
theorem of_facts (hG : Grp) (hF : SmoothKFiniteClosure₂) (hP : PlaceStructureHolds) (hPr : Proj) {M : Submodule ℂ (GK K n → ℂ)}
    {𝔞 : Place K → Set (GK K n →₀ ℂ)} {S : Finset (Pl K)} (hfa : Facts M 𝔞 S)
    (hI : ∀ φ ∈ M, Fin' φ ∧ ∀ k ∈ StandardMaximalCompactAdelic K n, rt k φ ∈ M)
    (hAdm : ∀ T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ), FiniteDimensional ℂ T → ∃ U : Submodule ℂ (GK K n → ℂ),
      FiniteDimensional ℂ U ∧ ∀ f ∈ M, (∀ a, (fun κ : StandardMaximalCompactAdelic K n => f (a * κ.1)) ∈ T) → f ∈ U)
    (hM : IsAdelicLieCompactSubmodule M) (hne : M ≠ ⊥) : ∃ V₀, IsIrreducibleAdelicSubquotient V₀ M := by
  have hW := w_fd hP hfa (fun φ h => (hI φ h).1) hAdm
  refine irr_of_gen hM ((Submodule.fg_iff_finiteDimensional _).2 hW) inf_le_left hne
    fun V hV hVM hWV => le_antisymm hVM fun f hf => ?_
  exact gen_of_step (M : Set (GK K n → ℂ)) (V : Set _) (fun u => LocalTypeFunctions (𝔞 u) (PlaceCompactSubgroup u))
    (fin_of hfa fun φ h => (hI φ h).1) (fun f hf hall => hWV ⟨hf, (Submodule.mem_iInf _).2 hall⟩)
    (step_of hG hF hP hPr hfa hI hV hVM) f hf
end InducedModule.TypeSpaceFiniteDim
end
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {H : Type} [Group H] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem exists_linearMap_eq_lieDeriv (j : GL (Fin n) 𝕜 →* H) (X : Matrix (Fin n) (Fin n) 𝕜) (I : Submodule ℂ (H → ℂ))
    (hd : ∀ φ ∈ I, ∀ g, HasDerivAt (fun t : ℝ => φ (g * j (matrixExpGL X t))) (lieDerivativeAlong j X φ g) 0) :
    ∃ D : (H → ℂ) →ₗ[ℂ] (H → ℂ), ∀ φ ∈ I, D φ = lieDerivativeAlong j X φ := by
  let L : I →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun φ => lieDerivativeAlong j X φ.1
      map_add' := fun φ ψ => funext fun g => ((hd _ φ.2 g).add (hd _ ψ.2 g)).deriv
      map_smul' := fun r φ => funext fun g => ((hd _ φ.2 g).const_mul r).deriv }
  obtain ⟨D, hD⟩ := LinearMap.exists_extend L
  exact ⟨D, fun φ hφ => congrArg (fun M : I →ₗ[ℂ] (H → ℂ) => M ⟨φ, hφ⟩) hD⟩
theorem lieDeriv_translate_of_commute (j : GL (Fin n) 𝕜 →* H) (X : Matrix (Fin n) (Fin n) 𝕜) {c : H} (hc : ∀ a, j a * c = c * j a)
    (φ : H → ℂ) : lieDerivativeAlong j X (rt c φ) = rt c (lieDerivativeAlong j X φ) := by
  funext g
  simp only [lieDerivativeAlong, SymplecticTransfer.rt]
  congr 1
  funext t
  rw [mul_assoc, hc, ← mul_assoc]
theorem inf_step {K : Type} [Field K] [NumberField K] (j : GL (Fin n) 𝕜 →* RamanujanSelberg.GK K n) (Ck : Set (RamanujanSelberg.GK K n))
    (hjc : ∀ a, ∀ c ∈ Ck, j a * c = c * j a) {I V : Submodule ℂ (RamanujanSelberg.GK K n → ℂ)}
    (hd : ∀ X, ∀ φ ∈ I, ∀ g, HasDerivAt (fun t : ℝ => φ (g * j (matrixExpGL X t))) (lieDerivativeAlong j X φ g) 0)
    (hIl : ∀ X, ∀ φ ∈ I, lieDerivativeAlong j X φ ∈ I) (hIk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ φ ∈ I, rt (j k) φ ∈ I)
    (hVl : ∀ X, ∀ φ ∈ V, lieDerivativeAlong j X φ ∈ V) (hVk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ φ ∈ V, rt (j k) φ ∈ V)
    (e : (RamanujanSelberg.GK K n → ℂ) →ₗ[ℂ] (RamanujanSelberg.GK K n → ℂ)) (heI : ∀ φ ∈ I, e φ ∈ I)
    (hcomm : ∀ D : (RamanujanSelberg.GK K n → ℂ) →ₗ[ℂ] (RamanujanSelberg.GK K n → ℂ), (∀ φ ∈ I, D φ ∈ I ∧ ∀ c ∈ Ck,
      D (rt c φ) = rt c (D φ)) → ∀ φ ∈ I, e (D φ) = D (e φ)) (hIc : ∀ c ∈ Ck, ∀ φ ∈ I, rt c φ ∈ I)
    {P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (hP : IsGK P) {U : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (hUP : U ≤ P)
    (hU : ∀ Q ≤ P, IsGK Q → U ≤ Q → Q = P) (T : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (RamanujanSelberg.GK K n → ℂ)) (hT : IsArchimedeanModuleMap j P I T)
    (hUV : ∀ y ∈ U, e (T y) ∈ V) : ∀ y ∈ P, e (T y) ∈ V := by
  have ck : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ φ ∈ I, e (rt (j k) φ) = rt (j k) (e φ) := fun k hk φ hφ =>
    hcomm (rtL (j k)) (fun ψ hψ => ⟨hIk k hk ψ hψ, fun c hc => by
      funext x; simp only [rtL_apply, SymplecticTransfer.rt]; rw [mul_assoc, mul_assoc, hjc k c hc]⟩) φ hφ
  have cl : ∀ X, ∀ φ ∈ I, e (lieDerivativeAlong j X φ) = lieDerivativeAlong j X (e φ) := fun X φ hφ => by
    obtain ⟨D, hD⟩ := exists_linearMap_eq_lieDeriv j X I (hd X)
    have h1 := hcomm D (fun ψ hψ => ⟨(hD ψ hψ).symm ▸ hIl X ψ hψ, fun c hc => by
      rw [hD _ (hIc c hc ψ hψ), hD ψ hψ, lieDeriv_translate_of_commute j X (fun a => hjc a c hc)]⟩) φ hφ
    rw [← hD φ hφ, h1, hD _ (heI φ hφ)]
  let Q : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) := P ⊓ V.comap (e.comp T)
  have hQ : IsGK Q := fun f hf => by
    obtain ⟨s1, s2, s3, s4⟩ := hP f hf.1
    obtain ⟨t1, t2, t3⟩ := hT f hf.1
    refine ⟨s1, s2, fun k hk => ⟨s3 k hk, ?_⟩, fun X => ⟨s4 X, ?_⟩⟩
    · show e (T (rt k f)) ∈ V
      rw [t2 k hk, ck k hk _ t1]; exact hVk k hk _ hf.2
    · show e (T (lieDerivativeAlong (MonoidHom.id _) X f)) ∈ V
      rw [t3 X, cl X _ t1]; exact hVl X _ hf.2
  have e1 := hU Q inf_le_left hQ fun y hy => ⟨hUP hy, hUV y hy⟩
  intro y hy
  have : y ∈ Q := e1 ▸ hy
  exact this.2
end InducedModule.TypeSpaceFiniteDim
end
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (GLv)
open AutomorphicRepComparison (Fin' InIndI IsAdelicLieCompactSubmodule)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rt_jF_eq_rt_mk_one (v : Pl K) (g : GLv (Fin n) v) (φ : GK K n → ℂ) :
    rt (finitePlaceEmbeddingGL v g) φ = rt ((1, (finitePlaceEmbeddingGL v g).2) : GK K n) φ := rfl
theorem fin_step (hP : PlaceStructureHolds) (v : Pl K) {I V : Submodule ℂ (GK K n → ℂ)} (hV : IsAdelicLieCompactSubmodule V)
    (hIrt : ∀ φ ∈ I, ∀ g, rt ((1, g) : GK K n) φ ∈ I) (e : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ))
    (hcomm : ∀ D : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ), (∀ φ ∈ I, D φ ∈ I ∧ ∀ c ∈ CompactSubgroupAwayFrom₂ (n := n) (.inr v),
      D (rt c φ) = rt c (D φ)) → ∀ φ ∈ I, e (D φ) = D (e φ))
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {P : Submodule ℂ (GLv (Fin n) v → Y)} {S : Set (GLv (Fin n) v → Y)}
    (hPinv : SymplecticTransfer.IsRightInvariantSpace P) (hS : GenBy P S) (α : (GLv (Fin n) v → Y) →ₗ[ℂ] (GK K n → ℂ))
    (hα : ∀ F ∈ P, α F ∈ I ∧ ∀ g, α (rt g F) = rt (finitePlaceEmbeddingGL v g) (α F)) (hSV : ∀ y ∈ S, e (α y) ∈ V) :
    ∀ y ∈ P, e (α y) ∈ V := by
  let Q : Submodule ℂ (GLv (Fin n) v → Y) := P ⊓ (V.comap (e.comp α))
  have hcomm' : ∀ g : GLv (Fin n) v, ∀ φ ∈ I, e (rt (finitePlaceEmbeddingGL v g) φ) = rt (finitePlaceEmbeddingGL v g) (e φ) := fun g φ hφ =>
    hcomm (rtL (finitePlaceEmbeddingGL v g)) (fun ψ hψ => ⟨hIrt ψ hψ _, fun c hc => by
      funext x; simp only [rtL_apply, SymplecticTransfer.rt]
      rw [mul_assoc, mul_assoc, ((hP K).2 v).commuteOfEqOne₂ n g c hc.2]⟩) φ hφ
  have hQ : Q = P := hS.2 Q inf_le_left (fun g F hF => ⟨hPinv g F hF.1, by
      show e (α (rt g F)) ∈ V
      rw [(hα F hF.1).2 g, hcomm' g _ (hα F hF.1).1, rt_jF_eq_rt_mk_one]
      exact (hV _ hF.2).2.2 _⟩) (fun y hy => ⟨hS.1 hy, hSV y hy⟩)
  intro y hy
  have : y ∈ Q := hQ ▸ hy
  exact this.2
end InducedModule.TypeSpaceFiniteDim
end
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (GLv)
open AutomorphicRepComparison (Fin' InIndI IsAdelicLieCompactSubmodule)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem span_ind {M V : Submodule ℂ (GK K n → ℂ)} (e : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ)) {s : Set (GK K n → ℂ)}
    (hsp : M ≤ Submodule.span ℂ s) (hs : ∀ ψ ∈ s, e ψ ∈ V) : ∀ φ ∈ M, e φ ∈ V := fun φ hφ => by
  have h := hsp hφ
  clear hφ
  induction h using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => rw [map_zero]; exact V.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact V.smul_mem a hx
theorem gen_fin (hP : PlaceStructureHolds) (v : Pl K) {M : Submodule ℂ (GK K n → ℂ)}
    (hMrt : ∀ φ ∈ M, ∀ g, rt ((1, g) : GK K n) φ ∈ M)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {P : Submodule ℂ (GLv (Fin n) v → Y)} (hPinv : SymplecticTransfer.IsRightInvariantSpace P)
    {Sg : Set (GLv (Fin n) v → Y)} (hS : GenBy P Sg) {E : Set (GLv (Fin n) v → Y)} (hSE : Sg ⊆ E) (hEP : E ⊆ P)
    (hE : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ y ∈ E, rt k y ∈ E) {Fl : Finset (GLv (Fin n) v)} {c : _ → _ → ℂ}
    (hFl : ∀ p ∈ Fl, p ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (hrel : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ y ∈ E, rt k y = ∑ p ∈ Fl, c k p • rt p y)
    (hsp : M ≤ Submodule.span ℂ {φ | ∃ α : (GLv (Fin n) v → Y) →ₗ[ℂ] (GK K n → ℂ),
      (∀ F ∈ P, α F ∈ M ∧ ∀ g, α (rt g F) = rt (finitePlaceEmbeddingGL v g) (α F)) ∧ φ ∈ P.map α})
    (V : Submodule ℂ (GK K n → ℂ)) (hV : IsAdelicLieCompactSubmodule V) (e : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ))
    (hcomm : ∀ D : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ), (∀ φ ∈ M, D φ ∈ M ∧ ∀ c ∈ CompactSubgroupAwayFrom₂ (n := n) (.inr v),
      D (rt c φ) = rt c (D φ)) → ∀ φ ∈ M, e (D φ) = D (e φ))
    (hTy : ∀ ψ ∈ M, ψ ∈ LocalTypeFunctions (aRel (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (finitePlaceEmbeddingGL v) Fl c) ((SymplecticTransfer.IntegralGLSubgroup v (Fin n)).map (finitePlaceEmbeddingGL v)) → e ψ ∈ V) :
    ∀ φ ∈ M, e φ ∈ V := by
  refine span_ind e hsp ?_
  rintro _ ⟨α, hα, y, hy, rfl⟩
  exact fin_step hP v hV hMrt e hcomm hPinv hS α hα (fun y hy => hTy _ (hα y (hS.1 hy)).1
    (map_mem_localTypeFunctions _ (finitePlaceEmbeddingGL v) Fl c hFl E hE hrel α (fun y hy g _ => (hα y (hEP hy)).2 g) y (hSE hy))) y hy
end InducedModule.TypeSpaceFiniteDim
end
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
open AutomorphicRepComparison (Fin' InIndI IsAdelicLieCompactSubmodule)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
theorem gen_inf (j : GL (Fin n) 𝕜 →* GK K n) (Ck : Set (GK K n)) (hjc : ∀ a, ∀ c ∈ Ck, j a * c = c * j a)
    {M : Submodule ℂ (GK K n → ℂ)}
    (hd : ∀ X, ∀ φ ∈ M, ∀ g, HasDerivAt (fun t : ℝ => φ (g * j (matrixExpGL X t))) (lieDerivativeAlong j X φ g) 0)
    (hMl : ∀ X, ∀ φ ∈ M, lieDerivativeAlong j X φ ∈ M) (hMk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ φ ∈ M, rt (j k) φ ∈ M)
    (hMc : ∀ c ∈ Ck, ∀ φ ∈ M, rt c φ ∈ M)
    {P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (hP : IsGK P) {U : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (hUP : U ≤ P)
    (hU : ∀ Q ≤ P, IsGK Q → U ≤ Q → Q = P) (hUk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ f ∈ U, rt k f ∈ U)
    {Fl : Finset (GL (Fin n) 𝕜)} {c : _ → _ → ℂ} (hFl : ∀ p ∈ Fl, p ∈ UnitaryMaximalCompact 𝕜 (Fin n))
    (hrel : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ y ∈ U, rt k y = ∑ p ∈ Fl, c k p • rt p y) (hsp : IsSpannedByArchimedeanImages j P M)
    (V : Submodule ℂ (GK K n → ℂ)) (hVl : ∀ X, ∀ φ ∈ V, lieDerivativeAlong j X φ ∈ V)
    (hVk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ φ ∈ V, rt (j k) φ ∈ V) (e : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ))
    (heM : ∀ φ ∈ M, e φ ∈ M)
    (hcomm : ∀ D : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ), (∀ φ ∈ M, D φ ∈ M ∧ ∀ c ∈ Ck,
      D (rt c φ) = rt c (D φ)) → ∀ φ ∈ M, e (D φ) = D (e φ))
    (hTy : ∀ ψ ∈ M, ψ ∈ LocalTypeFunctions (aRel (UnitaryMaximalCompact 𝕜 (Fin n)) j Fl c) ((UnitaryMaximalCompact 𝕜 (Fin n)).map j) → e ψ ∈ V) :
    ∀ φ ∈ M, e φ ∈ V := by
  refine span_ind e hsp ?_
  rintro _ ⟨T, hT, y, hy, rfl⟩
  exact inf_step j Ck hjc hd hMl hMk hVl hVk e heM hcomm hMc hP hUP hU T hT (fun y hy => hTy _ (hT y (hUP hy)).1
    (map_mem_localTypeFunctions (UnitaryMaximalCompact 𝕜 (Fin n)) j Fl c hFl (U : Set _) hUk hrel T
      (fun y hy g hg => (hT y (hUP hy)).2.1 g hg) y hy)) y hy
end InducedModule.TypeSpaceFiniteDim
end
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
open AutomorphicRepComparison (Fin' InIndI IsAdelicLieCompactSubmodule)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
theorem facts_inf {J : ∀ n, GL (Fin n) 𝕜 →* GK K n} {R : ∀ n, GK K n →* GL (Fin n) 𝕜}
    (hpl : PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n))
    (hdF : ∀ φ : GK K n → ℂ, Fin' φ → ∀ X g, HasDerivAt (fun t : ℝ => φ (g * J n (matrixExpGL X t))) (lieDerivativeAlong (J n) X φ g) 0)
    (hSj : ∀ V : Submodule ℂ (GK K n → ℂ), IsAdelicLieCompactSubmodule V → ∀ X, ∀ φ ∈ V, lieDerivativeAlong (J n) X φ ∈ V)
    (hj1 : ∀ a, J n a = (((J n a).1, 1) : GK K n))
    {M : Submodule ℂ (GK K n → ℂ)} (hI : ∀ φ ∈ M, Fin' φ ∧ ∀ k ∈ StandardMaximalCompactAdelic K n, rt k φ ∈ M) (hM : IsAdelicLieCompactSubmodule M)
    {P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (hP : IsGK P) {U : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (hUP : U ≤ P)
    (hU : ∀ Q ≤ P, IsGK Q → U ≤ Q → Q = P) (hUk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ f ∈ U, rt k f ∈ U)
    {Fl : Finset (GL (Fin n) 𝕜)} {c : _ → _ → ℂ} (hFl : ∀ p ∈ Fl, p ∈ UnitaryMaximalCompact 𝕜 (Fin n))
    (hrel : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ y ∈ U, rt k y = ∑ p ∈ Fl, c k p • rt p y) (hsp : IsSpannedByArchimedeanImages (J n) P M)
    (V : Submodule ℂ (GK K n → ℂ)) (hV : IsAdelicLieCompactSubmodule V) (e : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ))
    (heM : ∀ φ ∈ M, e φ ∈ M)
    (hcomm : ∀ D : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ), (∀ φ ∈ M, D φ ∈ M ∧ ∀ c ∈ StandardMaximalCompactAdelic K n ⊓ (R n).ker,
      D (rt c φ) = rt c (D φ)) → ∀ φ ∈ M, e (D φ) = D (e φ))
    (hTy : ∀ ψ ∈ M, ψ ∈ LocalTypeFunctions (aRel (UnitaryMaximalCompact 𝕜 (Fin n)) (J n) Fl c) ((UnitaryMaximalCompact 𝕜 (Fin n)).map (J n)) → e ψ ∈ V) :
    ∀ φ ∈ M, e φ ∈ V := by
  have hVk : ∀ (V : Submodule ℂ (GK K n → ℂ)), IsAdelicLieCompactSubmodule V → ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ φ ∈ V, rt (J n k) φ ∈ V :=
    fun V hV k hk φ hφ => by
      rw [hj1]
      exact (hV φ hφ).2.1 _ ((LocalHarmonicAnalysis.NumberFieldFlath.mem_KA').1 (hpl.kJ n k hk)).1
  exact gen_inf (J n) ((StandardMaximalCompactAdelic K n ⊓ (R n).ker : Subgroup (GK K n)) : Set (GK K n))
    (fun a c hc => hpl.commuteOfEqOne₂ n a c hc.2) (fun X φ hφ g => hdF φ (hI φ hφ).1 X g) (fun X φ hφ => hSj M hM X φ hφ)
    (fun k hk φ hφ => (hI φ hφ).2 _ (hpl.kJ n k hk)) (fun c hc φ hφ => (hI φ hφ).2 c hc.1) hP hUP hU hUk hFl hrel
    hsp V (hSj V hV) (hVk V hV) e heM hcomm hTy
end InducedModule.TypeSpaceFiniteDim
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
variable {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup Y] [Module ℂ Y]
theorem rightTranslate_rightTranslate₈ (c d : G) (y : G → Y) : rt c (rt d y) = rt (c * d) y := by
  funext g; simp only [SymplecticTransfer.rt, mul_assoc]
theorem orb_fin (Kg : Subgroup G) (hK : IsCompact (Kg : Set G)) {y : G → Y} (hy : SymplecticTransfer.FSmooth y) :
    ((fun k => rt k y) '' (Kg : Set G)).Finite := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun k : Kg => (fun x => k.1⁻¹ * x) ⁻¹' {h | rt h y = y})
    (fun k => hy.preimage (continuous_const.mul continuous_id)) (fun x hx => Set.mem_iUnion.2
      ⟨⟨x, hx⟩, by simp only [Set.mem_preimage, Set.mem_setOf_eq, inv_mul_cancel]; funext g; simp [SymplecticTransfer.rt]⟩)
  refine ((t.finite_toSet.image fun k : Kg => rt k.1 y)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (ht hx)
  refine ⟨k, hk, ?_⟩
  have e1 : x = k.1 * (k.1⁻¹ * x) := by group
  show rt k.1 y = rt x y
  rw [e1, ← rightTranslate_rightTranslate₈, show rt (k.1⁻¹ * x) y = y from hxk]
def trS (Kg : Subgroup G) (S : Set (G → Y)) : Submodule ℂ (G → Y) :=
  Submodule.span ℂ {z | ∃ k ∈ Kg, ∃ y ∈ S, z = rt k y}
theorem finiteDimensional_span_compact_translates (Kg : Subgroup G) (hK : IsCompact (Kg : Set G)) {S : Set (G → Y)} (hS : S.Finite)
    (hsm : ∀ y ∈ S, SymplecticTransfer.FSmooth y) : FiniteDimensional ℂ (trS Kg S) := by
  have : {z | ∃ k ∈ Kg, ∃ y ∈ S, z = rt k y} ⊆ ⋃ y ∈ S, (fun k => rt k y) '' (Kg : Set G) := by
    rintro _ ⟨k, hk, y, hy, rfl⟩; exact Set.mem_biUnion hy ⟨k, hk, rfl⟩
  exact FiniteDimensional.span_of_finite ℂ ((hS.biUnion fun y hy => orb_fin Kg hK (hsm y hy)).subset this)
theorem rt_mem_trS (Kg : Subgroup G) (S : Set (G → Y)) : ∀ k ∈ Kg, ∀ z ∈ trS Kg S, rt k z ∈ trS Kg S := by
  intro k hk z hz
  let L : (G → Y) →ₗ[ℂ] (G → Y) := LinearMap.funLeft ℂ Y (· * k)
  have : L z ∈ (trS Kg S).map L := ⟨z, hz, rfl⟩
  rw [trS, Submodule.map_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨k', hk', y, hy, rfl⟩, rfl⟩
  exact ⟨k * k', Kg.mul_mem hk hk', y, hy, rightTranslate_rightTranslate₈ k k' y⟩
theorem subset_span_compact_translates (Kg : Subgroup G) (S : Set (G → Y)) : S ⊆ trS Kg S := fun y hy =>
  Submodule.subset_span ⟨1, Kg.one_mem, y, hy, by funext g; simp [SymplecticTransfer.rt]⟩
end InducedModule.TypeSpaceFiniteDim
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
variable {G Y : Type} [Group G] [AddCommGroup Y] [Module ℂ Y]
def rho (Kg : Subgroup G) (E : Submodule ℂ (G → Y)) (hE : ∀ k ∈ Kg, ∀ y ∈ E, rt k y ∈ E) (k : G) :
    Module.End ℂ E :=
  if hk : k ∈ Kg then
    { toFun := fun y => ⟨rt k y.1, hE k hk y.1 y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0
theorem rho_apply {Kg : Subgroup G} {E : Submodule ℂ (G → Y)} {hE : ∀ k ∈ Kg, ∀ y ∈ E, rt k y ∈ E} {k : G}
    (hk : k ∈ Kg) (y : E) : (rho Kg E hE k y).1 = rt k y.1 := by
  rw [rho, dif_pos hk]; rfl
theorem rel_fin (Kg : Subgroup G) (E : Submodule ℂ (G → Y)) [FiniteDimensional ℂ E]
    (hE : ∀ k ∈ Kg, ∀ y ∈ E, rt k y ∈ E) : ∃ Fl : Finset G, (∀ p ∈ Fl, p ∈ Kg) ∧
      ∀ k ∈ Kg, ∃ c : G → ℂ, ∀ y ∈ E, rt k y = ∑ p ∈ Fl, c p • rt p y := by
  set ρ := rho Kg E hE
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℂ (ρ '' (Kg : Set G))
  have hbf : b.Finite := Set.finite_coe_iff.1 hli.finite_of_isNoetherian
  obtain ⟨t, htK, htf, hts⟩ := (Set.exists_subset_image_finite_and
    (p := fun s => Submodule.span ℂ s = Submodule.span ℂ (ρ '' (Kg : Set G)))).1 ⟨b, hbS, hbf, hspan⟩
  refine ⟨htf.toFinset, fun p hp => htK ((Set.Finite.mem_toFinset _).1 hp), fun k hk => ?_⟩
  have hmem : ρ k ∈ Submodule.span ℂ (ρ '' t) := by
    rw [hts]; exact Submodule.subset_span ⟨k, hk, rfl⟩
  obtain ⟨l, hl, hlk⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 hmem
  refine ⟨l, fun y hy => ?_⟩
  have e1 : ρ k = ∑ p ∈ htf.toFinset, l p • ρ p := by
    rw [← hlk, Finsupp.linearCombination_apply]
    exact Finsupp.sum_of_support_subset l (fun p hp => (Set.Finite.mem_toFinset _).2 (hl hp))
      (fun p a => a • ρ p) (fun _ _ => zero_smul _ _)
  have e2 := congrArg (fun A : Module.End ℂ E => (A ⟨y, hy⟩).1) e1
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul] at e2
  rw [← rho_apply (hE := hE) hk ⟨y, hy⟩]; erw [e2]
  exact Finset.sum_congr rfl fun p hp => by
    erw [rho_apply (hE := hE) (htK ((Set.Finite.mem_toFinset _).1 hp))]
end InducedModule.TypeSpaceFiniteDim
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (GLv)
open AutomorphicRepComparison (Fin' InIndI IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient InducedModuleAdmissible)
namespace TypeSpaceFiniteDim
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def placeRelations (S : Finset (Pl K)) (FlR : RP K → Finset (GL (Fin n) ℝ)) (cR : RP K → GL (Fin n) ℝ → GL (Fin n) ℝ → ℂ)
    (FlC : CP K → Finset (GL (Fin n) ℂ)) (cC : CP K → GL (Fin n) ℂ → GL (Fin n) ℂ → ℂ)
    (FlF : ∀ v : Pl K, Finset (GLv (Fin n) v)) (cF : ∀ v : Pl K, GLv (Fin n) v → GLv (Fin n) v → ℂ) :
    Place K → Set (GK K n →₀ ℂ)
  | .inl (.inl w) => aRel (UnitaryMaximalCompact ℝ (Fin n)) (jR w) (FlR w) (cR w)
  | .inl (.inr w) => aRel (UnitaryMaximalCompact ℂ (Fin n)) (jC w) (FlC w) (cC w)
  | .inr v => if v ∈ S then aRel (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (finitePlaceEmbeddingGL v) (FlF v) (cF v)
      else aRel (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (finitePlaceEmbeddingGL v) {1} fun _ _ => 1
theorem inf_data {𝕜 : Type} [RCLike 𝕜] (P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) (hG : IsFinitelyGeneratedGK P) :
    ∃ U ≤ P, (∀ Q ≤ P, IsGK Q → U ≤ Q → Q = P) ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ f ∈ U, rt k f ∈ U) ∧
      ∃ Fl : Finset (GL (Fin n) 𝕜), (∀ p ∈ Fl, p ∈ UnitaryMaximalCompact 𝕜 (Fin n)) ∧ ∃ c : GL (Fin n) 𝕜 → GL (Fin n) 𝕜 → ℂ,
        ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ y ∈ U, rt k y = ∑ p ∈ Fl, c k p • rt p y := by
  obtain ⟨U, hUP, hfd, hUk, hU⟩ := hG
  obtain ⟨Fl, hFl, hc⟩ := rel_fin (UnitaryMaximalCompact 𝕜 (Fin n)) U hUk
  choose! c hc using hc
  exact ⟨U, hUP, hU, hUk, Fl, hFl, c, hc⟩
theorem fin_data (v : Pl K) {Y : Type} [AddCommGroup Y] [Module ℂ Y] (S : Set (GLv (Fin n) v → Y))
    (hS : S.Finite) (hsm : ∀ y ∈ S, SymplecticTransfer.FSmooth y) :
    ∃ Fl : Finset (GLv (Fin n) v), (∀ p ∈ Fl, p ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) ∧ ∃ c : GLv (Fin n) v → GLv (Fin n) v → ℂ,
      ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ y ∈ trS (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) S, rt k y = ∑ p ∈ Fl, c k p • rt p y := by
  have := finiteDimensional_span_compact_translates (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) SymplecticTransfer.integralGLSubgroup_compact hS hsm
  obtain ⟨Fl, hFl, hc⟩ := rel_fin (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (trS (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) S) (rt_mem_trS _ _)
  choose! c hc using hc
  exact ⟨Fl, hFl, c, hc⟩
end TypeSpaceFiniteDim
open TypeSpaceFiniteDim in
theorem maximalQuotientImplication_holds : MaximalQuotientImplication := by
  intro hG hF hP hI0 hSt hPr hAd K _ _ r m h π hne hloc hgood hinf
  have hI : ∀ φ ∈ globalInducedModule π, Fin' φ ∧ ∀ k ∈ StandardMaximalCompactAdelic K _, rt k φ ∈ globalInducedModule π := fun φ hφ =>
    ⟨(((hI0 K r m h π).1 φ).1 hφ).1, fun k hk => ((hI0 K r m h π).2.1 φ hφ k hk).1⟩
  have hMrt : ∀ φ ∈ globalInducedModule π, ∀ g, rt ((1, g) : GK K _) φ ∈ globalInducedModule π := (hI0 K r m h π).2.2.2.2.1
  have hAdm : ∀ T : Submodule ℂ (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ), FiniteDimensional ℂ T → ∃ U : Submodule ℂ (GK K _ → ℂ),
      FiniteDimensional ℂ U ∧ ∀ f ∈ globalInducedModule π, (∀ a, (fun κ : StandardMaximalCompactAdelic K _ => f (a * κ.1)) ∈ T) → f ∈ U := fun T hT =>
    let ⟨U, hU, hfU⟩ := hAd K r m π h T hT
    ⟨U, hU, fun f hf ha => hfU f (((hI0 K r m h π).1 f).1 hf) ha⟩
  have hM : IsAdelicLieCompactSubmodule (globalInducedModule π) := hSt K r m h π
  set S : Finset (Pl K) := (Filter.eventually_cofinite.1 hgood).toFinset with hSdef
  have hSg : ∀ v, v ∉ S → GenBy (localInducedModule π h v) {F | F ∈ localInducedModule π h v ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v _, rt k F = F} :=
    fun v hv => by simpa [hSdef] using hv
  choose hspF Sv hSvf hSvg using hloc
  choose! FlF hFlF cF hcF using fun v => fin_data v (Sv v) (hSvf v) fun y hy => AutomorphicComparison.smooth_of_mem_parabolicInducedSpace y ((hSvg v).1 hy)
  obtain ⟨hR, hC⟩ := hinf
  choose PR hPR using hR
  choose PC hPC using hC
  choose! UR hURP hUR hURk FlR hFlR cR hcR using fun w => inf_data (PR w) (hPR w).2.1
  choose! UC hUCP hUC hUCk FlC hFlC cC hcC using fun w => inf_data (PC w) (hPC w).2.1
  set 𝔞 := placeRelations S FlR cR FlC cC FlF cF with h𝔞
  have eb : ∀ v ∈ S, 𝔞 (.inr v) = aRel (SymplecticTransfer.IntegralGLSubgroup v (Fin _)) (finitePlaceEmbeddingGL v) (FlF v) (cF v) := fun v hv => if_pos hv
  have eg : ∀ v ∉ S, 𝔞 (.inr v) = aRel (SymplecticTransfer.IntegralGLSubgroup v (Fin _)) (finitePlaceEmbeddingGL v) {1} fun _ _ => 1 := fun v hv => if_neg hv
  have h1 : ∀ v : Pl K, ∀ p ∈ ({1} : Finset (GLv (Fin (∑ i, m i)) v)), p ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin _) := fun v p hp => by
    rw [Finset.mem_singleton.1 hp]; exact Subgroup.one_mem _
  have hfa : Facts (globalInducedModule π) 𝔞 S := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ((w | w) | v)
      · exact aRel_supp (hFlR w)
      · exact aRel_supp (hFlC w)
      · by_cases hv : v ∈ S
        · rw [eb v hv]; exact aRel_supp (hFlF v)
        · rw [eg v hv]; exact aRel_supp (h1 v)
    · rintro ((w | w) | v) V hV hVM e heM hcomm hTy
      · exact facts_inf ((hP K).1.1 w) (fun φ hφ X g => ((((hF K _).2.2.1 φ hφ).2.2.2.2.2).1 w X).2 g)
          (fun V hV X φ hφ => (hV φ hφ).1.1 w X) (fun a => rfl) hI hM (hPR w).1 (hURP w) (hUR w) (hURk w)
          (hFlR w) (hcR w) (hPR w).2.2 V hV e heM hcomm hTy
      · exact facts_inf ((hP K).1.2 w) (fun φ hφ X g => (((((hF K _).2.2.1 φ hφ).2.2.2.2.2).2 w).1 X).2 g)
          (fun V hV X φ hφ => ((hV φ hφ).1.2 w).1 X) (fun a => rfl) hI hM (hPC w).1 (hUCP w) (hUC w) (hUCk w)
          (hFlC w) (hcC w) (hPC w).2.2 V hV e heM hcomm hTy
      · by_cases hv : v ∈ S
        · rw [eb v hv] at hTy
          exact gen_fin hP v hMrt (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (hSvg v) (subset_span_compact_translates _ _)
            (Submodule.span_le.2 (by rintro _ ⟨k, hk, y, hy, rfl⟩; exact AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _ k y ((hSvg v).1 hy)))
            (rt_mem_trS _ _) (hFlF v) (hcF v) (hspF v) V hV e hcomm hTy
        · rw [eg v hv] at hTy
          exact gen_fin hP v hMrt (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (hSg v hv) subset_rfl (fun y hy => hy.1)
            (fun k hk y hy => by rw [hy.2 k hk]; exact hy) (h1 v)
            (fun k hk y hy => by
              rw [Finset.sum_singleton, one_smul, hy.2 k hk]; funext g; simp [SymplecticTransfer.rt])
            (hspF v) V hV e hcomm hTy
    · rintro ((w | w) | v) hu
      · exact ⟨(FlR w).image (jR w), fun p hp => let ⟨q, hq, e⟩ := Finset.mem_image.1 hp; ⟨q, hFlR w q hq, e⟩,
          fun k p => cR w (pRe w k) (pRe w p),
          fun f hf => relation_of_mem_localTypeFunctions _ (jR w) (pRe w) (fun g => ((hP K).1.1 w).sec _ g) _ _ hf⟩
      · exact ⟨(FlC w).image (jC w), fun p hp => let ⟨q, hq, e⟩ := Finset.mem_image.1 hp; ⟨q, hFlC w q hq, e⟩,
          fun k p => cC w (complexPlaceProjection w k) (complexPlaceProjection w p),
          fun f hf => relation_of_mem_localTypeFunctions _ (jC w) (complexPlaceProjection w) (fun g => ((hP K).1.2 w).sec _ g) _ _ hf⟩
      · have hv : v ∈ S := by
          rcases hu with hu | ⟨v', hv', e⟩
          · exact absurd hu (by simp)
          · rwa [Sum.inr.inj e]
        refine ⟨(FlF v).image (finitePlaceEmbeddingGL v), fun p hp => let ⟨q, hq, e⟩ := Finset.mem_image.1 hp; ⟨q, hFlF v q hq, e⟩,
          fun k p => cF v (finitePlaceProjection v k) (finitePlaceProjection v p), fun f hf => ?_⟩
        rw [eb v hv] at hf
        exact relation_of_mem_localTypeFunctions _ (finitePlaceEmbeddingGL v) (finitePlaceProjection v) (fun g => ((hP K).2 v).sec _ g) _ _ hf
    · intro v hv f hf
      rw [eg v hv] at hf
      exact invariant_of_mem_localTypeFunctions _ (finitePlaceEmbeddingGL v) _ (fun _ => rfl) hf
    · intro v hv f hinv
      rw [eg v hv]
      exact mem_localTypeFunctions_of_invariant _ (finitePlaceEmbeddingGL v) _ (fun _ => rfl) hinv
  exact of_facts hG hF hP hPr hfa hI hAdm hM hne
end InducedModule
end
end
section
namespace InducedModule
open AutomorphicRepComparison (InducedModuleAdmissible A2I)
theorem irreducible_quotient_of_admissible (h : InducedModuleAdmissible) : InducedHasIrreducibleQuotient := maximalQuotientImplication_holds grp finC placeStructure_holds ind0 indSt proj h
theorem lQ2 (h : InducedModuleAdmissible) (a : A2I) : AutomorphicRepComparison.LanglandsQuotientFinitePlaces := ((asEnd ind0 indSt finSp locFin locQ).2 a (irreducible_quotient_of_admissible h) fgFin infA quotientMapComposition_holds).1.1
theorem lQ3 (h : InducedModuleAdmissible) (a : A2I) : AutomorphicRepComparison.LanglandsQuotientConstantRealPart := ((asEnd ind0 indSt finSp locFin locQ).2 a (irreducible_quotient_of_admissible h) fgFin infA quotientMapComposition_holds).1.2
theorem lQ4 (h : InducedModuleAdmissible) (a : A2I) : AutomorphicRepComparison.LanglandsQuotientAllPlaces := (((asEnd ind0 indSt finSp locFin locQ).2 a (irreducible_quotient_of_admissible h) fgFin infA quotientMapComposition_holds).2 t5C).2 t5R
end InducedModule
end
