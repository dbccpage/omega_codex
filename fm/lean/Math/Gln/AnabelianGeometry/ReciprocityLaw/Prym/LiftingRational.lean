import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingSource
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.OperatorCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.LinearFunctional

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
open Module Function ProPGrothendieck.AbsoluteGenusZero.N LinearMap
open Polynomial (aeval)

variable {p : ℕ} [Fact p.Prime] {G E M U W : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E]
  [AddCommGroup M] [Module ℚ_[p] M] [AddCommGroup U] [Module ℚ_[p] U] [AddCommGroup W]
  [Module ℚ_[p] W] {C : Cy p G E} {S : Set G} {d : G}

theorem comp_aeval_mem {Ψ : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] W)} {A : End ℚ_[p] M}
    (h : ∀ ψ ∈ Ψ, ψ ∘ₗ A ∈ Ψ) (P : Polynomial ℚ_[p]) {ψ : M →ₗ[ℚ_[p]] W} (hψ : ψ ∈ Ψ) :
    ψ ∘ₗ aeval A P ∈ Ψ := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, comp_smul]
    exact Ψ.smul_mem a hψ
  | add P Q hP hQ => rw [map_add, comp_add]; exact add_mem hP hQ
  | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]; exact h _ ih

theorem stable_ratSpan {g : G → End ℚ_[p] W} {s : Set (W →ₗ[ℚ_[p]] E)}
    (h : ∀ j ∈ s, ∀ i, s4_op C g S i j ∈ Submodule.span (RationalSubfieldOfPadics p) s) :
    C.IsStableMapSet g S (Submodule.span (RationalSubfieldOfPadics p) s) := by
  have key (i) : Submodule.span (RationalSubfieldOfPadics p) s ≤
      (Submodule.span (RationalSubfieldOfPadics p) s).comap ((s4_op C g S i).restrictScalars (RationalSubfieldOfPadics p)) :=
    Submodule.span_le.2 fun j hj => h j hj i
  exact (stable_iff_forall_operator_mem C g S _).2 fun _ hj i => key i hj

variable [FiniteDimensional ℚ_[p] M] {g : G → End ℚ_[p] M} {L : Submodule (RationalSubfieldOfPadics p) (M →ₗ[ℚ_[p]] E)}
  {D : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] E)}

theorem IsSimpleSpace.exists_rational [FiniteDimensional ℚ_[p] W] (h : IsSimpleSpace C g S d D)
    (hD : Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E)) = D) (hL : IndependenceExtendsToPadics L) (stable : C.IsStableMapSet g S L)
    (g' : G → End ℚ_[p] W) (L' : Submodule (RationalSubfieldOfPadics p) (W →ₗ[ℚ_[p]] E))
    (Ψ : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] W)) (hL' : IndependenceExtendsToPadics L') (ne : L' ≠ ⊥) (stable' : C.IsStableMapSet g' S L')
    (top : ⨆ ψ ∈ Ψ, ψ.range = ⊤) (deck : ∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ)
    (equivariant : ∀ ψ ∈ Ψ, ∀ σ ∈ S, ψ ∘ₗ g σ = g' σ ∘ₗ ψ) (mem : ∀ ψ ∈ Ψ, ∀ j ∈ L', j ∘ₗ ψ ∈ D) :
    ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ ∀ j ∈ L', j ∘ₗ ψ ∈ L := by
  let D' := Submodule.span ℚ_[p] (L' : Set (W →ₗ[ℚ_[p]] E))
  let pull : (M →ₗ[ℚ_[p]] W) →ₗ[ℚ_[p]] (W →ₗ[ℚ_[p]] E) →ₗ[ℚ_[p]] M →ₗ[ℚ_[p]] E :=
    (llcomp ℚ_[p] M W E).flip
  have eq_zero (j : W →ₗ[ℚ_[p]] E) (hj : ∀ ψ ∈ Ψ, j ∘ₗ ψ = 0) : j = 0 := by
    rw [← ker_eq_top, eq_top_iff, ← top]
    exact iSup₂_le fun ψ hψ => range_le_ker_iff.2 (hj ψ hψ)
  have pull_mem (ψ) (hψ : ψ ∈ Ψ) : D' ≤ D.comap (pull ψ) := Submodule.span_le.2 (mem ψ hψ)
  have pull_op (ψ) (hψ : ψ ∈ Ψ) (j) : ∀ i, pull ψ (s4_op C g' S i j) = s4_op C g S i (pull ψ j)
    | .inl _ => rfl
    | .inr σ => congrArg (C.t σ.1⁻¹ ∘ₗ j ∘ₗ ·) (equivariant ψ hψ σ σ.2).symm
  obtain ⟨j, hj, hj₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨ψ, hψ, hjψ⟩ : ∃ ψ ∈ Ψ, j ∘ₗ ψ ≠ 0 := by
    by_contra! none
    exact hj₀ (eq_zero j none)
  obtain ⟨r, r_ne, r_mem, r_op⟩ := s4_proj L hL (pull ψ j) (hD.ge (mem ψ hψ j hj)) hjψ
  obtain ⟨φ, hφ : ∀ x ∈ L', φ x = r (pull ψ x)⟩ :=
    s4_ext L' hL' (r ∘ₗ (pull ψ).restrictScalars (RationalSubfieldOfPadics p))
  have φ_mem : D' ≤ D.comap φ := Submodule.span_le.2 fun x hx =>
    hD.le (Submodule.subset_span (show φ x ∈ L from hφ x hx ▸ r_mem _))
  have φ_op (i) : Set.EqOn (φ ∘ₗ s4_op C g' S i) (s4_op C g S i ∘ₗ φ) D' := eqOn_span' fun x hx => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ _ ((stable_iff_forall_operator_mem C g' S _).1 stable' x hx i), hφ x hx,
      pull_op ψ hψ]
    exact r_op _ (fun y hy => (stable_iff_forall_operator_mem C g S _).1 stable y hy i) _ (hD.ge (mem ψ hψ x hx))
  obtain ⟨s, hs⟩ : Ψ.FG := IsNoetherian.noetherian Ψ
  obtain ⟨_, ⟨ψ', hψ', rfl⟩, agree⟩ := s4_dens (s4_op C g S) (s4_op C g' S) D D' (Ψ.map pull)
    (fun i x hx => (stable_iff_forall_operator_mem C g' S _).1 (stable_span stable') x hx i)
    (fun D₀ le hD₀ => h.simple D₀ le ((stable_iff_forall_operator_mem C g S _).2 hD₀))
    (by rintro _ ⟨ψ, hψ, rfl⟩ x hx; exact ⟨pull_mem ψ hψ hx, pull_op ψ hψ x⟩)
    (by
      rintro f hf _ ⟨ψ, hψ, rfl⟩
      obtain ⟨P, hP⟩ := h.commutant f fun j hj =>
        ⟨(hf j hj).1, fun i => (hf j hj).2 (.inl i), fun σ hσ => (hf j hj).2 (.inr ⟨σ, hσ⟩)⟩
      exact ⟨_, ⟨_, comp_aeval_mem deck P hψ, rfl⟩, fun x hx => (hP _ (pull_mem ψ hψ hx)).symm⟩)
    (s.toList.map pull)
    (List.forall_mem_map.2 fun x hx => ⟨x, hs.le (Submodule.subset_span (s.mem_toList.1 hx)), rfl⟩)
    φ (fun x hx => ⟨φ_mem hx, fun i => φ_op i hx⟩) fun x _ hx => by
      have : Ψ ≤ ker (pull.flip x) := hs.ge.trans <| Submodule.span_le.2 fun y hy =>
        hx _ (List.mem_map.2 ⟨y, s.mem_toList.2 hy, rfl⟩)
      rw [eq_zero x this, map_zero]
  have key (x) (hx : x ∈ L') : x ∘ₗ ψ' = r (pull ψ x) :=
    (agree x (Submodule.subset_span hx)).trans (hφ x hx)
  exact ⟨ψ', hψ', fun e => r_ne (by rw [← key j hj, e, LinearMap.comp_zero]),
    fun x hx => key x hx ▸ r_mem _⟩

theorem IsSimpleSpace.hasRationalMaps (h : IsSimpleSpace C g S d (equivariantMapSubmodule C g))
    (hD : Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E)) = equivariantMapSubmodule C g) (hL : IndependenceExtendsToPadics L)
    (stable : C.IsStableMapSet g S L) (one : g 1 = 1) : HasRationalMaps C g L S d := by
  intro U _ _ _ r L' Ψ hL' quaternion ne hΨ matrices
  generalize hW : ⨆ ψ ∈ Ψ, ψ.range = W at matrices
  have mem (ψ) (hψ : ψ ∈ Ψ) (v) : ψ v ∈ W :=
    hW.le (Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hψ ⟨v, rfl⟩))
  have eq_top (T : Submodule ℚ_[p] W) (hT : ∀ ψ hψ v, ⟨_, mem ψ hψ v⟩ ∈ T) : T = ⊤ := by
    rw [← T.comap_map_eq_of_injective W.injective_subtype, Submodule.comap_subtype_eq_top]
    exact hW.ge.trans (iSup₂_le fun ψ hψ _ ⟨v, hv⟩ => ⟨_, hT ψ hψ v, hv⟩)
  let coord (i : Fin r) : W →ₗ[ℚ_[p]] U := proj i ∘ₗ W.subtype
  have columns (γ) (hγ : γ ∈ insert 1 S) : ∃ e : Fin r → U →ₗ[ℚ_[p]] W,
      (∀ i k, ∀ j ∈ L', C.t γ⁻¹ ∘ₗ j ∘ₗ coord i ∘ₗ e k ∈ L') ∧
        ∀ ψ hψ v, ⟨_, mem ψ hψ (g γ v)⟩ = ∑ k, e k (ψ v k) := by
    obtain ⟨B, keeps, acts, image⟩ := matrices γ hγ
    refine ⟨fun k => (pi fun i => B i k).codRestrict W (image · k), keeps, fun ψ hψ v => ?_⟩
    ext i
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    exact acts ψ hψ v i
  choose! e keeps acts using columns
  let LW := Submodule.span (RationalSubfieldOfPadics p) {x | ∃ j ∈ L', ∃ i, x = j ∘ₗ coord i}
  let gW (γ : G) : End ℚ_[p] W := ∑ k, e γ k ∘ₗ coord k
  let ΨW : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] W) := Ψ.comap (llcomp ℚ_[p] M W (Fin r → U) W.subtype)
  have generator (j) (hj : j ∈ L') (i) : j ∘ₗ coord i ∈ LW := Submodule.subset_span ⟨j, hj, i, rfl⟩
  have independent : IndependenceExtendsToPadics LW := by
    refine s5_holds p r E U W L' coord (e 1) hL' (eq_top _ fun ψ hψ v => ?_) fun j hj i k => ?_
    · have := acts 1 (.inl rfl) ψ hψ v
      simp only [one, End.one_apply] at this
      exact this ▸ sum_mem fun k _ => Submodule.mem_iSup_of_mem k ⟨_, rfl⟩
    · simpa only [inv_one, C.mul.1, End.one_eq_id, LinearMap.id_comp] using
        keeps 1 (.inl rfl) i k j hj
  have neW : LW ≠ ⊥ := fun bot => ne <| eq_bot_iff.2 fun ψ hψ =>
    LinearMap.ext fun v => funext fun i => ((hΨ ψ hψ).2 i).1 v fun j hj =>
      LinearMap.congr_fun (bot.le (generator j hj i)) ⟨_, mem ψ hψ v⟩
  have stableW : C.IsStableMapSet gW S LW := stable_ratSpan <| by
    rintro _ ⟨j, hj, i, rfl⟩ (k | σ)
    · exact generator _ (quaternion j hj k) i
    · refine Set.mem_of_eq_of_mem (LinearMap.ext fun w => ?_)
        (LW.sum_mem (t := .univ) fun k _ => generator _ (keeps σ (.inr σ.2) i k j hj) k)
      simp [s4_op, gW]
  have top : ⨆ ψ ∈ ΨW, LinearMap.range ψ = ⊤ := eq_top _ fun ψ hψ v =>
    Submodule.mem_iSup_of_mem (ψ.codRestrict W (mem ψ hψ)) (Submodule.mem_iSup_of_mem hψ ⟨v, rfl⟩)
  have equivariant (ψ) (hψ : ψ ∈ ΨW) (σ) (hσ : σ ∈ S) : ψ ∘ₗ g σ = gW σ ∘ₗ ψ :=
    LinearMap.ext fun v => (acts σ (.inr hσ) _ hψ v).trans (by simp [gW, coord])
  have pull_mem (ψ) (hψ : ψ ∈ ΨW) :
      LW ≤ ((equivariantMapSubmodule C g).comap (lcomp ℚ_[p] E ψ)).restrictScalars (RationalSubfieldOfPadics p) := Submodule.span_le.2 <| by
    rintro _ ⟨j, hj, i, rfl⟩
    exact ((hΨ _ hψ).2 i).2 j hj
  obtain ⟨ψ, hψ, hψ₀, rational⟩ := h.exists_rational hD hL stable gW LW ΨW independent neW stableW top
    (fun ψ hψ => (hΨ _ hψ).1) equivariant pull_mem
  exact ⟨_, hψ, fun zero => hψ₀ (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun zero v)),
    fun j hj i => rational _ (generator j hj i)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
