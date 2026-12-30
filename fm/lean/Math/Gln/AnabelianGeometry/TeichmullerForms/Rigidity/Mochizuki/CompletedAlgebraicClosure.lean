import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.GaloisTheory
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.HodgeTate
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.TateInvariants

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Filter Topology Submodule

variable {p : ℕ} [hp : Fact p.Prime] {k C F E Ω A : Type} {P : ProfiniteGrp.{0}} [NormedField k]
  [NontriviallyNormedField C] [NormedAlgebra k C] [NormedAlgebra ℚ_[p] C]

variable (p) in
def IsInvariant (M : OpenNormalSubgroup P) (σ : k ≃+* k) (α : P ≃ₜ* P) (β : P → C) : Prop :=
  ∀ τ : C →ₐ[ℚ_[p]] C, Isometry τ → (∀ c, τ (algebraMap k C c) = algebraMap k C (σ c)) →
    ∀ γ ∈ M, α γ ∈ M → β (α γ) = τ (β γ)

theorem norm_eq_of_extension {σ : k ≃+* k} {τ : C →ₐ[ℚ_[p]] C} (iso : Isometry τ)
    (h : ∀ c, τ (algebraMap k C c) = algebraMap k C (σ c)) (c : k) : ‖σ c‖ = ‖c‖ := by
  rw [← norm_algebraMap' C, ← h, iso.norm_map_of_map_zero (map_zero τ), norm_algebraMap']

variable (C) in
theorem IsDualBasis.padic {ι : Type} [DecidableEq ι] {M : Subgroup P} {e : ι → P} {β : ι → P → ℤ_[p]}
    (h : IsDualBasis M e β) : IsDualBasis M e fun i γ => padic C (β i γ) :=
  ⟨h.1, fun i => ⟨(AddMonoidHomClass.isometry_of_norm _ norm_padic).continuous.comp_continuousOn (h.2 i).1,
    fun a ha b hb => by rw [(h.2 i).2 a ha b hb, map_add]⟩, by simp [h.3]⟩

namespace Cover
variable [IsUltrametricDist k] [IsAlgClosed k] [CharZero k] [CompleteSpace C] [Field F] [Algebra k F]
  [IsFunctionField k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [MulSemiringAction P E]
  [IsGalois F E] [Field Ω] [Algebra k Ω] [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω] [IsScalarTower k F Ω]
  [IsGalois F Ω] [IsAlgClosed Ω] [NormedCommRing A] [CompleteSpace A] [IsUltrametricDist A] [NormOneClass A]
  [NormedAlgebra C A] [Algebra Ω A] [Algebra k A] [IsScalarTower k C A] [IsScalarTower k Ω A]
  [MulSemiringAction Gal(Ω/F) A] [SMulDistribClass Gal(Ω/F) Ω A] [IsIsometricSMul Gal(Ω/F) A]
  [SMulCommClass Gal(Ω/F) C A] (X : Cover p k F E P) (hC : DenseRange (algebraMap k C))

variable (Ω A) in
def embed : E →+* A := (algebraMap Ω A).comp (algebraMap E Ω)

variable (Ω) in
def HasImage (M : OpenNormalSubgroup P) (β : P → C) (w : A) : Prop :=
  IsCoboundary (M.toSubgroup.comap (X.proj Ω)) (⊤ : Subalgebra C A) fun γ =>
    β (X.proj Ω γ) • 1 - padic C (X.roots.kummer (algebraMap F Ω X.t) γ) • w

variable (Ω A) in
def Splits (M : OpenNormalSubgroup P) (φ : E) (β : P → C) : Prop :=
  ∃ u ∈ completed A hC (inside k (algebraMap F Ω X.t)), u - embed Ω A φ ∈ completed A hC (outside k (algebraMap F Ω X.t)) ∧
    ∀ γ, X.proj Ω γ ∈ M → γ • u - u = β (X.proj Ω γ) • 1

variable (Ω) in
structure IsHodgeTateBasis (M : OpenNormalSubgroup P) {n : ℕ} (β : Fin n → P → C) (w : Fin n → A) : Prop where
  hasImage (c : Fin n → C) : X.HasImage Ω M (∑ i, c i • β i) (embed Ω A (algebraMap F E (X.t / X.r)) * ∑ i, c i • w i)
  span_eq : span C (Set.range w) = span C (embed Ω A '' X.forms M)
  norm_le {K : ℝ} : (∀ f ∈ X.level M, gaussNorm k (algebraMap F Ω X.t)
    (derivative k (algebraMap F Ω X.t) (algebraMap E Ω f) / algebraMap E Ω f) ≤ K) →
      ∀ i, ‖w i‖ ≤ ‖embed Ω A (algebraMap F E X.r)‖ * K
  splits : ∀ φ ∈ X.level M, ∃ c : Fin n → C, X.Splits Ω A hC M φ (∑ i, c i • β i)
  kernel (c : Fin n → C) : ∑ i, c i • w i = 0 →
    c ∈ span C {c : Fin n → C | ∃ φ ∈ X.level M, X.Splits Ω A hC M φ (∑ i, c i • β i)}
  tate : ∃ K > 0, ∀ w x : A, ∀ δ > 0, (∀ γ, X.proj Ω γ ∈ M → γ • w = w) → (∀ γ, X.proj Ω γ ∈ M →
    ‖γ • x - x - padic C (X.roots.kummer (algebraMap F Ω X.t) γ) • w‖ ≤ δ) → ‖w‖ ≤ K * δ

variable (h : IsCompletion k (algebraMap F Ω X.t) A)
include h

theorem exists_isHodgeTateBasis_of_level {M : OpenNormalSubgroup P} {L : Type} [Field L] [Algebra k L] [Algebra F L]
    [IsScalarTower k F L] [IsFunctionField k L] (φ : L →ₐ[F] E) (range : φ.fieldRange = X.level M)
    (forms : X.forms M = φ '' polar k (algebraMap F L X.t))
    (pencil : IsCanonicalPencil k (algebraMap F L X.t) (algebraMap F L X.r)) {e : Fin (2 * genus k L) → P}
    {β : _ → P → ℤ_[p]} (basis : IsDualBasis M.toSubgroup e β) (kummer : ∀ i n, ∃ (y : E) (f : L), y ≠ 0 ∧
      y ^ p ^ n = φ f ∧ (∀ v : Place k L, (p : ℤ) ^ n ∣ v.ord f) ∧ ∀ γ ∈ M, γ • y = X.roots.pow n (β i γ) • y) :
    ∃ w : _ → A, X.IsHodgeTateBasis Ω hC M (fun i γ => padic C (β i γ)) w := by
  let : Algebra L Ω := ((algebraMap E Ω).comp φ).toAlgebra
  let : Algebra L A := ((embed Ω A).comp (φ : L →+* E)).toAlgebra
  have : IsScalarTower F L Ω := .of_algHom ((IsScalarTower.toAlgHom F E Ω).comp φ)
  have : IsScalarTower L Ω A := .of_algebraMap_eq' rfl
  have := IsScalarTower.to₁₃₄ k F L Ω
  have := IsScalarTower.to₁₃₄ k F E Ω
  have := IsGalois.tower_top_of_isGalois F L Ω
  have := IsParameter.of_transcendental pencil.transcendental
  let ρ : Gal(Ω/L) →* Gal(Ω/F) := .mk' (·.restrictScalars F) fun _ _ => rfl
  let := MulSemiringAction.compHom A ρ
  have : SMulDistribClass Gal(Ω/L) Ω A := ⟨fun γ => smul_distrib_smul (ρ γ)⟩
  have : IsIsometricSMul Gal(Ω/L) A := ⟨fun γ => isometry_smul A (ρ γ)⟩
  have : SMulCommClass Gal(Ω/L) C A := ⟨fun γ => smul_comm (ρ γ)⟩
  have mem γ : X.proj Ω (ρ γ) ∈ M := X.proj_mem_iff.2 (range ▸ fun _ ⟨y, e⟩ => e ▸ γ.commutes y)
  have lift {γ} (hγ : X.proj Ω γ ∈ M) : ∃ g, ρ g = γ :=
    ⟨.ofRingEquiv (f := γ.toRingEquiv) fun y => X.proj_mem_iff.1 hγ _ (range.le ⟨y, rfl⟩), rfl⟩
  have base x : embed Ω A (algebraMap F E x) = algebraMap L A (algebraMap F L x) := congrArg _ (φ.commutes x).symm
  have ht := IsScalarTower.algebraMap_apply F L Ω X.t
  rw [ht] at h
  choose y f y0 pow dvd eigen using kummer
  have hf i : X.roots.Represents (f i) fun γ => β i (X.proj Ω (ρ γ)) := by
    refine ⟨dvd i, fun n γ => toZModPow_eq_iff.1 ?_⟩
    have : algebraMap E Ω (y i n) ^ p ^ n = algebraMap L Ω (f i n) := by rw [← map_pow, pow]; rfl
    refine X.roots.toZModPow_kummer (by simp [← this, y0]) this ((X.proj_smul (ρ γ) _).symm.trans ?_)
    rw [eigen _ _ _ (mem γ)]
    exact map_smul (IsScalarTower.toAlgHom k E Ω) _ _
  choose w hw x hx using fun i => h.exists_tendsto_dlog C pencil (hf i)
  obtain ⟨onto, split, kernel⟩ := h.hodgeTate pencil hC (β := fun i γ => β i (X.proj Ω (ρ γ)))
    (Fintype.linearIndependent_iff.2 fun c hc i => by
      obtain ⟨γ, hγ⟩ := X.proj_surjective Ω (e i)
      obtain ⟨γ, rfl⟩ := lift (hγ ▸ basis.mem i)
      simpa [hγ, basis.apply_eq] using congrFun hc γ) hf hw
  rw [← ht] at split kernel hx
  have splits {a : L} {c : _ → C} (h : (algebraMap L A a, ∑ i, c i • fun γ => padic C (β i (X.proj Ω (ρ γ)))) ∈
      splittings Gal(Ω/L) (completed A hC (inside k (algebraMap F Ω X.t))) (completed A hC (outside k (algebraMap F Ω X.t)))) :
      X.Splits Ω A hC M (φ a) (∑ i, c i • fun γ => padic C (β i γ)) := by
    refine h.imp fun u hu => ⟨hu.1, hu.2.1, fun γ hγ => ?_⟩
    obtain ⟨γ, rfl⟩ := lift hγ
    exact (hu.2.2 γ).trans (by simp only [Finset.sum_apply, Pi.smul_apply])
  refine ⟨w, fun c => ⟨∑ i, c i • x i, trivial, fun γ hγ => ?_⟩, by rw [onto, forms, Set.image_image]; rfl,
    fun hK i => le_of_tendsto' (hw i).norm fun n => ?_, range ▸ fun _ ⟨a, e⟩ => e ▸ (split a).imp fun _ => splits,
    fun c hc => span_mono (by exact fun c ⟨a, ha⟩ => ⟨_, range.le ⟨a, rfl⟩, splits ha⟩) (kernel c hc), ?_⟩
  · obtain ⟨γ, rfl⟩ := lift hγ
    simp only [Finset.smul_sum, Finset.sum_apply, Finset.sum_smul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, mul_smul_comm, smul_comm (padic C _), Pi.smul_apply, smul_assoc, ← smul_sub, ← smul_sub, base, map_div₀]
    exact congrArg _ (hx i γ)
  · rw [dlog, mul_div_assoc, map_mul, base]
    refine norm_mul_le_of_le le_rfl ((h.1 (algebraMap L Ω _)).trans_le ?_)
    rw [map_div₀, algebraMap_derivative, ← ht]
    exact hK _ (range.le ⟨_, rfl⟩)
  · obtain ⟨K, hK, tate⟩ := h.tate C X.roots
    rw [← ht] at tate
    exact ⟨K, hK, fun w x δ hδ hw hx => tate w x δ hδ (fun γ => hw _ (mem γ)) fun γ => hx _ (mem γ)⟩

theorem exists_isHodgeTateBasis (M : OpenNormalSubgroup P) : ∃ (n : ℕ) (e : Fin n → P) (β : Fin n → P → C) (w : Fin n → A),
    IsDualBasis M.toSubgroup e β ∧ X.IsHodgeTateBasis Ω hC M β w := by
  obtain ⟨e, β, basis⟩ := X.dualBasis M
  obtain ⟨w, hw⟩ := X.exists_isHodgeTateBasis_of_level hC h (X.level M).val (X.level M).fieldRange_val rfl
    (X.pencil_level M) basis fun i => X.kummer (basis.2 i)
  exact ⟨_, e, _, w, basis.padic C, hw⟩

include hC in
theorem exists_extension {σ : k ≃+* k} {α : P ≃ₜ* P} {s : Finset E} (lifts : Lifts σ α s) (ht : algebraMap F E X.t ∈ s)
    {τ : C →ₐ[ℚ_[p]] C} (iso : Isometry τ) (hτ : ∀ c, τ (algebraMap k C c) = algebraMap k C (σ c)) :
    ∃ (ε : Ω →+* Ω) (f : A →+* A), Continuous f ∧ (∀ c, ε (algebraMap k Ω c) = algebraMap k Ω (σ c)) ∧
      ε (algebraMap F Ω X.t) = algebraMap F Ω X.t ∧ (∀ x, f (algebraMap Ω A x) = algebraMap Ω A (ε x)) ∧
      (∀ y ∈ s, f (embed Ω A y) = embed Ω A y) ∧ (∀ (c : C) x, f (c • x) = τ c • f x) ∧ ∀ γ' : Gal(Ω/F), ∃ γ,
        X.proj Ω γ = α.symm (X.proj Ω γ') ∧ (∀ x, ε (γ • x) = γ' • ε x) ∧ ∀ x, f (γ • x) = γ' • f x := by
  have := IsScalarTower.to₁₃₄ k F E Ω
  have : IsAlgClosure E Ω := ⟨‹_›, .tower_top (K := F) E⟩
  obtain ⟨e, const, conj, fix⟩ := lifts
  obtain ⟨ε, hε⟩ : ∃ ε : Ω ≃+* Ω, ∀ y, ε (algebraMap E Ω y) = algebraMap E Ω (e y) :=
    ⟨_, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e⟩
  replace const c : ε (algebraMap k Ω c) = algebraMap k Ω (σ c) := by simp only [IsScalarTower.algebraMap_apply k E Ω, hε, const]
  replace ht : ε (algebraMap F Ω X.t) = algebraMap F Ω X.t := by rw [IsScalarTower.algebraMap_apply F E Ω, hε, fix _ ht]
  obtain ⟨f, isof, hf⟩ := h.exists_extension (ε : Ω →+* Ω) σ (norm_eq_of_extension iso hτ) const ht
  refine ⟨ε, f, isof.continuous, const, ht, hf, fun y hy => by simp [embed, hf, hε, fix y hy], fun c x => ?_, fun γ' => ?_⟩
  · refine hC.induction_on c (isClosed_eq (isof.continuous.comp (continuous_id.smul continuous_const))
      (iso.continuous.smul continuous_const)) fun c => ?_
    rw [hτ, algebraMap_smul, algebraMap_smul]
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply k Ω A, map_mul, hf, RingHom.coe_coe, const]
  have key y : ε.symm (γ' • ε (algebraMap E Ω y)) = algebraMap E Ω (α.symm (X.proj Ω γ') • y) := by
    rw [ε.symm_apply_eq, hε, hε, conj, α.apply_symm_apply, proj_smul]
  let γ : Gal(Ω/F) := .ofRingEquiv (f := ε.trans (γ'.toRingEquiv.trans ε.symm)) fun y => by
    rw [IsScalarTower.algebraMap_apply F E Ω]
    exact (key _).trans (by rw [X.smul_algebraMap])
  have hγ x : ε (γ • x) = γ' • ε x := ε.apply_symm_apply _
  exact ⟨γ, X.proj_eq key, hγ, fun x => h.2.induction_on x
    (isClosed_eq (isof.continuous.comp (continuous_const_smul γ)) (isof.continuous.const_smul γ')) fun x => by
      simp only [conj_algebraMap, hf, RingHom.coe_coe, hγ]⟩

theorem isInvariant_of_splits {M : OpenNormalSubgroup P} {φ : E} {β : P → C} (split : X.Splits Ω A hC M φ β) :
    ∃ s : Finset E, ∀ (σ : k ≃+* k) α, Lifts σ α s → IsInvariant p M σ α β := by
  classical
  refine ⟨{algebraMap F E X.t, φ}, fun σ α lifts τ iso hτ g hg hg' => ?_⟩
  obtain ⟨ε, f, cont, const, ht, hf, fix, smul, conj⟩ := X.exists_extension hC h lifts (by simp) iso hτ
  obtain ⟨u, hu, hv, e⟩ := split
  have norm := norm_eq_of_extension iso hτ
  obtain ⟨c, hc⟩ := (h.isConnectedPair hC (norm_prime_lt_one p k C)).exists_constant
    (sub_mem (map_mem_completed cont ε σ const (by simp [norm]) ht hf hu) hu) (by
      simpa [fix φ (by simp)] using sub_mem (map_mem_completed cont ε σ const (by simp [norm]) (by simp [ht]) hf hv) hv)
  obtain ⟨γ', hγ'⟩ := X.proj_surjective Ω (α g)
  obtain ⟨γ, hγ, -, conj⟩ := conj γ'
  rw [hγ', α.symm_apply_apply] at hγ
  have := congrArg f (e γ (hγ ▸ hg))
  rw [map_sub, conj, smul, eq_add_of_sub_eq hc, smul_add, smul_comm, smul_one, add_sub_add_left_eq_sub, e γ' (hγ' ▸ hg'),
    hγ, hγ', map_one] at this
  exact (algebraMap_isometry C A).injective (by simpa only [Algebra.algebraMap_eq_smul_one])

theorem eq_zero_of_isInvariant (tate : IsTateField p (algebraMap k C)) {M : OpenNormalSubgroup P} {β : P → C} {w : A}
    (image : X.HasImage Ω M β w) (mem : w ∈ span C (Set.range (embed Ω A (E := E))))
    (fixed : ∀ γ, X.proj Ω γ ∈ M → γ • w = w) (invariant : ∀ s : Finset E, ∃ s' : Finset k, ∀ σ : k ≃+* k,
      (∀ c ∈ s', σ c = c) → ∃ α, Lifts σ α s ∧ IsInvariant p M σ α β) : w = 0 := by
  classical
  have := IsScalarTower.to₁₃₄ k F E Ω
  obtain ⟨ι, e⟩ := Module.Free.exists_basis k E
  have independent : LinearIndependent C fun i => embed Ω A (e i) := h.linearIndependent tate.1
    (e.linearIndependent.map_injOn (IsScalarTower.toAlgHom k E Ω).toLinearMap (algebraMap E Ω).injective.injOn)
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := C) (v := fun i => embed Ω A (e i))).1 <|
    (span_le (s := Set.range (embed Ω A (E := E))) (p := span C _)).2 (Set.range_subset_iff.2 fun y => span_le_restrictScalars k C _ <| by
      rw [Set.range_comp' (embed Ω A)]
      exact apply_mem_span_image_of_mem_span
        ((IsScalarTower.toAlgHom k Ω A).comp (IsScalarTower.toAlgHom k E Ω)).toLinearMap (e.mem_span y)) mem
  obtain ⟨s, hs⟩ := invariant (insert (algebraMap F E X.t) (c.support.image e))
  refine hc ▸ Finset.sum_eq_zero fun i hi => smul_eq_zero_of_left (tate.2 s _ fun σ τ a iso hτ hσ ha => ?_) _
  obtain ⟨α, lifts, invariant⟩ := hs σ hσ
  obtain ⟨ε, f, -, const, ht, -, fix, smul, conj⟩ := X.exists_extension tate.1 h lifts (by simp) iso hτ
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (M.isOpen.inter (M.isOpen.preimage (map_continuous α.symm))) ⟨M.one_mem, by simp⟩
  obtain ⟨_, _, _, _, -, basis⟩ := X.exists_isHodgeTateBasis tate.1 h N
  obtain ⟨K, -, bound⟩ := basis.tate
  obtain ⟨x, -, hx⟩ := image
  have twist : f w - padic C a • w = 0 := by
    refine eq_zero_of_norm_le_mul K fun δ hδ => bound _ (padic C a • (x - f x)) δ hδ ?_ ?_
    all_goals
      intro γ' hγ'
      obtain ⟨γ, hγ, εconj, fconj⟩ := conj γ'
      have mem : X.proj Ω γ ∈ M := hγ ▸ (hN hγ').2
    · rw [smul_sub, smul_comm, ← fconj, fixed γ mem, fixed γ' (hN hγ').1]
    have h₁ := congrArg f (hx γ mem)
    have h₂ := hx γ' (hN hγ').1
    have h₃ := invariant τ iso hτ _ (hN hγ').2 (by rw [α.apply_symm_apply]; exact (hN hγ').1)
    have h₄ (b : ℤ_[p]) : τ (padic C b) = padic C b := τ.commutes b
    have h₅ := X.roots.kummer_conj (a := a) ε εconj (IsParameter.ne_zero k _) (γ.commutes _) ht
      fun n ζ hζ => by rw [const, ha n ζ hζ]
    refine (norm_le_zero_iff.2 ?_).trans hδ.le
    simp only [map_sub, fconj, smul, hγ, ← h₃, h₄, h₅, α.apply_symm_apply, map_one, smul_sub, smul_comm γ' (_ : C)] at h₁ h₂ ⊢
    simp only [Algebra.smul_def, map_mul] at h₁ h₂ ⊢
    linear_combination algebraMap C A (padic C a) * (h₂ - h₁)
  refine sub_eq_zero.1 (linearIndependent_iff'.1 independent _ (fun i => τ (c i) - (a : ℚ_[p]) • c i) ?_ i hi)
  rw [← twist, ← hc, Finsupp.sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul, fix _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)), sub_smul, Algebra.smul_def _ (c i), mul_smul]
  rfl

end Cover

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
