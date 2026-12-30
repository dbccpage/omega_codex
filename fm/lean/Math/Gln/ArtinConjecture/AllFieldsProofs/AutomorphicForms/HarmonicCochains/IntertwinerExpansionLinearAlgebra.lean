import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
set_option autoImplicit false
open scoped Topology Classical InnerProductSpace
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer
open UnitaryBaseChange.FlathDecompositionLemmas
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_ClassExp2

section lin
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {A : Module.End ℂ V} {B : Module.End ℂ W} {f : V →ₗ[ℂ] W}

theorem pow_int (h : ∀ x, f (A x) = B (f x)) (μ : ℂ) (k : ℕ) (x : V) :
    f (((A - μ • 1) ^ k) x) = ((B - μ • 1) ^ k) (f x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, Module.End.mul_apply]
    rw [ih]
    simp [h]

theorem gen_map (h : ∀ x, f (A x) = B (f x)) {μ : ℂ} {x : V} (hx : x ∈ Module.End.maxGenEigenspace A μ) :
    f x ∈ Module.End.maxGenEigenspace B μ := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A μ x).1 hx
  exact (Module.End.mem_maxGenEigenspace B μ _).2 ⟨k, by rw [← pow_int h, hk, map_zero]⟩

theorem gen_comap (h : ∀ x, f (A x) = B (f x)) (inj : Function.Injective f) {μ : ℂ} {x : V}
    (hx : f x ∈ Module.End.maxGenEigenspace B μ) : x ∈ Module.End.maxGenEigenspace A μ := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace B μ _).1 hx
  exact (Module.End.mem_maxGenEigenspace A μ x).2 ⟨k, inj (by rw [pow_int h, hk, map_zero])⟩

theorem alg_int {G : Type} [Monoid G] (σ : Representation ℂ G V) (τ : Representation ℂ G W)
    (h : ∀ g x, f (σ g x) = τ g (f x)) (t : MonoidAlgebra ℂ G) (x : V) :
    f (σ.asAlgebraHom t x) = τ.asAlgebraHom t (f x) := by
  induction t using MonoidAlgebra.induction_on with
  | of g => simp [h]
  | add a b ha hb => simp [ha, hb]
  | smul r a ha => simp [ha]

theorem gen_coord {I : Type} (Θ : (I →₀ V) →ₗ[ℂ] W) (inj : Function.Injective Θ) (A : Module.End ℂ V)
    (h : ∀ y, Θ (Finsupp.mapRange.linearMap A y) = B (Θ y)) (y : I →₀ V) (a : I) {μ : ℂ}
    (hy : Θ y ∈ Module.End.maxGenEigenspace B μ) : y a ∈ Module.End.maxGenEigenspace A μ :=
  gen_map (A := Finsupp.mapRange.linearMap A) (B := A) (f := Finsupp.lapply a) (fun _ => rfl)
    (gen_comap (A := Finsupp.mapRange.linearMap A) (B := B) h inj hy)

theorem span_bound {I C : Type} [AddCommGroup C] [Module ℂ C] (b : Module.Basis I ℂ C) (Θ : (I →₀ V) →ₗ[ℂ] W)
    {E : Type} [AddCommGroup E] [Module ℂ E] (ev : V →ₗ[ℂ] E) (hev : ∀ v, ev v = 0 → v = 0) (U0 : Submodule ℂ E) :
    ∃ Rg : Submodule ℂ W, Module.rank ℂ Rg ≤ Module.rank ℂ C * Module.rank ℂ U0 ∧
      ∀ y : I →₀ V, (∀ a, ev (y a) ∈ U0) → Θ y ∈ Rg := by
  let U := U0.comap ev
  refine ⟨LinearMap.range (Θ.comp (Finsupp.mapRange.linearMap U.subtype)), ?_, fun y hy => ?_⟩
  · refine (rank_range_le _).trans ?_
    rw [rank_finsupp', ← b.mk_eq_rank'']
    refine mul_le_mul' le_rfl (LinearMap.rank_le_of_injective (ev.restrict fun v (hv : v ∈ U) => hv) ?_)
    exact (injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (hev _ (congrArg Subtype.val e))
  refine ⟨Finsupp.onFinset y.support (fun a => (⟨y a, hy a⟩ : U))
    (fun a ha => Finsupp.mem_support_iff.2 fun e => ha (Subtype.ext e)), ?_⟩
  exact congrArg Θ (Finsupp.ext fun a => rfl)

end lin

section flath
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} {π : UnitaryContinuousRep H} {Z : Submodule ℂ π.E}
  (hZ : π.IrrSub Z) {X : URep G1} {Q : Type} [Finite Q] {C : Submodule ℂ (Q → X.E)} {I : Type}
  (b : Module.Basis I ℂ C)

def th : (I →₀ JSp X (ur hZ.irreducibleSubrep) j1 j2) →ₗ[ℂ] (Q → π.E) :=
  Finsupp.lsum ℂ fun i =>
    ({ toFun := fun T q => lf hZ T ((b i).1 q)
       map_add' := fun T T' => funext fun q => by rw [lift_add₂]; rfl
       map_smul' := fun c T => funext fun q => by rw [lift_smul₂]; rfl } :
      JSp X (ur hZ.irreducibleSubrep) j1 j2 →ₗ[ℂ] (Q → π.E))

theorem th_single (i : I) (T : JSp X (ur hZ.irreducibleSubrep) j1 j2) :
    th hZ b (Finsupp.single i T) = fun q => lf hZ T ((b i).1 q) := by
  rw [th, Finsupp.lsum_single]
  rfl

theorem th_ap (z : I →₀ JSp X (ur hZ.irreducibleSubrep) j1 j2) (q : Q) :
    th hZ b z q = ∑ i ∈ z.support, lf hZ (z i) ((b i).1 q) := by
  simp [th, Finsupp.sum, Finset.sum_apply]

theorem th_map (A : Module.End ℂ (JSp X (ur hZ.irreducibleSubrep) j1 j2)) (B : Module.End ℂ π.E)
    (h : ∀ T u, lf hZ (A T) u = B (lf hZ T u)) (z : I →₀ JSp X (ur hZ.irreducibleSubrep) j1 j2) :
    th hZ b (Finsupp.mapRange.linearMap A z) = B.compLeft Q (th hZ b z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | single i T =>
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, th_single, th_single]
    funext q
    exact h T _

variable {f : Gen2 j1 j2} {ip : JSp X (ur hZ.irreducibleSubrep) j1 j2 →ₗ⋆[ℂ] JSp X (ur hZ.irreducibleSubrep) j1 j2 →ₗ[ℂ] ℂ}
  (P : FlathSmoothTensorDecomposition f (ur hZ.irreducibleSubrep) X ip)
include P

theorem th_inj : Function.Injective (th (j1 := j1) (j2 := j2) hZ b) := by
  refine (injective_iff_map_eq_zero _).2 fun z e => Finsupp.ext fun i => ?_
  by_contra hne
  have h1 : ∀ q, ∑ j ∈ z.support, ip (z i) (z j) • (b j).1 q = 0 := fun q => by
    have := congrArg (adjoint (lf hZ (z i))) (congrFun e q)
    rw [th_ap, map_sum] at this
    simpa only [adjoint_lift_lift (G2 := G2) hZ P, Pi.zero_apply, map_zero] using this
  have h2 : ∑ j ∈ z.support, ip (z i) (z j) • b j = 0 := Subtype.ext (funext fun q => by
    simpa [Finset.sum_apply] using h1 q)
  have h3 := linearIndependent_iff'.1 b.linearIndependent z.support _ h2 i (Finsupp.mem_support_iff.2 hne)
  have h4 := P.pd.1 (z i) hne
  rw [h3] at h4
  simp at h4

theorem th_surj (lg : HasCompactOpenSubgroupBasis G2) {c : Q → π.E} (hc : ∀ p, c p ∈ Z) (hs : ∀ p, c p ∈ OpenFixedVectors π j2)
    (ad : ∀ T : JSp X (ur hZ.irreducibleSubrep) j1 j2, (fun p => adjoint (lf hZ T) (c p)) ∈ C) :
    ∃ z : I →₀ JSp X (ur hZ.irreducibleSubrep) j1 j2, th hZ b z = c := by
  obtain ⟨m, e, he⟩ := expand (G2 := G2) hZ P lg c hc hs
  refine ⟨∑ a, (b.repr ⟨_, ad (e a)⟩).mapRange (fun r => r • e a) (by simp), funext fun p => ?_⟩
  rw [map_sum, Finset.sum_apply, ← he p]
  refine Finset.sum_congr rfl fun a _ => ?_
  have key : ∀ r : I →₀ ℂ, th hZ b (r.mapRange (fun r => r • e a) (by simp)) p =
      lf hZ (e a) ((Finsupp.linearCombination ℂ b r : C).1 p) := by
    intro r
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [Finsupp.mapRange_add (fun x y => add_smul x y (e a)), map_add, Pi.add_apply, hx, hy, map_add]
      simp
    | single i r =>
      rw [Finsupp.mapRange_single, th_single]
      simp
      rfl
  rw [key, b.linearCombination_repr]

omit P in
def intertwinerLiftEvalAt (v : X.E) : JSp X (ur hZ.irreducibleSubrep) j1 j2 →ₗ[ℂ] π.E where
  toFun T := lf hZ T v
  map_add' T T' := by rw [lift_add₂]; rfl
  map_smul' c T := by rw [lift_smul₂]; rfl

omit P in
theorem eval_intertwiner_rep (h : G2) (v : X.E) (T : JSp X (ur hZ.irreducibleSubrep) j1 j2) :
    intertwinerLiftEvalAt hZ v (UnitaryMultiplicityRepresentation f X (ur hZ.irreducibleSubrep) h T) = π.ρ (j2 h) (intertwinerLiftEvalAt hZ v T) := rfl

omit P in
def intertwinerLiftLinear : JSp X (ur hZ.irreducibleSubrep) j1 j2 →ₗ[ℂ] (X.E →L[ℂ] π.E) where
  toFun T := lf hZ T
  map_add' T T' := lift_add₂ hZ T T'
  map_smul' c T := lift_smul₂ hZ c T

theorem bound (lg : HasCompactOpenSubgroupBasis G2) (τ : Representation ℂ G2 π.E)
    (hτ : ∀ h v, τ h v = π.ρ (j2 h) v) {K : Set G2} {D : Type} (t : D → MonoidAlgebra ℂ G2) (μ : D → ℂ)
    (U0 : Submodule ℂ (X.E →L[ℂ] π.E))
    (hU : ∀ T ∈ BoundedIntertwiners X π j1, (∀ v, T v ∈ Z) → (∀ k ∈ K, ∀ v, τ k (T v) = T v) →
      (∀ d v, T v ∈ Module.End.maxGenEigenspace (τ.asAlgebraHom (t d)) (μ d)) → T ∈ U0) :
    ∃ Rg : Submodule ℂ (Q → π.E), Module.rank ℂ Rg ≤ Module.rank ℂ C * Module.rank ℂ U0 ∧
      ∀ c : Q → π.E, (∀ p, c p ∈ Z) → (∀ p, c p ∈ OpenFixedVectors π j2) →
        (∀ T : JSp X (ur hZ.irreducibleSubrep) j1 j2, (fun p => adjoint (lf hZ T) (c p)) ∈ C) →
        (∀ k ∈ K, (fun p => τ k (c p)) = c) →
        (∀ d, c ∈ Module.End.maxGenEigenspace ((τ.asAlgebraHom (t d)).compLeft Q) (μ d)) → c ∈ Rg := by
  let R := UnitaryMultiplicityRepresentation f X (ur hZ.irreducibleSubrep)
  have hR : ∀ v h T, intertwinerLiftEvalAt (j1 := j1) (j2 := j2) hZ v (R h T) = τ h (intertwinerLiftEvalAt hZ v T) := fun v h T =>
    (eval_intertwiner_rep hZ h v T).trans (hτ _ _).symm
  have hA : ∀ d T v, lf hZ (R.asAlgebraHom (t d) T) v = τ.asAlgebraHom (t d) (lf hZ T v) := fun d T v =>
    alg_int (f := intertwinerLiftEvalAt (j1 := j1) (j2 := j2) hZ v) R τ (hR v) (t d) T
  let b := Module.Basis.ofVectorSpace ℂ C
  have inj := th_inj hZ b P
  obtain ⟨Rg, hr, hRg⟩ := span_bound b (th (j1 := j1) (j2 := j2) hZ b) (intertwinerLiftLinear (j1 := j1) (j2 := j2) hZ)
    (fun T e => by
      by_contra hne
      obtain ⟨u₀, h0⟩ := @exists_ne X.E X.nontriv 0
      exact h0 (eq_zero_of_lf_eq_zero hZ P hne (DFunLike.congr_fun e u₀))) U0
  refine ⟨Rg, hr, ?_⟩
  intro c hc hs ad hfix hgen
  obtain ⟨zz, ez⟩ := th_surj hZ b P lg hc hs ad
  have memU : ∀ a, intertwinerLiftLinear hZ (zz a) ∈ U0 := fun a => by
    refine hU _ (lf_mem_HomG hZ _) (lift_apply_mem hZ _) (fun k hk u₀ => ?_) fun d u₀ => ?_
    · have e1 := th_map hZ b (R k) (τ k) (fun T v => hR v k T) zz
      have e3 : Finsupp.mapRange.linearMap (R k) zz = zz := inj (e1.trans (by rw [ez]; exact hfix k hk))
      have e4 : R k (zz a) = zz a := DFunLike.congr_fun e3 a
      exact (hR u₀ k (zz a)).symm.trans (congrArg (intertwinerLiftEvalAt hZ u₀) e4)
    · have g1 := hgen d
      rw [← ez] at g1
      have g2 := gen_coord (th hZ b) inj (R.asAlgebraHom (t d))
        (th_map hZ b _ (τ.asAlgebraHom (t d)) (hA d)) zz a g1
      exact gen_map (A := R.asAlgebraHom (t d)) (B := τ.asAlgebraHom (t d)) (f := intertwinerLiftEvalAt hZ u₀) (fun T => hA d T u₀) g2
  exact ez ▸ hRg zz memU

end flath
end ArtinAllFieldsLemmas.JO3_d11_ClassExp2
