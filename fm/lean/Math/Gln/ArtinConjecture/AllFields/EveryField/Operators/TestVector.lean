import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.TruncatedKernel
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {𝔰 : Stage Q K F} {A : Type} [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A] {u : P} (τ : 𝔰.Twist Λ A) (X : Side p K)

include X in
theorem isVec_mu {R B : Type} [CommRing R] [Ring B] [Algebra R B] {j : Z2 p →+* R} {J : Subgroup (GL (Fin N) (𝒦 u))} {σ : _ → B} (ty : IsType J σ) {S M}
    {la : (Af K)ˣ → A} (cls : IsClassFn S la) (cond : Cond N 𝔰 u M la) {ℓ : A →+ R} (cts : ContinuousOnFG Λ ℓ)
    (lin : ∀ (z : Z2 p) a, ℓ (algebraMap _ Λ (toW ((z : PadicAlgCl p) : ℂ_[p])) • a) = j z * ℓ a) {C : Submodule Λ A} (fg : C.FG) :
    IsVec τ S M C j J σ (muTest τ J σ la ℓ) := isVec_muTest X ty cls cts cond lin fg

set_option maxHeartbeats 800000 in
theorem exists_vecOp (int : ∀ x, ∃ z : Λ, τ.ψ x = algebraMap Λ A z) (L : At N (GL (Fin N) (𝒦 u)) {𝔰.X.pl u}) (hL : L.loc = GeneralLinearGroup.map (𝔰.X.π u))
    (M : ℕ) [NeZero M] : ∃ C₀ : Submodule Λ A, C₀.FG ∧ ∀ C ≥ C₀, C.FG → (∃ pr : A →+ C, ∀ a : C, pr a = a) → ∀ S₀ S, wild p K ⊆ S₀ → S₀ ⊆ S → τ.IsGlobal S →
      ∀ (R B : Type) [CommRing R] [Ring B] [Algebra R B] (j : Z2 p →+* R) (J) (σ : _ → B), IsType J σ →
        ∃ Z : _ → IndOp R X S₀ (L.nat X) J σ ∅, IsVecOp τ S M C j Z := by
  obtain ⟨C₀, f, bd⟩ := exists_bound N (offOf u τ) int M
  refine ⟨C₀, f, fun C le fg ⟨pr, hpr⟩ S₀ S w sub gl R B _ _ _ j J σ ty => ?_⟩
  let _ : TopologicalSpace B := ⊥
  have _ : DiscreteTopology B := ⟨rfl⟩
  replace int (x) (a) (m : a ∈ C) : τ.ψ x * a ∈ C := by obtain ⟨z, e⟩ := int x; rw [e, ← Algebra.smul_def]; exact C.smul_mem z m
  choose c hc using fun s : List (Kx N N K) => PartialKernel.exists_c (offOf u τ) gl.1 (s.map (filteredMapsVertex k))
  obtain ⟨ρ, pa⟩ : ∃ ρ, IsPart S L (PartialKernel.rep N Λ (F u) (PartialKernel.psi 𝔰 τ.ψ u)) c τ.χ ρ := PartialKernel.isPart gl.1 hL hc
  obtain ⟨e⟩ := piece_incl (N := N) (u := u) fg int
  obtain ⟨ρ', eρ⟩ := exists_restrict ρ e.inj fun γ D => exists_incl fg fun α => by
    have := congrArg (τ.χ (γ.1.det / γ.2.det)⁻¹ • ·) (pa.act γ (incl C _ D))
    simp only [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, ← e.hr] at this
    rw [this, Submodule.coe_smul, Pi.smul_apply, incl_apply fg]
    have k (x) : τ.χ x = τ.ψ (part (wild p K) (princ x))⁻¹ := by rw [map_inv]; rfl
    rw [k]; exact int _ _ (Subtype.prop _)
  obtain ⟨c', cut, ec⟩ := Cut.exists_cut (n := M) (X := X) pa.1 (incl C _) (.mk' (fun D α => pr (D.1 α)) fun _ _ => funext fun _ => pr.map_add _ _)
    (fun D => funext fun α => (congrArg pr (incl_apply fg D α)).trans (hpr _)) eρ fun s Y t k => exists_incl fg fun α => le <|
      bd S (w.trans sub) _ _ (hc s) Y t (fun g m y h => by
        have := k (part (wild p K \ {𝔰.X.pl u}) (X.nat g)) (part_mem_cong _ (nat_cong X m)) (by rw [part_part, Set.inter_self]) y
        rw [X.nat_part, X.nat_nat] at this; exact this.mpr h) α
  have lu : {𝔰.X.pl u} ⊆ S₀ := Set.singleton_subset_iff.2 (w ((PartialKernel.mem_wild 𝔰).2 ⟨u, rfl⟩))
  have ne : ¬ wild p K ⊆ {𝔰.X.pl u} := fun h => X.nonempty.1.ne_empty (Set.ssubset_singleton_iff.1 (X.nonempty.2.trans_subset h))
  exact exists_laws hL gl ty hc pa ⟨sub, lu, ⟨(L.nat X).isLvl X (isLev_of gl.1) (lu.trans sub) ne ty.test, fun _ => At.mem_off_lev _ (lu.trans sub)⟩,
    ty.test, .inl rfl, pa.1.1⟩ fg int cut eρ ec

end ArtinAllFields.EF.Op.TestVectors₂
