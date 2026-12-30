import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.ChangeOfVariables
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.UniformSmoothness
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundaryTwistKernel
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
  {𝔰 : Stage Q K F} {A : Type} [CommRing A] {S : Set (Pl K)}

theorem finrank_of_supp (hS : 𝔰.IsModulus S) {r : List (Kx N N K)} {y G} (inv : y ∈ invOn N S) (h : y ∈ supp p 𝔰.j ∅ (r.map (filteredMapsVertex k))) (sh : Shares r G) :
    finrank K G.1 = finrank K G.2 := have := Fact.mk 𝔰.prime; finrank_supp hS.2 inv h sh

theorem map_toMV_movePairVertex (γ) (r : List (Kx N N K)) : (r.map (Tr.movePairVertex γ)).map (filteredMapsVertex k) = (r.map (filteredMapsVertex k)).map (MatrixSiteVertex.act γ) := by simp [KernelFaces.toMV_movePairVertex_eq_act]

theorem isCoc_plain (hS : 𝔰.IsModulus S) {χ : Kˣ →* A} {n c} (h : (site p 𝔰.j k N χ ∅).IsCocycle n c) : IsCoc S ∅ (fun s => c (s.map (filteredMapsVertex k))) (chi χ) := 
  have := Fact.mk 𝔰.prime
  ⟨isKer_plain hS.2 h.1, fun r Y t => by simpa only [ArtinSoluble.Z.K.cob_map] using h.closed (r.map (filteredMapsVertex k)) Y trivial (t.mono (KernelFaces.invOn_le hS.2))⟩

theorem isLev_of (hS : 𝔰.IsModulus S) : IsLev p S := ⟨hS.1, fun _ m => hS.2.1 (by rw [KernelFaces.wild_mul]; exact .inl m)⟩

variable [Algebra Λ A] [Algebra ℤ_[p] A] (τ : 𝔰.Twist Λ A) (X : Side p K)

include τ in
theorem nil_of : IsNilpotent (p : A) := by
  have 𝔟 := τ.𝔟 (𝔰.X.emb.symm (Classical.arbitrary _)).1
  obtain ⟨e, h⟩ := 𝔟.nil
  have := Ideal.mem_map_of_mem (algebraMap _ (𝔟.E.𝔸 𝔟.Λ₀)) (𝔟.E.natCast_mem_I 𝔟.Λ₀)
  exact ⟨e, by simpa using h (Ideal.pow_mem_pow this e)⟩

variable (N) in
theorem exists_plain_le : ∃ c, τ.IsPre (N := N) c ∧ ∀ S₀ S, S₀ ⊆ S → 𝔰.IsModulus S → ∀ la, IsTwFn S τ.χ la → ∀ (R : Type) [CommRing R] (ℓ : A →+ R) (𝒜), 𝒜 = ∅ ∨ 𝒜 = .univ →
    ∃ H : ∀ (W : Type) [AddCommGroup W] [Module R W] (π : Submodule R (GA K N → W)), Module.End R (X.sys (coef S₀ (cong p K N) π) 𝒜).Ch,
      ∀ (W : Type) [AddCommGroup W] [Module R W] (π), Deg 1 (H W π) ∧
        (∀ x, coeff X S (τ.ker X N) la ℓ _ x - op X S ∅ (cong p K N) (fun s => c (s.map (filteredMapsVertex k))) (coeffTest la ℓ .id) _ _ x = d (H W π x) + H W π (d x)) ∧
        ∀ (W' : Type) [AddCommGroup W'] [Module R W'] (π') (w : W →ₗ[R] W'), (∀ f ∈ coef S₀ (cong p K N) π, w ∘ f ∈ coef S₀ (cong p K N) π') →
          ∀ x, H W' π' (Sys.map _ _ id (w ∘ ·) x) = Sys.map _ _ id (w ∘ ·) (H W π x) := by
  have := Fact.mk 𝔰.prime
  obtain ⟨lift, c, pre, b, hb, e⟩ := Classical.epsilon_spec (τ.exists_isLift X.mu N)
  refine ⟨c, pre, fun S₀ S sub hS la tw R _ ℓ 𝒜 h𝒜 => ?_⟩
  have kb := isKer_plain hS.2 hb
  choose H ht eq using fun (W : Type) [AddCommGroup W] [Module R W] (π : Submodule R (GA K N → W)) =>
    (isTest_coeff_le X sub (isLev_of hS) tw ℓ π).htpy h𝒜 (isKer_plain hS.2 lift.1) (isKer_plain hS.2 pre.1.1) kb fun r Y t =>
      (e _ Y trivial (t.mono (KernelFaces.invOn_le hS.2))).trans (ArtinSoluble.Z.K.cob_map ..)
  refine ⟨H, fun W _ _ π => ⟨(ht W π).1, ?_, fun W' _ _ π' w k x => ?_⟩⟩
  · intro x
    refine .trans (congrArg (· - _) (LinearMap.congr_fun ?_ x)) ((ht W π).2 x)
    rw [BorelIwasawa.coef_enlarge sub isLv_congruence_group]
    exact coeff_eq_op X (nil_of τ) (isLev_of hS) hS.2 lift tw ℓ _ 𝒜
  induction x using Sys.Ch.ind with
  | add x y hx hy => simp only [map_add, hx, hy]
  | of s f m =>
    rw [map_of (isMap_pt w k) m, eq W π s f m, eq W' π' s _ (k f m), map_smul]
    simp only [coeffTest_map la ℓ .id .id w f (w ∘ f) fun _ => rfl]
    rw [← (isTest_coeff_le X sub (isLev_of hS) tw ℓ π).natural (η := Sys.of _) (η' := Sys.of _) kb m w.toAddMonoidHom
      ((X.sys (coef S₀ (cong p K N) π) 𝒜).map (X.sys (coef S₀ (cong p K N) π') 𝒜) id (w ∘ ·)).toAddMonoidHom (by simp)
      fun _ _ => map_of (isMap_pt w k), LinearMap.toAddMonoidHom_coe]

variable (N) in
theorem exists_plain : ∃ c, τ.IsPre (N := N) c ∧ ∀ S, 𝔰.IsModulus S → ∀ la, IsTwFn S τ.χ la → ∀ (R : Type) [CommRing R] (ℓ : A →+ R) (𝒜), 𝒜 = ∅ ∨ 𝒜 = .univ →
    ∃ H : ∀ (W : Type) [AddCommGroup W] [Module R W] (π : Submodule R (GA K N → W)), Module.End R (X.sys (coef S (cong p K N) π) 𝒜).Ch,
      ∀ (W : Type) [AddCommGroup W] [Module R W] (π), Deg 1 (H W π) ∧
        (∀ x, coeff X S (τ.ker X N) la ℓ _ x - op X S ∅ (cong p K N) (fun s => c (s.map (filteredMapsVertex k))) (coeffTest la ℓ .id) _ _ x = d (H W π x) + H W π (d x)) ∧
        ∀ (W' : Type) [AddCommGroup W'] [Module R W'] (π') (w : W →ₗ[R] W'), (∀ f ∈ coef S (cong p K N) π, w ∘ f ∈ coef S (cong p K N) π') →
          ∀ x, H W' π' (Sys.map _ _ id (w ∘ ·) x) = Sys.map _ _ id (w ∘ ·) (H W π x) := 
  (exists_plain_le N τ X).imp fun _ => .imp_right fun h S => h S S subset_rfl

end ArtinAllFields.EF.Op.TestVectors₂
