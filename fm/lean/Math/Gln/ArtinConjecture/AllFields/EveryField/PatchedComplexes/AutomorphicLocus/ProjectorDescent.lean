import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.ResolvingSummand
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.GoingDown
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FiniteFreeModel
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open CategoryTheory TensorProduct
open ArtinAllFields.OperatorCalculus (tens RankAt)
open RankInduction₂ (Vec)
variable {K L ι : Type} {E : Type*} [Field K] [Field L] [Fintype ι] [Monoid E] {Y : ArtinAllFields.OperatorCalculus.Cx K} {Y' : ArtinAllFields.OperatorCalculus.Cx L} {j : ℤ} {r : ℕ}

theorem exists_inner {M N : ModuleCat.{0} K} (d : M →ₗ[K] N) : ∃ g : N →ₗ[K] M, ∀ x, d (g (d x)) = d x := by
  obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨g, rfl⟩ := s.exists_extend
  exact ⟨g, fun x => congrArg (fun f => (f (d.rangeRestrict x)).1) hs⟩

theorem exists_homology (h : RankAt (.id K) (𝟙 Y) j r) : ∃ (V : ModuleCat.{0} K) (_ : Module.Finite K V) (s : Y.X j →ₗ[K] V) (t : V →ₗ[K] Y.X j)
    (α : Y.X j →ₗ[K] Y.X (j - 1)) (β : Y.X (j + 1) →ₗ[K] Y.X j), (∀ x, s ((Y.d (j - 1) j).hom x) = 0) ∧ (∀ v, (Y.d j (j + 1)).hom (t v) = 0) ∧
      (∀ v, s (t v) = v) ∧ ∀ x, t (s x) = x - β ((Y.d _ _).hom x) - (Y.d _ _).hom (α x) := by
  obtain ⟨a, b, s, t, h⟩ := FiniteFreeModel.rank_one h rfl
  have dd (x) : (Y.d j (j + 1)).hom ((Y.d (j - 1) j).hom x) = 0 := congrArg (·.hom x) (Y.d_comp_d (j - 1) j (j + 1))
  generalize (Y.d j (j + 1)).hom = δ, (Y.d (j - 1) j).hom = d at *
  obtain ⟨⟨g, hg⟩, β, hβ⟩ := And.intro (exists_inner d) (exists_inner δ)
  obtain ⟨P, hP⟩ : ∃ P : Module.End K (Y.X j), ∀ x, P x = x - β (δ x) - d (g (x - β (δ x))) := ⟨(1 - d ∘ₗ g) ∘ₗ (1 - β ∘ₗ δ), fun _ => rfl⟩
  have Pd (x) : P (d x) = 0 := by simp [hP, dd, hg]
  have dP (x) : δ (P x) = 0 := by simp [hP, dd, hβ]
  have PP (x) : P (P x) = P x := by rw [hP (P x), dP]; simp [hP, hg]
  refine ⟨.of K P.range, .of_surjective (P.rangeRestrict ∘ₗ t) ?_, P.rangeRestrict, P.range.subtype, g ∘ₗ (1 - β ∘ₗ δ), β, fun _ => Subtype.ext (Pd _), ?_, ?_, hP⟩ <;>
    rintro ⟨_, x, rfl⟩
  exacts [⟨s (P x), Subtype.ext (show P (t _) = P x by simp [← h, Pd, dP, PP])⟩, dP x, Subtype.ext (PP x)]

theorem descend_null [Algebra K L] (μ : L →ₗ[K] K) {c : ι → L} {T : ι → (Y ⟶ Y)} (g : Y ⟶ Y) {α β}
    (k : ∑ l, c l • ((T l).f j).hom.baseChange L = (Y.d (j - 1) j).hom.baseChange L ∘ₗ α + β ∘ₗ (Y.d j (j + 1)).hom.baseChange L) :
    RankAt (.id K) (g ≫ ∑ l, μ (c l) • T l) j 0 := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ∀ i, L ⊗[K] Y.X i →ₗ[K] Y.X i, ∀ i c x, Λ i (c ⊗ₜ x) = μ c • x := ⟨fun i => TensorProduct.lift (LinearMap.lsmul K (Y.X i) ∘ₗ μ), by simp⟩
  have d (x) : Λ j ((Y.d (j - 1) j).hom.baseChange L x) = (Y.d (j - 1) j).hom (Λ (j - 1) x) :=
    x.inductionOn (by simp [hΛ]) fun _ _ a b => by simp only [LinearMap.map_add, a, b]
  refine rank_zero.2 ⟨Λ (j - 1) ∘ₗ α.restrictScalars K ∘ₗ TensorProduct.mk K L (Y.X j) 1 ∘ₗ (g.f j).hom,
    Λ j ∘ₗ β.restrictScalars K ∘ₗ TensorProduct.mk K L (Y.X (j + 1)) 1 ∘ₗ (g.f (j + 1)).hom, fun x => ?_⟩
  simpa [sum_f, d, smul_tmul', hΛ, d_comm] using congrArg (Λ j) (LinearMap.congr_fun k (1 ⊗ₜ (g.f j).hom x))

variable [CharZero K] (h : RankAt (.id K) (𝟙 Y) j r) {a : E → (Y ⟶ Y)} (hom : ∃ f : E →* End Y, ⇑f = a) (θ : E →* K) {c : ι → L} {T : ι → E}
include h hom

set_option maxHeartbeats 600000 in
theorem descend_aux [Algebra K L] {e : ∀ i, Module.End L (L ⊗[K] Y.X i)} (he : ∀ i, e i = ∑ l, c l • ((a (T l)).f i).hom.baseChange L)
    (v : L ⊗[K] Y.X j) (ℓ : L ⊗[K] Y.X j →ₗ[L] L) (cyc : (Y.d j (j + 1)).hom.baseChange L v = 0) (co : ∀ x, ℓ ((Y.d (j - 1) j).hom.baseChange L x) = 0) (one : ℓ v = 1)
    (val : ∀ U, ℓ (((a U).f j).hom.baseChange L v) = algebraMap K L (θ U))
    (eq : ∃ α β, e j = ℓ.smulRight v + (Y.d (j - 1) j).hom.baseChange L ∘ₗ α + β ∘ₗ (Y.d j (j + 1)).hom.baseChange L)
    (up : ∀ i > j, ∃ α β, e i = (Y.d (i - 1) i).hom.baseChange L ∘ₗ α + β ∘ₗ (Y.d i (i + 1)).hom.baseChange L) :
    ∃ e ∈ Submodule.span K (Set.range a), ∃ w : Vec Y j, w.IsProj e ∧ ∀ U, w.val (a U) = θ U := by
  obtain ⟨V, _, s, t, α, β, sd, dt, st, ts⟩ := exists_homology h
  obtain ⟨α', β', eq⟩ := eq
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  have down (x : ι → K) (y) (k : ∑ l, c l * algebraMap K L (x l) = algebraMap K L y) : ∑ l, μ (c l) * x l = y := by
    simpa [Algebra.algebraMap_eq_smul_one, hμ, mul_comm (x _)] using congrArg μ k
  let ρ : End Y →ₐ[K] Module.End K V := .ofLinearMap ⟨⟨fun f : Y ⟶ Y => s ∘ₗ (f.f j).hom ∘ₗ t, fun _ _ => LinearMap.ext fun _ => s.map_add _ _⟩,
    fun _ _ => LinearMap.ext fun _ => s.map_smul _ _⟩ (LinearMap.ext st) fun f g : Y ⟶ Y => LinearMap.ext fun x =>
      show s ((f.f j).hom ((g.f j).hom (t x))) = s ((f.f j).hom (t (s ((g.f j).hom (t x))))) by simp [ts, d_comm g, ← d_comm f, sd, dt]
  have hρ (f : Y ⟶ Y) : ρ f = s ∘ₗ (f.f j).hom ∘ₗ t := rfl
  clear_value ρ
  have tr (U) : ∑ l, μ (c l) * LinearMap.trace K V (s ∘ₗ ((a (T l)).f j).hom ∘ₗ ((a U).f j).hom ∘ₗ t) = θ U := down _ _ <| by
    have k₁ : s.baseChange L ∘ₗ (Y.d (j - 1) j).hom.baseChange L = 0 := by ext; simp [sd]
    have k₂ : ∑ l, c l • (s ∘ₗ ((a (T l)).f j).hom ∘ₗ ((a U).f j).hom ∘ₗ t).baseChange L = (ℓ ∘ₗ (((a U).f j).hom ∘ₗ t).baseChange L).smulRight (s.baseChange L v) := by
      replace k₁ (x) : s.baseChange L ((Y.d (j - 1) j).hom.baseChange L x) = 0 := LinearMap.congr_fun k₁ x
      ext x; simpa [he, k₁, d_comm, dt] using congrArg (fun f => s.baseChange L (f (1 ⊗ₜ ((a U).f j).hom (t x)))) eq
    have k₃ : ℓ ∘ₗ (((a U).f j).hom ∘ₗ t).baseChange L ∘ₗ s.baseChange L = ℓ ∘ₗ ((a U).f j).hom.baseChange L ∘ₗ (.id - β.baseChange L ∘ₗ (Y.d j _).hom.baseChange L) := by
      ext x; simpa [ts, tmul_sub, d_comm] using co (1 ⊗ₜ ((a U).f _).hom (α x))
    simpa [cyc, val] using ((congrArg (LinearMap.trace L _) k₂).trans (LinearMap.trace_smulRight _ _)).trans (LinearMap.congr_fun k₃ v)
  obtain ⟨O, hO⟩ : ∃ O : MonoidAlgebra K E →ₐ[K] End Y, ∀ U, O (.of K E U) = a U := hom.elim fun f k => k ▸ ⟨_, MonoidAlgebra.lift_of f⟩
  obtain ⟨u, w, m, k, vl⟩ := exists_rank_one (ρ.comp O) (MonoidAlgebra.lift _ _ _ θ) (E := ∑ l, μ (c l) • .of K E (T l))
    (by simpa using down (θ ∘ T) 1 (by simpa [he, val, one, co, cyc] using congrArg (fun f => ℓ (f v)) eq)) fun f => by
      induction' f using MonoidAlgebra.induction_on with U _ _ x y _ _ x
      · simp only [MonoidAlgebra.lift_of, ← tr, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, AlgHom.comp_apply, map_mul O, hO]
        exact Finset.sum_congr rfl fun l _ => congrArg (μ (c l) * LinearMap.trace K V ·) (hρ (a U ≫ a (T l)))
      · simp only [mul_add, map_add, x, y]
      · simp only [mul_smul_comm, map_smul, x]
  have mem (f) : (O f).asHom ∈ Submodule.span K (Set.range a) := by
    induction' f using MonoidAlgebra.induction_on with U _ _ x y _ _ x
    exacts [Submodule.subset_span ⟨U, (hO U).symm⟩, by rw [map_add]; exact Submodule.add_mem _ x y, by rw [map_smul]; exact Submodule.smul_mem _ _ x]
  obtain ⟨f, mf, ⟨g, hg⟩, k⟩ : ∃ f ∈ Submodule.span K (Set.range a), (∃ g : Y ⟶ Y, f = g ≫ ∑ l, μ (c l) • a (T l)) ∧ ∀ x, s ((f.f j).hom (t x)) = m x • w := by
    have : (O (∑ l, μ (c l) • .of K E (T l))).asHom = ∑ l, μ (c l) • a (T l) := by simp only [map_sum, map_smul, hO]; try rfl
    generalize ∑ l, μ (c l) • MonoidAlgebra.of K E (T l) = e₀ at k this
    rw [← this]
    exact ⟨(O (e₀ * u)).asHom, mem _, ⟨(O u).asHom, map_mul O e₀ u⟩, fun x => LinearMap.congr_fun ((hρ (O (e₀ * u))).symm.trans k) x⟩
  refine ⟨f, mf, ⟨t w, m ∘ₗ s, dt _, by ext; simp [sd], by have := vl 1; rw [map_one, map_one] at this; simpa [st] using this⟩, ⟨fun i lt => ?_,
    ModuleCat.ofHom ((f.f _).hom ∘ₗ α + α ∘ₗ (f.f j).hom ∘ₗ t ∘ₗ s), ModuleCat.ofHom ((f.f j).hom ∘ₗ β), ?_⟩, fun U => ?_⟩
  · obtain ⟨α, β, k⟩ := up i lt
    rw [hg]; exact descend_null μ g ((he i).symm.trans k)
  · ext x
    have k₁ := ts ((f.f j).hom (t (s x)))
    have k₂ := congrArg (f.f j).hom (ts x)
    simp [k, d_comm, dt] at k₁ k₂ ⊢
    linear_combination (norm := module) -k₁ - k₂
  · dsimp only [Vec.val]; rw [← MonoidAlgebra.lift_of (R := K) θ, ← vl (.of K E U), AlgHom.comp_apply, hO, hρ]; rfl

theorem descend {φ : K →+* L} {b : E → (Y' ⟶ Y')} (ex : Ext a b φ) {v : Vec Y' j} (pr : v.IsProj (∑ l, c l • b (T l))) (val : ∀ U, v.val (b U) = φ (θ U)) :
    ∃ e ∈ Submodule.span K (Set.range a), ∃ w : Vec Y j, w.IsProj e ∧ ∀ U, w.val (a U) = θ U := by
  obtain ⟨e, o⟩ := ex
  replace o (U) : b U ≫ e.symm.hom = e.symm.hom ≫ (tens φ).cx.map (a U) := (CommSq.mk (o U)).vert_inv.w
  obtain ⟨w, k⟩ := RankInduction₂.InductionComplexes.vec_iso v e.symm
  obtain ⟨up, α, β, eq⟩ := (k _ (∑ l, c l • (tens φ).cx.map (a (T l))) (by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, o])).2 pr
  let := φ.toAlgebra
  refine descend_aux h hom θ (c := c) (T := T) (sum_f c fun l => (tens φ).cx.map (a (T l))) w.v w.ℓ w.cyc (LinearMap.congr_fun w.cocyc) w.one
    (fun U => (k _ _ (o U)).1.trans (val U)) ⟨α.hom, β.hom, congrArg (·.hom) eq⟩ fun i l => ?_
  obtain ⟨α, β, k⟩ := rank_zero.1 (up i l)
  exact ⟨α, β, LinearMap.ext k⟩

end ArtinAllFields.EF.Sh.AutomorphicLocus
