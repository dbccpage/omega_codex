import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.InhomogeneousCochains
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace UniformisedVarietyConstruction₂
open TopDegreeFunctional

def ptsCast {X : SmallScheme₂} {f f' : X ⟶ Sp ℂ} (h : f = f') (x : Pts f) : Pts f' := ⟨x.1, by rw [← h]; exact x.2⟩

theorem unif_cast {X : SmallScheme₂} {f f' : X ⟶ Sp ℂ} (h : f = f') {G D S : Type} [Group G] [TopologicalSpace D]
    [MulAction G D] [MulAction G S] {u : D → S → Pts f} (hu : Unif f G D S u) :
    Unif f' G D S (fun x s => ptsCast h (u x s)) := by
  subst h
  exact hu

variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]

variable (Λ G D) in
abbrev uniformisedVariety {X Xb : SmallScheme₂} (j : X ⟶ Xb) [IsOpenImmersion j] (f : Xb ⟶ Sp ℂ) (pf : IsProj f) (S : Type) [MulAction G S]
    (u : D → S → Pts (j ≫ f)) (un : Unif (j ≫ f) G D S u) : UniformisationData₃ Λ G D where
  Xb := Xb
  X := X
  j := j
  f := f
  pf := pf
  S := S
  u := u
  un := un
  J := (exists_isExt0 j (done Λ X)).choose
  e := (exists_isExt0 j (done Λ X)).choose_spec.choose
  he := (exists_isExt0 j (done Λ X)).choose_spec.choose_spec.1

theorem exists_t₀ {Λ : Type} [Field Λ] {p : ℕ} [hΛ : Coef Λ p 1] {d : ℕ} (U : UniformisationData₃ Λ G D)
    [SmoothOfRelativeDimension d (U.j ≫ U.f)] : ∃ t₀ : EtaleHypercohomology U.J (TopDegreeFunctional.topDeg (2 * d)) →ₗ[Λ] Λ,
    ∀ (i m : ℤ) (h : m + i = TopDegreeFunctional.topDeg (2 * d)), Function.Bijective fun v : DerivedArrowOver (𝟙 U.Xb) m U.J U.J =>
      (t₀ ∘ₗ v.actLinearMap i _ h : Module.Dual Λ (EtaleHypercohomology U.J i)) := by
  have hpr : IsProper U.f := U.pf.isProper
  have hl : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hΛ.pr.ne_zero
  have hpbc : UniversalPushforwardBaseChange Λ U.f := properBaseChange_of_isProj (n := p ^ 1) (by rw [Nat.cast_pow]; exact (isUnit_iff_ne_zero.2 hl).pow 1) U.pf
  obtain ⟨t, ht⟩ := poincare_open hl U.j U.f hpbc (d := d) U.he
  have h1 : U.J.IsGE 0 := isGE_of_isExt0 U.he 0
  have h2 : U.J.IsLE 0 := isLE_of_isExt0 U.he 0
  have ht' := ht U.J 0 0 U.he.2
  have hd : TopDegreeFunctional.topDeg (2 * d) = 2 * (d : ℤ) := by simp [TopDegreeFunctional.topDeg]
  refine ⟨t ∘ₗ (DerivedArrowOver.id U.J).actLinearMap (TopDegreeFunctional.topDeg (2 * d)) (2 * d) (by rw [zero_add, hd]), fun i m h => ?_⟩
  have h' : m + i = 2 * (d : ℤ) := h.trans hd
  have e : (fun v : DerivedArrowOver (𝟙 U.Xb) m U.J U.J => ((t ∘ₗ (DerivedArrowOver.id U.J).actLinearMap (TopDegreeFunctional.topDeg (2 * d)) (2 * d) (by rw [zero_add, hd])) ∘ₗ
      v.actLinearMap i _ h : Module.Dual Λ (EtaleHypercohomology U.J i))) =
      fun v : DerivedArrowOver (𝟙 U.Xb) m U.J U.J => (t ∘ₗ v.actLinearMap i _ h' : Module.Dual Λ (EtaleHypercohomology U.J i)) :=
    funext fun v => LinearMap.ext fun y => by
      show t ((DerivedArrowOver.id U.J).act (v.act y _ h) _ _) = t (v.act y _ h')
      rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id (𝟙 U.Xb)) h (by rw [zero_add, hd]) (zero_add _), DerivedArrowOver.id_comp]
  rw [e]
  exact ht' i m h'
end UniformisedVarietyConstruction₂
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
open CupProductFunctoriality TopDegreeFunctional PerfectFunctional HeckeDuality ZeroChainClasses UniformisedVarietyConstruction₂

theorem main
    (hHc : ∀ (Λ : Type) [Field Λ] (p : ℕ) [Coef Λ p 1] (G D : Type) [Group G] [TopologicalSpace D]
      [MulAction G D], StHc Λ G D)
    (hPF : ∀ (Λ : Type) [Field Λ] (p : ℕ) [Coef Λ p 1] (G D : Type) [Group G] [TopologicalSpace D]
      [MulAction G D], FiniteEtaleProjectionFormula Λ G D)
    (hTr : ∀ (Λ : Type) [Field Λ] (p : ℕ) [Coef Λ p 1] (G D : Type) [Group G] [TopologicalSpace D]
      [MulAction G D], ExistsTraceData Λ p 1 G D) : Main := by
  intro Λ _ p _ d X Xb j _ f _ G D S _ _ _ _ u hproj hD hO hU
  obtain ⟨eD⟩ := id hD
  have : PreconnectedSpace D := DegreeZeroClassValues.preconnected_of_homeomorph_euclidean eD
  obtain ⟨θ, -, hpull, htr, cupProductCompat⟩ := hHc Λ p G D (2 * d) hD hO
  let U : UniformisationData₃ Λ G D := uniformisedVariety Λ G D j f hproj S u hU
  have : SmoothOfRelativeDimension d (U.j ≫ U.f) := ‹SmoothOfRelativeDimension d (j ≫ f)›
  obtain ⟨t₀, ht₀⟩ := exists_t₀ (p := p) (d := d) U
  have P : PoincareTraceData U (2 * d) (θ U) t₀ := ⟨ht₀, fun x v hv a ha hs k y => cupProductCompat U x v hv a ha hs k y⟩
  have hbij : ∀ b, Function.Bijective (traceCompDual θ U b) := fun b => perfect P (eD.symm 0) b
  refine ⟨fun b => (poincarePairingEquiv₂ θ U hbij b).trans (dualIso Λ G S b).symm, ?_⟩
  intro C c₁ c₂ _ _ _ _ h S' _ u' π₁ π₂ hU' hc₁ hc₂ fin₁ fin₂ Cb jC _ cb₁ cb₂ hCp hov sq₁ sq₂ P₂ φ hφ τ hτ σ hσ b x
  have eq : c₁ ≫ j ≫ f = jC ≫ cb₁ ≫ f := by rw [← Category.assoc, ← Category.assoc, sq₁.w]
  let U' : UniformisationData₃ Λ G D := uniformisedVariety Λ G D jC (cb₁ ≫ f) hCp S' (fun x s => ptsCast eq (u' x s)) (unif_cast eq hU')
  let m₁ : U'.Mor U := { c := c₁, cb := cb₁, sq := sq₁, ov := rfl, π := π₁, finiteFibres₂ := fin₁, hu := fun x s => hc₁ x s }
  let m₂ : U'.Mor U := { c := c₂, cb := cb₂, sq := sq₂, ov := hov, π := π₂, finiteFibres₂ := fin₂, hu := fun x s => hc₂ x s }
  obtain ⟨Q₂, ψ₂, κ₂, ρ₂, h₂⟩ := hTr Λ p G D U' U m₂ P₂ φ τ hφ hτ
  obtain ⟨P₁, φ₁, -, hφ₁⟩ := DerivedArrowOver.exists_push c₁ (done Λ C) 0
  obtain ⟨τ₁, hτ₁, -⟩ := exists_isTr c₁ hφ₁
  obtain ⟨Q₁, ψ₁, κ₁, ρ₁, h₁⟩ := hTr Λ p G D U' U m₁ P₁ φ₁ τ₁ hφ₁ hτ₁
  apply (dualIso Λ G S b).injective
  refine LinearMap.ext fun hh => ?_
  have l : ∀ z, (dualIso Λ G S b) (((poincarePairingEquiv₂ θ U hbij b).trans (dualIso Λ G S b).symm) z) = poincarePairingEquiv₂ θ U hbij b z :=
    fun z => LinearEquiv.apply_symm_apply _ _
  rw [l, dual_hecke π₁ π₂ fin₂ σ hσ b, l]
  exact hecke θ (hPF Λ p G D) hpull htr hbij m₁ m₂ h₁ h₂ b x hh
end UniformisedCohomology
end
end
