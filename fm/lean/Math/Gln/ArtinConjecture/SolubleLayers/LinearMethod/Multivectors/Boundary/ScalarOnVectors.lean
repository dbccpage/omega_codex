import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.ScalarAllPlaces
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc
open Fam hiding Generic decompositionEmbedding₂ Approx twist
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {B : Base p} {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {V : Values B W} {ν : Ch L}
  {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {Λ R C A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] {X : Forms B W L Λ}
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[p] R A]

theorem FarAux.spread {G X : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedCommRing X] [NormedAlgebra ℂ_[p] X]
    [IsUltrametricDist X] {E : Edge p G} {f g Z : Chars G ℂ_[p] → X} {s : ℕ → Chars G ℂ_[p] → ℂ_[p]} {P Q Q' : Chars G ℂ_[p] → Prop} {c : X} {y : G}
    (val : E.Far fun n δ => ∀ (ζ : Roots p ℂ_[p]) χ, χ = E.θ ζ n * δ → P χ → s n χ ≠ 0 ∧ Z χ = s n χ • f χ)
    (h : E.Far fun n δ => ∀ (ζ : Roots p ℂ_[p]) χ, χ = E.θ ζ n * δ → Q χ → Z χ = c * (χ y * s n χ : ℂ_[p]) • g χ)
    (hf : E.OverFun f) (hg : E.OverFun g) (hQ : ∀ χ, Q χ → P χ) (hQ' : ∀ χ, Q' χ → P χ) (δ) (k : ∀ ξ, IsOfFinOrder ξ → Q (δ * ξ)) :
    E.Far fun n δ => ∀ (ζ : Roots p ℂ_[p]) χ, χ = E.θ ζ n * δ → Q' χ → Z χ = c * (χ y * s n χ : ℂ_[p]) • g χ := by
  have o : E.OverFun fun χ : Chars G ℂ_[p] => f χ - c * (χ y : ℂ_[p]) • g χ := hf.sub (.mul (.const c) (.smul (.apply y) hg))
  simp only [mul_comm _ (s _ _), mul_smul, mul_smul_comm (s _ _)] at h ⊢
  refine (val.and (far_all (o.eq_zero_of_θ δ fun ξ hξ => ((val.and h).frequently (δ * ξ)).mono ?_))).mono ?_
  · rintro n ⟨-, a, b⟩ ζ
    have q := k _ ((E.isOfFinOrder_θ ζ n).mul hξ)
    rw [mul_left_comm] at q
    obtain ⟨ne, a⟩ := a ζ _ rfl (hQ _ q)
    rw [b ζ _ rfl q, smul_right_inj ne] at a
    exact sub_eq_zero.2 a.symm
  rintro n δ - ⟨a, b⟩ ζ _ rfl q
  rw [(a ζ _ rfl (hQ' _ q)).2, sub_eq_zero.1 (b ζ)]

theorem isLocal_edge_locs [IsIso B] (v : B.PrimesAboveP L) : Blk.IsLocal (edge B L S) (localToClassGroup B L S v) := ⟨B.sign v.emb, fun u h =>
  have := Vec.CoefficientExtension₂.ultra v.K
  have h := Pow.norm_of_sub_one h
  ⟨(Scal.site B (toCl L.toSubgroup S) v.emb).mem u h, (Scal.ell_comp B _ _ u h).trans (by simp [Vec.logNorm, Units.smul_def])⟩⟩

variable (C) in
include C in
theorem Jet.Interp.high [IsIso B] (𝔖 : Setup V) {J : Jet X R A} {σ : Scalar (fun v : B.PrimesAboveP L => 𝔖.F v.K) 𝔖.𝒱 (Cl L.toSubgroup S) A} {t c y}
    (h : J.Interp V ν σ t c y fun χ => IsCrit B W t (tw ν χ)) (hν : IsFix ν) (hΘ : (V.Θ X ν S t).IsOver)
    (e : Equivariant J.line J.ω (fun v => B.comp v.emb ν) (localToClassGroup B L S) σ) :
    J.Interp V ν σ t c y fun χ => ∀ v, High W.top (χ.comp (localToClassGroup B L S v)) := by
  obtain ⟨f, hf, val⟩ := FarAux.exists_fun 𝔖 J t hν e
  obtain ⟨δ, δ₀, -, _, _, -, pr⟩ := exists_isCriticalTwistSequence B W L S
  obtain ⟨χ', k, l, cr, -⟩ := pr t 0
  unfold Jet.Interp at h ⊢
  refine FarAux.spread val h hf ((edge B L S).overFun_val J.point hΘ) (fun χ h v => FarAux.pos_of_crit 𝔖.basic h v _)
    (fun χ h v => ?_) (δ t 0) fun ξ h => ?_
  · rw [show B.comp v.emb (tw ν χ) = B.comp v.emb ν * χ.comp (localToClassGroup B L S v) from rfl]
    exact FarAux.pos_of_high 𝔖.basic _ (Scal.comp_fin B v.emb hν.fin) (h v)
  · rw [Scal.tw_mul]; exact IsCrit.mul ⟨_, _, l, cr⟩ (hν.tw h).fin

end ArtinSoluble.L.Multivectors
