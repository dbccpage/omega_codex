import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.LocalModels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.ScalarOnePlace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedVanishing
noncomputable section
namespace ArtinSoluble.L.Multivectors.FarAux
open Filter Topology Loc
open Fam hiding Generic decompositionEmbedding₂ Approx twist
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {V : Values B W} {ν : Ch L}
  {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {Λ R A : Type} [CommRing Λ] [IsLocalRing Λ] {X : Forms B W L Λ}
  [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [CommRing R] [Algebra ℂ_[p] R] [Nontrivial R] [Algebra R A] [IsScalarTower ℂ_[p] R A]
  {𝒱 : Weight W.N} {t : Bool}

theorem pos_of_high {K : PField p} [FiniteDimensional ℚ_[p] K] (h𝒱 : 𝒱.IsBasic W) (F : Model 𝔈 K) {ν χ : Chars Kˣ ℂ_[p]} (hν : IsOfFinOrder ν)
    (h : High W.top χ) : F.PosOn t 𝒱 (ν * χ) := by
  choose w lt e using h
  obtain ⟨a, b⟩ := isAlg_of_wt (χ := ν * χ) (k := fun σ => w σ) fun σ => by rw [wt_mul, wt_of_finOrder _ hν, e]; simp
  exact ⟨a, fun i => by have := lt (F.emb (t, i)); simp only [b, h𝒱.low]; omega⟩

theorem pos_of_crit (h𝒱 : 𝒱.IsBasic W) (h : IsCrit B W t ν) (v : B.PrimesAboveP L) (F : Model 𝔈 v.K) : F.PosOn t 𝒱 (B.comp v.emb ν) := by
  obtain ⟨_, k, l, cr⟩ := h
  refine ⟨(Scal.isAlg l _).1, fun i => ?_⟩
  have := cr.1 _ (Scal.glob_mem.2 (F.side_emb t i))
  simp only [Scal.wts_comp_eq_of_isLift l, h𝒱.low]; omega

theorem exists_fun (𝔖 : Setup V) (J : Jet X R A) {σ : Scalar (fun v : B.PrimesAboveP L => 𝔖.F v.K) 𝔖.𝒱 (Cl L.toSubgroup S) A} (t) (hν : IsFix ν)
    (e : Equivariant J.line J.ω (fun v => B.comp v.emb ν) (localToClassGroup B L S) σ) :
    ∃ f : Chars (Cl L.toSubgroup S) ℂ_[p] → A, (edge B L S).OverFun f ∧ (edge B L S).Far fun n δ => ∀ (ζ : Roots p ℂ_[p]) χ,
      χ = (edge B L S).θ ζ n * δ → (∀ v : B.PrimesAboveP L, (𝔖.F v.K).PosOn t 𝔖.𝒱 (B.comp v.emb (tw ν χ))) → V.scal t J.ϰ n (tw ν χ) ≠ 0 ∧
        σ (fun v => (J.line v).t (𝔖.F v.K) 𝔖.𝒱 t (B.comp v.emb (tw ν χ))) (fn χ) = V.scal t J.ϰ n (tw ν χ) • f χ := by
  have pro (v : B.PrimesAboveP L) (u : v.Kˣ) (m : ‖u.1‖ = 1) : ‖(B.comp v.emb ν u : ℂ_[p]) - 1‖ < 1 := hν.inertia.elim fun e h =>
    Scal.root_near (show (B.comp v.emb ν u : ℂ_[p]) ^ p ^ e = 1 from congrArg Units.val (h _ _ (Scal.loc_artin_mem_inertia B v.emb m)))
  choose a ha val using fun v : B.PrimesAboveP L => exists_far (𝔖.vec v.K) (Scal.site B (toCl L.toSubgroup S) v.emb) t (isCc_nebentypusIndicator (J.line v))
    (support_nebentypusIndicator_subset _) (nebentypusIndicator_central_mul (𝔖.F v.K) (J.isSph v) (B.comp v.emb J.ϰ).toMonoidHom (J.ϰ_units v))
    (Units.map (Int.castRingHom ℤ_[p]).toMonoidHom (B.sign v.emb)) (fun u h => (Scal.ell_comp B _ _ u h).trans (by simp)) (pro v)
    fun z => by simpa [z] using nebentypusIndicator_of_mem (J.line v) 1
  refine ⟨_, overFun_scalar σ ha, (Edge.Far.all val).mono fun n δ _ val ζ χ eχ pos => ?_⟩
  replace val (v : B.PrimesAboveP L) := val v ζ χ eχ (B.comp v.emb (tw ν χ)) rfl (pos v)
  replace e : IsHecke J.line J.ω (fun v => B.comp v.emb (tw ν χ)) (atTwist σ χ) := e χ
  simp only [Values.scal, 𝔖.u_eq]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ => mul_ne_zero (val v).1 (pow_ne_zero _ (Units.ne_zero _)), ?_⟩
  exact hecke_val 𝔖.basic J.isSph e (fun v => has_t _ (pos v)) (fun v => B.comp v.emb J.ϰ) J.ϰ_p fun v => (val v).2

end ArtinSoluble.L.Multivectors.FarAux
