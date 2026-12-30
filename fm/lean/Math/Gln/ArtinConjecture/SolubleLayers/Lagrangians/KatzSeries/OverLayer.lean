import Gln.ArtinConjecture.SolubleLayers.Lagrangians.KatzSeries.Reciprocity
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.KatzSeries.Katz
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FittingAssembly
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ProPKernel
noncomputable section
namespace ArtinSoluble.T.KatzSeriesTwists
open ArtinSoluble.D Iwasawa Z
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Fam D} {D' : R.Setting p}

theorem good_over {D : R.Setting p} (le : D'.K ≤ D.K) (c : D'.c * D.c⁻¹ ∈ D.K) (w) (h : D.Good w) : D'.Good w := by
  obtain ⟨hw, g, hg, good⟩ := h
  obtain ⟨n, n0, -, m⟩ := D'.K.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite g
  refine ⟨hw, _, pow_mem hg n, m, fun e => ((D.goodElt_pow good.1 n0.ne').2 good).2 ?_⟩
  refine (QuotientGroup.eq_one_iff (N := torKer D.K.toSubgroup D.c (pPlaces p)) _).2
    (Subgroup.mem_iInf.2 fun l => Subgroup.mem_iInf.2 fun ⟨cont, mul, unr, anti⟩ => ?_)
  let i : D'.GK →* D.GK := Subgroup.inclusion le
  refine Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 ((QuotientGroup.eq_one_iff (N := torKer D'.K.toSubgroup D'.c (pPlaces p)) _).1 e)
    fun g => l (i g)) ⟨cont.comp (continuous_inclusion le), fun a b => mul (i a) (i b), fun w a g => unr w a (i g), fun a b e => ?_⟩
  have : i b * ⟨_, c⟩ = ⟨_, c⟩ * D.cK (i a) := Subtype.ext (by simp [i, e, mul_assoc])
  replace this := congrArg l this
  rw [mul, mul, anti (i a) (D.cK (i a)) rfl] at this
  linear_combination this

theorem N_over (rho : ∃ ρ, R.IsRho Y.toFamily ρ ∧ ρ.map (algebraMap Y.𝕋 Y.Loc) = .of Y.ρ) (le : D'.Kω ≤ D.Kω) (x : D.GK)
    (hx : (x : 𝔾 p) ∈ D'.N) : Y.ρ x = 1 := by
  obtain ⟨ρ, h, e⟩ := rho
  have m : (x : 𝔾 p) ∈ D.N := mem_proPKer.2 fun _ hU => R.Construct.N_le_of_isGalPExt D'.Kω (D'.N_le_Kω.trans le) hU hx
  have : Matrix.traceLinearMap _ Y.Loc _ ∘ₗ .mulRight _ (Y.ρ x) = Matrix.traceLinearMap _ _ _ := LinearMap.ext_on Y.span <| by
    rintro _ ⟨g, -, rfl⟩
    have : (Det.of Y.ρ).poly (g * x) = (Det.of Y.ρ).poly g := by
      rw [← e]; exact congrArg (Polynomial.map _) (h.level g x (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left m)))
    have : (Y.ρ (g * x)).charpolyRev.coeff 1 = (Y.ρ g).charpolyRev.coeff 1 := congrArg (·.coeff 1) this
    simpa using this
  exact Matrix.ext_iff_trace_mul_left.2 fun a => by simpa using LinearMap.congr_fun this a

theorem OverLayer.exists_recip {B : Base p} {A : Type} [CommRing A] {Y' : R.Family D'} {f} {j : A →+* Y.𝕋W} {e : Y'.𝕋W →+* A}
    (h : OverLayer Y Y' f (j.comp e)) (z1 : OneFormMeasureTheorem B) (L : D.TotallyRealLayer) (eK : L.K = D'.K) {X : Z.Family B L.K A} {X' : Z.Family B D'.K A}
    (eX : HEq X X') (meas : X'.HasMeasures) {H : Place p → Polynomial Y.𝕋} (hH : ∀ w ∉ D.pR, H w = (Y'.H w).map f) 
    (jH : ∀ w ∉ X'.S₀, (X'.H w).map j = (H w).map (algebraMap _ _)) (level : X'.S₀ = D'.pR)
    (Θ : ∀ t T, mapCoeff _ e (Y'.Θ t T) = X'.meas t T (eta D' false le_rfl) (toCl _ T)) :
    ∃ θ, Recip Y L.K H θ ∧ ∀ t S, (θ t).meas S = mapCoeff _ j (X.meas t S (half L) (toCl _ S)) := by
  suffices ∀ K, K = D'.K → ∀ X : Z.Family B K A, HEq X X' → ∀ (le : K ≤ D.K) (η : K.toSubgroup →ₜ* ℤ_[p]ˣ),
    (∀ g, η g = D.sqrtEps (Subgroup.inclusion le g)) → ∃ θ, Recip Y K H θ ∧ ∀ t S, (θ t).meas S = mapCoeff _ j (X.meas t S η (toCl _ S)) from
    this _ eK X eX L.le _ fun _ => rfl
  rintro _ rfl X eX le η hη
  obtain rfl := eq_of_heq eX
  let _ := (e.comp ((algebraMap Y'.𝕋 _).comp (algebraMap ℤ_[p] _))).toAlgebra
  have one : ∀ g : D'.GK, ArtinSoluble.eps p g = 1 → η g = 1 := fun g k => (hη g).trans (D.sqrtEps_eq_one k)
  have eη : eta D' false le_rfl = η := DFunLike.ext _ _ fun x => by
    rw [hη]
    exact (mul_one (D'.sqrtEps x)).trans <| Units.ext <| TorusCoord.sqrt_unique D.p_ne_two (D'.sqrtEps_spec.2.1 _) (D.sqrtEps_spec.2.1 _)
      (congrArg Units.val ((D'.sqrtEps_spec.1 x).trans (D.sqrtEps_spec.1 (Subgroup.inclusion le x)).symm))
  have sub : X.S₀ ⊆ D.pR := level.le.trans (Set.union_subset_union_right _ h.R_le)
  let θ : Bool → System D'.K.toSubgroup A := fun t =>
    ⟨fun S => X.meas t S η (toCl _ S), fun w => (X.H w).comp (.C (algebraMap ℤ_[p] A (η (frob D'.K w))) * .X)⟩
  refine ⟨fun t => (θ t).map j, h.recip (fun t S => by rw [← mapCoeff_mapCoeff, Θ, eη]; rfl) (fun t => .map ?_ j) hH fun t w hw d => ?_, fun _ _ => rfl⟩
  · exact X.normRel (η := η) ((isLevel_pPlaces _).union (D.R_primeSet.mono (le.trans D.K_le_F))) (fun S a b => meas.at z1 a (sub.trans b))
      (fun _ _ _ k => (k.2 (sub k.1)).elim) (fun w a g b => one g (Place.eps_eq_one_of_mem_I (a ∘ .inl) b)) (fun _ => rfl)
      fun w => ⟨_, ZetaCocycleBoundary.isFrob_frob _ w, rfl⟩
  · rw [← jH w (mt (sub ·) hw)]
    simp [θ, one _ (d.2 ⟨(ZetaCocycleBoundary.isFrob_frob D'.K w).mem_D, (frob _ w).2⟩)]

end ArtinSoluble.T.KatzSeriesTwists
