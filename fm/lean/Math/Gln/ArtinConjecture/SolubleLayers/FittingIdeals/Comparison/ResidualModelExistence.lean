import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.ResidualModels
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.SelmerBundles
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function Lines IsLocalRing Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} (V : Small X) {B B' : D.Layer} {Q Q' : Finset D.Probe}

variable (X) in
theorem nonempty_small : Nonempty (Small X) := by
  let P := MvPowerSeries (Fin D.d) (ZMod p)
  have : CA.IsCNL (ZMod p) := {}
  have : CA.IsCNL P := {}
  have : CharP P p := charP_of_injective_algebraMap' (ZMod p) p
  have : CA.IsCNL (Iwasawa P D.Γ) := {}
  have : IsLocalHom (MvPowerSeries.constantCoeff : P →+* ZMod p) := ⟨fun _ => MvPowerSeries.isUnit_iff_constantCoeff.2⟩
  let r : Iwasawa P D.Γ →+* ZMod p := MvPowerSeries.constantCoeff.comp (Iwasawa.aug P D.Γ : Iwasawa P D.Γ →+* P)
  have : IsLocalHom r := RingHom.isLocalHom_comp _ _
  have : Finite (ResidueField (Iwasawa P D.Γ)) := .of_injective _ (ResidueField.lift r).injective
  have := X.axis_finite.to_isIntegral.isLocalHom X.axis_injective
  have : IsLocalHom X.axis₀ := RingHom.isLocalHom_comp _ _
  have hφ : ∀ q : D.Probe, D.V₀.twistBy D.toΓ q.φK = diagonal fun j => algebraMap P _ (D.θ₀ (D.ξ j q.φ)) := fun q => by
    have : D.toΓ q.φK = 1 := q.toT_eq_one_of_mem_decomposition q.notMem_pPlaces q.isDeep.isFrob.mem_D
    simp [MatRep.twistBy, this, D.V_K1 _ (g := q.φK) q.φ_mem_K1, P]
  refine ⟨{ R := Iwasawa P D.Γ, alg := (Iwasawa.mapCoeff D.Γ X.axis₀).toAlgebra
            loc := Iwasawa.isLocalHom_mapCoeff (p := p) X.axis₀, ρ := D.V₀.twistBy D.toΓ, base_eq := ?_, rep := ?_
            col := fun q => by rw [hφ, diagonal_mulVec_single]; simp
            row := fun q => by rw [hφ, single_vecMul_diagonal]; simp
            resid := fun g i j h => (h.map r).ne_zero ?_ }⟩
  · refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
    show Iwasawa.mapCoeff D.Γ X.axis₀ (D.V₀.twistBy D.toΓ g i j) = _
    by_cases e : i = D.act g j <;> simp [MatRep.twistBy_apply, Vtw, θtw, V_apply, e]
  · refine ((D.V_isRep D.θ₀ (by simp) (fun x h => ?_) le_rfl).localHom (algebraMap P (Iwasawa P D.Γ))).twist
      ((Main.isCont_univChar (p := p)).comp D.toΓ.continuous) fun g ⟨w, hw, hg⟩ => ?_
    · simpa [D.constantCoeff_θ₀] using h.map MvPowerSeries.constantCoeff
    · simp [show D.toΓ g = 1 from toTor_inertia hw hg]
  · by_cases e : i = D.act g j <;> simp [r, P, MatRep.twistBy_apply, PermutationModuleBar, V_apply, e, D.constantCoeff_θ₀]

theorem Small.isPt_field {y : D.Pt X.toSliceRing} (h : B.Sufficient y Q') (hQ : Q' ⊆ Q) (k : Type) [Field k]
    [Algebra (Iwasawa X.Λbar D.Γ) k] [Algebra V.R k] [IsScalarTower V.R (Iwasawa X.Λbar D.Γ) k]
    (hk : ∀ a, algebraMap _ k a = 0 → a ∈ y.asIdeal) :
    IsPt (K := B.U) k (V.res B) (fun w : B.Places Q => B.marked w.1 w.2)
      (fun w => V.ρ (B.lift w.2)⁻¹ 0) (fun w => w.1.1 ∈ Q') (incl B hQ) := by
  have e : (D.VΓ X.toSliceRing).base k = V.ρ.base k := by
    rw [← V.base_eq]
    exact MonoidHom.ext fun g => Matrix.ext fun i j => (IsScalarTower.algebraMap_apply _ _ _ _).symm
  have hρ : ((V.res B).base k).IsRep V.R (pPlaces p) := (V.rep.res _).base k
  refine ⟨fun a b e => by simpa [incl, Prod.ext_iff] using e,
    fun w => ⟨fun e => ⟨(⟨_, e⟩, w.2), rfl⟩, fun ⟨j, e⟩ => e ▸ j.1.2⟩, ⟨D.E, B.le_K.trans D.K_le_E⟩, fun hE => ?_, ?_⟩
  · have := h.splits.lined_VΓ (X := X.toSliceRing) k D.K_le_E fun q hq j hj =>
      isUnit_iff_ne_zero.2 fun e => simple_iff.1 (h.simple q hq) j hj (hk _ e)
    rw [e] at this
    exact ⟨this.odd, .tilde hE (isLevel_pPlaces _), hρ, this.new, this.line⟩
  have H := h.isBundlePoint_field k hk
  rw [e] at H
  have ht := hρ.tate_extend (Iwasawa X.Λbar D.Γ)
  have up : ∀ (ρ : MatRep B.U.toSubgroup (ZMod p) k), ρ.cocycles V.R (pPlaces p) ≤ ρ.cocycles (Iwasawa X.Λbar D.Γ) (pPlaces p) :=
    fun ρ c hc => ⟨hc.mul, hc.cont.extend (IsCont.jacobson_le _), hc.unr⟩
  refine ⟨H.reg, ?_, fun c hc => H.detects c (up _ hc), ?_⟩ <;> rw [← ht]
  · exact H.reg_tate
  · exact H.detects_tate.imp fun _ a => ⟨a.1, fun c hc => a.2 c (up _ hc)⟩

theorem Small.isPt {y : D.Pt X.toSliceRing} (h : B.Sufficient y Q') (hQ : Q' ⊆ Q) :
    IsPt (K := B.U) y.asIdeal.ResidueField (V.res B) (fun w : B.Places Q => B.marked w.1 w.2)
      (fun w => V.ρ (B.lift w.2)⁻¹ 0) (fun w => w.1.1 ∈ Q') (incl B hQ) :=
  V.isPt_field h hQ _ fun _ => Ideal.algebraMap_residueField_eq_zero.1

end ArtinSoluble.R.ModelComparison₂
