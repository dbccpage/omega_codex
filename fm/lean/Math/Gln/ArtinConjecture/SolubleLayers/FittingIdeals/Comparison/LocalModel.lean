import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.ResidualModels
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.LocalPresentation

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function Lines IsLocalRing Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {X : Slice D} (V : Small X) {B B' : D.Layer} {Q Q' : Finset D.Probe}

structure Reps (B : D.Layer) (t : Bool) where
  n : ℕ
  v : Fin n → Place p
  isReps : IsReps B.U.toSubgroup (D.strictAt t) v
  idx : Place p → Fin n
  γ : Place p → D.GK
  γ_mem : ∀ w, γ w ∈ B.sub
  spec : ∀ w ∈ (D.strictAt t), γ w • v (idx w) = w

instance (t : Bool) : Nonempty (Reps B t) := by
  obtain ⟨n, v, hv⟩ := ((Setting.Strict.isPrimeSet D t).mono B.le_K).exists_reps
  obtain ⟨o, -⟩ := hv.surj _ (Setting.Strict.nonempty D t).choose_spec
  have : ∀ w, ∃ k, ∃ g ∈ B.sub, w ∈ (D.strictAt t) → g • v k = w := fun w => by
    by_cases hw : w ∈ (D.strictAt t)
    · obtain ⟨k, g, hg, e⟩ := hv.surj w hw
      exact ⟨k, ⟨g, B.le_K hg⟩, hg, fun _ => e⟩
    · exact ⟨o, 1, one_mem _, fun h => (hw h).elim⟩
  choose idx γ h1 h2 using this
  exact ⟨n, v, hv, idx, γ, h1, h2⟩

variable {t : Bool} (r : Reps B t) (r' : Reps B' t)

theorem smul_mem_side (g : D.GK) {w} (h : w ∈ (D.strictAt t)) : g • w ∈ (D.strictAt t) :=
  (Setting.Strict.isPrimeSet D t).1 g g.2 w h

def Reps.δ (g : D.GK) (w : Place p) : D.GK := g * r.γ (g⁻¹ • w)

theorem Reps.δ_spec (g : D.GK) {w} (h : w ∈ (D.strictAt t)) : r.δ g w • r.v (r.idx (g⁻¹ • w)) = w := by
  rw [δ, mul_smul, r.spec _ (smul_mem_side _ h), smul_inv_smul]

def decompositionConj (hB : B' ≤ B) (g : D.GK) {v w : Place p} (h : g • v = w) : ↥(w.D ⊓ B'.U.toSubgroup) →* ↥(v.D ⊓ B.U.toSubgroup) :=
  .mk' (fun x => ⟨(g : 𝔾 p)⁻¹ * x * g, Place.mem_D_smul.1 (by subst h; exact x.2.1), (baseLayerConj hB g ⟨x, x.2.2⟩).2⟩)
    fun _ _ => Subtype.ext (by simp [mul_assoc])

namespace Small

def localModelOverBottom : FunctorComplex V.R (ZMod p) (Fin r.n × ZMod p) (Σ k, ↥((r.v k).D ⊓ B.U.toSubgroup)) Empty :=
  localComplexModel (K := B.U) (ρ := V.res B) (V.rep.res _) r.v

theorem localModelOverBottom_d (x) : (V.localModelOverBottom r).d x = (V.res B ⟨x.2, x.2.2.2⟩ - 1) * pick V.R (ZMod p) x.1 := rfl

def homLoc (h : B.Splits Q) : (V.residualModelX h).T.Hom (V.localModelOverBottom r) where
  θ x := ⟨x.2, x.2.2.2⟩
  A _ := 1
  φ0 := stack fun _ => 1
  α := 0
  mem M _ _ b hb k := by
    simp only [matVec_one]
    exact IsContCocycle.transport hb.1 (Subgroup.inclusion inf_le_right) (continuous_subtype_val.subtype_mk _)
      (fun _ h => h.elim) .id fun _ _ => rfl
  comm0 x := by rw [localModelOverBottom_d, Matrix.mul_assoc, pick_stack, mul_one, one_mul]; rfl
  comm1 _ _ _ _ _ k := k.elim

theorem rho_mul_res_baseLayerConj (hB : B' ≤ B) (g : D.GK) (x) : V.ρ g * V.res B (baseLayerConj hB g x) = V.res B' x * V.ρ g :=
  (map_mul V.ρ _ _).symm.trans ((congrArg V.ρ (Subtype.ext (by simp [baseLayerConj, mul_assoc]))).trans (map_mul V.ρ _ _))

def localModelHom (hB : B' ≤ B) (g : D.GK) : (V.localModelOverBottom r).Hom (V.localModelOverBottom r') where
  θ x := ⟨_, decompositionConj hB _ (r.δ_spec g (r'.isReps.mem x.1)) x.2⟩
  A x := V.ρ (r.δ g (r'.v x.1))
  φ0 := stack fun k => V.ρ (r.δ g (r'.v k)) * pick V.R (ZMod p) (r.idx (g⁻¹ • r'.v k))
  α := 0
  mem M _ _ b hb k := IsContCocycle.transport (hb _) (decompositionConj hB _ (r.δ_spec g (r'.isReps.mem k)))
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _) (fun _ h => h.elim)
    (matVecLin M (V.ρ (r.δ g (r'.v k)))) fun x y => by
      have := congrArg (mvec · y) (V.rho_mul_res_baseLayerConj hB (r.δ g (r'.v k)) ⟨x, x.2.2⟩)
      simp only [matVec_mul] at this
      exact this
  comm0 x := by
    rw [localModelOverBottom_d, localModelOverBottom_d, Matrix.mul_assoc, pick_stack, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sub_mul, mul_sub, one_mul, mul_one,
      ← V.rho_mul_res_baseLayerConj hB]
    rfl
  comm1 _ _ _ _ _ k := k.elim

end Small
end ArtinSoluble.R.ModelComparison₂
