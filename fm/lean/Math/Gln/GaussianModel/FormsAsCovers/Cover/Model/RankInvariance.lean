import Gln.GaussianModel.FormsAsCovers.Cover.Model.NoCompactQuotient
import Gln.GaussianModel.FormsAsCovers.FibrePowers.JointVariety.Pair

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology Grand.𝔸
open FormsAsCovers.Powers Shtuka Joint
open GaussianFoundations.Integers (constants)
open RamanujanBound.Cusp (GA)
open FormsAsCovers.Graph (base)
noncomputable section
variable {Γ ι : Type} [Finite ι] [Group Γ] [TopologicalSpace Γ]

theorem exists_conjugates [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {L Ω : Lin} [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {K N : SubField L}
    (E : GalExt K N Γ) (rich : K.Rich) {M : SubField Ω} (r : M.Rich) (σ : SitedFieldEmbedding M.lin Ω) {I : Type} (ℓ ℓ' : I → SitedFieldEmbedding N.lin Ω)
    (h : ∀ i ⦃ι : Type⦄ [Finite ι] (A : N.lin.Sub ι), K (N.incl A) → ∃ X, M.incl X = ℓ i A ∧ σ X = ℓ' i A) : ∃ γ : I → Γ,
      ∀ i j ⦃ι : Type⦄ [Finite ι] (X : M.lin.Sub ι) A A', rk (σ X ⊓ (ℓ' i (E.action (γ i) A) ⊓ ℓ' j (E.action (γ j) A'))) = rk (M.incl X ⊓ (ℓ i A ⊓ ℓ j A')) := by
  obtain ⟨R, gal, le, mem⟩ : ∃ R, IsGaloisExt M R ∧ M ≤ R ∧ ∀ i ⦃ι : Type⦄ [Finite ι] (A : N.lin.Sub ι), R (ℓ i A) := by
    refine ⟨_, isGaloisExt_iSup r.1 fun i => E.isGaloisExt.hasRoots rich ((ℓ i).compPartialFieldEmb N.toLin) fun ι _ A m => ?_, le_sup_left,
      fun i _ _ A => SubField.sup_right (SubField.mem_iSup i ⟨_, N.incl_mem A, congrArg (ℓ i ·) (N.toLin_incl A)⟩)⟩
    obtain ⟨X, e, -⟩ := h i (N.toLin A) (by rwa [N.incl_toLin (E.le m)])
    exact (congrArg (M ·) e).mp (M.incl_mem X)
  obtain ⟨Ω', _, _, j, τ, e⟩ := gal.extend r (σ.compPartialFieldEmb M.toLin)
  replace e {ι : Type} [Finite ι] (X : M.lin.Sub ι) : τ (M.incl X) = j (σ X) := by simpa using e (M.incl_mem X)
  have this (i : I) : ∃ γ, ∀ {ι : Type} [Finite ι] (A : N.lin.Sub ι), τ (ℓ i A) = j (ℓ' i (E.action γ A)) :=
    E.action.conjugate (j.comp (ℓ' i)).toPoint (τ.after (ℓ i) (mem i)).toPoint fun ι _ A fix => by
      obtain ⟨X, a, b⟩ := h i A (E.fixed_action.le fix)
      change τ (ℓ i A) = j (ℓ' i A)
      rw [← a, e, b]
  choose γ eq using this
  refine ⟨γ, fun a b _ _ X A A' => ?_⟩
  obtain ⟨⟨U, u⟩, ⟨V, v⟩, W, w⟩ := R.exists_incl (le (M.incl_mem X)), R.exists_incl (mem a A), R.exists_incl (mem b A')
  have := (τ.toSitedFieldEmbedding.rk_eq (U ⊓ (V ⊓ W))).trans (R.incl.rk_eq _).symm
  rw [← j.rk_eq]
  simp only [Hom.map_inf] at this ⊢
  rwa [← e, ← eq, ← eq, ← u, ← v, ← w]

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {B : Base} (E : GalExt (intField L) (Kbar L).field Γ) (x : B.Point L n) (y : B.Point L (base n))

variable (L B) in
abbrev slow : SitedFieldEmbedding (Kbar L).lin (B.Field L) := udiag _ _

variable (L B) in
abbrev fast : SitedFieldEmbedding (Kbar L).lin (B.Field L) := .ulim _ fun i => (Kbar L).flow (B.ξ i)

theorem action_flow (γ t) (A : (Kbar L).lin.Sub ι) : E.action γ ((Kbar L).flow t A) = (Kbar L).flow t (E.action γ A) := (Kbar L).incl.isometry.injective <| by
  simp only [E.incl_action, CoverField.incl_flow]
  exact ((closedFlow L).central (E γ) (fun _ _ _ m => E.fixes _ ((thetaCode L).constants_le m)) (by rintro _ _ _ ⟨_, m, rfl⟩; exact E.mem γ m) t
    ((Kbar L).closure_incl A)).symm

variable (L n ι) in
abbrev Four := (Sht (matrices L) n).Sub ι × (Sht (matrices L) (base n)).Sub ι × (Kbar L).lin.Sub ι × (Kbar L).lin.Sub ι

def meet (q : Four ι L n) : (B.Field L).Sub ι := x.emb q.1 ⊓ y.emb q.2.1 ⊓ (slow L B q.2.2.1 ⊓ fast L B q.2.2.2)

def turn (p : GA (frank n) (Fld n) × Γ × Γ) (q : Four ι L n) : Four ι L n := (Sht.act _ (resGL n p.1) q.1, Sht.act _ (detGL n p.1) q.2.1,
  E.action p.2.1⁻¹ q.2.2.1, (Kbar L).flow (absDet (resGL n p.1)).log (E.action p.2.2⁻¹ q.2.2.2))

@[simp] theorem turn_one (q : Four ι L n) : turn E 1 q = q := by simp [turn, E.action.one_apply]

theorem turn_mul (p p') (q : Four ι L n) : turn E (p * p') q = turn E p (turn E p' q) := by
  simp [turn, Sht.act_act, restrictScalarsGL_mem, detGL_mem, E.action.mul_apply, action_flow, Real.log_mul, (Ideles.inorm_pos _).ne']

def symmetries : Subgroup (GA (frank n) (Fld n) × Γ × Γ) where
  carrier := {p | ∀ ⦃ι : Type⦄ [Finite ι] (q : Four ι L n), rk (meet x y (turn E p q)) = rk (meet x y q)}
  one_mem' := by simp
  mul_mem' a b _ _ q := by rw [turn_mul, a, b]
  inv_mem' {p} a _ _ q := by rw [← a, ← turn_mul, mul_inv_cancel, turn_one]

variable [IsTopologicalGroup Γ]

theorem continuous_meet (q : Four ι L n) : Continuous fun p => meet x y (turn E p q) := by
  have flow : Continuous fun p : (Kbar L).lin.Sub ι × ℝ => (Kbar L).flow p.2 p.1 := continuous_prod_of_continuous_lipschitzWith _ 1
    (fun A => (Kbar L).incl.isometry.comp_continuous_iff.1 (((closedFlow L).continuous ((Kbar L).closure_incl A)).congr fun _ => (CoverField.incl_flow ..).symm))
    fun t => ((Kbar L).flow t).isometry.lipschitzWith
  have g : Continuous fun p : GA (frank n) (Fld n) × Γ × Γ => resGL n p.1 := (continuous_restrictScalarsGL n).comp continuous_fst
  exact ((x.emb.isometry.continuous.comp ((Sht.continuousOn_act _).comp_continuous g fun _ => restrictScalarsGL_mem ..)).inf
      (y.emb.isometry.continuous.comp ((Sht.continuousOn_act _).comp_continuous (continuous_detGL.comp continuous_fst) fun _ => detGL_mem _))).inf <|
    ((slow L B).isometry.continuous.comp ((E.action.continuous _).comp continuous_snd.fst.inv)).inf <| (fast L B).isometry.continuous.comp <|
      flow.comp₂ ((E.action.continuous _).comp continuous_snd.snd.inv) ((continuous_absDet.comp g).log fun _ => (absDet_pos _).ne')

theorem isClosed_symmetries : IsClosed (symmetries E x y).carrier := by
  simp only [symmetries, Set.ofPred_forall]
  exact isClosed_iInter fun ι => isClosed_iInter fun _ => isClosed_iInter fun q => isClosed_eq (.comp' (by fun_prop) (continuous_meet E x y q)) continuous_const

variable [CompactSpace Γ] [T2Space Γ] [NeZero n] {x y} (h : IsDet x y)
include h

theorem exists_mem_symmetries (g) : ∃ γ, (g, γ) ∈ symmetries E x y := by
  obtain ⟨σ, all⟩ := h.exists_act g
  have le : B.consts L ≤ field x y := by rintro _ _ _ ⟨C, -, rfl⟩; rw [← x.emb_const, ← incl_left x y]; exact SubField.incl_mem ..
  have : Volume.Exact (field x y) := ⟨Volume.Exact.packings.mono le, Volume.Exact.exchanges.mono le le_rfl⟩
  obtain ⟨γ, e⟩ := exists_conjugates E (Integers.rich (thetaCode L).constants_le) (Volume.Exact.rich _) σ ![slow L B, fast L B]
      ![slow L B, (fast L B).comp ((Kbar L).flow (absDet (resGL n g)).log)] <| Fin.forall_fin_two.2 <| by
    constructor <;> intro ι _ A m <;> replace m := intField_le_legField L n m
    · exact ⟨left x y _, (incl_left ..).trans (x.emb_leg₁ m), by rw [all.1, Sht.act_leg₁ m]; exact x.emb_leg₁ m⟩
    refine ⟨left x y _, (incl_left ..).trans (x.emb_leg₂ m), ?_⟩
    have := legField_frob m (absDet (resGL n g)).log
    rw [all.1, Sht.act_leg₂ m (restrictScalarsGL_mem ..)]
    rw [← CoverField.incl_flow] at this ⊢
    exact x.emb_leg₂ this
  exact ⟨((γ 0)⁻¹, (γ 1)⁻¹), fun ι _ q => by simpa [meet, turn, all.1, all.2.1] using e 0 1 (left x y q.1 ⊓ right x y q.2.1) q.2.2.1 q.2.2.2⟩

theorem special_mem_symmetries (g : Matrix.SpecialLinearGroup _ _) : (g.toGL, 1) ∈ symmetries E x y :=
  special_mem (isClosed_symmetries E x y) (exists_mem_symmetries E h) g

end
end FormsAsCovers.Cover.Model
