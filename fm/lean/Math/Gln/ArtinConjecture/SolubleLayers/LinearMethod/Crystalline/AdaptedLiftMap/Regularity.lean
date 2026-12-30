import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.GeneralTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.CocycleMatrix
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks
open Filter Topology
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineNaturality
open Blk
open Chars
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {L : Lift p A ν} (h : L.Adapted S) {χ₀ : S.X} {P : BallNeighbourhood χ₀}

theorem exists_approx {j} {s : ∀ χ, S.Block (S.v, j) χ} (k : IsSec (monomials S.G C) P.U s) :
    ∃ z : S.X → S.H S.v → ν → A, (∀ g i, Approx P.U (z · g i)) ∧
      ∀ χ ∈ P.U, z χ ∈ cocycles (rU h (S.π S.v) χ) ∧ ofGal _ (z χ) = (col h (S.π S.v) χ j).mul (s χ) := by
  obtain ⟨R⟩ := Fn.nonempty p A P.aff.unif ⟨_, P.mem⟩
  obtain ⟨f, c, hf⟩ := R.exists_hom (fun _ => .id A) (fun a => .const a) fun ε e => (tendsto_norm_zero.eventually_le_const e).mono fun _ k _ _ => k
  have hom : IsHom p f := ⟨c, fun a => R.ext fun χ m => (hf _ χ m).trans ((R.isHom χ).comm a).symm⟩
  obtain ⟨y, hy⟩ := R.exists_char (CrystallineBlocks.loc S.v) (fun g => (Approx.apply (S.π S.v g)).unif.map (algebraMapCLM C A)) fun ε h =>
    (((map_continuous (S.π S.v)).tendsto' 1 1 (map_one _)).eventually (P.aff.equi ε h)).mono fun g k χ m => by
      rw [CrystallineBlocks.loc_apply, ← map_one (algebraMap C A), ← map_sub, norm_algebraMap']; exact k χ m
  obtain ⟨η, hη⟩ : ∃ η : (S.K S.v)ˣ →ₜ* R.Rˣ, ∀ u, (η u : R.R) = (onUnits y u).1 * f (S.δ (S.v, j) u) := ⟨onUnits y * Blk.push f c (S.δ (S.v, j)), fun _ => rfl⟩
  have u : R.IsUniversalCharacter₂ η (twist (S.δ (S.v, j)) (onUnits (S.π S.v))) := fun χ m =>
    ⟨R.isHom χ, fun u => by rw [hη, map_mul, onUnits_apply, hy _ χ m, hf _ χ m, mul_comm]; rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : S.H S.v →ₜ* Matrix ν ν R.R, ∀ g i l, r g i l = (y g).1 * f (L.U g i l) := ⟨tws y (matrixRepBaseChange f c (liftMatrixRep h)), fun _ _ _ => rfl⟩
  have ga (w) : r (weilToGalois w) = r.comp weilToGalois w := rfl
  have a : IsPeriod (.of fun i _ => Per.map hom (L.X i j)) (ofChar η) (r.comp weilToGalois) := fun w i _ => by
    have := congrArg (Per.map hom) (h.period w i j)
    simp only [map_sum, Per.map_smul, Per.map_act] at this
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply, ofChar_apply, hη, ← ga, hr, onUnits_recip, mul_smul, this, Finset.smul_sum]; rfl
  obtain ⟨x, hx⟩ := u.exists_cls k
  obtain ⟨z, coc, e⟩ := exists_ofGal ga (a.mul x)
  refine ⟨fun χ g i => R.ev χ (z g i), fun g i => approx_iff.2 (R.hol _), fun χ m => ?_⟩
  have ev (g i l) : R.ev χ (r g i l) = rU h (S.π S.v) χ g i l := by rw [hr, map_mul, hy _ χ m, hf _ χ m]; exact (Algebra.smul_def _ _).symm
  have o : Over (R.ev χ) (r.comp weilToGalois) (wU h (S.π S.v) χ) := ⟨R.isHom χ, fun _ => ev _⟩
  refine ⟨map_mem (R.continuous χ) ev coc, ?_⟩
  rw [← map_ofGal ga o coc, e, ← hx χ m]
  refine (u χ m).over.map_mul o a _ (Matrix.ext fun i _ => (Per.map_map _ _ _).trans (Eq.trans ?_ (Per.map_id .id (L.X i j)))) x
  congr 2; exact RingHom.ext fun a => hf a χ m

theorem reg_nrm (c : χ₀ ∈ S.clean) {z : S.X → S.H S.v → ν → A} (k : ∀ g i, P.Reg (z · g i)) (g i) :
    P.Reg fun χ => nrm (rU h (S.π S.v) χ) (S.base S.v) (z χ) g i := by
  let O : Subring (S.X → A) := ⟨⟨⟨⟨{f | Approx P.U f}, fun a b => Approx.mul P.aff a b⟩, Approx.const (1 : A)⟩, Approx.add, Approx.const (0 : A)⟩, 
    fun a => approx_iff.2 (Approx.unif a).neg⟩
  have e (g i j) : Approx P.U fun χ => (rU h (S.π S.v) χ g - 1) i j := ((Approx.apply (S.π S.v g)).smul P.aff (.const (L.U g i j))).sub (.const _)
  obtain ⟨d, adj⟩ := det_mem O (e (S.base S.v))
  have inv : P.Reg fun χ => Ring.inverse (rU h (S.π S.v) χ (S.base S.v) - 1).det := CrystallineBlocks.reg_of_mul d (isUnit_det h (base_ne c))
    ((BallNeighbourhood.Reg.const 1).congr ((Site.eventually_clean c P).mono fun χ c => (Ring.mul_inverse_cancel _ (isUnit_det h (base_ne c))).symm))
  exact (k g i).sub (.sum _ fun j _ => .mul (.of_approx (e g i j)) (.sum _ fun l _ => .mul (inv.mul (.of_approx (adj j l))) (k _ l)))

include h in
theorem m_reg (F : S.Frames) {N : S.Comp L.U} (n : L.IsMap N) (sp : χ₀ ∈ S.gen ∨ ∃ i, S.Special i χ₀) {w : S.X → S.V A}
    (hw : ∀ b, P.Sec (F.blocks.hi b) (w · b)) (c t) : P.RegOn S.gen fun χ => N.m χ (w χ) c t := by
  have mem : ∀ᶠ χ in P.ballZariskiNhds, ∀ b, w χ b ∈ S.Z b χ := eventually_all.2 fun b => (hw b).mem.mono fun _ m => F.blocks.hi_le _ _ m
  obtain ⟨u, i⟩ := c
  obtain e | rfl := ne_or_eq u S.v
  · exact ⟨_, (hw (u, i)).reg t, mem.mono fun χ m g => congrFun ((n χ g _ m).2 (u, i) e) t⟩
  choose f s ap ne sec eq using fun j => F.exists_isSec sp (hw (S.v, j))
  choose z reg hz using fun j => exists_approx h (sec j)
  choose a ha using lo_eq h (S.π S.v) (F.F S.v)
  refine ⟨_, reg_nrm h (sp.elim (·.1) fun ⟨_, s⟩ => s.clean) (z := fun χ => ∑ j, ((f j χ)⁻¹ • (a j)⁻¹.1) • z j χ) (fun g i => ?_) t i, ?_⟩
  · simp only [Finset.sum_apply]
    exact .sum _ fun j _ => (((BallNeighbourhood.Reg.of_approx (ap j)).inv (ne j)).smul (.const _)).mul (.of_approx (reg j g i))
  filter_upwards [mem, CrystallineBlocks.eventually_mem P, eventually_all.2 eq, eventually_all.2 fun j => (BallNeighbourhood.Reg.of_approx (ap j)).ne (ne j)] with χ m u eq ne g
  let y := ∑ j, ((f j χ)⁻¹ • (a j)⁻¹.1) • (⟨_, (hz j χ u).1⟩ : cocycles (rU h (S.π S.v) χ))
  have un := isUnit_det h (good g).ne
  rw [← show y.1 = ∑ j, ((f j χ)⁻¹ • (a j)⁻¹.1) • z j χ from Submodule.coe_sum ..]
  refine congrFun₂ (eq_of_ofGal (rU_galK_eq_wU h _ χ) un (m_mem h g N m) (nrm_mem y.2 _) (by rw [m_base g N m, nrm_base un]) ?_) t i
  rw [ofGal_nrm (rU_galK_eq_wU h _ χ) y.2, m_cls h g n m]
  refine ((map_sum (ofGalL (rU_galK_eq_wU h _ χ)) _ _).trans (Finset.sum_congr rfl fun j _ => (ofGal_smul (rU_galK_eq_wU h _ χ) (hz j χ u).1 _).trans ?_)).symm
  rw [(hz j χ u).2, ← map_smul, ← (good g).mu_lo h]
  refine congrArg (mu h g j) ((ha j χ (S.shift (S.v, j) χ) _).trans ?_)
  rw [smul_smul, mul_smul_comm, Units.mul_inv]
  refine (map_smul ((F.F S.v).shift (S.shift (S.v, j) χ)) _ _).trans ?_
  rw [eq j, ← CrystallineBlocks.cls_smul (Submodule.smul_of_tower_mem _ _ (m _)), smul_one_smul, inv_smul_smul₀ (ne j)]

end ArtinSoluble.L.Crys.CrystallineNaturality
