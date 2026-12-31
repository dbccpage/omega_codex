import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.SegmentsOfCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.Reordering

open NumberField Matrix
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open ArtinGalois.PrincipalSeriesJacquet
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesConstituent
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem det_cont : Continuous fun g : x.G 1 => GeneralLinearGroup.det g :=
  Units.continuous_iff.2 ⟨by
    show Continuous fun g : x.G 1 => g.val.det
    exact Units.continuous_val.matrix_det, by
    show Continuous fun g : x.G 1 => ((g⁻¹ : x.G 1)).val.det
    exact Units.continuous_coe_inv.matrix_det⟩

theorem stab_open (c : x.Kˣ →* ℂˣ) (hc : IsOpen {z | c z = 1}) (a : ℂ) :
    IsOpen {g : x.G 1 | (c (GeneralLinearGroup.det g) : ℂ) * a = a} := by
  by_cases h0 : a = 0
  · have : {g : x.G 1 | (c (GeneralLinearGroup.det g) : ℂ) * a = a} = Set.univ :=
      Set.eq_univ_of_forall fun g => by show _ * a = a; rw [h0, mul_zero]
    rw [this]
    exact isOpen_univ
  · have : {g : x.G 1 | (c (GeneralLinearGroup.det g) : ℂ) * a = a} =
        (fun g : x.G 1 => GeneralLinearGroup.det g) ⁻¹' {z | c z = 1} := Set.ext fun g =>
      (mul_eq_right₀ h0).trans Units.val_eq_one
    rw [this]
    exact hc.preimage det_cont

@[reducible] def chi (c : x.Kˣ →* ℂˣ) (hc : IsOpen {z | c z = 1}) : LocalCorrespondence.Irr x 1 where
  V := ℂ
  π :=
    { toFun := fun g => (c (GeneralLinearGroup.det g) : ℂ) • LinearMap.id
      map_one' := by ext; simp
      map_mul' := fun g h => by ext; simp [mul_comm] }
  smooth a := stab_open c hc a
  irr :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h => one_ne_zero (α := ℂ)
        ((Submodule.mem_bot ℂ).1 (show (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) from
          (show (⊥ : Submodule ℂ ℂ) = ⊤ from congrArg Subrepresentation.toSubmodule h) ▸ Submodule.mem_top))⟩
      eq_bot_or_eq_top := fun S => (eq_bot_or_eq_top S.toSubmodule).imp
        (fun h => Subrepresentation.toSubmodule_injective h) (fun h => Subrepresentation.toSubmodule_injective h) }

theorem chi_good (c : x.Kˣ →* ℂˣ) (hc : IsOpen {z | c z = 1}) : (chi c hc).rp.Good :=
  ⟨(chi c hc).smooth, RegularReciprocity.WeilDeligneComparison₂.irred_of (chi c hc)⟩

theorem chi_cc (c : x.Kˣ →* ℂˣ) (hc : IsOpen {z | c z = 1}) : (chi c hc).IsCentralCharacter c := fun z a => by
  show (c (GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal 1 z)) : ℂ) * a = (c z : ℂ) * a
  have : GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal (n := 1) 1 z) = z := by ext; simp [RamanujanSelberg.blockScalarDiagonal]
  rw [this]

theorem expo (c : x.Kˣ →* ℂˣ) (hc : IsOpen {z | c z = 1}) : ∃ t : ℝ, ∀ z : x.Kˣ, ‖(c z : ℂ)‖ = ‖(z : x.K)‖ ^ t := by
  haveI : Fact AutomorphicRepresentationsGL.WeilGroupTheorems := ⟨LocalCoefficients.wlf⟩
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  let χ : M.pt.Kˣ →* ℂˣ := c.comp (Units.map M.c.toRingHom.toMonoidHom)
  have hm : Continuous (Units.map M.c.toRingHom.toMonoidHom) := Units.continuous_map M.tp.cont
  have hχ : Continuous χ := continuous_of_continuousAt_one χ (by
    refine (continuousAt_const (y := (1 : ℂˣ))).congr ?_
    filter_upwards [(hc.preimage hm).mem_nhds (show c _ = 1 by rw [map_one, map_one])] with z hz
    exact hz.symm)
  obtain ⟨t, ht⟩ := LocalCoefficients.PrincipalSeriesSegments.ex_exp hχ
  refine ⟨t, fun z => ?_⟩
  have := ht (Units.map M.c.symm.toRingHom.toMonoidHom z)
  have e : Units.map M.c.toRingHom.toMonoidHom (Units.map M.c.symm.toRingHom.toMonoidHom z) = z :=
    Units.ext (M.c.apply_symm_apply _)
  simp only [χ, MonoidHom.comp_apply, e] at this
  rw [this]
  exact congrArg (· ^ t) (M.tp.symm.nrm _)

def dk (k : Fin n) : x.Kˣ →* x.G n :=
  (Units.map (Matrix.diagonalRingHom (Fin n) x.K).toMonoidHom).comp
    (Units.map (MonoidHom.mulSingle (fun _ : Fin n => x.K) k))

theorem diagonalSingle_val (k : Fin n) (z : x.Kˣ) (a : Fin n) :
    (dk (x := x) k z).val a a = if a = k then (z : x.K) else 1 := by
  show Matrix.diagonal (Pi.mulSingle k (z : x.K) : Fin n → x.K) a a = _
  rw [Matrix.diagonal_apply_eq]
  split_ifs with h
  · subst h; simp
  · simp [h]

theorem dk_blockTriangular (k : Fin n) (z : x.Kˣ) : (dk (x := x) k z).val.BlockTriangular id :=
  Matrix.blockTriangular_diagonal _

theorem continuous_dk (k : Fin n) : Continuous (dk (x := x) k) := by
  refine (Units.continuous_map ?_).comp ?_
  · exact Continuous.matrix_diagonal continuous_id
  · exact Units.continuous_map (f := MonoidHom.mulSingle (fun _ : Fin n => x.K) k)
      (continuous_mulSingle (A := fun _ : Fin n => x.K) k)

def wt (C : Fin n → (x.Kˣ →* ℂˣ)) (b : x.G n) : ℂ :=
  ∏ k : Fin n, cK (C k) (b.val k k) * (‖b.val k k‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2)

theorem ker_open {C : Fin n → (x.Kˣ →* ℂˣ)} (h : PS C ≠ ⊥) (k : Fin n) : IsOpen {z | C k z = 1} := by
  obtain ⟨f, ⟨hU, hf⟩, hne⟩ : ∃ f : x.G n → ℂ, (IsOpen {k : x.G n | ∀ g, f (g * k) = f g} ∧
      ∀ b g : x.G n, b.val.BlockTriangular id → f (b * g) = wt C b * f g) ∧ f ≠ 0 := by
    by_contra! q
    exact h (Submodule.span_eq_bot.2 fun f hf => q f hf)
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  have hcn : Continuous fun z => g⁻¹ * dk (x := x) k z * g :=
    (continuous_const.mul (continuous_dk (x := x) k)).mul continuous_const
  have h1 : IsOpen {z : x.Kˣ | ‖(z : x.K)‖ = 1} := by
    have := (IsUltrametricDist.isOpen_sphere (0 : x.K) one_ne_zero).preimage (Units.continuous_val (M := x.K))
    convert this using 1
    ext z
    exact (mem_sphere_zero_iff_norm).symm
  apply Subgroup.isOpen_of_mem_nhds (C k).ker (g := 1)
  filter_upwards [(hU.preimage hcn).mem_nhds (show ∀ a, f (a * (g⁻¹ * dk k 1 * g)) = f a by simp),
    h1.mem_nhds (show ‖((1 : x.Kˣ) : x.K)‖ = 1 by simp)] with z hz h1z
  have e := (hf (dk k z) g (dk_blockTriangular k z)).symm.trans ((congrArg f (by group)).trans (hz g))
  have ew : wt C (dk k z) = (C k z : ℂ) := by
    rw [wt, Finset.prod_eq_single k (fun b _ hb => by simp [diagonalSingle_val, hb, cK]) (by simp), diagonalSingle_val, if_pos rfl]
    simp [cK, h1z]
  rw [ew] at e
  exact Units.ext (mul_right_cancel₀ hg (by simpa using e))

end ArtinGaloisProofs.PrincipalSeriesConstituent
