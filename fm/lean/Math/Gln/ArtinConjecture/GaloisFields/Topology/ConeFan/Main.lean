import Gln.ArtinConjecture.GaloisFields.Topology.ConeFan.AdmissibleCover
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OrderedFanCone
open ArtinGalois.Z ArtinGalois.LoewnerFineOrderedFan ArtinGalois.FineOrderedFan ArtinGalois.OpenConeFanExistence

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def eqv (o : Fin (Fintype.card X.ι) ≃ X.ι) : X.H ≃ₗ[ℝ] (Fin (Fintype.card X.ι) → ℝ) where
  toFun y i := y (o i).1 (o i).2.1 (o i).2.2
  invFun z σ a b := z (o.symm (σ, a, b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by funext σ a b; simp
  right_inv z := by funext i; simp

def bo (o : Fin (Fintype.card X.ι) ≃ X.ι) : Module.Basis (Fin (Fintype.card X.ι)) ℝ X.H :=
  Module.Basis.ofEquivFun (eqv X o)

theorem orient_lift (o : Fin (Fintype.card X.ι) ≃ X.ι) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (s : Fin (Fintype.card X.ι) → X.H) :
    X.orient o (lift X s q) = ((SignType.sign ((bo X o).det s) : SignType) : ℤ) := by
  rw [Module.Basis.det_apply]
  rfl

theorem sign_ne (d : ℝ) (h : d ≠ 0) : ((SignType.sign d : SignType) : ℤ) ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [sign_neg h]; decide
  · rw [sign_pos h]; decide

theorem sign_opp (d d' : ℝ) (h : d' * d < 0) :
    ((SignType.sign d' : SignType) : ℤ) = - ((SignType.sign d : SignType) : ℤ) := by
  rcases lt_or_gt_of_ne (show d ≠ 0 by rintro rfl; simp at h) with hd | hd
  · have : 0 < d' := by nlinarith
    rw [sign_neg hd, sign_pos this]; decide
  · have : d' < 0 := by nlinarith
    rw [sign_neg this, sign_pos hd]; decide

theorem cFanEx_of (hO : OFanGen) (hP : StabRaysProper) : CFanEx := by
  intro K _ _ N X o hS ε hε q
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hε1 : min ε 1 ≤ 1 := min_le_right _ _
  have hδ : 0 < min ε 1 / 4 := by positivity
  have hδ1 : min ε 1 / 4 < 1 := by linarith
  obtain ⟨S, hinv, hgood, hcov, hdisj, hloc, hfac⟩ := hO X.H (Fintype.card X.ι) (bo X o) X.cone (stab X q)
    (stabilizerActionHom X q) (cov X (min ε 1 / 4)) (cone_openConeOfTuple X) (act_raysProper X hP hS q) (cov_adm X q hδ hδ1)
  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg s hs
    exact hinv ⟨g, (mem_stab X q g).mpr hg⟩ s hs
  · intro s hs
    obtain ⟨_, hΩ, V, ⟨x, hx, rfl⟩, hV⟩ := hgood s hs
    exact ⟨hΩ, fun i j => near_mono X (min_le_left _ _) (hΩ i)
      (near_of_box X hε' hε1 rfl hx (hV i) (hV j))⟩
  · intro s hs
    rw [orient_lift]
    exact sign_ne _ (hgood s hs).1
  · intro y hy
    exact hcov y hy
  · intro s hs s' hs' h
    exact hdisj s hs s' hs' h
  · intro y hy
    exact hloc y hy
  · intro e hpos s hs k
    obtain ⟨s', hs', hne, hfc, hdet, huniq⟩ := hfac e hpos s hs k
    refine ⟨s', hs', hne, ?_, ?_, ?_⟩
    · exact congrArg (fun f : Fin (Fintype.card X.ι - 1) → X.H => fun a => (f a, q)) hfc
    · rw [orient_lift, orient_lift]
      exact sign_opp _ _ hdet
    · intro s'' hs'' k'' h
      exact huniq s'' hs'' k'' (funext fun a => congrArg Prod.fst (congrFun h a))

end ArtinGaloisProofs.OrderedFanCone

theorem ArtinGalois.OpenConeFanExistence.cFanJ2_holds : ArtinGalois.OpenConeFanExistence.CFanJ2 := by
  unfold ArtinGalois.OpenConeFanExistence.CFanJ2
  intro hO hP
  exact ArtinGaloisProofs.OrderedFanCone.cFanEx_of hO hP
