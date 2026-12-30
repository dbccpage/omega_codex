import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.PairsTwistedInvariants
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.ClassStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.LatticeConjugation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Ps
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

def ps_f_atEveryPrime (w : X.F) : Fin (M.d + 1) → ℂ_[p] := fun j => form (z.c j) (M.ab w)

theorem ps_f_mul_atEveryPrime {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : ps_f_atEveryPrime z (v * w) = ps_f_atEveryPrime z v + ps_f_atEveryPrime z w := by
  funext j
  simp only [ps_f_atEveryPrime, TowerLatticeConjugation.isHom_apply_mul (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂_atEveryPrime M).1 hv hw, Eta.et_form_add, Pi.add_apply]

theorem ps_f_conj_atEveryPrime {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : ps_f_atEveryPrime z (v * w * v⁻¹) = ps_f_atEveryPrime z w := by
  funext j
  simp only [ps_f_atEveryPrime, TowerLatticeConjugation.isHom_apply_conj₂ (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂_atEveryPrime M).1 hv hw]

theorem ps_beta_atEveryPrime (w : X.F) : z.β (M.ab w) = ps_Th z.G (ps_f_atEveryPrime z w) := rfl

theorem ps_ind_atEveryPrime (la : Fin (M.d + 1) → ℂ_[p]) (h : ∀ w ∈ M.V, ∑ j, la j * ps_f_atEveryPrime z w j = 0) : la = 0 := by
  funext j
  refine Fintype.linearIndependent_iff.mp z.c_ind la ?_ j
  funext i
  obtain ⟨w, hw, e⟩ := (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂_atEveryPrime M).2 (Pi.single i 1)
  have h1 := h w hw
  have h2 : ∀ j, ps_f_atEveryPrime z w j = z.c j i := by
    intro j
    simp only [ps_f_atEveryPrime, e, form]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  simpa [h2, Finset.sum_apply] using h1

theorem ps_uniq_atEveryPrime {N N' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]} (l : Fin (M.d + 1))
    (h : ∀ w ∈ M.V, N.mulVec (ps_f_atEveryPrime z w) l = N'.mulVec (ps_f_atEveryPrime z w) l) (j : Fin (M.d + 1)) : N l j = N' l j := by
  have h1 := ps_ind_atEveryPrime z (fun j => N l j - N' l j) fun w hw => by
    have h2 := h w hw
    simp only [Matrix.mulVec, dotProduct] at h2
    simp only [sub_mul, Finset.sum_sub_distrib, h2, sub_self]
  exact sub_eq_zero.mp (congrFun h1 j)

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Ps

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Ps
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

open Classical in
def ps_u_atEveryPrime (v : X.F) (τ : padicInertiaSubgroup p) : X.F := if h : τ ∈ X.H0 then v⁻¹ * X.ρ ⟨τ, h⟩ v else 1

theorem ps_u_coe_atEveryPrime (v : X.F) (τ : X.H0) : ps_u_atEveryPrime v (τ : padicInertiaSubgroup p) = v⁻¹ * X.ρ τ v := by
  simp [ps_u_atEveryPrime]

def ps_Ev_atEveryPrime (X : CtxAtEveryPrime p) (Q : X.H0 → Prop) : Prop := ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
  H ≤ X.H0 ∧ ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → Q τ

theorem ps_ev_and_atEveryPrime {Q Q' : X.H0 → Prop} (h : ps_Ev_atEveryPrime X Q) (h' : ps_Ev_atEveryPrime X Q') : ps_Ev_atEveryPrime X fun τ => Q τ ∧ Q' τ := by
  obtain ⟨H, h1, h2, h3⟩ := h
  obtain ⟨H', h1', -, h3'⟩ := h'
  exact ⟨H ⊓ H', h1.inter h1', inf_le_left.trans h2, fun τ hτ => ⟨h3 τ hτ.1, h3' τ hτ.2⟩⟩

theorem ps_ev_mono_atEveryPrime {Q Q' : X.H0 → Prop} (h : ps_Ev_atEveryPrime X Q) (h' : ∀ τ, Q τ → Q' τ) : ps_Ev_atEveryPrime X Q' := by
  obtain ⟨H, h1, h2, h3⟩ := h
  exact ⟨H, h1, h2, fun τ hτ => h' τ (h3 τ hτ)⟩

theorem ps_ev_tate_atEveryPrime (c : ℂ_[p]) (h : ps_Ev_atEveryPrime X fun τ => chi p ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) *
    ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • c = c) : c = 0 := by
  obtain ⟨H, h1, h2, h3⟩ := h
  exact tate_eq_zero_of_chi_mul_smul_eq_self_atEveryPrime X.hyp.1.1 H h1 c fun τ hτ => h3 ⟨τ, h2 hτ⟩ hτ

theorem ps_ev_of_atEveryPrime {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) :
    ps_Ev_atEveryPrime X fun τ => (τ : padicInertiaSubgroup p) ∈ H :=
  ⟨H ⊓ X.H0, hH.inter X.hyp.1.2.1, inf_le_right, fun _ hτ => hτ.1⟩

theorem ps_u_cont_atEveryPrime (v : X.F) : Continuous fun τ : X.H0 => v⁻¹ * X.ρ τ v :=
  continuous_const.mul ((show Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 from X.hyp.1.2.2.2.2.1).comp
    (continuous_id.prodMk continuous_const))

def preservesSubgroupAndForms₂AtEveryPrime (z : PtAtEveryPrime M) (τ : X.H0) : Prop := (∀ w, X.ρ τ w ∈ M.V ↔ w ∈ M.V) ∧ ∀ w ∈ M.V, ∀ j,
  ps_f_atEveryPrime z (X.ρ τ w) j = chi p ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ps_f_atEveryPrime z w j

theorem ps_ev_u_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) (v : X.F) :
    ps_Ev_atEveryPrime X fun τ => preservesSubgroupAndForms₂AtEveryPrime z τ ∧ v⁻¹ * X.ρ τ v ∈ M.V := by
  obtain ⟨U, ⟨h1, h2, h3, h4⟩, -⟩ := (hC X M z).2.2.2.2.2.2.2.1
  let K : Subgroup X.H0 :=
    { carrier := {τ | (τ : padicInertiaSubgroup p) ∈ U ∧ v⁻¹ * X.ρ τ v ∈ M.V}
      one_mem' := ⟨U.one_mem, by simp⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨U.mul_mem ha hb, ?_⟩
        have h5 := M.V.mul_mem ha' ((h3 a ha _).mpr hb')
        simpa [mul_assoc] using h5
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨U.inv_mem ha, (h3 a ha _).mp ?_⟩
        have h5 := M.V.inv_mem ha'
        simpa [mul_assoc] using h5 }
  have hK : IsOpen (K : Set X.H0) :=
    (h1.preimage continuous_subtype_val).inter ((exists_pair_foxDerivationMatrix₂_atEveryPrime M).1.preimage (ps_u_cont_atEveryPrime v))
  refine ⟨K.map X.H0.subtype, ?_, Subgroup.map_subtype_le K, ?_⟩
  · exact (IsOpen.isOpenMap_subtype_val X.hyp.1.2.1) _ hK
  · rintro τ ⟨σ, hσ, e⟩
    obtain rfl : σ = τ := Subtype.ext e
    exact ⟨⟨h3 σ hσ.1, fun w hw j => h4 σ hσ.1 w hw j⟩, hσ.2⟩

def ps_can_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) (y : SymAtEveryPrime M M) (v : X.F) (hy : y.Conj v) : SymAtEveryPrime M M where
  φ := y.φ
  bij := y.bij
  mul := y.mul
  cont := y.cont
  σ := y.σ
  u := ps_u_atEveryPrime v
  tw := by
    obtain ⟨H, h1, h2, h3⟩ := ps_ev_u_atEveryPrime hC z v
    refine ⟨H, h1, h2, ?_, fun τ hτ => ?_⟩
    · refine ContinuousOn.mono (s := (X.H0 : Set (padicInertiaSubgroup p))) ?_ h2
      rw [continuousOn_iff_continuous_domRestrict]
      exact (ps_u_cont_atEveryPrime v).congr fun τ => (ps_u_coe_atEveryPrime v τ).symm
    · obtain ⟨⟨h4, -⟩, h5⟩ := h3 τ hτ
      rw [ps_u_coe_atEveryPrime]
      refine ⟨h5, τ, by rw [hy.1]; simp, fun w hw => ?_⟩
      rw [hy.2 w hw, hy.2 _ (M.V.mul_mem (M.V.mul_mem h5 ((h4 w).mpr hw)) (M.V.inv_mem h5))]
      simp [mul_assoc]
  q := y.q
  hq := y.hq

def isCocycleVector₂AtEveryPrime (z : PtAtEveryPrime M) (v : X.F) (a : Fin (M.d + 1) → ℂ_[p]) : Prop := ps_Ev_atEveryPrime X fun τ => ∀ j,
  ps_f_atEveryPrime z (v⁻¹ * X.ρ τ v) j = chi p ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a j - a j

theorem isCocycleVector_transport_atEveryPrime {z : PtAtEveryPrime M} (t : TrAtEveryPrime z z) {v : X.F} (h : t.y.u = ps_u_atEveryPrime v) : isCocycleVector₂AtEveryPrime z v t.a := by
  obtain ⟨H, h1, h2⟩ := t.ha
  refine ps_ev_mono_atEveryPrime (ps_ev_of_atEveryPrime h1) fun τ hτ j => ?_
  rw [← h2 τ hτ j, h, ps_u_coe_atEveryPrime]
  rfl

theorem isCocycleVector_unique₂_atEveryPrime {z : PtAtEveryPrime M} {v : X.F} {a a' : Fin (M.d + 1) → ℂ_[p]} (h : isCocycleVector₂AtEveryPrime z v a) (h' : isCocycleVector₂AtEveryPrime z v a') :
    a = a' := by
  funext j
  refine sub_eq_zero.mp (ps_ev_tate_atEveryPrime (X := X) _ (ps_ev_mono_atEveryPrime (ps_ev_and_atEveryPrime h h') fun τ hτ => ?_))
  have h1 := (hτ.1 j).symm.trans (hτ.2 j)
  rw [galois_smul_sub_complexPadic]
  linear_combination h1

theorem isCocycleVector_of_mem₂_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) {v : X.F} (hv : v ∈ M.V) : isCocycleVector₂AtEveryPrime z v (ps_f_atEveryPrime z v) := by
  refine ps_ev_mono_atEveryPrime (ps_ev_u_atEveryPrime hC z v) fun τ hτ j => ?_
  have h1 := congrFun (ps_f_mul_atEveryPrime z hv hτ.2) j
  rw [mul_inv_cancel_left, hτ.1.2 v hv j, Pi.add_apply] at h1
  linear_combination -h1

def isConjugationMatrix₂AtEveryPrime (z : PtAtEveryPrime M) (v : X.F) (N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]) : Prop :=
  ∀ w ∈ M.V, v * w * v⁻¹ ∈ M.V ∧ ps_f_atEveryPrime z (v * w * v⁻¹) = N.mulVec (ps_f_atEveryPrime z w)

theorem isConjugationMatrix_of_lat₂_atEveryPrime {z : PtAtEveryPrime M} {y : SymAtEveryPrime M M} {v : X.F} {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (hy : y.Conj v) (hN : y.Lat z z N) : isConjugationMatrix₂AtEveryPrime z v N := by
  intro w hw
  refine ⟨hy.2 w hw ▸ y.bij.1 hw, funext fun l => ?_⟩
  have h := hN.2.2 l (M.ab w)
  rw [← y.hq w hw, hy.2 w hw, hy.1, ps_chi_one, one_mul] at h
  simpa only [ps_f_atEveryPrime, Matrix.mulVec, dotProduct, galois_one_smul_complexPadic] using h

theorem isConjugationMatrix_unique₂_atEveryPrime {z : PtAtEveryPrime M} {v : X.F} {N N' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : isConjugationMatrix₂AtEveryPrime z v N) (h' : isConjugationMatrix₂AtEveryPrime z v N') : N = N' :=
  Matrix.ext fun l j => ps_uniq_atEveryPrime z l (fun w hw => by rw [← (h w hw).2, ← (h' w hw).2]) j

theorem isConjugationMatrix_mul₂_atEveryPrime {z : PtAtEveryPrime M} {v v' : X.F} {N N' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : isConjugationMatrix₂AtEveryPrime z v N) (h' : isConjugationMatrix₂AtEveryPrime z v' N') : isConjugationMatrix₂AtEveryPrime z (v * v') (N * N') := by
  intro w hw
  have e : v * v' * w * (v * v')⁻¹ = v * (v' * w * v'⁻¹) * v⁻¹ := by group
  rw [e, (h _ (h' w hw).1).2, (h' w hw).2, Matrix.mulVec_mulVec]
  exact ⟨(h _ (h' w hw).1).1, rfl⟩

theorem isConjugationMatrix_one_of_mem₂_atEveryPrime (z : PtAtEveryPrime M) {v : X.F} (hv : v ∈ M.V) : isConjugationMatrix₂AtEveryPrime z v 1 := fun w hw =>
  ⟨M.V.mul_mem (M.V.mul_mem hv hw) (M.V.inv_mem hv), by rw [ps_f_conj_atEveryPrime z hv hw, Matrix.one_mulVec]⟩

theorem isConjugationMatrix_eventually_fixed₂_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {z : PtAtEveryPrime M} {v : X.F} {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : isConjugationMatrix₂AtEveryPrime z v N) : ps_Ev_atEveryPrime X fun τ => ∀ l j, ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • N l j = N l j := by
  refine ps_ev_mono_atEveryPrime (ps_ev_u_atEveryPrime hC z v) fun τ hτ l j => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hτ
  set σ : padicAbsGaloisGroup p := ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) with hσ
  have h4 := ps_ind_atEveryPrime z (fun j => N l j - σ⁻¹ • N l j) fun w hw => by
    have hw' := (h1 w).mpr hw
    have e : X.ρ τ (v * w * v⁻¹) = v * ((v⁻¹ * X.ρ τ v) * X.ρ τ w * (v⁻¹ * X.ρ τ v)⁻¹) * v⁻¹ := by
      simp [mul_assoc]
    have h5 := h2 _ (h w hw).1 l
    rw [e, (h _ (M.V.mul_mem (M.V.mul_mem h3 hw') (M.V.inv_mem h3))).2, ps_f_conj_atEveryPrime z h3 hw', (h w hw).2] at h5
    simp only [Matrix.mulVec, dotProduct, h2 w hw] at h5
    have h6 : ∑ j, N l j * σ • ps_f_atEveryPrime z w j = σ • ∑ j, N l j * ps_f_atEveryPrime z w j := by
      apply mul_left_cancel₀ (ps_chi_ne σ)
      rw [← h5, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h7 : σ⁻¹ • ∑ j, N l j * σ • ps_f_atEveryPrime z w j = ∑ j, N l j * ps_f_atEveryPrime z w j := by rw [h6, galois_inv_smul_smul_complexPadic]
    rw [galois_smul_sum_complexPadic] at h7
    simp only [galois_smul_mul_complexPadic, galois_inv_smul_smul_complexPadic] at h7
    simp only [sub_mul, Finset.sum_sub_distrib, h7, sub_self]
  have h5 : N l j = σ⁻¹ • N l j := sub_eq_zero.mp (congrFun h4 j)
  exact (smul_eq_iff_eq_inv_smul σ).mpr h5

theorem isCocycleVector_mul₂_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {z : PtAtEveryPrime M} {v v' : X.F} {N' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    {a a' a'' : Fin (M.d + 1) → ℂ_[p]} (hN : isConjugationMatrix₂AtEveryPrime z v' N') (h : isCocycleVector₂AtEveryPrime z v a) (h' : isCocycleVector₂AtEveryPrime z v' a')
    (h'' : isCocycleVector₂AtEveryPrime z (v * v') a'') : N'.mulVec a'' = a + N'.mulVec a' := by
  funext l
  refine sub_eq_zero.mp (ps_ev_tate_atEveryPrime (X := X) _ (ps_ev_mono_atEveryPrime (ps_ev_and_atEveryPrime (ps_ev_and_atEveryPrime (ps_ev_and_atEveryPrime h h') h'')
    (ps_ev_and_atEveryPrime (ps_ev_and_atEveryPrime (ps_ev_u_atEveryPrime hC z v) (ps_ev_u_atEveryPrime hC z v')) (ps_ev_and_atEveryPrime (ps_ev_u_atEveryPrime hC z (v * v'))
      (isConjugationMatrix_eventually_fixed₂_atEveryPrime hC hN)))) fun τ hτ => ?_))
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨-, h4⟩, -, h5⟩, ⟨-, h6⟩, h7⟩ := hτ
  have e : v' * ((v * v')⁻¹ * X.ρ τ (v * v')) * v'⁻¹ = (v⁻¹ * X.ρ τ v) * (v' * (v'⁻¹ * X.ρ τ v') * v'⁻¹) := by
    simp [mul_assoc]
  have h8 := congrFun (hN _ h6).2 l
  rw [e, ps_f_mul_atEveryPrime z h4 (hN _ h5).1, (hN _ h5).2] at h8
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, h1, h2, h3, mul_sub, Finset.sum_sub_distrib] at h8
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, galois_smul_sub_complexPadic, galois_smul_add_complexPadic, galois_smul_sum_complexPadic, galois_smul_mul_complexPadic, h7,
    mul_sub, mul_add, Finset.mul_sum, mul_left_comm (chi p _)]
  linear_combination -h8

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Ps

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Ps
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

structure ps_D_atEveryPrime (z : PtAtEveryPrime M) (W : Subgroup X.F) where
  y : X.F → SymAtEveryPrime M M
  N : X.F → Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]
  a : X.F → Fin (M.d + 1) → ℂ_[p]
  cl : ClassesOfPointAtEveryPrime p
  conj : ∀ v ∈ W, (y v).Conj v
  hu : ∀ v ∈ W, (y v).u = ps_u_atEveryPrime v
  lat : ∀ v ∈ W, (y v).Lat z z (N v)
  ha : ∀ v ∈ W, ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ τ ∈ H, ∀ j,
    form (z.c j) (M.ab ((y v).u τ)) = chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • a v j - a v j
variable {z : PtAtEveryPrime M} {W : Subgroup X.F} (D : ps_D_atEveryPrime z W)

theorem ps_D_N_atEveryPrime {v : X.F} (hv : v ∈ W) : isConjugationMatrix₂AtEveryPrime z v (D.N v) := isConjugationMatrix_of_lat₂_atEveryPrime (D.conj v hv) (D.lat v hv)

theorem ps_D_a_atEveryPrime {v : X.F} (hv : v ∈ W) : isCocycleVector₂AtEveryPrime z v (D.a v) := by
  obtain ⟨H, h1, h2⟩ := D.ha v hv
  refine ps_ev_mono_atEveryPrime (ps_ev_of_atEveryPrime h1) fun τ hτ j => ?_
  rw [← h2 τ hτ j, D.hu v hv, ps_u_coe_atEveryPrime]
  rfl

theorem ps_N_mul_atEveryPrime {v v' : X.F} (hv : v ∈ W) (hv' : v' ∈ W) : D.N (v * v') = D.N v * D.N v' :=
  isConjugationMatrix_unique₂_atEveryPrime (ps_D_N_atEveryPrime D (W.mul_mem hv hv')) (isConjugationMatrix_mul₂_atEveryPrime (ps_D_N_atEveryPrime D hv) (ps_D_N_atEveryPrime D hv'))

theorem ps_N_mem_atEveryPrime {v : X.F} (hv : v ∈ W) (hv' : v ∈ M.V) : D.N v = 1 :=
  isConjugationMatrix_unique₂_atEveryPrime (ps_D_N_atEveryPrime D hv) (isConjugationMatrix_one_of_mem₂_atEveryPrime z hv')

theorem ps_a_mem_atEveryPrime {v : X.F} (hv : v ∈ W) (hv' : v ∈ M.V) : D.a v = ps_f_atEveryPrime z v :=
  isCocycleVector_unique₂_atEveryPrime (ps_D_a_atEveryPrime D hv) (isCocycleVector_of_mem₂_atEveryPrime D.cl z hv')

def ps_G_atEveryPrime : Subgroup (X.F × RingAut z.G.CC) where
  carrier := {g | g.1 ∈ W ∧ (∀ a, ‖g.2 a‖ = ‖a‖) ∧ (∀ a, g.2 (z.G.io a) = z.G.io a) ∧
    ∀ j, g.2 (z.G.θ j) = ∑ l, z.G.θ l * z.G.io (D.N g.1 l j)}
  one_mem' := ⟨W.one_mem, fun _ => rfl, fun _ => rfl, fun j => by
    rw [Prod.fst_one, ps_N_mem_atEveryPrime D W.one_mem M.V.one_mem, ps_Th_one]
    rfl⟩
  mul_mem' := by
    rintro g g' ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    refine ⟨W.mul_mem h1 h1', fun a => (h2 (g'.2 a)).trans (h2' a),
      fun a => (congrArg g.2 (h3' a)).trans (h3 a), fun j => ?_⟩
    rw [Prod.fst_mul, ps_N_mul_atEveryPrime D h1 h1']
    exact (congrArg g.2 (h4' j)).trans (ps_Th_map z.G g.2 _ h3 h4 fun l => D.N g'.1 l j)
  inv_mem' := by
    rintro g ⟨h1, h2, h3, h4⟩
    refine ⟨W.inv_mem h1, fun a => ?_, fun a => ?_, fun j => ?_⟩
    · exact (h2 (g.2.symm a)).symm.trans (congrArg norm (g.2.apply_symm_apply a))
    · exact g.2.symm_apply_eq.mpr (h3 a).symm
    · refine g.2.symm_apply_eq.mpr ?_
      have h5 := ps_N_mul_atEveryPrime D h1 (W.inv_mem h1)
      rw [mul_inv_cancel, ps_N_mem_atEveryPrime D W.one_mem M.V.one_mem] at h5
      refine Eq.trans ?_ (ps_Th_map z.G g.2 _ h3 h4 fun l => D.N g.1⁻¹ l j).symm
      rw [← ps_Th_one z.G j, h5]
      rfl

def ps_mp_atEveryPrime : ps_G_atEveryPrime D →* Equiv.Perm z.G.CC := MonoidHom.mk'
  (fun g => (Equiv.addRight (ps_Th z.G (D.a g.1.1))).trans g.1.2.toEquiv) (by
    intro g g'
    ext x
    show g.1.2 (g'.1.2 (x + ps_Th z.G (D.a (g.1.1 * g'.1.1)))) =
      g.1.2 (g'.1.2 (x + ps_Th z.G (D.a g'.1.1)) + ps_Th z.G (D.a g.1.1))
    have h := isCocycleVector_mul₂_atEveryPrime D.cl (ps_D_N_atEveryPrime D g'.2.1) (ps_D_a_atEveryPrime D g.2.1) (ps_D_a_atEveryPrime D g'.2.1)
      (ps_D_a_atEveryPrime D (W.mul_mem g.2.1 g'.2.1))
    congr 1
    rw [map_add, map_add, ps_Th_map z.G _ _ g'.2.2.2.1 g'.2.2.2.2, ps_Th_map z.G _ _ g'.2.2.2.1 g'.2.2.2.2, h,
      ps_Th_add]
    ring)

theorem ps_mp_apply_atEveryPrime (g : ps_G_atEveryPrime D) (x : z.G.CC) : ps_mp_atEveryPrime D g x = g.1.2 (x + ps_Th z.G (D.a g.1.1)) := rfl

def ps_tr_atEveryPrime (g : ps_G_atEveryPrime D) : TrAtEveryPrime z z where
  y := D.y g.1.1
  N := D.N g.1.1
  lat := D.lat _ g.2.1
  γ := g.1.2
  γ_norm := g.2.2.1
  mapEmbeddingEqSmul := fun a => by rw [(D.conj _ g.2.1).1, galois_one_smul_complexPadic]; exact g.2.2.2.1 a
  γ_θ := g.2.2.2.2
  a := D.a g.1.1
  ha := D.ha _ g.2.1

theorem ps_tr_map_atEveryPrime (g : ps_G_atEveryPrime D) (x : z.G.CC) : (ps_tr_atEveryPrime D g).map x = ps_mp_atEveryPrime D g x := by
  show z.G.io (chi p (D.y g.1.1).σ) * _ = _
  rw [(D.conj _ g.2.1).1, ps_chi_one, map_one, one_mul]
  rfl

theorem ps_of_tr_atEveryPrime (t : TrAtEveryPrime z z) {v : X.F} (hv : v ∈ W) (hy : t.y = D.y v) (hN : t.N = D.N v) :
    ∃ g : ps_G_atEveryPrime D, g.1.1 = v ∧ (∀ x, g.1.2 x = t.γ x) ∧ ∀ x, ps_mp_atEveryPrime D g x = t.map x := by
  have hσ : t.y.σ = 1 := hy ▸ (D.conj v hv).1
  refine ⟨⟨(v, t.γ), hv, t.γ_norm, fun a => ?_, fun j => ?_⟩, rfl, fun _ => rfl, fun x => ?_⟩
  · have h := t.mapEmbeddingEqSmul a
    rw [hσ, galois_one_smul_complexPadic] at h
    exact h
  · have h := t.γ_θ j
    rw [hN] at h
    exact h
  · have h : t.a = D.a v := isCocycleVector_unique₂_atEveryPrime (isCocycleVector_transport_atEveryPrime t (hy ▸ D.hu v hv)) (ps_D_a_atEveryPrime D hv)
    show t.γ (x + ps_Th z.G (D.a v)) = _
    rw [TrAtEveryPrime.map, hσ, ps_chi_one, map_one, one_mul, h]
    rfl

theorem ps_mp_eqv_atEveryPrime (g : ps_G_atEveryPrime D) {x x' : z.G.CC} (h : Eqv z.β x x') : Eqv z.β (ps_mp_atEveryPrime D g x) (ps_mp_atEveryPrime D g x') := by
  obtain ⟨b, rfl⟩ := h
  obtain ⟨w, hw, rfl⟩ := (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂_atEveryPrime M).2 b
  refine ⟨M.ab (g.1.1 * w * g.1.1⁻¹), ?_⟩
  rw [ps_beta_atEveryPrime, ps_beta_atEveryPrime, (ps_D_N_atEveryPrime D g.2.1 w hw).2, ← ps_Th_map z.G _ _ g.2.2.2.1 g.2.2.2.2, ps_mp_apply_atEveryPrime,
    ps_mp_apply_atEveryPrime, ← map_add]
  congr 1
  ring

def ps_St_atEveryPrime (x : z.G.CC) : Subgroup (ps_G_atEveryPrime D) where
  carrier := {g | Eqv z.β x (ps_mp_atEveryPrime D g x)}
  one_mem' := by
    show Eqv z.β x (ps_mp_atEveryPrime D 1 x)
    rw [map_one]
    exact Eta.et_refl_atEveryPrime z x
  mul_mem' := fun {g g'} h h' => by
    show Eqv z.β x (ps_mp_atEveryPrime D (g * g') x)
    rw [map_mul]
    exact Eta.et_trans_atEveryPrime z h (ps_mp_eqv_atEveryPrime D g h')
  inv_mem' := fun {g} h => by
    have h1 := Eta.et_symm_atEveryPrime z (ps_mp_eqv_atEveryPrime D g⁻¹ h)
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h1
    exact h1

theorem ps_mem_fix_atEveryPrime (g : ps_G_atEveryPrime D) (hg : g.1.1 ∈ M.V) :
    (∀ a ∈ z.G.FF, g.1.2 a = a) ∧ ∀ x, ps_mp_atEveryPrime D g x = g.1.2 x + z.β (M.ab g.1.1) := by
  have h4 := g.2.2.2.2
  have hN := ps_N_mem_atEveryPrime D g.2.1 hg
  refine ⟨ps_fix z.G _ g.2.2.1 g.2.2.2.1 fun j => by rw [h4, hN, ps_Th_one], fun x => ?_⟩
  rw [ps_mp_apply_atEveryPrime, map_add, ps_Th_map z.G _ _ g.2.2.2.1 h4, hN, Matrix.one_mulVec, ps_a_mem_atEveryPrime D g.2.1 hg, ps_beta_atEveryPrime]

theorem ps_mem_one_atEveryPrime {v : X.F} (hv : v ∈ W) (hv' : v ∈ M.V) : (v, 1) ∈ ps_G_atEveryPrime D :=
  ⟨hv, fun _ => rfl, fun _ => rfl, fun j => by
    rw [ps_N_mem_atEveryPrime D hv hv', ps_Th_one]
    rfl⟩

theorem ps_D_ex_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hP : TransportsAndPairsExistAtEveryPrime p) (Q : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p] → Prop)
    (h : ∀ v ∈ W, ∃ (y : SymAtEveryPrime M M) (N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]),
      y.Conj v ∧ y.Lat z z N ∧ Q N) : ∃ D : ps_D_atEveryPrime z W, ∀ v ∈ W, Q (D.N v) := by
  have h1 : ∀ v ∈ W, ∃ t : TrAtEveryPrime z z, t.y.Conj v ∧ t.y.u = ps_u_atEveryPrime v ∧ Q t.N := by
    intro v hv
    obtain ⟨y, N, h1, h2, h3⟩ := h v hv
    obtain ⟨t, h4, h5⟩ := hP.1 X X M M z z (ps_can_atEveryPrime hC z y v h1) N h2
    exact ⟨t, h4 ▸ h1, h4 ▸ rfl, h5 ▸ h3⟩
  have h2 : ∀ v, ∃ t : TrAtEveryPrime z z, v ∈ W → t.y.Conj v ∧ t.y.u = ps_u_atEveryPrime v ∧ Q t.N := by
    intro v
    by_cases hv : v ∈ W
    · obtain ⟨t, ht⟩ := h1 v hv
      exact ⟨t, fun _ => ht⟩
    · obtain ⟨t, -⟩ := h1 1 W.one_mem
      exact ⟨t, fun h => absurd h hv⟩
  choose t ht using h2
  exact ⟨⟨fun v => (t v).y, fun v => (t v).N, fun v => (t v).a, hC, fun v hv => (ht v hv).1,
    fun v hv => (ht v hv).2.1, fun v _ => (t v).lat, fun v _ => (t v).ha⟩, fun v hv => (ht v hv).2.2⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Ps

end
