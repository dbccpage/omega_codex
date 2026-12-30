import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Pairs.TwistedInvariants

namespace AbsoluteGrothendieck.W80.Ps
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {M : Mod X}

theorem galois_smul_sub_complexPadic (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a - b) = σ • a - σ • b := smul_sub σ a b
theorem galois_smul_add_complexPadic (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a + b) = σ • a + σ • b := smul_add σ a b
theorem galois_smul_mul_complexPadic (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b := smul_mul' σ a b
theorem galois_one_smul_complexPadic (a : ℂ_[p]) : (1 : padicAbsGaloisGroup p) • a = a := one_smul _ a
theorem galois_inv_smul_smul_complexPadic (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) : σ⁻¹ • σ • a = a := inv_smul_smul σ a
theorem galois_smul_sum_complexPadic {n : ℕ} (σ : padicAbsGaloisGroup p) (a : Fin n → ℂ_[p]) : σ • ∑ j, a j = ∑ j, σ • a j :=
  Finset.smul_sum

open Classical in
def ps_u (v : X.F) (τ : padicInertiaSubgroup p) : X.F := if h : τ ∈ X.H0 then v⁻¹ * X.ρ ⟨τ, h⟩ v else 1

theorem ps_u_coe (v : X.F) (τ : X.H0) : ps_u v (τ : padicInertiaSubgroup p) = v⁻¹ * X.ρ τ v := by
  simp [ps_u]

def ps_Ev (X : Ctx p) (Q : X.H0 → Prop) : Prop := ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
  H ≤ X.H0 ∧ ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → Q τ

theorem ps_ev_and {Q Q' : X.H0 → Prop} (h : ps_Ev X Q) (h' : ps_Ev X Q') : ps_Ev X fun τ => Q τ ∧ Q' τ := by
  obtain ⟨H, h1, h2, h3⟩ := h
  obtain ⟨H', h1', -, h3'⟩ := h'
  exact ⟨H ⊓ H', h1.inter h1', inf_le_left.trans h2, fun τ hτ => ⟨h3 τ hτ.1, h3' τ hτ.2⟩⟩

theorem ps_ev_mono {Q Q' : X.H0 → Prop} (h : ps_Ev X Q) (h' : ∀ τ, Q τ → Q' τ) : ps_Ev X Q' := by
  obtain ⟨H, h1, h2, h3⟩ := h
  exact ⟨H, h1, h2, fun τ hτ => h' τ (h3 τ hτ)⟩

theorem ps_ev_tate (c : ℂ_[p]) (h : ps_Ev X fun τ => chi p ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) *
    ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • c = c) : c = 0 := by
  obtain ⟨H, h1, h2, h3⟩ := h
  exact ps_tate X.hyp.1.1 H h1 c fun τ hτ => h3 ⟨τ, h2 hτ⟩ hτ

theorem ps_ev_of {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) :
    ps_Ev X fun τ => (τ : padicInertiaSubgroup p) ∈ H :=
  ⟨H ⊓ X.H0, hH.inter X.hyp.1.2.1, inf_le_right, fun _ hτ => hτ.1⟩

theorem ps_u_cont (v : X.F) : Continuous fun τ : X.H0 => v⁻¹ * X.ρ τ v :=
  continuous_const.mul ((show Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 from X.hyp.1.2.2.2.2.1).comp
    (continuous_id.prodMk continuous_const))

def preservesLevelAndForms (z : Pt M) (τ : X.H0) : Prop := (∀ w, X.ρ τ w ∈ M.V ↔ w ∈ M.V) ∧ ∀ w ∈ M.V, ∀ j,
  ps_f z (X.ρ τ w) j = chi p ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ps_f z w j

theorem ps_ev_u (hC : ClassesOfPoint p) (z : Pt M) (v : X.F) :
    ps_Ev X fun τ => preservesLevelAndForms z τ ∧ v⁻¹ * X.ρ τ v ∈ M.V := by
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
    (h1.preimage continuous_subtype_val).inter (M.ex.1.preimage (ps_u_cont v))
  refine ⟨K.map X.H0.subtype, ?_, Subgroup.map_subtype_le K, ?_⟩
  · exact (IsOpen.isOpenMap_subtype_val X.hyp.1.2.1) _ hK
  · rintro τ ⟨σ, hσ, e⟩
    obtain rfl : σ = τ := Subtype.ext e
    exact ⟨⟨h3 σ hσ.1, fun w hw j => h4 σ hσ.1 w hw j⟩, hσ.2⟩

def ps_can (hC : ClassesOfPoint p) (z : Pt M) (y : Sym M M) (v : X.F) (hy : y.Conj v) : Sym M M where
  φ := y.φ
  bij := y.bij
  mul := y.mul
  cont := y.cont
  σ := y.σ
  u := ps_u v
  tw := by
    obtain ⟨H, h1, h2, h3⟩ := ps_ev_u hC z v
    refine ⟨H, h1, h2, ?_, fun τ hτ => ?_⟩
    · refine ContinuousOn.mono (s := (X.H0 : Set (padicInertiaSubgroup p))) ?_ h2
      rw [continuousOn_iff_continuous_domRestrict]
      exact (ps_u_cont v).congr fun τ => (ps_u_coe v τ).symm
    · obtain ⟨⟨h4, -⟩, h5⟩ := h3 τ hτ
      rw [ps_u_coe]
      refine ⟨h5, τ, by rw [hy.1]; simp, fun w hw => ?_⟩
      rw [hy.2 w hw, hy.2 _ (M.V.mul_mem (M.V.mul_mem h5 ((h4 w).mpr hw)) (M.V.inv_mem h5))]
      simp [mul_assoc]
  q := y.q
  hq := y.hq

def isCocycleVector₃ (z : Pt M) (v : X.F) (a : Fin (M.d + 1) → ℂ_[p]) : Prop := ps_Ev X fun τ => ∀ j,
  ps_f z (v⁻¹ * X.ρ τ v) j = chi p ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a j - a j

theorem isCocycleVector_transport₂ {z : Pt M} (t : Tr z z) {v : X.F} (h : t.y.u = ps_u v) : isCocycleVector₃ z v t.a := by
  obtain ⟨H, h1, h2⟩ := t.ha
  refine ps_ev_mono (ps_ev_of h1) fun τ hτ j => ?_
  rw [← h2 τ hτ j, h, ps_u_coe]
  rfl

theorem isCocycleVector_unique₃ {z : Pt M} {v : X.F} {a a' : Fin (M.d + 1) → ℂ_[p]} (h : isCocycleVector₃ z v a) (h' : isCocycleVector₃ z v a') :
    a = a' := by
  funext j
  refine sub_eq_zero.mp (ps_ev_tate (X := X) _ (ps_ev_mono (ps_ev_and h h') fun τ hτ => ?_))
  have h1 := (hτ.1 j).symm.trans (hτ.2 j)
  rw [galois_smul_sub_complexPadic]
  linear_combination h1

theorem isCocycleVector_of_mem₃ (hC : ClassesOfPoint p) (z : Pt M) {v : X.F} (hv : v ∈ M.V) : isCocycleVector₃ z v (ps_f z v) := by
  refine ps_ev_mono (ps_ev_u hC z v) fun τ hτ j => ?_
  have h1 := congrFun (ps_f_mul z hv hτ.2) j
  rw [mul_inv_cancel_left, hτ.1.2 v hv j, Pi.add_apply] at h1
  linear_combination -h1

def isConjugationMatrix₃ (z : Pt M) (v : X.F) (N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]) : Prop :=
  ∀ w ∈ M.V, v * w * v⁻¹ ∈ M.V ∧ ps_f z (v * w * v⁻¹) = N.mulVec (ps_f z w)

theorem isConjugationMatrix_of_lattice {z : Pt M} {y : Sym M M} {v : X.F} {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (hy : y.Conj v) (hN : y.Lat z z N) : isConjugationMatrix₃ z v N := by
  intro w hw
  refine ⟨hy.2 w hw ▸ y.bij.1 hw, funext fun l => ?_⟩
  have h := hN.2.2 l (M.ab w)
  rw [← y.hq w hw, hy.2 w hw, hy.1, ps_chi_one, one_mul] at h
  simpa only [ps_f, Matrix.mulVec, dotProduct, galois_one_smul_complexPadic] using h

theorem isConjugationMatrix_unique₃ {z : Pt M} {v : X.F} {N N' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : isConjugationMatrix₃ z v N) (h' : isConjugationMatrix₃ z v N') : N = N' :=
  Matrix.ext fun l j => ps_uniq z l (fun w hw => by rw [← (h w hw).2, ← (h' w hw).2]) j

theorem isConjugationMatrix_mul₃ {z : Pt M} {v v' : X.F} {N N' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : isConjugationMatrix₃ z v N) (h' : isConjugationMatrix₃ z v' N') : isConjugationMatrix₃ z (v * v') (N * N') := by
  intro w hw
  have e : v * v' * w * (v * v')⁻¹ = v * (v' * w * v'⁻¹) * v⁻¹ := by group
  rw [e, (h _ (h' w hw).1).2, (h' w hw).2, Matrix.mulVec_mulVec]
  exact ⟨(h _ (h' w hw).1).1, rfl⟩

theorem isConjugationMatrix_one_of_mem₃ (z : Pt M) {v : X.F} (hv : v ∈ M.V) : isConjugationMatrix₃ z v 1 := fun w hw =>
  ⟨M.V.mul_mem (M.V.mul_mem hv hw) (M.V.inv_mem hv), by rw [ps_f_conj z hv hw, Matrix.one_mulVec]⟩

theorem isConjugationMatrix_eventually_fixed₃ (hC : ClassesOfPoint p) {z : Pt M} {v : X.F} {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : isConjugationMatrix₃ z v N) : ps_Ev X fun τ => ∀ l j, ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • N l j = N l j := by
  refine ps_ev_mono (ps_ev_u hC z v) fun τ hτ l j => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hτ
  set σ : padicAbsGaloisGroup p := ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) with hσ
  have h4 := ps_ind z (fun j => N l j - σ⁻¹ • N l j) fun w hw => by
    have hw' := (h1 w).mpr hw
    have e : X.ρ τ (v * w * v⁻¹) = v * ((v⁻¹ * X.ρ τ v) * X.ρ τ w * (v⁻¹ * X.ρ τ v)⁻¹) * v⁻¹ := by
      simp [mul_assoc]
    have h5 := h2 _ (h w hw).1 l
    rw [e, (h _ (M.V.mul_mem (M.V.mul_mem h3 hw') (M.V.inv_mem h3))).2, ps_f_conj z h3 hw', (h w hw).2] at h5
    simp only [Matrix.mulVec, dotProduct, h2 w hw] at h5
    have h6 : ∑ j, N l j * σ • ps_f z w j = σ • ∑ j, N l j * ps_f z w j := by
      apply mul_left_cancel₀ (ps_chi_ne σ)
      rw [← h5, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h7 : σ⁻¹ • ∑ j, N l j * σ • ps_f z w j = ∑ j, N l j * ps_f z w j := by rw [h6, galois_inv_smul_smul_complexPadic]
    rw [galois_smul_sum_complexPadic] at h7
    simp only [galois_smul_mul_complexPadic, galois_inv_smul_smul_complexPadic] at h7
    simp only [sub_mul, Finset.sum_sub_distrib, h7, sub_self]
  have h5 : N l j = σ⁻¹ • N l j := sub_eq_zero.mp (congrFun h4 j)
  exact (smul_eq_iff_eq_inv_smul σ).mpr h5

theorem isCocycleVector_mul₃ (hC : ClassesOfPoint p) {z : Pt M} {v v' : X.F} {N' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    {a a' a'' : Fin (M.d + 1) → ℂ_[p]} (hN : isConjugationMatrix₃ z v' N') (h : isCocycleVector₃ z v a) (h' : isCocycleVector₃ z v' a')
    (h'' : isCocycleVector₃ z (v * v') a'') : N'.mulVec a'' = a + N'.mulVec a' := by
  funext l
  refine sub_eq_zero.mp (ps_ev_tate (X := X) _ (ps_ev_mono (ps_ev_and (ps_ev_and (ps_ev_and h h') h'')
    (ps_ev_and (ps_ev_and (ps_ev_u hC z v) (ps_ev_u hC z v')) (ps_ev_and (ps_ev_u hC z (v * v'))
      (isConjugationMatrix_eventually_fixed₃ hC hN)))) fun τ hτ => ?_))
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨-, h4⟩, -, h5⟩, ⟨-, h6⟩, h7⟩ := hτ
  have e : v' * ((v * v')⁻¹ * X.ρ τ (v * v')) * v'⁻¹ = (v⁻¹ * X.ρ τ v) * (v' * (v'⁻¹ * X.ρ τ v') * v'⁻¹) := by
    simp [mul_assoc]
  have h8 := congrFun (hN _ h6).2 l
  rw [e, ps_f_mul z h4 (hN _ h5).1, (hN _ h5).2] at h8
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, h1, h2, h3, mul_sub, Finset.sum_sub_distrib] at h8
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, galois_smul_sub_complexPadic, galois_smul_add_complexPadic, galois_smul_sum_complexPadic, galois_smul_mul_complexPadic, h7,
    mul_sub, mul_add, Finset.mul_sum, mul_left_comm (chi p _)]
  linear_combination -h8

end
end AbsoluteGrothendieck.W80.Ps
