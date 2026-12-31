import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Pairs.Cocycle

namespace AbsoluteGrothendieck.W80.Ps
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {M : Mod X}

structure ps_D (z : Pt M) (W : Subgroup X.F) where
  y : X.F → Sym M M
  N : X.F → Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]
  a : X.F → Fin (M.d + 1) → ℂ_[p]
  cl : ClassesOfPoint p
  conj : ∀ v ∈ W, (y v).Conj v
  hu : ∀ v ∈ W, (y v).u = ps_u v
  lat : ∀ v ∈ W, (y v).Lat z z (N v)
  ha : ∀ v ∈ W, ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ τ ∈ H, ∀ j,
    form (z.c j) (M.ab ((y v).u τ)) = chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • a v j - a v j

variable {z : Pt M} {W : Subgroup X.F} (D : ps_D z W)

theorem ps_D_N {v : X.F} (hv : v ∈ W) : isConjugationMatrix₃ z v (D.N v) := isConjugationMatrix_of_lattice (D.conj v hv) (D.lat v hv)

theorem ps_D_a {v : X.F} (hv : v ∈ W) : isCocycleVector₃ z v (D.a v) := by
  obtain ⟨H, h1, h2⟩ := D.ha v hv
  refine ps_ev_mono (ps_ev_of h1) fun τ hτ j => ?_
  rw [← h2 τ hτ j, D.hu v hv, ps_u_coe]
  rfl

theorem ps_N_mul {v v' : X.F} (hv : v ∈ W) (hv' : v' ∈ W) : D.N (v * v') = D.N v * D.N v' :=
  isConjugationMatrix_unique₃ (ps_D_N D (W.mul_mem hv hv')) (isConjugationMatrix_mul₃ (ps_D_N D hv) (ps_D_N D hv'))

theorem ps_N_mem {v : X.F} (hv : v ∈ W) (hv' : v ∈ M.V) : D.N v = 1 :=
  isConjugationMatrix_unique₃ (ps_D_N D hv) (isConjugationMatrix_one_of_mem₃ z hv')

theorem ps_a_mem {v : X.F} (hv : v ∈ W) (hv' : v ∈ M.V) : D.a v = ps_f z v :=
  isCocycleVector_unique₃ (ps_D_a D hv) (isCocycleVector_of_mem₃ D.cl z hv')

def ps_G : Subgroup (X.F × RingAut z.G.CC) where
  carrier := {g | g.1 ∈ W ∧ (∀ a, ‖g.2 a‖ = ‖a‖) ∧ (∀ a, g.2 (z.G.io a) = z.G.io a) ∧
    ∀ j, g.2 (z.G.θ j) = ∑ l, z.G.θ l * z.G.io (D.N g.1 l j)}
  one_mem' := ⟨W.one_mem, fun _ => rfl, fun _ => rfl, fun j => by
    rw [Prod.fst_one, ps_N_mem D W.one_mem M.V.one_mem, ps_Th_one]
    rfl⟩
  mul_mem' := by
    rintro g g' ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    refine ⟨W.mul_mem h1 h1', fun a => (h2 (g'.2 a)).trans (h2' a),
      fun a => (congrArg g.2 (h3' a)).trans (h3 a), fun j => ?_⟩
    rw [Prod.fst_mul, ps_N_mul D h1 h1']
    exact (congrArg g.2 (h4' j)).trans (ps_Th_map z.G g.2 _ h3 h4 fun l => D.N g'.1 l j)
  inv_mem' := by
    rintro g ⟨h1, h2, h3, h4⟩
    refine ⟨W.inv_mem h1, fun a => ?_, fun a => ?_, fun j => ?_⟩
    · exact (h2 (g.2.symm a)).symm.trans (congrArg norm (g.2.apply_symm_apply a))
    · exact g.2.symm_apply_eq.mpr (h3 a).symm
    · refine g.2.symm_apply_eq.mpr ?_
      have h5 := ps_N_mul D h1 (W.inv_mem h1)
      rw [mul_inv_cancel, ps_N_mem D W.one_mem M.V.one_mem] at h5
      refine Eq.trans ?_ (ps_Th_map z.G g.2 _ h3 h4 fun l => D.N g.1⁻¹ l j).symm
      rw [← ps_Th_one z.G j, h5]
      rfl

def ps_mp : ps_G D →* Equiv.Perm z.G.CC := MonoidHom.mk'
  (fun g => (Equiv.addRight (ps_Th z.G (D.a g.1.1))).trans g.1.2.toEquiv) (by
    intro g g'
    ext x
    show g.1.2 (g'.1.2 (x + ps_Th z.G (D.a (g.1.1 * g'.1.1)))) =
      g.1.2 (g'.1.2 (x + ps_Th z.G (D.a g'.1.1)) + ps_Th z.G (D.a g.1.1))
    have h := isCocycleVector_mul₃ D.cl (ps_D_N D g'.2.1) (ps_D_a D g.2.1) (ps_D_a D g'.2.1)
      (ps_D_a D (W.mul_mem g.2.1 g'.2.1))
    congr 1
    rw [map_add, map_add, ps_Th_map z.G _ _ g'.2.2.2.1 g'.2.2.2.2, ps_Th_map z.G _ _ g'.2.2.2.1 g'.2.2.2.2, h,
      ps_Th_add]
    ring)

theorem ps_mp_apply (g : ps_G D) (x : z.G.CC) : ps_mp D g x = g.1.2 (x + ps_Th z.G (D.a g.1.1)) := rfl

def ps_tr (g : ps_G D) : Tr z z where
  y := D.y g.1.1
  N := D.N g.1.1
  lat := D.lat _ g.2.1
  γ := g.1.2
  γ_norm := g.2.2.1
  mapEmbeddingEqSmul := fun a => by rw [(D.conj _ g.2.1).1, galois_one_smul_complexPadic]; exact g.2.2.2.1 a
  γ_θ := g.2.2.2.2
  a := D.a g.1.1
  ha := D.ha _ g.2.1

theorem ps_tr_map (g : ps_G D) (x : z.G.CC) : (ps_tr D g).map x = ps_mp D g x := by
  show z.G.io (chi p (D.y g.1.1).σ) * _ = _
  rw [(D.conj _ g.2.1).1, ps_chi_one, map_one, one_mul]
  rfl

theorem ps_of_tr (t : Tr z z) {v : X.F} (hv : v ∈ W) (hy : t.y = D.y v) (hN : t.N = D.N v) :
    ∃ g : ps_G D, g.1.1 = v ∧ (∀ x, g.1.2 x = t.γ x) ∧ ∀ x, ps_mp D g x = t.map x := by
  have hσ : t.y.σ = 1 := hy ▸ (D.conj v hv).1
  refine ⟨⟨(v, t.γ), hv, t.γ_norm, fun a => ?_, fun j => ?_⟩, rfl, fun _ => rfl, fun x => ?_⟩
  · have h := t.mapEmbeddingEqSmul a
    rw [hσ, galois_one_smul_complexPadic] at h
    exact h
  · have h := t.γ_θ j
    rw [hN] at h
    exact h
  · have h : t.a = D.a v := isCocycleVector_unique₃ (isCocycleVector_transport₂ t (hy ▸ D.hu v hv)) (ps_D_a D hv)
    show t.γ (x + ps_Th z.G (D.a v)) = _
    rw [Tr.map, hσ, ps_chi_one, map_one, one_mul, h]
    rfl

theorem ps_mp_eqv (g : ps_G D) {x x' : z.G.CC} (h : Eqv z.β x x') : Eqv z.β (ps_mp D g x) (ps_mp D g x') := by
  obtain ⟨b, rfl⟩ := h
  obtain ⟨w, hw, rfl⟩ := (Sex.isHom_and_surjective_abelianisation M).2 b
  refine ⟨M.ab (g.1.1 * w * g.1.1⁻¹), ?_⟩
  rw [ps_beta, ps_beta, (ps_D_N D g.2.1 w hw).2, ← ps_Th_map z.G _ _ g.2.2.2.1 g.2.2.2.2, ps_mp_apply,
    ps_mp_apply, ← map_add]
  congr 1
  ring

def ps_St (x : z.G.CC) : Subgroup (ps_G D) where
  carrier := {g | Eqv z.β x (ps_mp D g x)}
  one_mem' := by
    show Eqv z.β x (ps_mp D 1 x)
    rw [map_one]
    exact Eta.et_refl z x
  mul_mem' := fun {g g'} h h' => by
    show Eqv z.β x (ps_mp D (g * g') x)
    rw [map_mul]
    exact Eta.et_trans z h (ps_mp_eqv D g h')
  inv_mem' := fun {g} h => by
    have h1 := Eta.et_symm z (ps_mp_eqv D g⁻¹ h)
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h1
    exact h1

theorem ps_mem_fix (g : ps_G D) (hg : g.1.1 ∈ M.V) :
    (∀ a ∈ z.G.FF, g.1.2 a = a) ∧ ∀ x, ps_mp D g x = g.1.2 x + z.β (M.ab g.1.1) := by
  have h4 := g.2.2.2.2
  have hN := ps_N_mem D g.2.1 hg
  refine ⟨ps_fix z.G _ g.2.2.1 g.2.2.2.1 fun j => by rw [h4, hN, ps_Th_one], fun x => ?_⟩
  rw [ps_mp_apply, map_add, ps_Th_map z.G _ _ g.2.2.2.1 h4, hN, Matrix.one_mulVec, ps_a_mem D g.2.1 hg, ps_beta]

theorem ps_mem_one {v : X.F} (hv : v ∈ W) (hv' : v ∈ M.V) : (v, 1) ∈ ps_G D :=
  ⟨hv, fun _ => rfl, fun _ => rfl, fun j => by
    rw [ps_N_mem D hv hv', ps_Th_one]
    rfl⟩

theorem ps_D_ex (hC : ClassesOfPoint p) (hP : TransportsAndPairsExist p) (Q : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p] → Prop)
    (h : ∀ v ∈ W, ∃ (y : Sym M M) (N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]),
      y.Conj v ∧ y.Lat z z N ∧ Q N) : ∃ D : ps_D z W, ∀ v ∈ W, Q (D.N v) := by
  have h1 : ∀ v ∈ W, ∃ t : Tr z z, t.y.Conj v ∧ t.y.u = ps_u v ∧ Q t.N := by
    intro v hv
    obtain ⟨y, N, h1, h2, h3⟩ := h v hv
    obtain ⟨t, h4, h5⟩ := hP.1 X X M M z z (ps_can hC z y v h1) N h2
    exact ⟨t, h4 ▸ h1, h4 ▸ rfl, h5 ▸ h3⟩
  have h2 : ∀ v, ∃ t : Tr z z, v ∈ W → t.y.Conj v ∧ t.y.u = ps_u v ∧ Q t.N := by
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
end AbsoluteGrothendieck.W80.Ps
