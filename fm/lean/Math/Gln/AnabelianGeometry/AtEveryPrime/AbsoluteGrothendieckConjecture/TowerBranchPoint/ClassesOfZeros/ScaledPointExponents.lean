import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.ScaledPointExponents
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Pigeonhole
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement


namespace AbsoluteGrothendieck.W82.Cm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem cm_beta_inj_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) {a : M.B} (h : z.β a = 0) : a = 0 := by
  obtain ⟨e, he, h4⟩ := (hcl X M z).2.1
  have h5 := h4 a
  rw [h, norm_zero] at h5
  by_contra h7
  exact absurd h5 (not_le.mpr (mul_pos he (norm_pos_iff.mpr h7)))

theorem cm_eta_lin_atEveryPrime (h : InAtEveryPrime p) (z : PtAtEveryPrime M) (a : Fin (M.d + 1) → ℂ_[p]) : z.eta (linAtEveryPrime z a) = 0 := by
  have hsub : ∀ c ∈ (z.G.C' : Set z.G.CC) ∪ Set.range z.G.θ, c ∈ z.G.FF := fun c hc => by
    change c ∈ (z.G.FF : Set z.G.CC)
    rw [z.G.FF_eq]
    exact subset_closure (Subfield.subset_closure hc)
  have hFF : linAtEveryPrime z a ∈ z.G.FF := sum_mem fun j _ =>
    mul_mem (hsub _ (Or.inr ⟨j, rfl⟩)) (hsub _ (Or.inl ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)))
  have hb0 : z.β 0 = 0 := by simp [PtAtEveryPrime.β, form]
  have hP : z.P (linAtEveryPrime z a) = fun _ => 0 := funext fun σ => by
    have h1 := Classical.epsilon_spec (p := fun b => z.β b = σ.1 (linAtEveryPrime z a) - linAtEveryPrime z a)
      ⟨0, by rw [σ.2.2 _ hFF, sub_self, hb0]⟩
    exact cm_beta_inj_atEveryPrime h.h.cl z (h1.trans (by rw [σ.2.2 _ hFF, sub_self]))
  have hev : ∀ Q : z.G.De → Prop, (∀ σ, Q σ) → z.G.HoldsOnOpenGaussSubgroup Q := fun Q hQ => ⟨∅, fun s hs => by simp at hs, fun σ _ => hQ σ⟩
  have h0 : z.G.IsEtaFormOf (fun _ => (0 : M.B)) 0 := ⟨0, hev _ fun σ => by simp⟩
  rw [PtAtEveryPrime.eta, hP]
  exact (h.h.hy _ _ z.G).1 _ _ _ (Classical.epsilon_spec ⟨_, h0⟩) h0

theorem cm_eta_of_E_atEveryPrime (h : InAtEveryPrime p) (z : PtAtEveryPrime M) (hf : M.IsFull) {x x' : z.G.CC} (hx : z.Cl x) (hx' : z.Cl x')
    (he : ∀ j k, z.E x j k = z.E x' j k) : z.eta x = z.eta x' := by
  obtain ⟨L, hL⟩ := (h.dec.1 X M z hf).2.2
  funext i k
  rw [hL _ z.G (fun i => z.eta x i k) (fun c hc => ((h.h.cl X M z).2.2.2.2.2.2.2.2 x hx).2.2.1 c hc k) i,
    hL _ z.G (fun i => z.eta x' i k) (fun c hc => ((h.h.cl X M z).2.2.2.2.2.2.2.2 x' hx').2.2.1 c hc k) i]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (he j k)

theorem cm_E_ne_atEveryPrime (h : InAtEveryPrime p) (z : PtAtEveryPrime M) (hf : M.IsFull) {x : z.G.CC} (hx : z.Cl x) (he : z.eta x ≠ 0) :
    ∃ j k, z.E x j k ≠ 0 := by
  by_contra h1
  push Not at h1
  obtain ⟨L, hL⟩ := (h.dec.1 X M z hf).2.2
  refine he (funext fun i => funext fun k => ?_)
  rw [hL _ z.G (fun i => z.eta x i k) (fun c hc => ((h.h.cl X M z).2.2.2.2.2.2.2.2 x hx).2.2.1 c hc k) i]
  exact Finset.sum_eq_zero fun j _ => by rw [show z.G.frm (z.c j) (fun i => z.eta x i k) = 0 from h1 j k, mul_zero]

theorem ept_eq_neg_E_atEveryPrime (z : PtAtEveryPrime M) {x : z.G.CC} {q : z.G.De → X.F} (h : z.eta x = - z.G.hy fun δ => M.ab (q δ))
    (j k : Fin (M.d + 1)) : EptAtEveryPrime z q j k = - z.E x j k := by
  simp [EptAtEveryPrime, PtAtEveryPrime.E, h, GaussField₂.frm]

theorem exists_omZ_of_alg₂_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hz : z.Alg A) : ∃ g, OmZAtEveryPrime T.toPre0AtEveryPrime z g := by
  choose g hg using fun l => exists_characterDifferential_atEveryPrime h.h.gal h.h.om T M.ex.1 ((h.span X A M z hz).1 l)
  exact ⟨g, hg⟩

theorem step_V_eq_of_depth_zero_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hk : s.k = 0) : M'.V = M.V := by
  ext v
  rw [s.hV v, hk]
  simp

theorem cm_le_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') : M'.V ≤ M.V := fun v hv => ((s.hV v).mp hv).1

theorem cm_scale_c_atEveryPrime (z : PtAtEveryPrime M) (J : Set (Fin (M.d + 1))) (N : ℕ) (j : Fin (M.d + 1)) :
    (z.scale J N).c j = (p : ℂ_[p]) ^ cm_ex J N j • z.c j := by
  simp only [PtAtEveryPrime.scale, cm_ex]
  split_ifs <;> simp

theorem cm_dat_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {g : Fin (M.d + 1) → T.KK} (hz : z.Alg A) (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g)
    (z1 : PtAtEveryPrime M) (e : Fin (M.d + 1) → ℕ) (he : ∀ j, z1.c j = (p : ℂ_[p]) ^ e j • z.c j) :
    (onAtEveryPrime z z1).Alg A ∧ OmZAtEveryPrime T.toPre0AtEveryPrime (onAtEveryPrime z z1) (fun j => (p : T.KK) ^ e j * g j) ∧
      ∀ U, z.Grp U → (onAtEveryPrime z z1).Grp U := by
  have h1 : ∀ j a, form ((onAtEveryPrime z z1).c j) a = (p : ℂ_[p]) ^ e j * form (z.c j) a := fun j a => by
    rw [← W77.form_smul, ← he]
  have h2 : ∀ (σ : padicAbsGaloisGroup p) (j : Fin (M.d + 1)) (a : ℂ_[p]),
      σ • ((p : ℂ_[p]) ^ e j * a) = (p : ℂ_[p]) ^ e j * σ • a := fun σ j a => by
    change MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ _ = _
    rw [map_mul, map_pow, map_natCast]
    rfl
  refine ⟨?_, fun j => ?_, fun U hU => ⟨hU.1, hU.2.1, hU.2.2.1, fun u hu v hv j => ?_⟩⟩
  · obtain ⟨U, hU, h3⟩ := hz
    refine ⟨U, hU, fun u hu v hv => ⟨(h3 u hu v hv).1, fun j => ?_⟩⟩
    rw [h1, h1, (h3 u hu v hv).2, h2]
    ring
  · have := (characterDifferential_smul_atEveryPrime h.h.gal h.h.om T M.ex.1 ((h.span X A M z hz).1 j) (hg j) ((p : Qb p) ^ e j)).2
    rw [map_pow, map_pow, map_natCast, map_natCast] at this
    exact characterDifferential_congr_atEveryPrime _ this fun v _ => (h1 j _).symm
  · rw [h1, h1, hU.2.2.2 u hu v hv, h2]
    ring

theorem cm_dat_ex_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {g : Fin (M.d + 1) → T.KK} (hz : z.Alg A)
    (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g) (h0 : g ≠ 0) : ∃ B U, DatAtEveryPrime T.toPre0AtEveryPrime z g B U := by
  classical
  obtain ⟨B, U1, hB0, hB⟩ := h.gens X A T.toPre0AtEveryPrime M.V (Finset.univ.image g) M.ex.1 fun b hb => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hb
    exact characterDifferential_mem_atEveryPrime h.h.gal h.h.om T M.ex.1 ((h.span X A M z hz).1 l) (hg l)
  obtain ⟨U2, hU2, -⟩ := (h.h.cl X M z).2.2.2.2.2.2.2.1
  have hUo : IsOpen ((U1 ⊓ U2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hB.1.inter hU2.1
  exact ⟨B, U1 ⊓ U2, hz, hg, h0, gens_of_le_of_isOpen_atEveryPrime _ hB hUo inf_le_left, grp_of_le_of_isOpen_atEveryPrime z hU2 hUo inf_le_right,
    fun l => hB0 (Finset.mem_image_of_mem _ (Finset.mem_univ l))⟩

theorem exists_isZeroWithClass_scaled₂_atEveryPrime (h : InAtEveryPrime p) (h3 : PointClassEigensectionValuesAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {g : Fin (M.d + 1) → T.KK} {B : Finset T.KK}
    {U : Subgroup (padicInertiaSubgroup p)} (hd : DatAtEveryPrime T.toPre0AtEveryPrime z g B U) (z1 : PtAtEveryPrime M) (e : Fin (M.d + 1) → ℕ)
    (he : ∀ j, z1.c j = (p : ℂ_[p]) ^ e j • z.c j) (io : T.KK →+* z.G.CC) (hio : IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G io)
    (h0 : ∑ j, z.G.θ j * io ((p : T.KK) ^ e j * g j) = 0) :
    ∃ x q, IsZeroWithClass₂AtEveryPrime T.toPre0AtEveryPrime (onAtEveryPrime z z1) (fun j => (p : T.KK) ^ e j * g j) B U io x q := by
  obtain ⟨a1, a2, a3⟩ := cm_dat_atEveryPrime h T hd.1 hd.2.1 z1 e he
  refine h3 X A T M (onAtEveryPrime z z1) _ B U io a1 a2 (fun h1 => hd.2.2.1 (funext fun j => ?_)) hd.2.2.2.1
    (a3 U hd.2.2.2.2.1) hio h0
  have h4 : io ((p : T.KK) ^ e j * g j) = 0 := by rw [show (p : T.KK) ^ e j * g j = 0 from congrFun h1 j, map_zero]
  rw [map_mul, map_pow, map_natCast] at h4
  exact (map_eq_zero io).mp ((mul_eq_zero.mp h4).resolve_left
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)))

end

end AbsoluteGrothendieck.W82.Cm
