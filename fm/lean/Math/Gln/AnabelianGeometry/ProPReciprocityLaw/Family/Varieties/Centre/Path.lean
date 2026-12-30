import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Centre.Branches
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Steps
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.AlgebraicPoints
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.SecondOrderJets
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.ComplexMultiplication.PadicEigenvectors

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Centre
open Filter Topology Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw MumfordTateTateForms.LG.LevelRing MumfordTateTateForms.LG.LevelRing.W

variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] {io : ℂ →+* ℂ_[p]} {Φ : Raw K₀ n g}
  {Z : Lin n g} {c : Fin g → ℕ} {Γ : Subring (Fn n)} {w : Fin n → ℂ} {τ : (Fin n → ℂ) → Fin n → ℂ}

variable (Φ Γ w τ) in
structure IsPath : Prop where
  mem : ∀ ξ, τ ξ ∈ Φ.T
  analytic : AnalyticAt ℂ τ 0
  zero : τ 0 = w
  y_mem : ∀ i, (fun ξ => Φ.y (τ ξ) i) ∈ Γ

theorem exists_isPath (hΓ : IsBranchRing io Γ) (hF : Φ.Fam l) (hw : w ∈ Φ.T) : ∃ τ, IsPath Φ Γ w τ := by
  classical
  choose y hy y0 using fun i => hΓ.exists_eq (Φ.y w i)
  obtain ⟨an, s0, hs⟩ := hF.chart.2 w hw
  let u (ξ : Fin n → ℂ) (i : Fin n) := y i ξ - Φ.y w i
  have au : AnalyticAt ℂ u 0 := analyticAt_pi_iff.2 fun i => (hΓ.convergent (hy i)).1.sub analyticAt_const
  have u0 : u 0 = 0 := funext fun i => sub_eq_zero.2 (y0 i)
  let τ (ξ : Fin n → ℂ) := if Φ.sec w (u ξ) ∈ Φ.T then Φ.sec w (u ξ) else w
  have e : Φ.sec w ∘ u =ᶠ[𝓝 0] τ :=
    ((tend au u0).eventually (hF.sec_mem hw)).mono fun ξ h => by simp [τ, h]
  refine ⟨τ, fun ξ => ?_, (an.comp_of_eq au u0).congr e, by simp [τ, u0, s0], fun i => hΓ.congr (hy i) ?_⟩
  · simp only [τ]
    split_ifs with h
    exacts [h, hw]
  · filter_upwards [e, (tend au u0).eventually hs] with ξ e h
    rw [← e, Function.comp_apply, h]
    simp [u]

theorem exists_deRham (hF : Φ.Fam l) (hP : Pre Φ) (hw : w ∈ Φ.T) (hg : Φ.Good io w) (φ : Mx g ℤ) :
    ∃ M : Mx g (Φ.SlowGrowthSubring io w), (∀ v ∈ Φ.T, M.map (valueAt _ v) = dRm Φ v φ) ∧ ∀ x (hx : Φ.Near io w x),
      M.map (valHom hx) * Jm Φ io w x = Jm Φ io w x * (dRm Φ w φ).map io := by
  obtain ⟨C, slow⟩ := hg.2.2.2
  let K (A : Mx g ℂ) : Mx g (Φ.SlowGrowthSubring io w) := of fun i j => ⟨_, const_mem_admissible (A i j)⟩
  let Q : Mx g (Φ.SlowGrowthSubring io w) := of fun i j => ⟨_, fullPeriodMatrix_entry_mem_admissible hF hw hg i j⟩
  let J : Mx g (Φ.SlowGrowthSubring io w) := of fun i j => ⟨_, hF.period_frame_mem_admissible hw slow i j⟩
  obtain ⟨M, hM⟩ : ∃ M : Mx g (Φ.SlowGrowthSubring io w), ∀ v ∈ Φ.T, M.map (valueAt _ v) = dRm Φ v φ := by
    let a : ℂ := 2 * Real.pi * Complex.I
    refine ⟨Q * K (φ.map Int.cast) * (K (-a • StandardAlternatingMatrix₂ ℂ g) * (Qᵀ * K (StandardAlternatingMatrix₂ ℂ g))), fun v hv => ?_⟩
    have : (Φ.per v)⁻¹ = -a • StandardAlternatingMatrix₂ ℂ g * ((Φ.per v)ᵀ * StandardAlternatingMatrix₂ ℂ g) := Matrix.inv_eq_left_inv (by
      rw [Matrix.mul_assoc, P.per_sim hP hv, smul_mul_smul_comm, symplecticForm_sq_eq_neg_one, _root_.neg_mul,
        mul_inv_cancel₀ Complex.two_pi_I_ne_zero]
      simp)
    simp only [Matrix.map_mul, dRm, this]
    rfl
  refine ⟨M, hM, fun x hx => ?_⟩
  have eq (v) (hv : v ∈ Φ.T) : (M * J).map (valueAt _ v) = (J * K (dRm Φ w φ)).map (valueAt _ v) := by
    rw [Matrix.map_mul, Matrix.map_mul, hM v hv]
    change _ * (Φ.per v * (Φ.per w)⁻¹) = Φ.per v * (Φ.per w)⁻¹ * dRm Φ w φ
    simp only [dRm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (hF.per_unit hv),
      nonsing_inv_mul_cancel_left _ _ (hF.per_unit hw)]
  have : (M * J).map (valHom hx) = (J * K (dRm Φ w φ)).map (valHom hx) := Matrix.ext fun i j => by
    change Φ.val io w x ((M * J) i j).1 = Φ.val io w x ((J * K (dRm Φ w φ)) i j).1
    rw [Raw.val_eq, Raw.val_eq, hF.ser_congr hw (F := ((M * J) i j).1) (G := ((J * K (dRm Φ w φ)) i j).1)
      fun v hv => congrFun₂ (eq v hv) i j]
  rwa [Matrix.map_mul, Matrix.map_mul, show (K (dRm Φ w φ)).map (valHom hx) = (dRm Φ w φ).map io from
    Matrix.ext fun _ _ => val_const _] at this

theorem torsion_mem_tower (N : ℕ) (m i) : (fun v : Φ.T => Φ.Y N m i v) ∈ LG.LevelRing Φ K₀ N :=
  thetaJet_zero (Φ := Φ) (N := N) m i ▸ thetaJet_zero_mem_levelRing Φ K₀ N m i

namespace IsPath
variable (h : IsPath Φ Γ w τ)
include h

theorem base_mem : w ∈ Φ.T := h.zero ▸ h.mem 0

theorem regular_mem (hΓ : IsBranchRing io Γ) (hS : LG.Std Φ K₀ l) {G : Fn n} (hG : G ∈ Φ.Reg) :
    G ∘ τ ∈ Γ := by
  have := hS.fin
  have const (r : IntegersAwayFrom₂ K₀ Φ.b) : (fun _ => (r : ℂ)) ∈ Γ :=
    hΓ.const_mem ((IsIntegral.of_finite ℚ (⟨r, mem_field_of_mem_localizedIntegers₂ r.2⟩ : K₀)).map K₀.val)
  let θ : MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b) →+* Fn n :=
    RingHom.pi fun ξ => (MvPolynomial.aeval (Φ.y (τ ξ))).toRingHom
  have poly (Q) : θ Q ∈ Γ := by
    induction Q using MvPolynomial.induction_on with
    | C r => exact mem_eq (const r) (funext fun ξ => MvPolynomial.aeval_C (Φ.y (τ ξ)) r)
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | mul_X _ i a =>
      rw [_root_.map_mul]
      exact mul_mem a (mem_eq (h.y_mem i) (funext fun ξ => MvPolynomial.aeval_X (Φ.y (τ ξ)) i))
  refine Algebra.adjoin_induction (p := fun G _ => G ∘ τ ∈ Γ) ?_ const (fun _ _ _ _ a b => Γ.add_mem a b)
    (fun _ _ _ _ a b => Γ.mul_mem a b) hG
  rintro _ (rfl | rfl | ⟨i, rfl⟩)
  · obtain ⟨A, -, -, monic, -, e⟩ := hS.fam.etale
    exact hΓ.mem_of_monic θ poly monic ((hS.fam.an.1 _ (h.mem 0)).comp h.analytic) fun ξ => e _ (h.mem ξ)
  · exact hΓ.inv_mem (poly Φ.d) (hS.fam.dom.2.2 _ (h.mem 0))
  · exact h.y_mem i

theorem tower_mem [Fact l.Prime] (hΓ : IsBranchRing io Γ) (hS : LG.Std Φ K₀ l) {ν : ℕ} {G : Fn n}
    (hG : (fun v : Φ.T => G v) ∈ LG.LevelRing Φ K₀ (l ^ ν)) : G ∘ τ ∈ Γ := by
  obtain ⟨X, e⟩ := tow_gen hS ν
  rw [← e] at hG
  obtain ⟨A, monic, root⟩ := X.int _ hG
  let ev (ξ) : BaseFunction Φ →+* ℂ := Pi.evalRingHom (fun _ => ℂ) ⟨τ ξ, h.mem ξ⟩
  refine hΓ.mem_of_monic ((RingHom.pi ev).comp (RegK Φ K₀).subtype) (fun f => ?_) monic
    (((X.an _ hG _ (h.mem 0)).congr (extendZero_eventuallyEq_of_eq hS.fam.dom.1 (fun _ => rfl) (h.mem 0))).comp h.analytic)
    fun ξ => (Polynomial.hom_eval₂ A _ (ev ξ) _).symm.trans (congrArg (ev ξ) root)
  obtain ⟨F, hF, e⟩ := (brgRow K₀ n g Φ hS.fam.b_dvd.2.1 f).1 f.2
  exact mem_eq (h.regular_mem hΓ hS hF) (funext fun ξ => e ⟨τ ξ, h.mem ξ⟩)

theorem deRham_mem [Fact l.Prime] (spec : EndomorphismsSpecialise) (hΓ : IsBranchRing io Γ)
    (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) {φ : Mx g ℤ} (hφ : LevelRing.Hom Φ w w φ) (i j) :
    (fun ξ => dRm Φ (τ ξ) φ i j) ∈ Γ := by
  have := hS.fin
  obtain ⟨F, spec⟩ := spec K₀ n g Φ Z c l hS hF w h.base_mem φ hφ
  choose b hb b0 using hΓ.exists_eq
  obtain ⟨E, hE, gen⟩ : ∃ E : Set (Fn n), E.Finite ∧ Φ.Reg = Algebra.adjoin _ E :=
    ⟨_, ((Set.finite_range _).insert _).insert _, rfl⟩
  let N (ξ) : Mx g ℂ := of fun i j => b (dRm Φ w φ i j) ξ
  let E' := (· ∘ τ) '' E ∪ b '' (F ∪ Set.range fun s : _ × _ => dRm Φ w φ s.1 s.2)
  have sub : E' ⊆ Γ := by
    rintro _ (⟨G, hG, rfl⟩ | ⟨a, -, rfl⟩)
    exacts [h.regular_mem hΓ ⟨hF, le_rfl, this⟩ (gen ▸ Algebra.subset_adjoin hG), hb a]
  have reg {G} (hG : G ∈ Φ.Reg) : G ∘ τ ∈ Algebra.adjoin K₀ E' :=
    Algebra.adjoin_induction (p := fun G _ => G ∘ τ ∈ Algebra.adjoin K₀ E')
      (fun G hG => Algebra.subset_adjoin (.inl ⟨G, hG, rfl⟩))
      (fun r : IntegersAwayFrom₂ K₀ Φ.b => (Algebra.adjoin K₀ E').algebraMap_mem ⟨r, mem_field_of_mem_localizedIntegers₂ r.2⟩)
      (fun _ _ _ _ a b => Subalgebra.add_mem _ a b) (fun _ _ _ _ a b => Subalgebra.mul_mem _ a b) (gen ▸ hG)
  have int : ∀ᶠ ξ in 𝓝 0, ∃ φ', N ξ = dRm Φ (τ ξ) φ' := by
    filter_upwards [hΓ.eventually_takes K₀ ((hE.image _).union (Set.toFinite _)) sub] with ξ ⟨R, ψ, k⟩
    have kb (a) (ha : a ∈ ↑F ∪ Set.range fun s : _ × _ => dRm Φ w φ s.1 s.2) : Takes ψ a (b a ξ) := by
      simpa only [b0] using k _ (Algebra.subset_adjoin (.inr ⟨a, ha, rfl⟩))
    obtain ⟨φ', -, e, -⟩ := spec R ψ _ (h.mem ξ) (fun a ha => (kb a (.inl ha)).fst)
      (fun q => (k _ (Subalgebra.algebraMap_mem _ (q : K₀))).fst) fun G hG => h.zero ▸ k _ (reg hG)
    exact ⟨φ', Matrix.ext fun i j => (kb _ (.inr ⟨(i, j), rfl⟩)).unique (e i j)⟩
  let U (ξ) := (Φ.per (τ ξ))⁻¹ * N ξ * Φ.per (τ ξ)
  have hU {ξ φ'} (e : N ξ = dRm Φ (τ ξ) φ') : U ξ = φ'.map Int.cast := by
    have u := hF.per_unit (h.mem ξ)
    simp only [U, e, dRm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ u, nonsing_inv_mul _ u,
      Matrix.mul_one]
  have cont {M : (Fin n → ℂ) → Mx g ℂ} (a : ∀ i j, AnalyticAt ℂ (fun ξ => M ξ i j) 0) : ContinuousAt M 0 :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (a i j).continuousAt
  have an (i j) : AnalyticAt ℂ (fun ξ => Φ.per (τ ξ) i j) 0 := (hF.an.2.1 i j _ (h.mem 0)).comp h.analytic
  have cU : ContinuousAt U 0 := ((cont (D.analyticAt_matrix_inv_apply an (hF.per_unit (h.mem 0)).ne_zero)).mul
    (cont (M := N) fun i j => (hΓ.convergent (hb _)).1)).mul (cont an)
  have near (i j) : ∀ᶠ ξ in 𝓝 0, dist (U ξ i j) (U 0 i j) < 1 :=
    Metric.tendsto_nhds.1 (continuousAt_pi.1 (continuousAt_pi.1 cU i) j) 1 one_pos
  refine hΓ.congr (hb (dRm Φ w φ i j)) ?_
  filter_upwards [int, eventually_all.2 fun i => eventually_all.2 (near i)] with ξ ⟨φ', e⟩ k
  rw [hU e, hU (ξ := 0) (φ' := φ) (by rw [h.zero]; exact Matrix.ext fun _ _ => b0 _)] at k
  obtain rfl : φ' = φ := Matrix.ext fun i j => by
    have := k i j
    rw [map_apply, map_apply, dist_eq_norm, ← Int.cast_sub, Complex.norm_intCast] at this
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
  exact congrFun₂ e i j

theorem exists_point {ι : ℂ ≃+* ℂ_[p]} (hΓ : IsBranchRing ι.toRingHom Γ) (hF : Φ.Fam l) {I : Set ℂ}
    (free : ∀ c ∈ I, ∃ i, Φ.y w i = c ∧ (fun ξ => Φ.y w i + ξ i) ∈ Γ)
    (alg : ∀ i, IsAlgebraic (Algebra.adjoin ℤ I) (Φ.y w i)) {F : Set ℂ} (fin : F.Finite) :
    ∃ (R : Subring ℂ) (ψ : R →+* ℂ) (x : _), F ⊆ R ∧ Φ.Near ι.toRingHom w x ∧ (∀ i, ι.symm (x i) ∈ Qb) ∧
      ∀ G ∈ Φ.SlowGrowthSubring ι.toRingHom w, G ∘ τ ∈ Γ → Takes ψ (G w) (ι.symm (Φ.val ι.toRingHom w x G)) := by
  choose b hb b0 using hΓ.exists_eq
  choose d hd using fun i => exists_forall_algebraic (alg i)
  have small {G : Fn n} (hG : G ∈ GermsWithSeriesIn ι.toRingHom (Cv n p)) := eventually_isSmallOnDisc_comp_smul hG one_half_pos
  obtain ⟨k, kF, ky, kt⟩ := (((fin.union (Set.finite_range d)).eventually_all.2 fun a _ =>
    small (hΓ.convergent (hb a))).and ((eventually_all.2 fun i =>
    small (sub_mem (hΓ.convergent (h.y_mem i)) (const_mem_convergentGerms (Φ.y w i)))).and
    (eventually_all.2 fun i => small (add_mem (const_mem_convergentGerms (Φ.y w i)) (coordinate_mem i))))).exists
  have q0 : ι (p ^ k) ≠ 0 := pk0 ι.toRingHom k
  generalize (p : ℂ) ^ k = q at *
  have dense (i : Fin n) : ∃ ξ : ℂ_[p], ‖ξ‖ < 1 ∧ ι.symm (ι (Φ.y w i) + ι q * ξ) ∈ Qb := by
    obtain ⟨_, ⟨a, ha, rfl⟩, lt⟩ := ((fieldRow.1 p).2 ι).exists_dist_lt (ι (Φ.y w i)) (norm_pos_iff.2 q0)
    refine ⟨(ι a - ι (Φ.y w i)) / ι q, ?_, ?_⟩
    · rwa [norm_div, div_lt_one (norm_pos_iff.2 q0), ← dist_eq_norm']
    · rwa [mul_div_cancel₀ _ q0, add_sub_cancel, ι.symm_apply_apply]
  choose ξ hξ aξ using dense
  replace hξ : ‖ξ‖ < 1 := (pi_norm_lt_iff one_pos).2 hξ
  obtain ⟨R, ψ, hψ⟩ := hΓ.exists_takes_sum q hξ
  obtain ⟨x, hx, sum⟩ := pull hF h.base_mem (h.analytic.comp_of_eq (analyticAt_const_smul_id q 0) (smul_zero q))
    (by simp [h.zero]) one_half_pos.le one_half_lt_one ky hξ
  have near : Φ.Near ι.toRingHom w x := fun i => (hx i).2.trans_lt one_half_lt_one
  have mem (a) (ha : a ∈ F ∪ Set.range d) : a ∈ R := b0 a ▸ (hψ _ (hb a) (kF a ha).mem).fst
  have main (G) (hG : G ∈ Φ.SlowGrowthSubring ι.toRingHom w) (k : G ∘ τ ∈ Γ) :
      Takes ψ (G w) (ι.symm (Φ.val ι.toRingHom w x G)) := by
    rw [← (sum G hG).2, ← h.zero]
    exact hψ _ k (sum G hG).1
  refine ⟨R, ψ, x, fun a ha => mem a (.inl ha), near,
    fun i => hd i R ψ _ (mem _ (.inr ⟨i, rfl⟩)) (fun t ht => ?_) ?_, main⟩
  · obtain ⟨i, rfl, k⟩ := free t ht
    have : Takes ψ (Φ.y w i + 0) (ι.symm (S.ev ξ (W.T ι.toRingHom fun ξ => Φ.y w i + q * ξ i))) :=
      hψ _ k (kt i).mem
    have an := (coordinate_mem (io := ι.toRingHom) i).1
    rw [add_zero, T_add _ analyticAt_const (analyticAt_const.fun_mul an), T_cm _ q an, T_C, T_X] at this
    refine ⟨_, aξ i, ?_⟩
    have e : S.evB hξ (algebraMap _ (S.BoundedPowerSeries ℂ_[p] n) (ι (Φ.y w i)) + algebraMap _ _ (ι q) * S.BoundedSeriesVariable i) =
        ι (Φ.y w i) + ι q * ξ i := by
      rw [map_add, _root_.map_mul, AlgHom.commutes, AlgHom.commutes, S.evB_X]; rfl
    exact e ▸ this
  · simpa only [hF.val_y h.base_mem near] using main _ (hF.coord_mem_admissible h.base_mem i) (h.y_mem i)

end IsPath

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Centre
