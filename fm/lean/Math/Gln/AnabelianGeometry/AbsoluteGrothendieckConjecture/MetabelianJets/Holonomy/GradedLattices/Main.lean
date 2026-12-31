import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.GradedLattices.Forms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.GradedLattices.GradedOrthonormalBases

namespace AbsoluteGrothendieck.TM.HolonomyTower.Lat
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pow_prime_pow_sub_mem_tower_level {X : AbsoluteGrothendieck.TM.Ctx p} (T : Tow X) {k i : ℕ} (hk : k ≤ i) : ∀ y ∈ T.W k, y ^ p ^ (i - k) ∈ T.W i := by
  induction i, hk using Nat.le_induction with
  | base => intro y hy; simpa using hy
  | succ n hn ih =>
    intro y hy
    rw [Nat.succ_sub hn, pow_succ, pow_mul]
    exact T.pw n _ (ih y hy)

theorem lt_main (p : ℕ) [Fact p.Prime] : GradedStableLatticeExists p := by
  classical
  intro hE hP X T i M hV
  have anti : Antitone T.W := antitone_nat_of_succ_le T.anti
  have hp0 : ∀ n : ℕ, p ^ n ≠ 0 := fun n => pow_ne_zero n (Fact.out : p.Prime).ne_zero
  have hp1 : ∀ n : ℕ, ((p ^ n : ℕ) : ℂ_[p]) ≠ 0 := fun n => by exact_mod_cast hp0 n
  have fin : (T.W i).FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen (T.W i) (T.opn i)
    exact Subgroup.finiteIndex_of_finite_quotient
  have nor : ∀ v ∈ T.W 0, ∀ y ∈ T.W i, v * y * v⁻¹ ∈ T.W i := fun v hv y hy => by
    simpa using (T.keep i v hv 1 T.H.one_mem y).2 hy
  have hle : ∀ k, T.W k ≤ T.W 0 := fun k => anti (Nat.zero_le k)
  choose r hr using lt_r M hE hV
  have hr1 := fun v hv => (hr v (nor v hv)).1
  obtain ⟨g, lv, c, h1, h2, h3, h4, h5⟩ := lt_gr i T.W anti fin nor r
    (fun x hx y hy u => lt_ev_ext M hV fun z hz => by
      rw [hr1 _ ((T.W 0).mul_mem hx hy) _ z hz, hr1 y hy _ z hz, hr1 x hx _ _ (nor y hy z hz)]
      congr 2
      group)
    (fun x hx u => lt_ev_ext M hV fun z hz => by
      rw [hr1 x (hle i hx) _ z hz]
      exact lt_conj (f := fun y => form u (M.ab y)) (lt_ev_add M hV u) hx hz)
    (lt_D p) lt_D_dense {c | WtF p M.act 1 c}
    ⟨M.act.G, M.act.G_open, le_rfl, fun σ _ a => by simp [lt_form_zero, padicAbsGalois_smul_def]⟩
    (fun x hx y hy => lt_S_add _ x y hx hy) (fun a ha x hx => lt_S_smul _ a ha x hx)
    (fun n => ⟨⊤, isOpen_univ, fun σ _ => by simp [padicAbsGalois_smul_def]⟩) ⟨⊤, isOpen_univ, fun σ _ => by simp [padicAbsGalois_smul_def]⟩
    fun x hx u hu => (hr x (nor x hx)).2 u hu
  choose C hC hCe using fun l => lt_extend (f := fun y => form (c l) (M.ab y)) fin (anti (h1 l))
    (fun v hv => nor v (hle _ hv)) (hp0 _) (pow_prime_pow_sub_mem_tower_level T (h1 l)) ((lt_ev_wt M hE hV 1 _).1 (h2 l).1)
    fun v hv y hy => by
      show form _ _ = form _ _
      rw [← hr1 v (hle _ hv) _ y hy, (h2 l).2 v hv]
  have span : ∀ k, k ≤ i → ∀ f, isWeightHomOn X (T.W k) 1 f → ∀ y ∈ T.W k, (∀ l, lv l ≤ k → C l y = 0) → f y = 0 := by
    intro k hk f hf y hy h0
    have hf' := lt_res hf (anti hk)
    obtain ⟨x, hx⟩ := lt_ev_ex M hE hV f hf'.1 hf'.2.1
    obtain ⟨a, ha, hl⟩ := h4 k hk x ((lt_ev_wt M hE hV 1 x).2 (lt_congr hf' hx))
      fun w hw => lt_ev_ext M hV fun z hz => by
        rw [hr1 w (hle _ hw) _ z hz, hx _ (nor w (hle _ hw) z hz), hx z hz, lt_conj hf.2.1 hw (anti hk hz)]
    have hy' := pow_prime_pow_sub_mem_tower_level T hk y hy
    have e := hx _ hy'
    rw [lt_pow hf.2.1 hy, ha, lt_form_sum, Finset.sum_eq_zero] at e
    · exact (mul_eq_zero.1 e.symm).resolve_left (hp1 _)
    · intro l _
      by_cases hlk : lv l ≤ k
      · have := hCe l _ hy'
        rw [lt_pow (hC l).2.1 (anti hlk hy), h0 l hlk, mul_zero] at this
        rw [← this, mul_zero]
      · rw [hl l (by omega), zero_mul]
  have hζ : isWeightHomOn X (T.W 0) (-(T.b : ℤ)) T.ζ := by
    obtain ⟨H', hH, -, hm⟩ := T.H_open
    exact ⟨continuousOn_iff_continuous_domRestrict.2 T.hom.1, fun x hx y hy => T.hom.2 ⟨x, hx⟩ ⟨y, hy⟩,
      (lt_ev X hH).mono fun τ hτ u hu _ => T.eig τ ((hm τ).2 hτ) u hu⟩
  have hζ' := lt_res hζ (hle i)
  obtain ⟨z, hz⟩ := lt_ev_ex M hE hV T.ζ hζ'.1 hζ'.2.1
  have mat : ∀ v ∈ T.V, ∀ σ ∈ T.H, ∃ (B : (Fin M.h → ℂ_[p]) →+ (Fin M.h → ℂ_[p])) (a : Fin g → Fin g → ℂ_[p]),
      (∀ c, ∀ y ∈ T.W i, form (B c) (M.ab y) = ga σ⁻¹ (form c (M.ab (v * X.ρ σ y * v⁻¹)))) ∧
      (∀ (a : ℂ_[p]) c, B (a • c) = ga σ⁻¹ a • B c) ∧
      ∀ l, B (c l) = ∑ j, a l j • c j ∧ ∀ j, ‖a l j‖ ≤ 1 ∧ (lv j ≠ lv l → a l j = 0) := by
    intro v hv σ hσ
    have hm := fun y hy => (T.keep i v hv σ hσ y).2 hy
    obtain ⟨B, b1, b2, b3, b4⟩ := lt_B M hE hV v σ hm
    have com : ∀ k, ∀ w' ∈ T.W k, ∀ x, B (r (v * X.ρ σ w' * v⁻¹) x) = r w' (B x) := by
      intro k w' hw' x
      refine lt_ev_ext M hV fun y hy => ?_
      rw [b1 _ y hy, hr1 _ (hle k ((T.keep k v hv σ hσ w').2 hw')) _ _ (hm y hy), hr1 w' (hle k hw') _ y hy,
        b1 _ _ (nor w' (hle k hw') y hy), map_mul, map_mul, map_inv]
      congr 3
      group
    choose a ha using h5 B b4 b3 (fun k w hw => by
      obtain ⟨w', rfl⟩ : ∃ w', w = v * X.ρ σ w' * v⁻¹ := ⟨(X.ρ σ).symm (v⁻¹ * w * v), by simp [mul_assoc]⟩
      have hw' := (T.keep k v hv σ hσ w').1 hw
      exact ⟨w', hw', com k w' hw'⟩) fun k w' hw' => ⟨_, (T.keep k v hv σ hσ w').2 hw', com k w' hw'⟩
    exact ⟨B, a, b1, b2, ha⟩
  refine ⟨⟨hV, g, lv, h1, ?_, C, fun l => (mem_weightHom_iff_isWeightHomOn X _ 1 _).2 (hC l), c, fun l y hy => (hCe l y hy).symm,
    fun l => (h2 l).1, h3, z, hz, (lt_ev_wt M hE hV _ z).2 (lt_congr hζ' hz), ?_, fun k hk y hy h0 => ?_,
    fun v hv σ hσ => ?_⟩⟩
  · by_contra hne
    obtain ⟨M0, hM0⟩ := (hE X).1 (T.W 0) (T.opn 0)
    obtain ⟨c0, hc0, hw⟩ := (hP X M0).1
    refine hc0 (lt_ev_ext M0 hM0 fun y hy => ?_)
    rw [lt_form_zero]
    exact span 0 (Nat.zero_le i) _ ((lt_ev_wt M0 hE hM0 1 c0).1 hw) y hy
      fun l hl => absurd ⟨l, Nat.le_zero.1 hl⟩ hne
  · rintro rfl
    obtain ⟨v, hv, hne⟩ := T.ne
    have e := hz _ (pow_prime_pow_sub_mem_tower_level T (Nat.zero_le i) v hv)
    rw [lt_form_zero, lt_pow hζ.2.1 hv] at e
    exact hne ((mul_eq_zero.1 e.symm).resolve_left (hp1 _))
  · refine T.ker k ⟨y, hy⟩ fun φ hφ => ?_
    have e : φ = fun u : T.W k => (fun x => if hx : x ∈ T.W k then φ ⟨x, hx⟩ else 0) (u : X.F) :=
      funext fun u => by simp
    rw [e] at hφ
    simpa [hy] using span k hk _ ((mem_weightHom_iff_isWeightHomOn X _ 1 fun x => if hx : x ∈ T.W k then φ ⟨x, hx⟩ else 0).1 hφ) y hy h0
  · obtain ⟨B, a, b1, b2, ha⟩ := mat v hv σ hσ
    have hv' : X.ρ σ⁻¹ v⁻¹ ∈ T.V := by
      have := (T.keep 0 1 T.V.one_mem σ⁻¹ (T.H.inv_mem hσ) v⁻¹).2 (T.V.inv_mem hv)
      rw [one_mul, inv_one, mul_one] at this
      exact this
    obtain ⟨B', a', b1', b2', ha'⟩ := mat _ hv' σ⁻¹ (T.H.inv_mem hσ)
    rw [inv_inv] at b1' b2'
    have uq : ∀ (t : Fin g → ℂ_[p]) l, ∑ j, t j • c j = c l → ∀ j, t j = if l = j then 1 else 0 := by
      intro t l ht j
      have := Fintype.linearIndependent_iff.1 h3 (fun j => t j - if l = j then 1 else 0)
        (by simp [sub_smul, Finset.sum_sub_distrib, ht]) j
      exact sub_eq_zero.1 this
    have hBB : ∀ x, B' (B x) = x := fun x => lt_ev_ext M hV fun y hy => by
      rw [b1' _ y hy, b1 _ _ ((T.keep i _ hv' _ (T.H.inv_mem hσ) y).2 hy), galoisAct_inv_cancel]
      congr 2
      simp [mul_assoc]
    have hχ : ch σ * ch σ⁻¹ = 1 := lt_chi_inv _
    have hNN : (Matrix.of fun l j => ch σ⁻¹ * ga σ (a l j)) * (Matrix.of fun l j => ch σ * a' l j) = 1 := by
      ext l k
      rw [Matrix.mul_apply, Matrix.one_apply, ← uq (fun k => ∑ j, ga σ (a l j) * a' j k) l ?_ k]
      · exact Finset.sum_congr rfl fun j _ => by
          simp only [Matrix.of_apply]; linear_combination (ga σ (a l j) * a' j k) * hχ
      · conv_rhs => rw [← hBB (c l), (ha l).1, map_sum]
        simp only [b2', fun j => (ha' j).1, Finset.smul_sum, Finset.sum_smul, smul_smul]
        exact Finset.sum_comm
    refine ⟨_, _, fun l j => ?_, fun l j => ?_, mul_eq_one_comm.1 hNN, hNN, fun l j hlj => ?_, fun l y hy => ?_,
      fun h1' l j hvl => ?_⟩
    · rw [Matrix.of_apply, norm_mul, norm_galoisAct]
      exact mul_le_one₀ (norm_padicIntCoe_le_one _) (norm_nonneg _) ((ha l).2 j).1
    · rw [Matrix.of_apply, norm_mul]
      exact mul_le_one₀ (norm_padicIntCoe_le_one _) (norm_nonneg _) ((ha' l).2 j).1
    · simp [((ha l).2 j).2 hlj.symm, ((ha' l).2 j).2 hlj.symm, galoisAct_eq_galoisExtendCompletion]
    · rw [hCe l _ ((T.keep i v hv σ hσ y).2 hy), ← galoisAct_inv_cancel σ (form _ _), ← b1 _ y hy, (ha l).1, lt_form_sum,
        Finset.mul_sum, galoisAct_eq_galoisExtendCompletion, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← galoisAct_eq_galoisExtendCompletion, galoisAct_mul, hCe j y hy, Matrix.of_apply]
      linear_combination (-(ga σ (a l j) * ga σ (form (c j) (M.ab y)))) * hχ
    · subst h1'
      have e : B (c l) = c l := lt_ev_ext M hV fun y hy => by
        rw [b1 _ y hy]
        have := hr1 v hv (c l) y hy
        rw [(h2 l).2 v hvl] at this
        simpa [galoisAct_one_apply] using this.symm
      rw [Matrix.of_apply, uq _ l ((ha l).1.symm.trans e) j, galoisAct_one_apply]
      simp [ch, chi]

end
end AbsoluteGrothendieck.TM.HolonomyTower.Lat
