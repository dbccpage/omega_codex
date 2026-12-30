import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ExponentialClassUnits
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.TightFamilies

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N
variable {b : Base} {ι : ExponentialSizeIndexSets b} {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {Λ : Lt b}

theorem Tight.box {z z' : ∀ j, ι.ι j → (W j).M.F} (h : Tight W z) (h' : Tight W z') : Tight W fun j a => z j a ⊞₂ z' j a := fun ε hε => by
  obtain ⟨a, ha⟩ := h (ε / 4) (by positivity)
  obtain ⟨c, hc⟩ := h' (ε / 4) (by positivity)
  refine ⟨a + c, (ha.and hc).mono fun j k i => ?_⟩
  have := Fil.dist_clip_le_two_mul_of_within (x := z j i ⊞₂ z' j i) (R := a + c)
    (FilUltralimit.within_box (Fil.within_clip_self (z j i) a) (Fil.within_clip_self (z' j i) c))
  linarith [dist_box (z j i) (z' j i) ((z j i).clip a) ((z' j i).clip c), k.1 i, k.2 i]
theorem Tight.smul {z : ∀ j, ι.ι j → (W j).M.F} (h : Tight W z) (c : ℝ≥0) : Tight W fun j a => c • z j a := fun ε hε => by
  obtain ⟨a, ha⟩ := h (ε / (c + 1)) (by positivity)
  refine ⟨c * a, ha.mono fun j k i => ?_⟩
  have k := k i
  rw [Gr.filtration_clip_smul, HCone.dist_smul]
  rw [le_div_iff₀ (by positivity)] at k
  nlinarith [dist_nonneg (x := z j i) (y := (z j i).clip a)]
theorem tight_of {z : ∀ j, ι.ι j → (W j).M.F} {C : ℝ} (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ a, nrm (z j a) ≤ C)
    (h' : ∀ j a, ∃ (c : ℝ≥0) (x : LeveledPartitionParty Name), x.Plus ∧ z j a = c • (W j).F x) : Tight W z := fun ε hε => by
  obtain ⟨a, ha⟩ := uniform_variable_laws.2.2 C ε hε
  refine ⟨a, h.mono fun j hi i => ?_⟩
  obtain ⟨c, x, p, e⟩ := h' j i
  have := hi i
  rw [e] at this ⊢
  exact ha _ _ x _ p this
theorem tight_near {Y : Λ.Var} {z : ∀ j, (W j).M.F} {C : ℝ} (h : ∀ᶠ j in (b.U : Filter ℕ), nrm (z j) ≤ C)
    (d : Tendsto (fun j => dist (z j) (Λ.fil (W j) j (Y j))) b.U (𝓝 0)) : Tight W (ι := ι) fun j _ => Λ.fil (W j) j (Y j) := by
  refine tight_of (C := 1 + C) ?_ fun j _ => ⟨_, _, (uniform_variable_laws.2.1 _ _ _ _ (W j)).plus _, rfl⟩
  filter_upwards [h, d.eventually (gt_mem_nhds one_pos)] with i a c _
  have := dist_triangle (Λ.fil (W i) i (Y i)) (z i) 0
  rw [dist_comm _ (z i)] at this
  unfold nrm at *
  linarith
theorem Sys.par_sq (S : Sys W b k) {z z' : ∀ j, (W j).M.F} (h : Tight W (ι := ι) fun j _ => z j) (h' : Tight W (ι := ι) fun j _ => z' j) :
    Tendsto (fun j => dist (z j) (z' j) ^ 2) b.U (𝓝 (dist (S.par (ι := ι) fun j _ => z j) (S.par fun j _ => z' j) ^ 2)) := by
  simpa using S.par_dist _ _ h h'
theorem Sys.par_eq (S : Sys W b k) {z z' : ∀ j, (W j).M.F} (h : Tight W (ι := ι) fun j _ => z j) (h' : Tight W (ι := ι) fun j _ => z' j)
    (d : Tendsto (fun j => dist (z j) (z' j)) b.U (𝓝 0)) : S.par (ι := ι) (fun j _ => z j) = S.par fun j _ => z' j := by
  simpa using tendsto_nhds_unique (S.par_sq h h') (d.pow 2)
theorem Sys.inner_partitionPoint_of_tight (S : Sys W b k) {z z' : ∀ j, (W j).M.F} (h : Tight W (ι := ι) fun j _ => z j) (h' : Tight W (ι := ι) fun j _ => z' j) :
    Tendsto (fun j => ip (z j) (z' j)) b.U (𝓝 (ip (S.par (ι := ι) fun j _ => z j) (S.par fun j _ => z' j))) := by
  have t : Tight W (ι := ι) fun j _ => (0 : (W j).M.F) := by simpa using h.smul 0
  have e : S.par (ι := ι) (fun j _ => (0 : (W j).M.F)) = 0 := by simpa using S.par_smul 0 _ h
  simp only [ip, nrm, ← e]
  exact (((S.par_sq h t).add (S.par_sq h' t)).sub (S.par_sq h h')).div_const 2

variable (W) in
open Classical in
theorem flat_fin {ι : Type} [Fintype ι] {Γ : ι → ℕ → Type} [∀ k i, Fintype (Γ k i)] (f : ∀ k i, Λ.Ω i → Γ k i)
    (c : ι → ℝ) (hu : ∀ ε > 0, ∀ᶠ i in (b.U : Filter ℕ), IsNearUniform ε fun ω k => f k i ω)
    (hc : ∀ k, Tendsto (fun i => Real.log (card (Γ k i)) / Λ.t i) b.U (𝓝 (c k))) :
    ∃ Ψ : (ι → ℝ≥0) → ∀ i, (W i).M.F, (∀ a b i, Ψ (a + b) i = Ψ a i ⊞₂ Ψ b i) ∧ (∀ (t : ℝ≥0) a i, Ψ (t • a) i = t • Ψ a i) ∧
      (∀ k i, ∃ (c : ℝ≥0) (x : LeveledPartitionParty Name), x.Plus ∧ Ψ (Pi.single k 1) i = c • (W i).F x) ∧
      (∀ a a', Tendsto (fun i => dist (Ψ a i) (Ψ a' i) ^ 2) b.U (𝓝 (∑ k, c k * ((a k : ℝ) - a' k) ^ 2))) ∧
      ∀ J : Set ι, Tendsto (fun i => dist (Ψ (J.indicator 1) i) (Λ.fil (W i) i (Setoid.ker fun ω (k : J) => f k i ω)))
        b.U (𝓝 0) := by
  have ne : ∀ k i, Nonempty (Γ k i) := fun k i => .map (f k i) inferInstance
  have : ∀ i, ∃ ε : ℝ, 0 ≤ ε ∧ ∀ δ, IsNearUniform δ (fun ω k => f k i ω) ↔ ε ≤ δ := fun i =>
    ⟨_, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun _ => Iff.rfl⟩
  choose ε ε0 hε using this
  have εt : Tendsto ε b.U (𝓝 0) := tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (ε0 i),
    fun a ha => (hu (a / 2) (by positivity)).mono fun i h => ((hε i _).1 h).trans_lt (by linarith)⟩
  have lt : Tendsto (fun i => Real.log (card (∀ k, Γ k i)) / Λ.t i) b.U (𝓝 (∑ k, c k)) := by
    refine (tendsto_finset_sum _ fun k _ => hc k).congr fun i => ?_
    rw [card_pi, Nat.cast_prod, Real.log_prod fun k _ => by exact_mod_cast card_ne_zero, Finset.sum_div]
  have cw : ∀ᶠ i in (b.U : Filter ℕ), card (∀ k, Γ k i) ≤ Λ.N i ^ Λ.J i ∧ 0 < Λ.t i := by
    filter_upwards [lt.eventually (gt_mem_nhds (lt_add_one _)), Λ.t_top.eventually_gt_atTop 0,
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp Λ.J_top).eventually_ge_atTop (∑ k, c k + 1)] with i a t b
    have p : (0 : ℝ) < Λ.N i := by exact_mod_cast NeZero.pos _
    have := (div_le_iff₀ t).1 (a.le.trans b)
    rw [Lt.t, Function.comp_apply, ← Real.log_pow, Real.log_le_log_iff (by exact_mod_cast card_pos) (by positivity)] at this
    exact ⟨by exact_mod_cast this, t⟩
  have : ∀ i, ∃ Ψ : (ι → ℝ≥0) → (W i).M.F, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧
      (∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a) ∧ (∀ k, ∃ x : LeveledPartitionParty Name, x.Plus ∧ Ψ (Pi.single k 1) = (W i).F x) ∧
      (card (∀ k, Γ k i) ≤ Λ.N i ^ Λ.J i →
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ k, Real.log (card (Γ k i)) * ((a k : ℝ) - b k) ^ 2) ∧
      ∀ J : Set ι, dist (Ψ (J.indicator 1)) ((W i).F ((Λ.ν i).par (Setoid.ker fun ω (k : J) => f k i ω))) ≤
        2 * √(ε i * Real.log (card (∀ k, Γ k i)) + 1)) := fun i => by
    have L := uniform_variable_laws.2.1 _ _ (Λ.ν i) _ (W i)
    by_cases h : card (∀ k, Γ k i) ≤ Λ.N i ^ Λ.J i
    · obtain ⟨Ψ, a, b, d, e, g⟩ := L.flat (fun k => f k i) (ε i) h ((hε i _).2 le_rfl)
      exact ⟨Ψ, a, b, e, fun _ => ⟨d, g⟩⟩
    · exact ⟨fun _ => 0, by simp, by simp, fun _ => ⟨_, L.plus ⊤, L.top.symm⟩, fun h' => absurd h' h⟩
  choose Ψ h₁ h₂ h₃ h₄ using this
  refine ⟨fun a i => (NNReal.sqrt (Λ.t i).toNNReal)⁻¹ • Ψ i a, fun a b i => by simp only [h₁, smul_box], fun t a i => ?_,
    fun k i => ⟨_, (h₃ i k).imp fun x hx => ⟨hx.1, congrArg _ hx.2⟩⟩, fun a b => ?_, fun J => ?_⟩
  · simp only [h₂, ← mul_smul, mul_comm]
  · refine (tendsto_finset_sum _ fun k _ => (hc k).mul_const _).congr' (cw.mono fun i h => ?_)
    simp only [HCone.dist_smul, mul_pow, (h₄ i h.1).1, Finset.mul_sum, NNReal.coe_inv, Real.coe_sqrt, Real.coe_toNNReal _ h.2.le,
      inv_pow, Real.sq_sqrt h.2.le]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · have t := ((εt.mul lt).add Λ.t_top.inv_tendsto_atTop).sqrt.const_mul 2
    simp only [zero_mul, add_zero, Real.sqrt_zero, mul_zero] at t
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (cw.mono fun i h => ?_) t
    simp only [Lt.fil, HCone.dist_smul]
    refine Lt.sc_le h.2 ((h₄ i h.1).2 J) (le_of_eq ?_)
    have := h.2.ne'
    simp only [Pi.inv_apply]
    field_simp

theorem Sys.ptSys (S : Sys W b k) (Λ : Lt b) (ι : ExponentialSizeIndexSets b) : PtSys (b.U : Filter ℕ) Λ.t (S.pt (Λ := Λ) ι) := by
  classical
  have nr : ∀ {ι : Type} [Fintype ι] {Ψ : (ι → ℝ≥0) → ∀ i, (W i).M.F} {c : ι → ℝ}, (∀ (t : ℝ≥0) a i, Ψ (t • a) i = t • Ψ a i) →
      (∀ a a', Tendsto (fun i => dist (Ψ a i) (Ψ a' i) ^ 2) b.U (𝓝 (∑ k, c k * ((a k : ℝ) - a' k) ^ 2))) → ∀ a,
      Tendsto (fun i => nrm (Ψ a i)) b.U (𝓝 √(∑ k, c k * (a k : ℝ) ^ 2)) := fun {ι _ Ψ c} h₂ h₄ a => by
    have z : ∀ i, Ψ 0 i = 0 := fun i => by simpa using h₂ 0 0 i
    simpa [z, Real.sqrt_sq dist_nonneg, nrm] using (h₄ a 0).sqrt
  refine ⟨fun y y' m hs hm hd => ?_, fun y Γ _ f c hs hf hc hl => ?_, fun {κ _ Γ _} f c hf hc => ?_⟩
  · have d : Tendsto (fun i => dist (Λ.fil (W i) i (y i)) (Λ.fil (W i) i (y' i))) b.U (𝓝 0) := by
      have t := hm.sqrt.const_mul 2
      rw [Real.sqrt_zero, mul_zero] at t
      refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ((hd.and (Λ.t_top.eventually_gt_atTop 0)).mono fun i h => ?_) t
      rw [Lt.fil, Lt.fil, HCone.dist_smul]
      exact Lt.sc_le h.2 ((uniform_variable_laws.2.1 _ _ _ _ _).det _ _ _ h.1.1 h.1.2) (div_mul_cancel₀ _ h.2.ne').ge
    obtain ⟨C, hC⟩ := (Lt.uniformlySmall_const (P := fun _ => Unit) hs).nrm W
    exact S.par_eq ((Lt.uniformlySmall_const hs).tight W) (tight_near (hC.mono fun _ h => h ()) d) d
  · obtain ⟨Ψ, -, h₂, -, h₄, h₅⟩ := flat_fin W (ι := Unit) (Γ := fun _ => Γ) (fun _ => f) (fun _ => c)
      (fun ε hε => (hf ε hε).mono fun _ h => Ba.nu_unit h) fun _ => hc
    have n := nr h₂ h₄ (Set.univ.indicator 1)
    have d := h₅ Set.univ
    have e : ∀ i, (Setoid.ker fun ω (_ : (Set.univ : Set Unit)) => f i ω) = Setoid.ker (f i) :=
      fun i => Setoid.ext fun a b => ⟨fun h => congrFun h ⟨(), trivial⟩, fun h => funext fun _ => h⟩
    simp only [e] at d
    have n' : Tendsto (fun i => nrm (Λ.fil (W i) i (Setoid.ker (f i))) - nrm (Ψ (Set.univ.indicator 1) i))
        b.U (𝓝 0) := squeeze_zero_norm (fun i => by rw [dist_comm]; exact abs_dist_sub_le _ _ 0) d
    have q := h₄ (Set.univ.indicator 1) 0
    have z : ∀ i, Ψ 0 i = 0 := fun i => by simpa using h₂ 0 0 i
    have t := (n'.mul (n'.add (n.const_mul 2))).add q
    refine tendsto_nhds_unique (S.inner_partitionPoint_of_tight ((Lt.uniformlySmall_const hs).tight W) (tight_near (n.eventually (ge_mem_nhds (lt_add_one _))) d)) ?_
    simp only [zero_mul, zero_add, z] at t
    refine Tendsto.congr' (hl.mono fun i h => ?_) (by simpa using t)
    simp only [Lt.fil, coneInner_smul_smul, (uniform_variable_laws.2.1 _ _ _ _ _).ip_le _ _ h, nrm_smul]
    unfold nrm
    ring
  · obtain ⟨Ψ, h₁, h₂, h₃, h₄, h₅⟩ := flat_fin W f c hf hc
    have n := fun a => (nr h₂ h₄ a).eventually (ge_mem_nhds (lt_add_one _))
    have L := fun i => uniform_variable_laws.2.1 _ _ (Λ.ν i) _ (W i)
    have tt : ∀ a, Tight W (ι := ι) fun j _ => Ψ a j := fun a => by
      rw [pi_eq_sum_univ' a]
      refine Finset.sum_induction _ (fun a => Tight W (ι := ι) fun j _ => Ψ a j) (fun a b ha hb => ?_) ?_ fun k _ => ?_
      · simp only [h₁]; exact ha.box hb
      · exact tight_of ((n 0).mono fun _ h _ => h) fun i _ => ⟨0, _, (L i).plus ⊤, by simpa using h₂ 0 0 i⟩
      · simp only [h₂]; exact (tight_of ((n _).mono fun _ h _ => h) fun i _ => h₃ k i).smul _
    refine ⟨fun a => S.par fun j _ => Ψ a j, fun a b => ?_, fun t a => ?_, fun a b => ?_, fun J => ?_⟩
    · simp only [h₁, S.par_box _ _ (tt a) (tt b)]
    · simp only [h₂, S.par_smul _ _ (tt a)]
    · exact tendsto_nhds_unique (S.par_sq (tt a) (tt b)) (h₄ a b)
    · exact S.par_eq (tt _) (tight_near (n _) (h₅ J)) (h₅ J)

theorem point_proposition : LetterPointsStatement := fun _ _ _ _ _ _ S Λ ι => ⟨S.ptSys Λ ι, fun g _ s => S.rename_point_eq_point_comap s g⟩

end PeriodBoundConeSystems
