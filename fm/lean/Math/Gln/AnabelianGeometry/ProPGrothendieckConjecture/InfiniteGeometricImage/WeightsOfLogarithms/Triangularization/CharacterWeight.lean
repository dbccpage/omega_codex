import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Triangularization.TriangularForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Products

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime] {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [Group H] [TopologicalSpace H] [MulSemiringAction H ℂ_[p]] (χ : H →* ℤ_[p]ˣ) (f : Γ →* H)
def sgT (μ : Γ →* ℂ_[p]) (θ : ℂ_[p]) (L : Γ → ℂ_[p]) : Prop := Continuous μ ∧ (∀ s, laL p (μ s) (L s)) ∧ (∀ᶠ s : H in 𝓝 1, s • θ = θ) ∧
  ∃ u ≠ 0, ∀ᶠ s in 𝓝 1, ∀ l, OdL χ (f s) l → μ s * f s • u = u * exp ((l : ℚ_[p]) • θ)
variable {χ f} (hp : p ≠ 2) (o : TateSenOneVariable χ ℂ_[p]) (cf : Continuous f) {μ μ' : Γ →* ℂ_[p]} {θ θ' : ℂ_[p]} {L L' : Γ → ℂ_[p]}
theorem character_weight_one : sgT χ f 1 0 0 := ⟨continuous_const, fun _ => log_one_eq_zero, by simp, 1, one_ne_zero, by simp⟩
include hp o cf
theorem eventually_norm_smul_le_inv {E : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E] (A : E) : ∀ᶠ s in 𝓝 1, (∃ l, OdL χ (f s) l) ∧ ∀ l, OdL χ (f s) l → ‖(l : ℚ_[p]) • A‖ ≤ (p : ℝ)⁻¹ :=
  (cf.tendsto' 1 1 f.map_one).eventually (lo_small hp o.cc A (inv_prime_pos_and_le_half (p := p)).1)
theorem characterWeight_mul₂ (a : sgT χ f μ θ L) (b : sgT χ f μ' θ' L') : sgT χ f (μ * μ') (θ + θ') (L + L') := by
  obtain ⟨a1, a2, a3, u, u0, a4⟩ := a
  obtain ⟨b1, b2, b3, v, v0, b4⟩ := b
  refine ⟨a1.mul b1, fun s => ?_, (a3.and b3).mono fun s h => by rw [smul_add, h.1, h.2], u * v, mul_ne_zero u0 v0, ?_⟩
  · have := (Tendsto.mul (a2 s) (tendsto_pow_prime_pow_one_of_isLog (b2 s))).add (b2 s)
    rw [mul_one] at this
    exact this.congr fun k => by rw [smul_mul_assoc, ← smul_add, MonoidHom.mul_apply, mul_pow]; congr 1; ring
  · filter_upwards [a4, b4, eventually_norm_smul_le_inv hp o cf θ, eventually_norm_smul_le_inv hp o cf θ'] with s a b c d l h
    rw [smul_add, ((ex_holds₂ p _ hp o.one).1 _ _ (c.2 l h) (d.2 l h)).2.2 (.all _ _), smul_mul', MonoidHom.mul_apply, mul_mul_mul_comm, a l h, b l h, mul_mul_mul_comm]
theorem character_weight_inv (a : sgT χ f μ θ L) : sgT χ f (invMonoidHom.comp μ) (-θ) (-L) := by
  obtain ⟨a1, a2, a3, u, u0, a4⟩ := a
  have n : ∀ s, μ s ≠ 0 := fun s => ((Group.isUnit s).map μ).ne_zero
  refine ⟨a1.inv₀ n, fun s => ?_, a3.mono fun s h => by rw [smul_neg, h], u⁻¹, inv_ne_zero u0, ?_⟩
  · have := (Tendsto.mul (a2 s) ((tendsto_pow_prime_pow_one_of_isLog (a2 s)).inv₀ one_ne_zero)).neg
    rw [_root_.inv_one, mul_one] at this
    exact this.congr fun k => by rw [smul_mul_assoc, ← smul_neg, sub_mul, mul_inv_cancel₀ (pow_ne_zero _ (n s))]; simp
  · filter_upwards [a4, eventually_norm_smul_le_inv hp o cf θ, eventually_norm_smul_le_inv hp o cf (-θ)] with s a c d l h
    have := ((ex_holds₂ p _ hp o.one).1 _ _ (d.2 l h) (c.2 l h)).2.2 (.all _ _)
    rw [← smul_add, neg_add_cancel, smul_zero, exp_zero] at this
    rw [eq_inv_of_mul_eq_one_left this.symm, ← mul_inv, ← a l h, mul_inv, smul_inv'']; rfl
theorem character_weight_pow (a : sgT χ f μ θ L) (k : ℕ) : sgT χ f (μ ^ k) (k • θ) (k • L) := by
  induction k with
  | zero => simpa using character_weight_one
  | succ k h => rw [pow_succ, succ_nsmul, succ_nsmul]; exact characterWeight_mul₂ hp o cf h a
variable [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] (op : IsOpenMap f)
include op
omit hp o cf [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
theorem eventually_nhds_one_of_eventually_comp {R : H → Prop} (h : ∀ᶠ s in 𝓝 1, R (f s)) : ∀ᶠ s in 𝓝 1, R s := f.map_one ▸ op.nhds_le 1 h
omit cf in
theorem tate_character_weight_eq_zero_of_eventually_eq_one (a : sgT χ f μ θ L) (h : ∀ᶠ s in 𝓝 1, μ s = 1) : θ = 0 := by
  obtain ⟨-, -, a3, u, u0, a4⟩ := a
  have := mul_eq_mul_of_exp_intertwine hp o (A := 0) (B := θ) (b := u) ((a3.and (eventually_nhds_one_of_eventually_comp op (R := fun s => ∀ l, OdL χ s l → s • u = u * exp ((l : ℚ_[p]) • θ)) ((a4.and h).mono fun s k l m => by
    simpa [k.2] using k.1 l m))).mono fun s k => ⟨smul_zero _, k.1, fun l m => by simpa using k.2 l m⟩)
  simpa [u0] using this
variable [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
theorem exists_addMonoidHom_log_eq_character_weight {A : Type} [Countable A] {μ : A → Γ →* ℂ_[p]} {θ : A → ℂ_[p]} {L : A → Γ → ℂ_[p]} (h : ∀ a, sgT χ f (μ a) (θ a) (L a)) : ∃ (s : Γ) (φ : ℂ_[p] →+ ℂ_[p]), ∀ a, φ (L a s) = θ a := by
  let D : AddSubgroup (ℂ_[p] × (Γ → ℂ_[p])) := ⟨⟨⟨{z | ∃ ν, sgT χ f ν z.1 z.2}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, characterWeight_mul₂ hp o cf a b⟩⟩, _, character_weight_one⟩, fun ⟨_, a⟩ => ⟨_, character_weight_inv hp o cf a⟩⟩
  let W := Finsupp.linearCombination ℤ fun a => (θ a, L a)
  choose ν hν using fun m : A →₀ ℤ => show ∃ ν, sgT χ f ν (W m).1 (W m).2 from (sum_mem fun a _ => D.zsmul_mem (x := (θ a, L a)) ⟨_, h a⟩ _ : W m ∈ D)
  obtain ⟨s, hs⟩ := (dense_iInter_of_isOpen (f := fun i : {i : (A →₀ ℤ) × ℕ // ¬ IsOpen ((ν i.1 ^ p ^ i.2).ker : Set Γ)} => ((ν i.1.1 ^ p ^ i.1.2).ker : Set Γ)ᶜ)
    (fun i => (isClosed_eq (character_weight_pow hp o cf (hν _) _).1 continuous_const).isOpen_compl) fun i => interior_eq_empty_iff_dense_compl.1 (Set.eq_empty_of_forall_notMem fun x m =>
      i.2 (Subgroup.isOpen_of_mem_nhds _ (mem_interior_iff_mem_nhds.1 m)))).nonempty
  let F : (A →₀ ℤ) →+ ℂ_[p] := (Pi.evalAddMonoidHom _ s).comp ((AddMonoidHom.snd _ _).comp W.toAddMonoidHom)
  have k : F.ker ≤ ((AddMonoidHom.fst _ _).comp W.toAddMonoidHom).ker := fun m (e : (W m).2 s = 0) => by
    have a := (hν m).2.1 s
    rw [e] at a
    obtain ⟨k, l⟩ := (((tendsto_pow_prime_pow_one_of_isLog a).sub_const 1).norm.eventually_le_const (u := (p : ℝ)⁻¹ ^ 2) (by simpa using pow_pos (inv_prime_pos_and_le_half (p := p)).1 2)).exists
    have := norm_log_sub_log_sub_le_half l (by simp) (isLog_pow a _) log_one_eq_zero
    rw [smul_zero, sub_zero, zero_sub, norm_neg] at this
    have b : IsOpen ((ν m ^ p ^ k).ker : Set Γ) := by_contra fun q => Set.mem_iInter.1 hs ⟨(m, k), q⟩ (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith : ‖ν m s ^ p ^ k - 1‖ ≤ 0)))
    exact (nsmul_eq_zero_iff.1 (tate_character_weight_eq_zero_of_eventually_eq_one hp o op (character_weight_pow hp o cf (hν m) (p ^ k)) (b.mem_nhds (one_mem _)))).resolve_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨φ, e⟩ := (Module.Baer.of_divisible ℂ_[p]).extension_property_addMonoidHom _ (QuotientAddGroup.kerLift_injective F) (QuotientAddGroup.lift _ _ k)
  exact ⟨s, φ, fun a => by simpa [F, W] using DFunLike.congr_fun e (QuotientAddGroup.mk (Finsupp.single a 1))⟩
omit [T2Space Γ] in
theorem eventually_smul_eq_self_of_exp_relation [TotallyDisconnectedSpace Γ] {E : Type} [NormedRing E] [MulSemiringAction H E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] (h : TateSenOneVariable χ E) {u : Γ → E} (hu : ∀ s t, u (s * t) = u s * f s • u t)
    {P : Eˣ} {A : E} (g : ∀ᶠ s in 𝓝 1, ∀ l, OdL χ (f s) l → u s * f s • P.1 = P * exp ((l : ℚ_[p]) • A)) : ∀ᶠ s : H in 𝓝 1, s • A = A := by
  obtain ⟨U, k⟩ := exists_openNormalSubgroup_of_eventually_nhds_one (g.and (eventually_norm_smul_le_inv hp o cf A))
  have w := eventually_nhds_one_of_eventually_comp op (R := (· ∈ U.toSubgroup.map f)) ((U.isOpen.eventually_mem U.one_mem).mono fun s m => ⟨s, m, rfl⟩)
  obtain ⟨V, v⟩ := exists_openNormalSubgroup_of_eventually_nhds_one w
  obtain ⟨M, -, hM⟩ := h.tb V
  obtain ⟨t, t0, t2, t3, -⟩ := hM 1 one_pos
  obtain ⟨m, m1, m0⟩ := lo_ex hp t3
  obtain ⟨t, t1, rfl⟩ := v t t0
  filter_upwards [w]
  rintro _ ⟨s, s1, rfl⟩
  obtain ⟨a1, ⟨l, l1⟩, a2⟩ := k s s1
  have n1 := a2 l l1
  have n2 := (k t t1).2.2 m m1
  have c := (k _ (U.mul_mem s1 t1)).1 _ (map_mul f s t ▸ (lo_all hp l1 m1).1)
  rw [hu, map_mul, mul_smul, mul_assoc, ← smul_mul', (k t t1).1 m m1, smul_mul', ← mul_assoc, a1 l l1, PadicInt.coe_add, add_smul,
    ((ex_holds₂ p _ hp h.one).1 _ _ n1 n2).2.2 (((Commute.refl A).smul_left _).smul_right _), mul_assoc, Units.mul_right_inj, (exp_unit ex_holds₂ hp h.one n1).mul_right_inj, act_exp ex_holds₂ hp h.one h.iso _ n2] at c
  have := ((ex_holds₂ p _ hp h.one).1 _ _ ((h.iso (f s) _).trans_le n2) n2).2.1
  rw [c, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, act_smul h.iso] at this
  exact smul_right_injective _ (m0 t2) this
end ProPGrothendieck.SO.F
