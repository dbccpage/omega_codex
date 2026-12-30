import Gln.GaussianModel.AllRanks.LefschetzLift.StructureModule
import Gln.GaussianModel.AllRanks.Transport.Defs

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology Variety TensorProduct
open GaussianFoundations.TestsBoundedBy (even odd)
open Chow (ch fibre)

section
variable {U K L ι κ : Type} [AddCommGroup U] {𝒜 : ToricAlg U} [OpField K] [OpField L] {s : ℕ} {τ : Fin s → U} {S : Set Site} {ρ : ι → 𝒜.A →+* K}
  {χ : Chow U →ₗ[ℝ] ℝ} (Y : Stages τ S ρ χ) (φ : Ultra L fun n => (Y.X n).K')

abbrev Stages.act : 𝒜.A →+* L := φ.toRingHom.comp (RingHom.pi fun n => (Y.X n).act)

theorem Stages.isUnit [Algebra ℚ K] {p} (ne : p ≠ 0) : IsUnit (Y.act φ (param 𝒜 τ p)) := by
  refine isUnit_iff_rank.2 (le_antisymm (rank_le_one _) (le_of_forall_pos_le_add fun ε pos => ge_of_tendsto ((φ.tendsto _).add_const ε) (Nat.hyperfilter_le_atTop ?_)))
  obtain ⟨C, pC, thin⟩ := Y.thin (isPolytope_unit 0) (half_pos pos)
  obtain ⟨L₀, spans⟩ := eventually_atTop.1 ((eventually_spans ne (η := ε / 2 / C) (by positivity)).and (eventually_ne_atTop 0))
  filter_upwards [thin L₀] with n ⟨L, l, X, X', Z, h, a, b, maps⟩
  have same := (Y.X n).like.rk (fun _ : Unit => home) fun _ : Unit => param 𝒜 τ p
  have le : X ≤ X' := fun x m => by simpa using (maps _ 1 lies_one).1 (𝒜.unit_mem 0) m
  have := ((spans L l).1 h).trans (add_le_add b (mul_le_mul_of_nonneg_left ((Rk.real_mono' le le_rfl).trans a) (by positivity)))
  rw [show ε / 2 / C * L ^ s * (C / L ^ s) = ε / 2 by have := (spans L l).2; field_simp] at this
  simp [Mx.rk_unit, ← moveHom_apply] at same this ⊢; linarith

open Classical in
theorem Stages.interpolates [Fintype κ] (v : κ → 𝒜.A) {n : ℕ} {ε : ℝ}
    (h : ∀ᶠ i in atTop, ∃ T : Set Site, T.Countable ∧ T ⊆ range odd ∧ Rich T (Y.σ i <| v ·) ⊤ n ε) :
    ∃ g : Fin n → 𝔖, (∀ k t, g k (even t) = even t) ∧ (1 - ε) * n ≤ Mx.rk (.of fun k i => g k • Y.act φ (v i)) := by
  let u := Fin.valEmbedding (n := n).trans (Infinite.natEmbedding Site)
  refine ⟨fun k => Equiv.swap home (odd (u k)), fun k t => Equiv.swap_apply_of_ne_of_ne (even_not_odd t ⟨_, ·.symm⟩) (even_not_odd t ⟨_, ·.symm⟩), ?_⟩
  have := φ.tendsto_rk (fun i => (Y.X i).j) fun k a => Equiv.swap home (odd (u k)) • fun i => (Y.X i).act (v a)
  simp only [map_smul] at this
  refine ge_of_tendsto this (Nat.hyperfilter_le_atTop (h.mono fun i ⟨T, c, l, r⟩ => ?_))
  exact le_of_le_of_eq (by simpa using r.copies c l u.injective (by simp)) ((Y.X i).like.rk u v).symm

theorem Source.exists_countable [Countable U] [Countable ι] (N : Source S ρ) : ∃ T ⊆ S, T.Countable ∧
    ∀ {P}, IsPolytope P → ∃ t : Finset (ι → K), .span Kᵐᵒᵖ t = N.sec P ∧ ∀ ξ ∈ t, Lies T ξ := by
  have : Countable (Subtype (IsPolytope (E := U))) := by
    choose f a b using fun P : Subtype (IsPolytope (E := U)) => isPolytope_iff.1 P.2
    have le {P Q} (e : f P = f Q) : P ≤ Q := fun G => (b P G).elim fun φ h => h.2 ▸ a Q φ (e ▸ h.1) G
    exact Function.Injective.countable (f := f) fun _ _ e => (le e).antisymm (le e.symm)
  choose t e o using fun P : Subtype IsPolytope => N.generators P.2
  obtain ⟨T, l, c, o⟩ := (lies_pi (x := fun p : Σ P, t P => p.2.1).2 fun p => lies_pi.2 (o _ _ p.2.2)).exists_countable
  exact ⟨T, l, c, fun p => ⟨_, e ⟨_, p⟩, fun ξ m => o.apply ⟨_, ξ, m⟩⟩⟩

end

variable {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] {d s : ℕ} {X : Variety K E d} {V : Blocks} {τ : Fin s → E × V.Lat}

theorem IsSpace.lies_param {L : Type} [OpField L] {c : K → X.Lim} {j S} {σ : (V.alg X.alg).A →+* L} (h : IsSpace c j σ S) (p) : Lies S (σ (param _ τ p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    let f := (σ.comp (param _ τ)).comp MvPolynomial.C
    exact .of_fixed fun g => RingHom.congr_fun (Subsingleton.elim ((MulSemiringAction.toRingHom _ L g).comp f) f) a
  | add _ _ a b => simpa only [map_add] using lies_add a b
  | mul_X _ i a =>
    rw [map_mul, map_mul, param_X]
    exact lies_mul a ((h.lies (T := ∅) (V.unit (τ i).2) ((UltraPower.diag late).lies_iff.2 (.of_fixed (X.smul_x · (τ i).1)))).mono (by simp))

theorem eventually_sections {ε : ℝ} (pos : 0 < ε) : ∀ᶠ N in X.sections 0, N.Finite ∧ ∃ u y : X.Lim, ‖y‖ ≤ ε ∧ ∀ v ∈ N, ∃ b ∈ X.𝒜 X.H, y ∣ UltraPower.diag late v - u * b := by
  filter_upwards [X.eventually_move 0 one_pos pos, mem_inf_of_left (mem_principal_self _)] with N ⟨σ, _, unit, y, small, h⟩ (fin : N.Finite)
  have := fin.to_subtype
  obtain ⟨g, e⟩ := exists_move_eq even fun v : N => UltraPower.diag late v.1
  obtain ⟨u, inv⟩ := (unit.map od).exists_left_inv
  refine ⟨fin, g⁻¹ • u, g⁻¹ • (u * y), (rank_smul ..).trans_le ((rank_mul_le_right ..).trans small), fun v m => ?_⟩
  obtain ⟨b, sec, t, k⟩ := h v m
  rw [(evenEmbedding_apart_oddEmbedding _ σ).commute.eq, show ev (UltraPower.diag late v) = g • UltraPower.diag late v from
    (map_move even (fun f : N → X.Lim => f ⟨v, m⟩) (fun _ _ => rfl) _).symm.trans (congrFun e _)] at k
  exact ⟨_, X.copy_mem g⁻¹ (by simpa using sec), g⁻¹ • t, by simpa [mul_sub, ← mul_assoc, inv, smul_sub] using congr(g⁻¹ • (u * $k))⟩

variable {m : Model X.toPads} {χ : Chow (E × V.Lat) →ₗ[ℝ] ℝ} (Y : Stages τ m.S (fun i : ℕ × _ => atPoint m V i.2) χ)

theorem Stages.space (n) : IsSpace (fun a => UltraPower.diag late (emb K X.F a)) (m.j.comp (UltraPower.diag late)) (Y.σ n) (Y.T n) :=
  (Y.sum n).2.2.2.space (fun _ => isSpace_atPoint m V _) (Y.sum n).2.1 (Y.sum n).2.2.1

theorem Stages.rich {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0, ∀ᶠ N in X.sections 0, ∃ t : Finset X.F, ↑t = N ∧ ∀ (μ : ℝ) (k : ℕ), 1 ∈ N → 0 < μ → 1 - δ ≤ excess K μ N ∅ →
    ∀ᶠ n in atTop, ∃ T : Set Site, T.Countable ∧ T ⊆ range odd ∧ Rich T (fun i : t × (Fin s → Fin (k + 1)) =>
      Y.σ n ((V.hom X.alg).ring (UltraPower.diag late i.1.1) * param _ τ (monomial (i.2 ·)))) ⊤ (δ * (μ * (k + 1) ^ s)) ε := by
  have p : 0 < ε / 4 := by positivity
  obtain ⟨δ, pδ, rich⟩ := exists_corankSubsystemsCover m p
  obtain ⟨C, pC, thin⟩ := Y.thin (X.polytope.comp (.inl E V.Lat)) p
  obtain ⟨c, pc, small⟩ := exists_pos_mul_lt p (2 ^ s * 4 * C)
  refine ⟨min δ (c * δ), by positivity, (eventually_sections p).mono fun N ⟨fin, u, y, size, sec⟩ => ?_⟩
  lift N to Finset X.F using fin
  refine ⟨N, rfl, fun μ k one pμ large => (thin (k + 1)).mono fun n ⟨L, l, h⟩ => ?_⟩
  obtain ⟨T, cT, le, sub, r⟩ := rich (f := fun v => (V.hom X.alg).ring (UltraPower.diag late v)) (fun i v => (atPoint_tmul m V _ _ 1).trans (by simp)) (Y.sum n)
  refine ⟨T, cT, sub, ?_⟩
  simp only [map_mul]
  refine (h.rich le (r N μ one pμ (large.trans' (by gcongr; simp))) (fun p => ((Y.space n).lies_param p).mono le) (u := (V.hom X.alg).ring u) (y := (V.hom X.alg).ring y)
    (fun v => ?_) l pC (by positivity) pc).mono (by simp only [← mul_assoc]; gcongr; simp) ?_
  · obtain ⟨b, m, d⟩ := sec v v.2
    exact ⟨_, (V.hom X.alg).map_mem X.polytope m, by simpa only [map_sub, map_mul] using map_dvd (V.hom X.alg).ring d⟩
  · linarith [show ‖Y.σ n ((V.hom X.alg).ring y)‖ = ‖y‖ from norm_hom ((Y.σ n).comp (V.hom X.alg).ring) y]

theorem IsSpace.ambient {L : Type} [OpField L] {σ : (V.alg X.alg).A →+* L} {j S} (h : IsSpace (fun a => UltraPower.diag late (emb K X.F a)) j σ {home})
    (c : S.Countable) (l : S ⊆ range odd) : IsAmbient j ((σ.comp (V.hom X.alg).ring).comp (UltraPower.diag late).toRingHom) ({home} ∪ S) :=
  ⟨(countable_singleton _).union c, union_subset (singleton_subset_iff.2 ⟨_, rfl⟩) l, h.const,
    fun p q v => (h.smul p (q · <| .inl ·) _ 1).trans (congrArg (σ <| · ⊗ₜ 1) (map_smul (UltraPower.diag late) _ v).symm),
    fun o => (h.lies 1 ((UltraPower.diag late).lies_iff.2 o)).mono (union_subset_union_left _ subset_union_left)⟩

theorem map_tmul {A B L : Type} [Ring A] [Ring B] [Ring L] [Algebra ℚ A] [Algebra ℚ B] (σ : A ⊗[ℚ] B →+* L) (a b) : σ (a ⊗ₜ b) = σ (a ⊗ₜ 1) * σ (1 ⊗ₜ b) := by
  simp [← map_mul]

theorem Source.tmul_mem {L : Type} [OpField L] {𝒜 : ToricAlg E} {σ : (V.alg 𝒜).A →+* L} {S} (N : Source S fun _ : ℕ => σ) {Δ P Q a n ξ} (d : IsPolytope Δ)
    (p : IsPolytope P) (q : IsPolytope Q) (l : ∀ (G : Val E) (w : Val V.Lat), Δ G + w n + P (G.coprod w) ≤ Q (G.coprod w)) (sec : a ∈ 𝒜.sec Δ) (k : ξ ∈ N.sec P) :
    (σ (a ⊗ₜ 1) * σ (1 ⊗ₜ V.unit n)) • ξ ∈ N.sec Q := by
  have r : IsPolytope fun G => Toric.left V.Lat Δ G + G (0, n) := by fun_prop
  have a := Blocks.tmul_mem (N := 𝒜.sec) (P := fun G => Toric.left V.Lat Δ G + G (0, n)) (m := n) d (by simp) sec
  have b := N.act_mem r p a k
  rw [map_tmul σ] at b
  exact N.exact.mono (r.add p) q (Toric.forall_val.2 fun G w => le_of_eq_of_le (by simp) (l G w)) b

theorem Source.thick [Countable E] {L : Type} [OpField L] {σ : (V.alg X.alg).A →+* L} {j} (N : Source (range odd) fun _ : ℕ => σ)
    (h : IsSpace (fun a => UltraPower.diag late (emb K X.F a)) j σ {home}) (level : ∀ i z, N.chi (z * fibre (τ i)) = 0) (unit : ∀ p ≠ 0, IsUnit (σ (param _ τ p)))
    (rich : ∀ ε > 0, ∃ δ > 0, ∀ᶠ N in X.sections 0, ∃ t : Finset X.F, ↑t = N ∧ ∀ (μ : ℝ) (k n : ℕ), 1 ∈ N → 0 < μ → 1 - δ ≤ excess K μ N ∅ →
      n ≤ δ * (μ * (k + 1) ^ s) → ∃ g : Fin n → 𝔖, (∀ k t, g k (even t) = even t) ∧ (1 - ε) * n ≤ Mx.rk (.of fun l (i : t × (Fin s → Fin (k + 1))) =>
        g l • σ ((V.hom X.alg).ring (UltraPower.diag late i.1.1) * param _ τ (monomial (i.2 ·))))) : Nonempty (Thick X.toPads V τ N.chi) := by
  obtain ⟨S, sub, cS, gen⟩ := N.exists_countable
  refine ⟨{
    K' := L
    j
    ρ := σ.comp (V.hom X.alg).ring
    S := {home} ∪ S
    ambient := h.ambient cS sub
    y := σ.comp Algebra.TensorProduct.includeRight.toRingHom
    lies_y r := (h.lies (T := ∅) r lies_one).mono (union_subset_union_right _ (image_subset_iff.2 (empty_subset _)))
    commute a r := ((Commute.one_right a).tmul (.one_left r)).map σ
    c := σ.comp (param _ τ)
    c_X i := (congrArg σ (param_X τ i)).trans (map_tmul σ _ _)
    isUnit_c := unit _
    diffuse ε pos := ?_
    M := N.sec
    exact := N.exact
    generators p := (gen p).imp fun _ => .imp_right fun h ξ m => (h ξ m).mono le_sup_right
    smul_mem := N.tmul_mem
    c_mem i p k := by rw [RingHom.comp_apply, param_X]; exact N.unit_mem (level i) p k
    rank := N.rank
    injective p := let ⟨F, h⟩ := N.seen p; F.exists_nat_subset_range.imp fun _ l ξ m z => h ξ m fun i k => z i (Finset.mem_range.1 (l k)) }⟩
  · obtain ⟨δ, p, rich⟩ := rich ε pos
    refine ⟨δ, p, rich.mono ?_⟩
    rintro _ ⟨t, rfl, rich⟩ μ k n one big large - few
    obtain ⟨g, fix, low⟩ := rich μ k n one (one_pos.trans_le big) large few
    refine ⟨g, fix, low.trans (Rk.real_mono' (Mx.img_le.2 fun i => Submodule.subset_span ⟨(i.1, (i.2 ·)), ⟨i.1.2, fun _ => Fin.is_le _⟩, ?_⟩) le_rfl)⟩
    exact funext fun _ => congrArg (g _ • ·) (map_mul σ ..).symm

include Y in
theorem Stages.thick [Countable E] (level : ∀ i z, χ (z * fibre (τ i)) = 0) : Nonempty (Thick X.toPads V τ χ) := by
  obtain ⟨L, _, ⟨φ⟩⟩ := exists_ultra fun n => (Y.X n).K'
  obtain ⟨N, e⟩ := Y.exists_source φ
  obtain ⟨j, h⟩ := φ.space fun n => (Y.X n).like.space (Y.space n) (Y.sum n).2.2.1
  rw [← e] at level ⊢
  refine N.thick h level (fun _ => Y.isUnit φ) fun ε pos => (Y.rich pos).imp fun δ => .imp_right fun h => h.mono fun _ => .imp fun t => .imp_right ?_
  exact fun rich μ k n a b c few => Y.interpolates φ _ ((rich μ k a b c).mono fun _ ⟨T, c, l, r⟩ => ⟨T, c, l, r.mono few le_rfl⟩)

omit [Module ℚ E] in
theorem toric_start : IsToric (V.start (0 : Val E → ℝ)) := IsPolytope.toric (by unfold Blocks.start; fun_prop)

@[simp] theorem chernChar_start_mul_neg : ch (V.start (0 : Val E → ℝ)) * ch (-V.start 0) = 1 := (mul_comm ..).trans (Chow.chernChar_neg_mul toric_start)

variable (X V) in
theorem Liftable.thick {ξ z} (h : Liftable (V.alg X.alg) τ ξ) (zero : aug ξ = 0) (level : ∀ i, fibre (τ i) * ξ = 0) (hs : s ≠ 0)
    (ne : V.chi X.numbers.num (z * ∏ i, fibre (τ i)) ≠ 0) : ∃ (a : ℝ) (γ : Chow _), a ≠ 0 ∧
      Nonempty (Thick X.toPads V τ (a • (V.chi X.numbers.num ∘ₗ .mulLeft ℝ (ch (V.start 0))) ∘ₗ .mulRight ℝ ((∏ i, fibre (τ i)) * γ + ξ))) := by
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨N, e⟩ := exists_source m V
  have := X.finite
  have : Countable E := (Module.finBasis ℚ E).repr.injective.countable
  obtain ⟨a, γ, n, ⟨Y⟩⟩ := h.stages (z := ch (-V.start 0) * z) zero N (hasPivots m V) m.ambient.countable m.ambient.subset
    (fun _ => (isSpace_atPoint m V _).lives m.ambient.subset) hs
    (by simpa [e, ← mul_assoc])
  refine ⟨a, γ, n, e ▸ Y.thick fun i z => ?_⟩
  obtain ⟨t, k⟩ := Finset.dvd_prod_of_mem (fibre <| τ ·) (Finset.mem_univ i)
  have : z * fibre (τ i) * ((∏ i, fibre (τ i)) * γ + ξ) = 0 := by
    have sq : fibre (τ i) ^ 2 = 0 := Chow.of_posPart_sq _
    linear_combination z * level i + z * t * γ * sq + z * fibre (τ i) * γ * k
  simp [this]

end Grand.Lift
