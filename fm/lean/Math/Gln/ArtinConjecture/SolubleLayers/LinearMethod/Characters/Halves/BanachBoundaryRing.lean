import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Halves.BoundedSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.StrictBoundaryNorms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BanachRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.IdentityTheorem
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.GalAux
open Tilt
open PadicHodge (Cfl)
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R n : Type} [NormedCommRing R] [Algebra (Unr p) R]
  [hR : Coef p R] [Fintype n] [DecidableEq n] {r : K.fixingSubgroup →ₜ* Matrix n n R} {ρ : ContinuousWeilRep K R n} {J : Ivl} {C M : ℝ} {Φ : weil K}
  {A : Type} [NormedAddCommGroup A] [IsUltrametricDist A]
open Bdry IsLocalRing

theorem exists_tails {B : Type} [CommRing B] [IsNoetherianRing B] {𝔪 : Ideal B} [IsAdicComplete 𝔪 B] {Y : B} (hY : Y ∈ 𝔪) {I : Ideal B} (b : ℕ → B)
    (h : ∀ i, b i ∈ I) : ∃ s : ℕ → B, (∀ i, s i ∈ I) ∧ ∀ i, s i - Y * s (i + 1) = b i := by
  have (b : ℕ → B) : ∃ s : ℕ → B, ∀ i, s i = Y * s (i + 1) + b i := by
    have st (i) {m n} (le : m ≤ n) : ∑ k ∈ .range m, Y ^ k * b (i + k) ≡ ∑ k ∈ .range n, Y ^ k * b (i + k) [SMOD (𝔪 ^ m • ⊤ : Ideal B)] := by
      rw [SModEq.comm, SModEq.sub_mem, ← Finset.sum_Ico_eq_sub _ le]
      exact sum_mem fun k hk => Submodule.smul_mem_smul (Ideal.pow_le_pow_right (Finset.mem_Ico.1 hk).1 (Ideal.pow_mem_pow hY k)) trivial
    choose s hs using fun i => IsPrecomplete.prec' _ (@st i)
    refine ⟨s, fun i => (IsHausdorff.eq_iff_smodEq (I := 𝔪)).2 fun n => ((hs i n).symm.trans (st i n.le_succ)).trans ?_⟩
    simpa [Finset.sum_range_succ', Finset.mul_sum, pow_succ', mul_assoc, add_assoc, add_comm 1] using ((hs (i + 1) n).smul Y).add (.refl (b i))
  obtain ⟨n, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  choose a ha using fun i => Ideal.mem_span_range_iff_exists_fun.1 (h i)
  choose s hs using fun j => this (a · j)
  refine ⟨fun i => ∑ j, s j i * g j, fun i => Ideal.mem_span_range_iff_exists_fun.2 ⟨_, rfl⟩, fun i => ?_⟩
  simp [hs _ i, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, ha]

section
variable {B : Type} [CommRing B] [IsNoetherianRing B] {I : Ideal B} {T : B} [Regular I T] [IsAdicComplete (Ideal.span {T}) B] {c : ℕ}

theorem weak_banachBoundary {𝔪 : Ideal B} [IsAdicComplete 𝔪 B] {Y : B} (hY : Y ∈ 𝔪) : Weak (BoundedBanachRing.of I T c Y) := fun x ⟨M, bd⟩ => by
  obtain ⟨m, lt⟩ := pow_unbounded_of_one_lt M one_lt_two
  choose b hb using fun i => BoundedBanachRing.norm_le_two_pow.1 ((bd i).trans lt.le)
  choose a mem eq using fun k => exists_tails hY (b · k) fun i => (hb i).mem k
  choose y hy using fun i => exists_hasExp (T := T) c m (mem · i)
  choose s hs using fun i => BoundedBanachRing.exists_out ⟨_, hy i⟩
  refine ⟨s, ⟨2 ^ m, fun i => BoundedBanachRing.norm_le_two_pow.2 (hs i ▸ ⟨_, hy i⟩)⟩, fun i => BoundedBanachRing.out_injective ?_⟩
  refine (IsHausdorff.eq_iff_smodEq (I := ideal I T)).2 fun n => SModEq.sub_mem.2 ?_
  have := (hy i).sub ((hy (i + 1)).smul Y)
  simp only [eq] at this
  simpa [hs] using sub_mem ((hb i).sub_mem n) (this.sub_mem n)

theorem coef_banachBoundary [Algebra (Unr p) (BoundedBanachRing I T c)] (le : ∀ u : Unr p, ‖algebraMap _ (BoundedBanachRing I T c) u‖ ≤ 1) (mem : (p : B) ∈ I) (c0 : c ≠ 0) :
    Coef p (BoundedBanachRing I T c) := by
  obtain ⟨u, e, inv⟩ := BoundedBanachRing.exists_unit_T I T c
  have : ‖u.1‖ ≤ 2⁻¹ := e ▸ BoundedBanachRing.norm_T_le
  refine ⟨inferInstance, inferInstance, le, by simpa using (BoundedBanachRing.norm_of_mem (T := T) mem).trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) c0),
    u, by linarith, fun x => (norm_mul_le _ _).antisymm ?_⟩
  have := norm_mul_le_of_le inv (le_refl ‖u * x‖)
  rw [u.inv_mul_cancel_left] at this
  nlinarith [norm_nonneg x]
end

variable {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  {E : Edge p G} {φ : Kˣ →ₜ* G}

variable (Λ) in
theorem exists_char (h : IsLocal E φ) {c : ℕ} (c0 : c ≠ 0) :
    ∃ δ : Kˣ →ₜ* (BoundedBanachRing (E.I Λ) (E.T Λ) c)ˣ, ∀ u, BoundedBanachRing.of _ _ c (Iwasawa.of Λ (φ u)) = (δ u).1 := by
  obtain ⟨f, hf⟩ : ∃ f : Kˣ →* BoundedBanachRing (E.I Λ) (E.T Λ) c, ∀ u, BoundedBanachRing.of _ _ c (Iwasawa.of Λ (φ u)) = f u :=
    ⟨((BoundedBanachRing.of _ _ c).toMonoidHom.comp (Iwasawa.of Λ)).comp φ.toMonoidHom, fun _ => rfl⟩
  suffices Continuous f from ⟨⟨f.toHomUnits, Units.continuous_iff.2 ⟨this, this.comp continuous_inv⟩⟩, hf⟩
  refine continuous_of_continuousAt_one f ((Metric.nhds_basis_closedBall_pow (r := 2⁻¹) (by norm_num) (by norm_num)).tendsto_right_iff.2 fun n _ => ?_)
  have le : ∀ a ∈ (Ideal.span {E.T Λ} ⊔ E.I Λ) ^ n, ‖BoundedBanachRing.of (E.I Λ) (E.T Λ) c a‖ ≤ 2⁻¹ ^ n := by
    induction n with
    | zero => simp [BoundedBanachRing.norm_of_le]
    | succ n ih =>
      rw [pow_succ, pow_succ]
      refine fun a m => Submodule.mul_induction_on m (fun a u b v => ?_) fun a b u v => by rw [map_add]; exact le_add u v
      rw [map_mul]; exact norm_mul_le_of_le (ih a u) (BoundedBanachRing.norm_of_mem_sup v BoundedBanachRing.norm_T_le (pow_le_of_le_one (by norm_num) (by norm_num) c0))
  have := E.zpFinite
  obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (χ := (Iwasawa.univChar Λ G).comp E.D.subtype) (Ideal.mem_sup_right (E.natCast_mem_I Λ))
    (fun g => E.of_sub_one_mem_sup Λ g.2) n
  obtain ⟨V, nh, sub⟩ := (mem_nhds_subtype _ _ _).1 U.mem_nhds_one
  filter_upwards [(map_continuous φ).tendsto' 1 1 (map_one φ) nh,
    ((Units.continuous_val.sub (continuous_const (y := (1 : K)))).norm.tendsto 1).eventually_lt_const (u := 1) (by simp)] with u a b
  rw [mem_closedBall_iff_norm, map_one, ← hf, ← map_one (BoundedBanachRing.of _ _ c), ← map_sub]
  exact le _ (hU ⟨φ u, (h.choose_spec u b).1⟩ (sub a))

variable (Λ) in
theorem exists_near (odd : p ≠ 2) (h : IsLocal E φ) (n : ℕ) : ∀ᶠ c in atTop,
    ∃ δ : Kˣ →ₜ* (BoundedBanachRing (E.I Λ) (E.T Λ) c)ˣ, (∀ u, BoundedBanachRing.of _ _ c (Iwasawa.of Λ (φ u)) = (δ u).1) ∧ Near n δ := by
  have ⟨e, he⟩ := h
  obtain ⟨mem, l⟩ := he (StrictBoundaryNorm.gen K) StrictBoundaryNorm.gen_lt
  obtain ⟨v, hv⟩ := (E.isUnit_of_sub_mem (x := Iwasawa.of Λ (φ (StrictBoundaryNorm.gen K)) - 1) mem (fun one => by
    rw [one, toAdd_one, eq_comm, smul_eq_zero_iff_eq, StrictBoundaryNorm.norm_gen, ← norm_eq_zero, StrictBoundaryNorm.norm_padicLog odd (StrictBoundaryNorm.pow_lt p _), norm_sub_eq_zero_iff] at l
    exact StrictBoundaryNorm.pow_ne Module.finrank_pos.ne' l) (by simp)).exists_right_inv
  obtain ⟨c₁, m, ov⟩ := (isOver_algebraMap _).of_mul_eq_one hv
  filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop c₁, eventually_ge_atTop (m * n)] with c c0 c1 c2
  obtain ⟨δ, hδ⟩ := exists_char Λ h c0
  obtain ⟨w, rfl⟩ := BoundedBanachRing.exists_out (ov.mono c1 le_rfl)
  have inv : tOf δ * w = 1 := BoundedBanachRing.out_injective (by rw [show tOf δ = δ (StrictBoundaryNorm.gen K) - 1 from rfl]; simpa [← hδ] using hv)
  have key {x a} (mem : a ∈ E.I Λ) (e : tOf δ ^ n * x = BoundedBanachRing.of _ _ c a) : ‖x‖ ≤ 1 := by
    have := norm_mul_le_of_le (BoundedBanachRing.norm_of_mem mem) ((norm_pow_le w n).trans (pow_le_pow_left₀ (norm_nonneg _) (BoundedBanachRing.norm_le_two_pow.2 (ov.mono c1 le_rfl)) n))
    rw [← e, mul_right_comm, ← mul_pow, inv, one_pow, one_mul, ← pow_mul, inv_pow] at this
    exact this.trans (inv_mul_le_one_of_le₀ (pow_le_pow_right₀ one_le_two c2) (by positivity))
  refine ⟨δ, hδ, .of_mul_eq_one _ inv, (Metric.isBounded_closedBall (x := 0) (r := 1)).subset
    ((Submonoid.closure_le (S := .unitClosedBall _)).2 fun x hx => mem_closedBall_zero_iff.2 ?_)⟩
  obtain e | ⟨d, lt, one, e⟩ := hx
  · exact key (E.natCast_mem_I Λ) (by simpa)
  · exact key (E.of_sub_one_mem_I Λ (he d lt).1 (by simpa [one, P.padicLogarithm, tendsto_const_nhds.limUnder_eq] using (he d lt).2)) (by simpa [hδ])

theorem continuous_point {B : Type} [NormedCommRing B] [t : TopologicalSpace Λ] (adic : IsAdic (maximalIdeal Λ)) {ι : Λ →+* B} (h : IsPoint ι) :
    Continuous ι := by
  have : NonarchimedeanRing Λ := by cases adic; exact Ideal.nonarchimedean _
  obtain ⟨M, r, r0, r1, le⟩ := h
  refine continuous_of_tendsto_nhds_zero ι ((adic.hasBasis_nhds_zero.tendsto_iff Metric.nhds_basis_ball).2 fun ε e0 => ?_)
  exact (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists.imp fun k lt =>
    ⟨trivial, fun a m => mem_ball_zero_iff.2 ((le k a m).trans_lt lt)⟩

end ArtinSoluble.L.Blk.GalAux
