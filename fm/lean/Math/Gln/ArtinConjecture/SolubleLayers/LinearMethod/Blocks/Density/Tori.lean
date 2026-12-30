import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.DensityOnBall
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.UniformisersDigits
open Filter Topology Function
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Blk.Red
open Chars
variable {p : ℕ} [Fact p.Prime] {C A G V X : Type} [Fintype V]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
open Multiplicative

local instance (K : PField p) : IsTopologicalGroup Kˣ := (fun (F : Type) [NormedField F] => (inferInstance : IsTopologicalGroup Fˣ)) K
local instance (K : PField p) : ContinuousDiv Kˣ := IsTopologicalGroup.to_continuousDiv

theorem exists_retr (K : PField p) [FiniteDimensional ℚ_[p] K] : ∃ (o : Kˣ →ₜ* Multiplicative ℚ_[p]) (ρ : Kˣ →ₜ* Kˣ) (e : ℤ), e ≠ 0 ∧ o primeUnit₂ ≠ 1 ∧
    ρ primeUnit₂ = 1 ∧ (∀ u, ‖(ρ u : K)‖ = 1) ∧ ∀ u : Kˣ, ‖(u : K)‖ = 1 → ρ u = u ^ e := by
  obtain ⟨U⟩ := ArtinSoluble.C.Rec.LF.nonempty_unif p K
  choose o ho using fun u : Kˣ => ArtinSoluble.C.Rec.LF.exists_zpow U.ne U.lt U.max u.ne_zero
  have pos := norm_pos_iff.2 U.ne
  have inj {a b : ℤ} := (zpow_right_inj₀ (m := a) (n := b) pos U.lt.ne).1
  have mul u w : o (u * w) = o u + o w := inj (by rw [zpow_add₀ pos.ne', ← ho, ← ho, ← ho, Units.val_mul, norm_mul])
  have lc : IsLocallyConstant o := (IsLocallyConstant.iff_exists_open _).2 fun u =>
    ⟨_, (IsUltrametricDist.isOpen_sphere (0 : K) (norm_ne_zero_iff.2 u.ne_zero)).preimage Units.continuous_val, mem_sphere_zero_iff_norm.2 rfl,
      fun w h => inj (by rw [← ho, ← ho]; exact mem_sphere_zero_iff_norm.1 h)⟩
  have ne : o primeUnit₂ ≠ 0 := fun e => (ArtinSoluble.C.Rec.LF.norm_p_lt p K).ne ((ho primeUnit₂).trans (by rw [e, zpow_zero]))
  obtain ⟨ρ, e⟩ : ∃ ρ : Kˣ →ₜ* Kˣ, ∀ u, ρ u = u ^ o primeUnit₂ / primeUnit₂ ^ o u :=
    ⟨⟨.mk' (fun u => u ^ o primeUnit₂ / primeUnit₂ ^ o u) fun u w => by rw [mul, mul_zpow, zpow_add, mul_div_mul_comm],
      (continuous_zpow _).div' (lc.comp ((primeUnit₂ : Kˣ) ^ ·)).continuous⟩, fun _ => rfl⟩
  refine ⟨⟨.mk' (fun u => ofAdd (o u : ℚ_[p])) (by simp [mul]), (lc.comp fun n : ℤ => ofAdd (n : ℚ_[p])).continuous⟩, ρ, _, ne,
    (Int.cast_ne_zero (α := ℚ_[p])).2 ne, by simp [e], fun u => ?_, fun u h => ?_⟩
  · simp only [e, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow, ho]
    rw [zpow_comm, div_self (by positivity)]
  · rw [e, inj (b := 0) ((ho u).symm.trans h), zpow_zero, div_one]

variable (p) in
theorem exists_gap {x : C} (x0 : x ≠ 0) (h : ∀ j : ℤ, x ≠ p ^ j) : ∃ t > 0, ∀ j : ℤ, t ≤ ‖x - p ^ j‖ := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have fin := (Set.finite_singleton ‖x‖).preimage
    (zpow_right_injective₀ (norm_pos_iff.2 (ArtinSoluble.C.Rec.LF.p_ne p C)) (ArtinSoluble.C.Rec.LF.norm_p_lt p C).ne).injOn
  obtain ⟨t, t0, a, b⟩ := ((ge_mem_nhds (norm_pos_iff.2 x0)).and (fin.eventually_all.2 fun j _ => ge_mem_nhds (norm_sub_pos_iff.2 (h j)))).exists_gt
  refine ⟨t, t0, fun j => (em _).elim (b j) fun o => ?_⟩
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa [eq_comm] using o)]
  exact le_max_of_le_left a

include p in
theorem exists_avoid [Countable X] (g : X → G) (c : X → C) (ne : ∀ a, g a ≠ 1) {ε : ℝ} (h : 0 < ε) :
    ∃ ν ∈ ball C (.univ : Set G) ε, ∀ a, (ν (g a) : C) ≠ c a := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have := Hol.exists_forall_ne (fun a => (Hol.apply (C := C) (g a)).sub (Hol.const (c a))) (fun a => ?_) 1 h
  · simpa only [sub_ne_zero, one_mul] using this
  obtain ⟨χ, -, h⟩ := exists_ne_one C (ne a)
  by_contra! k
  exact h (by simpa using (k χ).trans (k 1).symm)

include p in
theorem tiny_root {n : ℕ} (n0 : n ≠ 0) {ε : ℝ} (h : 0 < ε) : ∀ᶠ ψ in tiny G C, ∃ ξ ∈ ball C .univ ε, ξ ^ n = ψ := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  obtain ⟨r, r0, l⟩ := exists_between (lt_min h (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)))
  rw [lt_min_iff] at l
  have n1 : 0 < ‖(n : C)‖ := by simpa
  filter_upwards [tiny_basis.mem_of_mem r0, tiny_basis.mem_of_mem (mul_pos r0 n1)] with ψ a b
  rw [mem_ball_univ] at a b
  have le g : ‖P.padicLogarithm (ψ g : C) / n‖ ≤ r := by rw [norm_div, HasLog.norm_padicLog_eq₂ ((a g).trans_lt l.2), div_le_iff₀ n1]; exact b g
  obtain ⟨ξ, e⟩ := Chars.exists_char_padicLog_eq_of_norm_lt (p := p) ((continuous_padicLog_char (p := p) ψ).div_const (n : C))
    (fun g h => by rw [padicLog_char_apply_mul (p := p), add_div]) fun g => (le g).trans_lt l.2
  have m : ξ ∈ ball C .univ r := mem_ball_univ.2 fun g => (e g).1.trans_le (le g)
  refine ⟨ξ, ball_mono l.1.le m, ext_val fun g => HasLog.eq_of_padicLog_eq
    ((mem_ball_univ.1 (pow_mem_ball (l.2.trans_le p.cast_inv_le_one) m n) g).trans_lt l.2) ((a g).trans_lt l.2) ?_⟩
  rw [← zpow_natCast, padicLog_zpow_apply, (e g).2, Int.cast_natCast, mul_div_cancel₀ _ (norm_pos_iff.1 n1)]

variable {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)] {ι : V → Type} [∀ v, Fintype (ι v)]
  {φ : ∀ v, (K v)ˣ →ₜ* G} (hφ : Full φ)
include hφ

theorem exists_end (f : ∀ v, (K v)ˣ →ₜ* G) : ∃ (n : ℕ) (π : G →ₜ* G), n ≠ 0 ∧ ∀ v u, π (φ v u) = f v u ^ n := by
  obtain ⟨r, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
  have this i : ∃ L : G →ₜ* Multiplicative ℚ_[p], ∀ v u, (L (φ v u)).toAdd = (e (f v u)).toAdd i := hφ fun v =>
    .comp ⟨.mk' (fun g => ofAdd ((e g).toAdd i : ℚ_[p])) (by simp),
      continuous_ofAdd.comp (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_toAdd.comp e.continuous)))⟩ (f v)
  choose L hL using this
  have c i : Continuous fun g => (L i g).toAdd := (L i).continuous
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_pi c).continuousOn
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  obtain ⟨a, ca, ea⟩ : ∃ a : G → Fin r → ℤ_[p], Continuous a ∧ ∀ g i, (a g i : ℚ_[p]) = p ^ k * (L i g).toAdd :=
    ⟨fun g i => ⟨p ^ k * (L i g).toAdd, by
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
      exact inv_mul_le_one_of_le₀ (((norm_le_pi_norm _ i).trans (hB g trivial)).trans hk.le) (by positivity)⟩,
      continuous_pi fun i => (continuous_const.mul (c i)).subtype_mk _, fun _ _ => rfl⟩
  have add g h : a (g * h) = a g + a h := funext fun i => PadicInt.ext (by simp [ea, mul_add])
  refine ⟨p ^ k, ⟨.mk' (fun g => e.symm (ofAdd (a g))) (by simp [add]), e.symm.continuous.comp ca⟩, NeZero.ne _, fun v u => ?_⟩
  exact e.symm_apply_eq.2 (toAdd.injective (funext fun i => PadicInt.ext (by simp [ea, hL])))

theorem exists_end_at {v} (f : (K v)ˣ →ₜ* G) : ∃ (n : ℕ) (π : G →ₜ* G), n ≠ 0 ∧ (∀ u, π (φ v u) = f u ^ n) ∧ ∀ w ≠ v, ∀ u, π (φ w u) = 1 := by
  classical
  obtain ⟨n, π, n0, e⟩ := exists_end hφ (Pi.mulSingle v f)
  exact ⟨n, π, n0, by simp [e], fun w o => by simp [e, o]⟩

theorem exists_alg (v) : ∃ π : G →ₜ* G, π (φ v primeUnit₂) = 1 ∧ (∀ w ≠ v, ∀ u, π (φ w u) = 1) ∧
    ∀ δ : Chars (K v)ˣ C, ∃ (χ : Chars G C) (m : _), ∀ u : (K v)ˣ, ‖(u : K v)‖ = 1 → (δ u : C) * χ (π (φ v u)) = algebraMap _ C (mono m u) := by
  classical
  obtain ⟨-, ρ, e, e0, -, ρp, ρ1, ρu⟩ := exists_retr (K v)
  obtain ⟨n, π, n0, E, off⟩ := exists_end_at hφ ((φ v).comp ρ)
  refine ⟨π, by simp [E, ρp], off, fun δ => ?_⟩
  have lg u : HasLog p (ρ u : K v) := .of_norm (p := p) (ρ1 u)
  have ker (u : (K v)ˣ) (h : ‖(u : K v)‖ = 1) (k : π (φ v u) = 1) : P.padicLogarithm (u : K v) = 0 := by
    have k : φ v u = 1 := by simpa [E, ρu u h, n0, e0] using k
    suffices P.padicLogarithm (ρ u : K v) = 0 by simpa [ρu u h, (HasLog.of_norm (p := p) h).padicLog_zpow₂, e0]
    refine (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun l => ?_
    have c : Continuous fun u => P.padicLogarithm (ρ u : K v) := continuous_iff_continuousAt.2 fun u =>
      Tendsto.comp (g := P.padicLogarithm) (lg u).continuousAt_padicLog ((continuous_val ρ).tendsto u)
    obtain ⟨L, hL⟩ := hφ (Pi.mulSingle v ⟨.mk' (fun u => ofAdd (l (P.padicLogarithm (ρ u : K v)))) (by simp [(lg _).padicLog_mul (lg _)]),
      continuous_ofAdd.comp (l.continuous_of_finiteDimensional.comp c)⟩)
    have := hL v u
    rw [k, map_one, Pi.mulSingle_eq_same] at this; exact this.symm
  obtain ⟨O, hO⟩ : ∃ O : Subgroup (K v)ˣ, ∀ {u}, u ∈ O ↔ ‖(u : K v)‖ = 1 := ⟨((normHom (α := K v)).toMonoidHom.comp (Units.coeHom _)).ker, .rfl⟩
  have := ArtinSoluble.C.Rec.LF.proper p (K v)
  have : CompactSpace O := isCompact_iff_compactSpace.1 (show IsCompact (O : Set (K v)ˣ) by
    rw [show (O : Set (K v)ˣ) = Units.val ⁻¹' Metric.sphere 0 1 from Set.ext fun _ => hO.trans mem_sphere_zero_iff_norm.symm]
    exact Units.isEmbedding_val₀.isCompact_preimage' (isCompact_sphere ..) fun x h => ⟨.mk0 x (Metric.ne_of_mem_sphere h one_ne_zero), rfl⟩)
  let j : O →ₜ* (K v)ˣ := ⟨O.subtype, continuous_subtype_val⟩
  let f := (π.comp (φ v)).comp j
  have : CompactSpace f.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage f.continuous).isCompact
  let i : f.ker →ₜ* (K v)ˣ := j.comp ⟨f.ker.subtype, continuous_subtype_val⟩
  have inj : Injective i := Subtype.val_injective.comp Subtype.val_injective
  have : DiscreteTopology f.ker := discreteTopology_of_isOpen_singleton_one (isOpen_iff_mem_nhds.2 (by
    rintro _ rfl
    filter_upwards [((continuous_val i).tendsto' 1 1 rfl).eventually (eventually_norm_sub_lt _ (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)))] with u h
    exact inj (Units.ext (eq_of_norm_sub_le_zero ((HasLog.norm_padicLog_eq₂ h).ge.trans (norm_le_zero_iff.2 (ker _ (hO.1 u.1.2) u.2)))))))
  have : Finite f.ker := finite_of_compact_of_discrete
  let σ := emb C (K v).val
  have σi : Injective (σ.comp i) := (Units.map_injective (RingHom.injective _)).comp inj
  obtain ⟨g, hg⟩ := (isCyclic_of_injective_ringHom ((Units.coeHom _).comp i.toMonoidHom) (Units.val_injective.comp inj)).exists_generator
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  obtain ⟨m, -, hm⟩ := ((IsPrimitiveRoot.orderOf g).map_of_injective σi).eq_pow_of_mem_rootsOfUnity (ξ := δ.comp i g)
    (by rw [mem_rootsOfUnity, ← map_pow, pow_orderOf_eq_one, map_one])
  obtain ⟨ψ, hψ⟩ := exists_descend (φ := ⟨f.rangeRestrict, f.continuous.subtype_mk _⟩) f.rangeRestrict_surjective ((σ ^ m / δ).comp j) fun u h =>
    (Subgroup.zpowers_le (H := ((σ ^ m / δ).comp i).ker)).2 (show (σ ^ m / δ) (i g) = 1 by rwa [div_apply, Chars.pow_apply, div_eq_one]) (hg ⟨u, congrArg Subtype.val h⟩)
  have : IsFiniteZpModule p f.range := .subgroup _ (isCompact_range f.continuous).isClosed
  obtain ⟨χ, rfl, -⟩ := exists_extend_of_injective (φ := ⟨f.range.subtype, continuous_subtype_val⟩) Subtype.val_injective ψ
  refine ⟨χ, Pi.single (K v).val m, fun u h => ?_⟩
  rw [show χ (π (φ v u)) = (σ ^ m / δ) u from DFunLike.congr_fun hψ ⟨u, hO.2 h⟩, ← Units.val_mul, div_apply, mul_div_cancel]
  simp [mono, Pi.single_apply, σ]

theorem exists_int (δ : ∀ v, Chars (K v)ˣ C) : ∃ χ : Chars G C, ∀ v (σ : Emb p (K v)), ∃ k : ℤ, wt (twist (δ v) (φ v) χ) σ = k := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) C := .of_algebraMap_eq' rfl
  choose π _ off χ m e using exists_alg (C := C) hφ
  refine ⟨∏ v, (χ v (δ v)).comp (π v), fun v σ => ⟨_, (wt_eq_int_iff (k := m v (δ v)) ..).2 ?_ σ⟩⟩
  filter_upwards [((IsUltrametricDist.isOpen_sphere (0 : K v) one_ne_zero).preimage Units.continuous_val).mem_nhds (x := 1) (by simp)] with u h
  rw [twist_apply, Chars.prod_apply, Fintype.prod_eq_single v fun w o => by simp [off w v o.symm]]
  exact e _ _ u (mem_sphere_zero_iff_norm.1 h)

theorem exists_unr (x : ∀ v, ι v → Cˣ) {ε : ℝ} (h : 0 < ε) : ∃ ν ∈ ball C .univ ε,
    (∀ v (u : (K v)ˣ), ‖(u : K v)‖ = 1 → ν (φ v u) = 1) ∧ ∀ v i (j : ℤ), (x v i : C) * ν (φ v primeUnit₂) ≠ p ^ j := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  choose o ρ e e0 op ρp _ ρu using fun v => exists_retr (K v)
  have H {Γ : Type} [Group Γ] [TopologicalSpace Γ] (a b : Γ →ₜ* G) (e : ℤ) : ∃ c : Γ →ₜ* G, ∀ u, c u = a u ^ e / b u :=
    ⟨⟨.mk' (fun u => a u ^ e / b u) (by simp [mul_zpow, mul_div_mul_comm]), (a.continuous.zpow e).div' b.continuous⟩, fun _ => rfl⟩
  choose c hc using fun v => H (φ v) ((φ v).comp (ρ v)) (e v)
  obtain ⟨n, π, n0, E⟩ := exists_end hφ c
  simp only [hc] at E
  obtain ⟨L, hL⟩ := hφ o
  have ne v : φ v primeUnit₂ ≠ 1 := fun e => op v (by rw [← hL, e, map_one])
  obtain ⟨ν, m, k⟩ := exists_avoid (fun a : Σ v, ι v × ℤ => π (φ a.1 primeUnit₂)) (fun a => (p : C) ^ a.2.2 / (x a.1 a.2.1 : C))
    (fun a => by simp [E, ρp, n0, e0, ne]) h
  exact ⟨ν.comp π, comp_mem_ball (fun _ _ => Set.mem_univ _) m, fun v u h => by simp [E, ρu v u h],
    fun v i j e => k ⟨v, i, j⟩ (eq_div_of_mul_eq (Units.ne_zero _) ((mul_comm ..).trans e))⟩

theorem exists_disc {v} (δ : ι v → Chars (K v)ˣ C) (inj : Injective δ) (w : ∀ i j (σ : Emb p (K v)), wt (δ i) σ = wt (δ j) σ)
    (gen : ∀ i (j : ℤ), (δ i primeUnit₂ : C) ≠ p ^ j) : ∃ (π : G →ₜ* G × G) (ϖ : C), Disc δ (π.comp (φ v)) ϖ ∧ (∀ w ≠ v, ∀ u, π (φ w u) = 1) ∧
      ∀ ε > 0, ∀ᶠ ψ in tiny G C, ∃ ξ ∈ ball C .univ ε, ∀ u, ξ (π (φ v u)) = ψ (φ v u) := by
  classical
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨π₁, πp, off, a⟩ := exists_alg (C := C) hφ v
  choose χ m e using fun i => a (δ i)
  obtain ⟨ϖ, ϖ0, ϖ1, mem⟩ : ∃ ϖ : C, ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧ ∀ i, χ i ∈ ball C .univ ‖ϖ‖ := by
    choose r r0 r1 m using fun i => exists_ball (χ i)
    have p0 := ArtinSoluble.C.Rec.LF.p_ne p C
    obtain ⟨n, n0, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i =>
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r0 i).le (r1 i)).eventually_le_const (norm_pos_iff.2 p0))).exists
    obtain ⟨ϖ, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : C) n0
    have p1 := ArtinSoluble.C.Rec.LF.norm_p_lt p C
    simp only [← e, norm_pow] at p0 p1 h
    exact ⟨ϖ, ne_zero_pow n0.ne' p0, (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0.ne').1 p1,
      fun i => ball_mono (le_of_pow_le_pow_left₀ n0.ne' (norm_nonneg _) (h i)) (m i)⟩
  choose t t0 ht using fun i => exists_gap p (Units.ne_zero _) (gen i)
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => eventually_pow_mem_ball p C (.univ : Set (G × G)) ϖ1 (div_pos (half_pos (t0 i)) (δ i primeUnit₂).norm_pos)).exists
  obtain ⟨n, π₂, n0, E, off'⟩ := exists_end_at hφ (φ v)
  obtain ⟨π, hπ⟩ : ∃ π : G →ₜ* G × G, ∀ g, π g = (π₁ g, π₂ g ^ p ^ k) := ⟨π₁.prod (.comp ⟨powMonoidHom (p ^ k), continuous_pow _⟩ π₂), fun _ => rfl⟩
  obtain ⟨N, N0, hN⟩ : ∃ N ≠ 0, ∀ u, (π (φ v u)).2 = φ v u ^ N := ⟨n * p ^ k, mul_ne_zero n0 (NeZero.ne _), by simp [hπ, E, pow_mul]⟩
  refine ⟨π, ϖ, ⟨ϖ0, ϖ1, fun l => ?_, inj, w, fun i => ?_, fun i => ⟨(χ i).comp (.fst G G), comp_mem_ball (fun _ _ => Set.mem_univ _) (mem i), m i, by simpa [hπ] using e i⟩⟩,
    fun w o u => by simp [hπ, off w o, off' w o], fun ε h => (tiny_root N0 h).mono fun ψ ⟨ξ, m, e⟩ =>
      ⟨ξ.comp (.snd G G), comp_mem_ball (fun _ _ => Set.mem_univ _) m, by simp [hN, ← e]⟩⟩
  · obtain ⟨L, hL⟩ := hφ (Pi.mulSingle v (l ()))
    refine ⟨.comp ⟨(AddMonoidHom.mulLeft (N : ℚ_[p])⁻¹).toMultiplicative, continuous_const_mul (N : ℚ_[p])⁻¹⟩ (L.comp (.snd G G)), fun _ u => ?_⟩
    change (N : ℚ_[p])⁻¹ * (L (π (φ v u)).2).toAdd = (l () u).toAdd
    simp [hN, hL, N0]
  have fam := isFam_twist (affinoid_ball (C := C) ϖ1) (δ i) (π.comp (φ v))
  refine ⟨fam, fun j => ?_⟩
  have d0 := sub_ne_zero.2 (gen i j)
  have le ξ (m : ξ ∈ ball C .univ ‖ϖ‖) : ‖((δ i primeUnit₂ : C) - p ^ j)⁻¹ * ((twist (δ i) (π.comp (φ v)) ξ primeUnit₂ : C) - p ^ j) - 1‖ ≤ 1 / 2 := by
    have := mem_ball_univ.1 (hk i ξ m) (1, π₂ (φ v primeUnit₂))
    rw [Chars.pow_apply, ← map_pow, Prod.pow_mk, one_pow, ← πp, ← hπ, le_div_iff₀' (Units.norm_pos _), ← norm_mul, mul_sub_one] at this
    rw [inv_mul_eq_div, div_sub_one d0, sub_sub_sub_cancel_right, norm_div, div_le_iff₀ (norm_pos_iff.2 d0)]
    exact this.trans (by linarith [ht i j])
  refine ⟨_, (((UnifLim.const _).mul fam.bdd ((fam.hol primeUnit₂).sub (.const _))).inverse fam.bdd (by norm_num) (by norm_num) le).mul fam.bdd
    (.const ((δ i primeUnit₂ : C) - p ^ j)⁻¹), fun ξ m => ?_⟩
  rw [mul_assoc, map_zpow₀, map_natCast]
  exact Ring.inverse_mul_cancel _ (Ne.isUnit fun e => by have := le ξ m; rw [e] at this; norm_num at this)

end ArtinSoluble.L.Blk.Red
