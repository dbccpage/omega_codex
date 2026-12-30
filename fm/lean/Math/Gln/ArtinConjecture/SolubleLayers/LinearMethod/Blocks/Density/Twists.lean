import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.TameFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HolomorphicPolynomials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Dens
open Chars Classical
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C G ι : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C] [CharZero C]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] {φ : Kˣ →ₜ* G} {r : Rad C}

theorem norm_recip_eq_one {w : weil K} : ‖(recip w : K)‖ = 1 ↔ deg w.1 = 0 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne', norm_recip,
    zpow_eq_one_iff_right₀ (by positivity) (by simpa using hp.out.ne_one), neg_eq_zero]

theorem hom_ext {M : Type} [Field M] {Φ : weil K} (hΦ : IsFrob Φ) (f g : Kˣ →* M) (a : ∀ u : Kˣ, ‖(u : K)‖ = 1 → f u = g u)
    (b : f (recip Φ) = g (recip Φ)) (u) : f u = g u := by
  obtain ⟨w, rfl⟩ := recip_surjective u
  obtain ⟨k, e⟩ := hΦ.2 w
  have : deg (Φ.1 ^ k) = k * deg Φ.1 := by simp [deg]
  rw [← inv_mul_cancel_right w (Φ ^ k), map_mul recip, map_mul f, map_mul g, a _ (norm_recip_eq_one.2 (by simp [e, this, mul_comm]))]
  simp only [map_zpow, b]

variable (φ) in
def lw (σ : Emb p K) (χ : Chars G C) : C := wt (pull φ χ) σ

section
variable (σ : Emb p K) (χ ψ : Chars G C)
@[simp] theorem characterWeight_mul : lw φ σ (χ * ψ) = lw φ σ χ + lw φ σ ψ := by simp only [lw, map_mul, wt_mul]
@[simp] theorem lw_div_eq_sub : lw φ σ (χ / ψ) = lw φ σ χ - lw φ σ ψ := by simp only [lw, map_div, wt_div]
@[simp] theorem characterWeight_pow (n : ℕ) : lw φ σ (χ ^ n) = n * lw φ σ χ := by simp only [lw, map_pow, wt_pow]
@[simp] theorem lw_zpow_eq_mul (n : ℤ) : lw φ σ (χ ^ n) = n * lw φ σ χ := by simp only [lw, map_zpow, wt_zpow]
theorem wt_twist (η : Kˣ →ₜ* Cˣ) : wt (twist η φ χ) σ = wt η σ + lw φ σ χ := by
  rw [lw, ← wt_mul, show twist η φ χ = η * pull φ χ from ext_val fun _ => rfl]
variable (φ r) in
theorem isVectorFunctionOver_characterWeight : IsVectorFunctionOver (hol G r) (lw φ σ) := .of_mem ((hol_wt (C := C) σ).comp φ _ (affinoid_ball r.2.lt))
end

theorem exists_lift (h : Full fun _ : Unit => φ) (κ : Kˣ →* K) (hc : Continuous κ) (n : ∀ u, ‖κ u‖ = 1) (σ : Emb p K) :
    ∃ χ : Chars G C, ∀ᶠ N in dv, ∀ u, (χ (φ u) : C) ^ N = algebraMap _ C (σ (κ u)) ^ N := by
  let j : K →+* C := (algebraMap _ C).comp σ.toRingHom
  have cj : Continuous j := (continuous_algebraMap _ C).comp (LocalCharacterWeights.continuous_emb σ)
  have lg (u) : HasLog p (κ u) := .of_norm p (n u)
  let b := Module.finBasis ℚ_[p] K
  choose L hL using fun i => h fun _ => ⟨.mk' (fun u => .ofAdd (b.coord i (P.padicLogarithm (κ u)))) fun u v => by simp [(lg u).padicLog_mul (lg v)],
    continuous_ofAdd.comp ((b.coord i).continuous_of_finiteDimensional.comp
      (continuous_iff_continuousAt.2 fun u => (lg u).continuousAt_padicLog.comp hc.continuousAt))⟩
  obtain ⟨χ, e⟩ := Chars.exists_char_padicLog_eq (p := p) (l := fun g => j (∑ i, (L i g).toAdd • b i))
    (cj.comp (continuous_finsetSum _ fun i _ => (continuous_toAdd.comp (L i).continuous).smul continuous_const))
    (by simp [add_smul, Finset.sum_add_distrib])
  obtain ⟨θ, hθ⟩ : ∃ θ : Chars Kˣ C, ∀ u, (θ u : C) = χ (φ u) / j (κ u) :=
    ⟨χ.comp φ / ofHom (j.toMonoidHom.comp κ) (cj.comp hc), fun u => by rw [Chars.div_apply, Units.val_div_eq_div_val]; rfl⟩
  have z (u) : P.padicLogarithm (θ u : C) = 0 := by
    rw [hθ, (HasLog.of_compact p χ _).padicLog_div ((lg u).map j cj), (e _).1, (lg u).padicLog_map j cj, sub_eq_zero]
    simp only [hL _ ()]; exact congrArg j (b.sum_repr _)
  obtain ⟨Φ, hΦ⟩ := exists_isFrob K
  let U := ((recip (K := K)).comp ofI).toMonoidHom.range
  have : CompactSpace U := isCompact_iff_compactSpace.1 (isCompact_range ((recip (K := K)).comp ofI).continuous)
  have o := isOfFinOrder_of_padicLog_eq_zero p (G := U) (χ := θ.comp ⟨U.subtype, continuous_subtype_val⟩) fun _ => z _
  have o' := (HasLog.padicLog_eq_zero_iff (p := p) (by rw [hθ, div_eq_mul_inv]; exact (HasLog.of_compact p χ _).mul ((lg _).map j cj).inv)).1 (z (recip Φ))
  use χ
  filter_upwards [eventually_dv_dvd o.orderOf_pos, eventually_dv_dvd o'.orderOf_pos] with N a a' u
  have : (θ u : C) ^ N = 1 := hom_ext hΦ ((Units.coeHom C).comp θ.toMonoidHom ^ N) 1 (fun u h => by
    obtain ⟨w, rfl⟩ := recip_surjective u
    have := congr(($(orderOf_dvd_iff_pow_eq_one.1 a) ⟨recip w, ⟨w.1, w.2, norm_recip_eq_one.1 h⟩, rfl⟩ : C))
    rw [Chars.pow_apply] at this; exact this) (orderOf_dvd_iff_pow_eq_one.1 a') u
  rw [hθ, div_pow] at this
  exact eq_of_div_eq_one this

variable (φ r) in
structure Data where
  M : ℕ
  pos : 0 < M
  x : Emb p K → Chars G C
  α : Chars G C
  β : Kˣ → C
  mem : ∀ σ, x σ ∈ bl G r
  eq : ∀ σ u, (x σ (φ u) : C) = algebraMap _ C (σ u) ^ M * β u
  unr : ∀ u : Kˣ, ‖(u : K)‖ = 1 → β u = 1 ∧ (α (φ u) : C) = 1
  inj : ∀ u : Kˣ, ‖(u : K)‖ ≠ 1 → Function.Injective fun j : ℕ => (α (φ u) : C) ^ j

theorem nonempty_data (h : Full fun _ : Unit => φ) (r : Rad C) : Nonempty (Data φ r) := by
  have f0 := Module.finrank_pos (R := ℚ_[p]) (M := K)
  choose o ho using show ∀ u : Kˣ, ∃ k : ℤ, (p : ℝ) ^ k = ‖(u : K)‖ ^ Module.finrank ℚ_[p] K from
    recip_surjective.forall.2 fun w => ⟨_, (norm_recip w).symm⟩
  generalize Module.finrank ℚ_[p] K = f at *
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have inj := zpow_right_injective₀ p0 (by simpa using hp.out.ne_one)
  have o0 (u) : o u = 0 ↔ ‖(u : K)‖ = 1 := by rw [← inj.eq_iff, ho, zpow_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) f0.ne']
  have om (u v) : o (u * v) = o u + o v := inj (by simp only [zpow_add₀ p0.ne', ho, Units.val_mul, norm_mul, mul_pow])
  have ch (a : K) (a0 : a ≠ 0) : ∃ κ : Kˣ →* K, Continuous κ ∧ ∀ u, κ u = a ^ o u :=
    ⟨⟨⟨fun u => a ^ o u, by simp [(o0 1).2]⟩, by simp [om, zpow_add₀ a0]⟩, IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun u =>
      ⟨_, (IsUltrametricDist.isOpen_sphere (0 : K) u.norm_pos.ne').preimage Units.continuous_val, mem_sphere_zero_iff_norm.2 rfl,
        fun v h => congrArg (a ^ ·) (inj (by simp only [ho, mem_sphere_zero_iff_norm.1 (Set.mem_preimage.1 h)]))⟩), fun _ => rfl⟩
  obtain ⟨κ, c, e⟩ := ch p (Nat.cast_ne_zero.2 hp.out.ne_zero)
  obtain ⟨κ', c', e'⟩ := ch (p + 1) (Nat.cast_add_one_ne_zero p)
  choose x hx using exists_lift (C := C) h (Units.coeHom K ^ f * κ) ((Units.continuous_val.pow f).mul c) fun u => by
    show ‖(u : K) ^ f * κ u‖ = 1
    rw [norm_mul, norm_pow, ← ho, e, norm_zpow, Pow.norm_p, ← mul_zpow, mul_inv_cancel₀ p0.ne', one_zpow]
  obtain ⟨α, hα⟩ := exists_lift (C := C) h κ' c' (fun u => by
    rw [e', norm_zpow, Pow.norm_of_sub_one (by rw [add_sub_cancel_right, Pow.norm_p]; exact Pow.inv_p_lt p), one_zpow]) K.val
  obtain ⟨N, N0, hα, hx⟩ := (((eventually_gt_atTop 0).filter_mono divisibleFilter_le_atTop).and (hα.and (eventually_all.2 fun σ => (eventually_pow_mem_characterBall (x σ) r).and (hx σ)))).exists
  replace hα (u) : ((α ^ N) (φ u) : C) = ((p + 1) ^ (o u * N) : ℚ) := by
    rw [Chars.pow_apply, Units.val_pow_eq_pow_val, hα, e', map_zpow₀]; simp [zpow_mul]
  refine ⟨f * N, by positivity, (x · ^ N), α ^ N, fun u => ((p : C) ^ o u) ^ N, fun σ => (hx σ).1, fun σ u => by simp [(hx σ).2, e, mul_pow, pow_mul],
    fun u k => by rw [hα]; simp [(o0 u).2 k], fun u k a b e => ?_⟩
  simp only [hα, ← Rat.cast_pow, Rat.cast_inj] at e
  exact pow_right_injective₀ (by positivity) (mt (zpow_eq_one_iff_right₀ (by positivity) (by simpa using hp.out.ne_zero)).1
    (mul_ne_zero (mt (o0 u).1 k) (by positivity))) e

namespace Data
variable (D : Data φ r)

theorem near_one : ∀ᶠ u : Kˣ in 𝓝 1, ‖(u : K)‖ = 1 :=
  Eventually.mono (((IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).preimage Units.continuous_val).mem_nhds (by simp))
    fun _ => mem_sphere_zero_iff_norm.1

@[simp] theorem lw_unramifiedTwist_eq_zero (σ : Emb p K) : lw φ σ D.α = 0 := wt_of_unramified (fun u h => Units.ext (D.unr u h).2) σ
@[simp] theorem lw_weightTwist_eq_ite (σ τ : Emb p K) : lw φ σ (D.x τ) = (if σ = τ then D.M else 0 : ℕ) := by
  rw [lw, wt_congr (δ := pull φ (D.x τ)) (δ' := ⇑(LocalCharacterWeights.char C τ ^ D.M)) (near_one.mono fun u h => Units.ext ((D.eq τ u).trans (by simp [D.unr u h]))), wt_pow, wt_char]
  simp

include D in
theorem dense {t : C} (t0 : t ≠ 0) (N : Emb p K → ℕ) : GermDense {η : Chars G C | ∀ σ, ∃ k ≥ N σ, lw φ σ η = t * k} := by
  choose c _ e using exists_logForm_wt (p := p) (K := K) C univ_mem
  have k (σ) (η : Chars G C) : logForm (t⁻¹ • (c σ).mapDomain φ) η = t⁻¹ * lw φ σ η := by
    rw [logForm_eq, map_smul, ← logForm_eq, ← logForm_comp, ← e]; rfl
  refine (GermDense.positive (c := fun σ => t⁻¹ • (c σ).mapDomain φ) (Fintype.linearIndependent_iff.2 fun g h σ => ?_) (Finset.univ.sup N)).mono
    fun η h σ => (h σ).imp fun n h => ⟨(Finset.le_sup (Finset.mem_univ σ)).trans h.1, by rw [← h.2, k, mul_inv_cancel_left₀ t0]⟩
  simpa [k, t0, D.pos.ne'] using congrFun h (D.x σ)

theorem alg (hr : r.1 < (p : ℝ)⁻¹) {η} (m : η ∈ bl G r) {k : Emb p K → ℕ} (h : ∀ σ, lw φ σ η = D.M * k σ) {u : Kˣ} (hu : ‖(u : K)‖ = 1) :
    (η (φ u) : C) = ∏ σ : Emb p K, algebraMap _ C (σ u) ^ (D.M * k σ) := by
  have m' : ∏ σ, D.x σ ^ k σ ∈ bl G r := prod_mem fun σ _ => pow_mem (D.mem σ) _
  refine (HasLog.eq_of_algebraLog_eq ((mem_ball_univ.1 m _).trans_lt hr) ((mem_ball_univ.1 m' (φ u)).trans_lt hr) ?_).trans (by simp [D.eq, D.unr u hu, pow_mul])
  refine (alog_eq_sum_padicLog_smul_wt p (pull φ η) hu).trans (.trans (Finset.sum_congr rfl fun σ _ => congrArg _ ?_) (alog_eq_sum_padicLog_smul_wt p (pull φ (∏ σ, D.x σ ^ k σ)) hu).symm)
  rw [map_prod, wt_prod]
  show lw φ σ η = ∑ τ, lw φ σ (D.x τ ^ k τ)
  simp [h, mul_comm]

end Data
end ArtinSoluble.L.Blk.Dens
