import Gln.GaussianModel.AllRanks.Variety.Sections
import Gln.GaussianModel.AllRanks.Variety.LimitDimensions
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Corank

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F I E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E]

section
variable {U : Ultrafilter I} {κ : I → ℕ} {A : I → Set F} {v : ℝ}

variable (K U κ) in
def IsStable (A : I → Set F) (v : ℝ) : Prop := ∀ Λ > 0, Tendsto (fun i => excess K (κ i * Λ) (A i) ∅) U (𝓝 (min 1 (v / Λ)))

theorem IsStable.dimLe (h : IsStable K U κ A v) : DimLe K U κ A (fun _ => ∅) v := fun Λ p _ q =>
  ((h Λ p).const_mul Λ).eventually_le_const (lt_add_of_le_of_pos ((le_div_iff₀' p).1 (min_le_right ..)) q)

variable [Countable I]

theorem IsStable.Rk_of [GaussianFoundations.Unbounded (U : Filter I)] (h : IsStable K U κ A v) (p : ∀ i, 0 < κ i) (f : ∀ i, (A i).Finite) :
    Rk (Ambient.of K U κ A) ⊥ = .ofReal v := by
  rw [← Ambient.of_empty]
  refine (Ambient.Rk_of_le h.dimLe).antisymm (not_lt.1 fun l => ?_)
  obtain ⟨r, z, l, k⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  obtain ⟨k, q⟩ := ENNReal.ofReal_lt_ofReal_iff'.1 k
  have := le_of_tendsto ((h v q).const_mul v) (Ambient.dimLe_of_Rk p f (by simp) h.dimLe z l.le v q _ (half_pos (sub_pos.2 k)))
  rw [div_self q.ne', min_self] at this; linarith

theorem move_mk (J) (s : I → F) : move J (UltraPower.mk U s) = .mk U fun i => move J (s i) :=
  (map_move J (UltraPower.mk U) (fun g s => (UltraPower.smul_mk U g s).symm) s).symm.trans
    (congrArg _ (funext fun i => map_move J (fun s : I → F => s i) (fun _ _ => rfl) s))

theorem ev_mk (s : I → F) : ev (UltraPower.mk U s) = .mk U fun i => ev (s i) := move_mk _ s

theorem oddEmbedding_mk (s : I → F) : od (UltraPower.mk U s) = .mk U fun i => od (s i) := move_mk _ s

theorem emb_mk (a : I → K) : emb _ (UltraPower F U) (UltraPower.mk U a) = .mk U fun i => emb K F (a i) := UltraPower.map_mk ..

instance [Serves K F] : Serves (UltraPower K U) (UltraPower F U) := ⟨fun g T x c f => by
  choose z e using fun n => UltraPower.mk_surjective U (x n)
  choose θ u l h using fun i => Serves.out (K := K) g T (z · i) c f
  refine ⟨.mk U θ, (Pi.isUnit_iff.2 u).map _, UltraPower.lies_mk U l, fun n => ?_⟩
  simp only [coe_toNHom, ← e, emb_mk, UltraPower.smul_mk, ← map_mul]; exact congrArg _ (funext (h · n))⟩

end

instance : GaussianFoundations.Unbounded (iteratedPairUltrafilter : Filter (ℕ × ℕ)) := .of_tendsto tendsto_fst_pairFilter

theorem tendsto_inv_nat : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop

namespace Pads

variable (X : Pads K E) {D D' : Val E → ℝ} {t ε : ℝ} {s s' : X.Lim}

theorem space_eq (D) : X.space D = Ambient.of K _ _ fun q => od '' X.pad D q.2 := (Ambient.saturated_lim _).closure_eq

theorem space_mono (h : ∀ G, D G ≤ D' G) : X.space D ≤ X.space D' :=
  Rk.closure_mono (Ambient.lim_mono fun _ => Submodule.span_mono (image_mono (image_mono (X.pad_mono h))))

theorem Γ_mono : Monotone X.Γ := fun _ _ h => iInf₂_mono fun _ _ => X.space_mono fun G => add_le_add (h G) le_rfl

theorem space_le_Γ (D) : X.space D ≤ X.Γ D := le_iInf₂ fun _ p => X.space_mono fun G => le_add_of_nonneg_right (mul_nonneg p.le (X.H_nonneg G))

theorem Γ_le_space (p : 0 < t) (h : ∀ G, D G + t * X.H G ≤ D' G) : X.Γ D ≤ X.space D' := iInf₂_le_of_le t p (X.space_mono h)

theorem saturated_bot : Saturated (⊥ : Submodule (Values K)ᵐᵒᵖ X.Amb) := Ambient.saturated_bot

theorem saturated_Γ (D) : Saturated (X.Γ D) := .iInf fun _ => .iInf fun _ => Rk.closed_closure _

theorem le_Γ {Z} (h : ∃ᶠ t : ℝ in 𝓝[>] 0, Z ≤ X.Γ (D + t • X.H)) : Z ≤ X.Γ D := le_iInf₂ fun _ p =>
  let ⟨t, l, m⟩ := (h.and_eventually (Ioo_mem_nhdsGT p)).exists
  l.trans (X.Γ_le_space (sub_pos.2 m.2) fun G => by dsimp; linarith)

abbrev act (s : X.Lim) : X.Amb →ₗ[(Values K)ᵐᵒᵖ] X.Amb := DistribSMul.toLinearMap _ _ s

theorem mk_smul (s : ℕ → X.F) (z) : UltraPower.mk late s • (Ambient.mk K _ _ z : X.Amb) = Ambient.mk K _ _ fun q => ev (ev (s q.1)) * z q :=
  show UltraPower.reindex _ tendsto_fst_pairFilter (ev (UltraPower.mk late s)) • (_ : X.Amb) = _ by rw [ev_mk, UltraPower.reindex_mk, Ambient.mk_smul]

theorem map_space (s : ℕ → X.F) (D) : (X.space D).map (X.act (.mk late s)) = Ambient.of K _ _ fun q => tens {s q.1} (X.pad D q.2) := by
  have e (s : X.F) (A) : span Kᵐᵒᵖ (ev '' tens {s} A) = (span Kᵐᵒᵖ (ev '' (od '' A))).map (lmul K (ev (ev s))) := by
    simp [Submodule.map_span, tens_eq, image_image]
  simp only [space_eq, Ambient.of, e]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩; exact ⟨_, fun q => Submodule.mem_map_of_mem (m q), (X.mk_smul s z).symm⟩
  · rintro _ ⟨w, m, rfl⟩; choose z m e using m; exact ⟨_, ⟨z, m, rfl⟩, (X.mk_smul s z).trans (congrArg _ (funext e))⟩

theorem mk_mem {s : ℕ → X.F} (h : Tendsto (fun n => {s n}) late (X.sections D)) : UltraPower.mk late s ∈ X.𝒜 D := fun D' ξ m => by
  refine (Submodule.mem_iInf _).2 fun t => (Submodule.mem_iInf _).2 fun p => ?_
  refine X.space_mono (D := D + (D' + (t / 2) • X.H) + (t / 2) • X.H) (fun G => by dsimp; linarith) ?_
  have := Submodule.mem_map_of_mem (f := X.act (.mk late s)) (X.Γ_le_space (D' := D' + (t / 2) • X.H) (half_pos p) (fun _ => le_rfl) m)
  rw [map_space] at this
  rw [space_eq]
  refine Ambient.of_le_of (fun ε q => ?_) this
  rw [eventually_pair_iff_eventually_eventually]; exact h.eventually (X.eventually_excess D (D' + (t / 2) • X.H) (half_pos p) q)

theorem 𝒜_mono : Monotone X.𝒜 := fun _ _ l _ h D ξ m => X.Γ_mono (add_le_add l le_rfl) (h D ξ m)

theorem mul_mem (h : s ∈ X.𝒜 D) (k : s' ∈ X.𝒜 D') : s * s' ∈ X.𝒜 (D + D') := fun _ ξ m => by rw [mul_smul, add_assoc]; exact h _ _ (k _ ξ m)

theorem const_mem (a : UltraPower K late) : emb _ X.Lim a ∈ X.𝒜 0 := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late a
  exact emb_mk (F := X.F) (U := late) a ▸ X.mk_mem fun U h => mem_map.2 <| univ_mem' fun n => X.one_mem_sections (X.eventually_span h) 1 _ (by simp)
    (by simpa [← singleton_one, Submodule.mem_span_singleton] using ⟨a n, rfl⟩)

theorem unit_eq (φ : E) : X.unit φ = UltraPower.diag late (X.x φ) := rfl

theorem unit_mem {φ : E} (h : ∀ G : Val E, G φ ≤ D G) : X.unit φ ∈ X.𝒜 D := X.mk_mem fun _ m => mem_map.2 <| univ_mem' fun _ => X.x_mem_sections h m

theorem commute_unit (φ : E) (s : X.Lim) : Commute (X.unit φ) s := (Apart.of_fixed fun g => by rw [unit_eq, ← map_smul, X.smul_x]).commute

theorem algebraMap_mem {k : Type*} [Field k] [Algebra k K] (a : k) : algebraMap k X.Lim a ∈ X.𝒜 0 := by
  convert X.const_mem (UltraPower.diag late (algebraMap k K a)) using 1; exact (UltraPower.map_diag (emb K X.F) _).symm

theorem algebraMap_smul {k : Type*} [Field k] [Algebra k K] (a : k) (ξ : X.Amb) : algebraMap k X.Lim a • ξ = op (algebraMap k (Values K) a) • ξ := by
  obtain ⟨z, rfl⟩ := Ambient.mk_surjective K _ _ ξ
  have e : ev (algebraMap k X.F a) = algebraMap k X.F a := by
    obtain ⟨g, h⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even (algebraMap k X.F a)
    obtain ⟨θ, u, -, e⟩ := OpField.swaps g ∅ (fun _ => algebraMap k X.F a) countable_empty (by simp)
    exact h.trans (u.mul_left_injective ((e 0).symm.trans (Algebra.commutes a θ).symm))
  refine (X.mk_smul (fun _ => algebraMap k X.F a) z).trans (.trans ?_ (Ambient.op_smul (fun _ => algebraMap k K a) z).symm)
  simp only [e, Algebra.commutes]; rfl

theorem tendsto_Rk (f : Rk (X.Γ (D + X.H)) ⊥ ≠ ∞) : Tendsto (fun t : ℝ => Rk (X.Γ (D + t • X.H)) (X.Γ D)) (𝓝[>] 0) (𝓝 0) := by
  have m {s t : ℝ} (l : s ≤ t) : X.Γ (D + s • X.H) ≤ X.Γ (D + t • X.H) := X.Γ_mono fun G => by dsimp; nlinarith [X.H_nonneg G]
  have fin : Rk (X.Γ (D + X.H)) (X.Γ D) ≠ ∞ := ne_top_of_le_ne_top f (Rk.anti_right bot_le)
  have h := (Rk.anti_right <| X.le_Γ (D := D) <| Eventually.frequently <| eventually_mem_nhdsWithin.mono fun t p =>
    let ⟨n, l⟩ := exists_nat_one_div_lt p; iInf_le_of_le n (m l.le)).trans
      (Global.rk_iInf (Y := fun n : ℕ => X.Γ (D + (1 / (n + 1) : ℝ) • X.H)) (fun _ => X.saturated_Γ _) (fun _ _ l => m (by gcongr)) (X.Γ (D + X.H)))
  refine ENNReal.tendsto_nhds_zero.2 fun ε p => ?_
  obtain ⟨n, l⟩ := lt_iSup_iff.1 ((ENNReal.lt_add_right fin p.ne').trans_le ((add_le_add h le_rfl).trans_eq (ENNReal.iSup_add _)))
  filter_upwards [Ioc_mem_nhdsGT (Nat.one_div_pos_of_nat (n := n))] with t i
  rw [← Rk.add_of_le (Y := X.Γ (D + (1 / (n + 1) : ℝ) • X.H)) (Z := X.Γ D) ((m (t := 1) (by simp [inv_le_one_iff₀])).trans (by simp))
    (le_trans (by simp) (m Nat.one_div_pos_of_nat.le))] at l
  exact (Rk.mono_left (m i.2)).trans (lt_of_add_lt_add_left l).le

namespace Axioms

variable {X} (h : X.Axioms)
include h

theorem dimLe (D) : ∃ r, DimLe K iteratedPairUltrafilter (X.κ ·.2) (fun q => od '' X.pad D q.2) (fun _ => ∅) r := by
  obtain ⟨n, p, s⟩ := X.exists_pad_subset D
  obtain ⟨v, -, k⟩ := h.stable n (by simpa)
  refine ⟨v, fun Λ q ε e => (tendsto_snd_pairFilter.eventually (IsStable.dimLe k Λ q ε e)).mono fun i => le_trans (mul_le_mul_of_nonneg_left ?_ q.le)⟩
  simpa using (excess_image_oddEmbedding (K := K) (X.finite_pad D i.2) finite_empty).trans_le (excess_mono le_rfl (s _) subset_rfl)

theorem fg_space (D) : (X.space D).FG := X.space_eq D ▸ Ambient.fg_of (fun _ => (X.finite_pad ..).image _) (h.dimLe D).choose_spec

theorem fg_Γ (D) : (X.Γ D).FG :=
  inf_eq_right.2 (X.Γ_le_space one_pos fun _ => le_rfl) ▸ (X.saturated_Γ D).fg_inf (h.fg_space fun G => D G + 1 * X.H G)

theorem Rk_Γ (D) : Rk (X.Γ D) ⊥ = .ofReal (X.vol D) := (ENNReal.ofReal_toReal (Rk_ne_top (h.fg_Γ D) _)).symm

theorem tendsto_Rk (D) : Tendsto (fun t : ℝ => Rk (X.Γ (D + t • X.H)) (X.Γ D)) (𝓝[>] 0) (𝓝 0) := X.tendsto_Rk (Rk_ne_top (h.fg_Γ _) _)

theorem tendsto_vol (D) : Tendsto (fun t : ℝ => X.vol (D + t • X.H)) (𝓝[>] 0) (𝓝 (X.vol D)) := by
  refine (ENNReal.tendsto_toReal (Rk_ne_top (h.fg_Γ D) _)).comp (.congr' ?_ (zero_add (Rk (X.Γ D) ⊥) ▸ (h.tendsto_Rk D).add_const (Rk (X.Γ D) ⊥)))
  exact eventually_mem_nhdsWithin.mono fun t p => Rk.add_of_le (X.Γ_mono fun G => le_add_of_nonneg_right (mul_nonneg (le_of_lt p) (X.H_nonneg G))) bot_le

theorem eventually_excess {s : ℕ → X.F} (l : Rk ((X.space D).map (X.act (.mk late s))) (X.space D') < .ofReal ε) :
    ∀ᶠ n in late, ∀ᶠ i in late, excess K (X.κ i) (tens {s n} (X.pad D i)) (od '' X.pad D' i) ≤ ε := by
  obtain ⟨r, z, l, k⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  obtain ⟨c, d⟩ := h.dimLe D
  rw [map_space, space_eq] at l
  refine (eventually_pair_iff_eventually_eventually.1 <| Ambient.dimLe_of_Rk (c := c) (fun _ => X.κ_pos _) (fun _ => finite_tens (by simp) (X.finite_pad ..))
    (fun _ => (X.finite_pad ..).image _) (fun Λ q ε e => (d Λ q ε e).mono fun i => le_trans (mul_le_mul_of_nonneg_left ?_ q.le)) z l.le 1 one_pos _
      (sub_pos.2 (ENNReal.ofReal_lt_ofReal_iff'.1 k).1)).mono fun n => by simp
  simpa [tens_eq, image_image] using excess_lmul (K := K) (ev (s i.1)) (od '' X.pad D i.2) ∅

theorem mk_mem_iff {s : ℕ → X.F} : UltraPower.mk late s ∈ X.𝒜 D ↔ Tendsto (fun n => {s n}) late (X.sections D) := by
  refine ⟨fun m => X.tendsto_sections.2 ⟨by simp, fun t p ε q => h.eventually_excess ((Rk.eq_zero ?_).trans_lt (by simpa))⟩, X.mk_mem⟩
  rintro _ ⟨ξ, i, rfl⟩
  exact X.Γ_le_space p (fun G => by dsimp; linarith) (m _ ξ (X.space_le_Γ _ i))

theorem copy_mem (g : 𝔖) (m : s ∈ X.𝒜 D) : g • s ∈ X.𝒜 D := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  rw [UltraPower.smul_mk]
  exact X.mk_mem fun U i => ((h.mk_mem_iff.1 m).eventually (X.eventually_span i)).mono fun n k => k g⁻¹ _ (by simp) (by simp)

theorem move_mem (J) (m : s ∈ X.𝒜 D) : move J s ∈ X.𝒜 D := let ⟨g, e⟩ := exists_move_eq J s; e ▸ h.copy_mem g m

theorem Rk_map_le (u : IsUnit s) (m : s ∈ X.𝒜 D') (D) : Rk (X.Γ D) ((X.Γ D).map (X.act s)) ≤ Rk (X.Γ (D + D')) (X.Γ D) := by
  have := Rk.swap (bot_le (a := X.Γ D)) (bot_le (a := (X.Γ D).map (X.act s)))
  rw [Rk.map_bot, LinearMap.ker_eq_bot.2 u.smul_bijective.1, ENNReal.add_left_inj (Rk_ne_top (h.fg_Γ D) _)] at this
  exact this.trans_le (Rk.mono_left (Submodule.map_le_iff_le_comap.2 (add_comm D D' ▸ m D)))

end Axioms

end Pads

end Grand.Variety
