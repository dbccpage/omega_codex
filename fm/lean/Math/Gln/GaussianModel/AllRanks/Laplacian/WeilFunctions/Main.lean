import Gln.GaussianModel.AllRanks.Laplacian.Defs
import Gln.GaussianModel.AllRanks.Laplacian.WeilFunctions.CellContact
import Gln.GaussianModel.AllRanks.Line.AdelicCoordinates
import Gln.GaussianModel.AllRanks.Weight.Main
import Gln.GaussianModel.AllRanks.Weight.Points.CompactifiedGroup
import Gln.GaussianModel.AllRanks.Weight.Sections.Cells
import Gln.GaussianModel.AllRanks.Weight.Sections.LineZeros

noncomputable section
namespace Grand.Laplace
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology FunField Pointwise System
open Maass (HaarGroup Profile thin)

section
variable {E : Type} [VField E] {G : HaarGroup} [NoncompactSpace G] [Divisible G] (F : FunField (lin E) G) [F.Line] {K : Set G} {m δ : ℝ}

instance : Nonempty F.Space := ⟨F.zero⟩

theorem exists_cell (k : K ∈ 𝓝 1) (m0 : 0 < m) (δ0 : 0 < δ) : ∃ c : Cell F, c.poles ⊆ K ∧ (∃ K' ∈ 𝓝 1, c.Covers K') ∧ c.ψ.mass = m ∧ c.α.mass ≤ m ∧
    (∀ b, StableZeros F.var (F.emb c.sys.N) c.sys.B (F.emb (ran (c.lattice b : E))) (m - δ) m) ∧
    StableZeros F.var (F.emb c.sys.N) c.sys.B (F.emb (ran (c.top m : E))) (m - δ) m := by
  obtain ⟨V, v, cV, sV, l⟩ := exists_closed_nhds_one_inv_eq_mul_subset k
  obtain ⟨ψ, one, s, rfl⟩ : ∃ ψ : Profile G, 0 < ψ 1 ∧ tsupport ψ ⊆ V ∧ ψ.mass = m := by
    obtain ⟨φ, a, b, -⟩ := Maass.exists_profile_nhds v
    have p : 0 < φ.mass := Maass.Divisor.mass_pos.2 fun e => by simpa [e] using a.self_of_nhds
    have q := div_pos m0 p
    exact ⟨(m / φ.mass) • φ, by simpa [a.self_of_nhds], closure_minimal (fun g h => b (right_ne_zero_of_mul h)) cV, by simp [q.le, p.ne']⟩
  obtain ⟨W, w, big⟩ := exists_nhds_one_split ((ψ.continuous.tendsto 1).eventually_const_le (half_lt_self one))
  obtain ⟨α, p, a, b, c, z, z'⟩ := (Maass.thin_mass_pos.and ((Maass.thin_support (inter_mem v w)).and ((Maass.thin_le (half_pos one)).and
    ((Maass.tendsto_mass_thin.eventually_le_const m0).and ((stableZeros_K (v := F.var) (fun _ _ => F.field) ψ δ0).and
    (stableZeros_kernel_at_infinity (v := F.var) (fun _ _ => F.field) ψ δ0)))))).exists
  obtain ⟨T, t, e, -⟩ := F.var.exists_frame (ψ.mass + α.mass) countable_empty
  refine ⟨⟨T, ψ, α, t, p, e⟩, (mul_subset_mul (inv_subset.2 (sV.symm ▸ a.trans inter_subset_left)) s).trans l, ⟨W, w, fun g h => ?_⟩, rfl, c, fun b => ?_, ?_⟩
  · refine T.K_anti (Maass.Divisor.le_def.2 fun y => ?_)
    by_cases n : α.about (g • 0) y = 0
    · exact n.trans_le (by simp)
    obtain ⟨u, rfl, pos⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := {u : G | u • g • (0 : F.P) = y}) n
    rw [Translates.about_smul, smul_smul, Translates.about_smul]
    exact (b u).trans (big u (a (subset_tsupport _ pos)).2 g h)
  · rw [Cell.emb_N, Cell.emb_lattice]; exact z T t e.ge b b.2
  rw [Cell.emb_N, Cell.emb_top]; exact z' T t e.ge

structure Contact extends Cell F where
  op : 𝒪 E
  trims : toCell.sys.Trims 4⁻¹ (toCell.lattice 0) op
  covers : ∃ K ∈ 𝓝 1, toCell.Covers K

instance : Nonempty (Contact F) := by
  obtain ⟨c, -, v, -⟩ := exists_cell F univ_mem one_pos one_pos
  obtain ⟨b, t⟩ := c.sys.exists_trims (c.lattice_le 0) (τ := 4⁻¹) (by simp) (by norm_num)
  exact ⟨c, b, t, v⟩

def contact : Contact F := Classical.arbitrary _

variable {F}

theorem Contact.le_cap (c : Contact F) {x s} {k : ℕ} (d : c.Deep 2⁻¹ 0 x s) (p : 0 ≤ s) (l : s ≤ k + 1) : s ≤ 4 * cap c.trims.le k x := by
  nlinarith [c.trims.le_cap k x p l, show _ < _ from d]

omit [NoncompactSpace G] [Divisible G] [F.Line] in
theorem tail_eq_one {S : F.System} {a : 𝒪 E} {y : F.VPoint E} (e : y.hom = .id E) (l : F.emb (ran (a : E)) ≤ F.emb (y.pt S.B)) (s) : S.tail a s y.space = 1 := by
  simp [tail_space, e, rksQuot_of_le ((Emb.le_iff _).1 l)]

theorem Cell.Covers.tail {c : Cell F} {g} (v : c.Covers K) (m : g ∈ K) (s) : c.sys.tail (c.lattice 0) s (F.point (F.tor g)).space = 1 :=
  tail_eq_one rfl (by rw [c.emb_lattice, emb_point, c.sys_B, F.var.val_K _ c.mem]; exact v g m) s

end

variable {E : Type} [VField E] [HasPure E] {n : ℕ} [NeZero n] (F : FunField (lin E) (FarGroup n)) [F.Line] [F.Closed]

@[reducible] def stage : Stage where
  toSpace := F.space
  V := Fin n → 𝔸
  tor := .mk' (fun u => F.tor (Grand.shift u)) fun u v => by rw [← tor_mul, shift_mul]
  continuous_tor := by simpa using F.continuous_tor.comp' Grand.shift.continuous
  W := F.cappedLattices
  respects_shift a := (F.affine 1 a).respects
  respects_scale k := (F.affine k 0).respects
  separates h := (FunField.Space.exists_ne h).elim fun _ h => ⟨_, h⟩
  c k := (cap (contact F).trims.le k).fn
  c_nonneg := cap_nonneg _
  c_mono _ _ l x := cap_mono _ x l
  c_deg := ⟨_, fun k => ⟨_, (cap_deg _ k).le, rfl⟩⟩
  c_le := ⟨_, (contact F).isCompact_poles.image Grand.shift.symm.continuous, fun _ u =>
    (contact F).trims.bounded ((contact F).lattice_le 0) (fun _ => (contact F).onto) (by simp) (by simpa [image_image] using u)⟩

theorem nonempty_weil {K ε} (k : K ∈ 𝓝 0) (ε0 : 0 < ε) : Nonempty ((stage F).Weil K ε) := by
  obtain ⟨K₁, k₁, v₁⟩ := (contact F).covers
  obtain ⟨K₂, k₂, div⟩ := exists_nhds_split_inv k₁
  obtain ⟨d, sd, ⟨K₃, k₃, v₃⟩, -⟩ := exists_cell F (inter_mem k₂ (Grand.shift.isOpenMap.image_mem_nhds k)) one_pos one_pos
  obtain ⟨c, sc, -, mass, thin, zeros, zeros'⟩ := exists_cell F (inter_mem k₁ k₃) (add_pos one_pos ε0) (half_pos ε0)
  obtain ⟨τ, τ0, τe⟩ : ∃ τ > 0, τ * (1 + ε) = ε / 4 := ⟨ε / 4 / (1 + ε), by positivity, by field_simp⟩
  have τ1 : τ ≤ 1 := by nlinarith
  choose a T using fun b => c.sys.exists_trims (c.lattice_le b) τ0.le τ1
  obtain ⟨e, T'⟩ := c.sys.exists_trims (c.top_le (1 + ε)) τ0.le τ1
  have trap (t : ℝ) : ∀ᶠ k in atTop, ∀ {a b} (T : c.sys.Trims τ a b), StableZeros F.var (F.emb c.sys.N) c.sys.B (F.emb (ran (a : E))) (1 + ε - ε / 2) (1 + ε) →
      1 ≤ (cap T.le k).trap {x | t ≤ cap T.le k x} := by
    filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop τ0).eventually_ge_atTop t] with k l a b T z
    exact le_trans (by linarith) ((T.sub_le_cap_trap_tail k z τ0).trans (CappedLatticeSystems.Weight.capturedWeight_mono _ fun x h => le_trans (by linarith) h.out))
  have tame {c' : Cell F} {B} (v : c'.Covers c.poles) (bd : F.space.Bounded B) : ∃ C ≥ (1 : ℝ), ∀ b ∈ B, ∀ {j k x r s}, 0 < r →
      r ≤ cap (T b).le k (F.shift b x) - cap (T b).le j (F.shift b x) → 1 ≤ s → C * s = j + r → c'.Deep 2⁻¹ 0 x s :=
    (c.tame v (mass ▸ thin) isClosed_closure (Space.bounded_iff.1 bd) τ0).imp fun C h => ⟨h.1, fun b m j k x r s p l o e =>
      h.2 b (subset_closure ⟨b, m, (F.affine_point 1 b 0).trans (by simp)⟩) x s o (e ▸ ((T b).deep p l).2)⟩
  have peak {C : ℝ} (one : 1 ≤ C) (t) : ∀ᶠ j : ℕ in atTop, ∀ (k : ℕ) x (r : ℝ), (0 < r → j + r ≤ k ∧ ∀ s ≥ 1, C * s = j + r → (contact F).Deep 2⁻¹ 0 x s) →
      r ≤ 4 * C * max (cap (contact F).trims.le k x - t) 0 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop C, tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * C * t)] with j p q k x r H
    obtain z | z := le_or_gt r 0
    · exact z.trans (by positivity)
    obtain ⟨s, e⟩ : ∃ s, C * s = j + r := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
    have o : 1 ≤ s := by nlinarith
    have := (contact F).le_cap (k := k) ((H z).2 s o e) (by positivity) (by nlinarith [(H z).1])
    nlinarith [le_max_left (cap (contact F).trims.le k x - t) 0]
  refine ⟨.single c.sys 1, by simp [CappedLatticeSystems.degree_single F.cappedLattices, Cell.sys, deg_cell_eq, c.width, mass],
    fun b => cap (T b).le, fun _ _ => rfl, fun _ => cap_nonneg _, fun _ => cap_mono _, fun k => ⟨_, fun _ => cap_le _ k⟩,
    fun t => (trap t).mono fun _ h b => h (T b) (zeros b), fun {B U} bd u => ?_, fun bd => ?_, fun bd => ?_, cap T'.le, fun _ => rfl,
    fun t => (trap t).mono fun _ h => h T' zeros',
    fun u => T'.bounded (Z := {F.inf}) (c.top_le _) (fun _ => c.onto_top (by positivity) mass.ge) τ0 (by rwa [nhdsSet_singleton])⟩
  · obtain ⟨C, one, H⟩ := tame (fun g h => v₃ g (sc h).2) bd
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_div_const (one_pos.trans_le one)).eventually_forall_ge_atTop ((eventually_ge_atTop 1).and
      (d.sys.eventually_tail_le (d.lattice_le 0) (isOpen_interior (s := U)).isClosed_compl (fun x m => d.onto fun ⟨g, i, e⟩ => m <| by
        obtain ⟨v, inside, rfl⟩ := (sd i).2
        exact subset_interior_iff_mem_nhdsSet.2 u ⟨v, inside, (F.affine_point 1 _ 0).trans (by simpa using e)⟩) (inv_pos.2 two_pos)))] with j h b m k x o
    refine sub_nonpos.1 (not_lt.1 fun p => ?_)
    have := h _ (div_le_div_of_nonneg_right (le_add_of_nonneg_right p.le) (zero_le_one.trans one))
    exact (this.2 x fun i => o (interior_subset i)).not_gt (H b m p le_rfl this.1 (mul_div_cancel₀ _ (by positivity)))
  · obtain ⟨C, one, H⟩ := tame (fun g h => v₁ g (sc h).1) bd
    exact ⟨4 * C, by positivity, fun t => (peak one t).mono fun j h b m k x => h k x _ fun p => ⟨((T b).deep p le_rfl).1, fun s => H b m p le_rfl⟩⟩
  obtain ⟨C, one, H⟩ := tame (fun g h => v₃ g (sc h).2) bd
  obtain ⟨D, one', Q⟩ := d.ultra (c' := (contact F).toCell) fun g h => v₁ g (div_subset_iff.2 (fun u a w b => div u (sd a).1 w (sd b).1) h)
  refine ⟨4 * (C * D), by positivity, fun t => (peak (one_le_mul_of_one_le_of_one_le one one') t).mono fun j h (r : ℝ) => ⟨⌈j + r⌉₊, fun b m b' m' k a x =>
    h _ _ _ fun p => ⟨(add_le_add le_rfl (min_le_right ..)).trans (Nat.le_ceil _), fun s o e => ?_⟩⟩⟩
  rw [show F.space.pt a = (F.point a).space from (F.affine_point 1 a 0).trans (by simp)]
  have q := one_le_mul_of_one_le_of_one_le one' o
  rw [mul_assoc] at e
  exact Q a x s o (H b m p ((min_le_left ..).trans (min_le_left ..)) q e) (H b' m' p ((min_le_left ..).trans (min_le_right ..)) q e)

@[reducible] def setting : Setting := ⟨stage F, nonempty_weil F⟩

end Grand.Laplace
