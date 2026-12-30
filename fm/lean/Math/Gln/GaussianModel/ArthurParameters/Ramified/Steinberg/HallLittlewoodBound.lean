import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.SmoothVectors
import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.Cancellation
import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.WallsPanels
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.CellClosures

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity.Sign
open Ramified (Ultra ultra IsSteinberg IwahoriSubgroup₂ translates)
open Ramified.Tempered (iwahoriSubgroup_eq_iwahori)
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing InnerProductSpace
variable {ι ι' n E H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
  (σ : C'.Embedding C) [Field E] [NumberField E] (v : Place E) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {χ : ι → ℂˣ}

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v
local notation "𝓛" => setting G v
local notation "𝓡" => localRep G v

attribute [-simp] Ultra.alg_apply

theorem inner_alg (A : H →L[ℂ] H) : ∀ x y, ⟪Ultra.alg A x, y⟫_ℂ = ⟪x, Ultra.alg (star A) y⟫_ℂ := Ultra.mk_surjective.forall₂.2 fun x y => by
  simp only [Ultra.alg_apply, Ultra.map_mk]
  exact tendsto_nhds_unique (Ultra.tendsto_inner _ _) ((Ultra.tendsto_inner _ _).congr fun _ => A.adjoint_inner_right _ _)

omit [CompleteSpace H] in
theorem norm_alg (A : H →L[ℂ] H) : ∀ x, ‖Ultra.alg A x‖ ≤ ‖A‖ * ‖x‖ := Ultra.mk_surjective.forall.2 fun x => by
  rw [Ultra.alg_apply, Ultra.map_mk]
  exact le_of_tendsto_of_tendsto' (Ultra.tendsto_norm _) ((Ultra.tendsto_norm _).const_mul _) fun _ => A.le_opNorm _

theorem pos_eq (x : G.points K) : G.pos (𝓛).D x = G.pos (disc v) x := by
  have := (𝓛).isField
  obtain ⟨i, p, j, q, e⟩ := G.inCell_pos (𝓛).D (G.points_le_scheme x.2)
  rw [show G.I (𝓛).D = G.I (disc v) by simp only [Chevalley.I, Disc.gauge, setting, global_pow]] at p q
  generalize G.pos (𝓛).D x = w at e
  refine (InCell.pos_eq ⟨_, mul_mem p (torus_mem_I G (z := (((global v).τ / (disc v).τ) ^ w.shift ·)) (by simp [disc_τ, (global_spec v).2.1])), j, q, ?_⟩).symm
  rw [e, mul_assoc i (G.torus _), affLift, affLift, ← mul_assoc (G.torus _), cochar_eq, cochar_eq, ← map_mul]
  simp only [Pi.mul_def, ← mul_zpow, div_mul_cancel]; rfl

theorem length_transl {μ} (d : C.IsDominant μ) : ((⟨μ, 1⟩ : C.AffWeyl).length : ℤ) = 2 * ∑ i, μ i := by
  have nonneg {α : C.Root} (p : α.Pos) := d.nonneg p.mem_cone
  have : (⟨μ, 1⟩ : C.AffWeyl).inversions = (fun p : Σ _ : C.Root, ℤ => ⟨-p.1, p.2⟩) '' ((Finset.univ.filter Root.Pos).sigma fun α : C.Root => Finset.Ioc 0 (α.wt ⬝ᵥ μ)) := Set.ext fun ⟨α, k⟩ => by
    have a := @nonneg α
    have b := @nonneg (-α)
    by_cases p : α.Pos <;> simp [AffWeyl.inversions, AffRoot.Pos, neg_eq_iff_eq_neg, p, -Finset.coe_sigma] at a b ⊢ <;> omega
  rw [AffWeyl.length, this, Set.ncard_image_of_injective _ (by simp +contextual [Function.Injective, Sigma.ext_iff]), Set.ncard_coe_finset, Finset.card_sigma, Nat.cast_sum, ← Cusp.sum_pos_dot (C := C)]
  exact Finset.sum_congr rfl (by simp +contextual [nonneg])

variable {G v} {π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H} {t : Poly ι}

open Ramified.Tempered in
theorem isSteinberg_iff {ξ} : IsSteinberg π ξ ↔ oper 𝓛 π (st 𝓛) ξ = ξ := by
  rw [Ramified.Tempered.isSteinberg_iff, st_eq_self, show (𝓛).I = IwahoriSubgroup₂ G v from iwahoriSubgroup_eq_iwahori.symm]
  refine and_congr_right fun m => forall_congr' fun i => ?_
  have this (o) : proj π (IwahoriSubgroup₂ G v) (π (side G v (.inl i) (some o)) ξ) = oper 𝓛 π (ess 𝓛 i) ξ := by
    rw [ess, linear_s, ← loc_panel_eq_refl_of_notMem_iwahori (side_notMem (G := G) o), loc, ← pos_eq, ← heckeT_eq₂, oper_heckeT, show (𝓛).I = IwahoriSubgroup₂ G v from iwahoriSubgroup_eq_iwahori.symm, coset_apply, proj_eq_self.2 m]; rfl
  rw [← proj_eq_self (I := IwahoriSubgroup₂ G v) |>.2 fun k h => around_mem m k (Subgroup.mem_sup_left h), around_apply, map_sum, Fintype.sum_option, neg_smul, ← smul_neg, eq_inv_smul_iff₀ (𝓛).q_ne]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, add_eq_zero_iff_eq_neg', Nat.cast_smul_eq_nsmul]
  rw [show Nat.card (Res v) = (𝓛).q from Spectrum.Induce.card_residues v]
  simp [proj_eq_self.2 m]

namespace IsForm
variable {ξ : Ultra H} (h : IsForm χ (setting G v) π ξ)
include h

theorem limit_st (A) : limit 𝓛 π (A * st 𝓛) ξ = limit 𝓛 π A ξ := by simpa only [limit, map_mul] using! congrArg (limit 𝓛 π A) h.fix

theorem inSpec : InSpec 𝓛 π χ := fun t s => le_of_eq_of_le (by rw [← limit, h.limit_st, h.eigen s, norm_smul, h.norm, mul_one])
  ((norm_alg (oper 𝓛 π (theta 𝓛 t * st 𝓛)) ξ).trans_eq (by rw [h.norm, mul_one, size]))

theorem inner_st (A) : ⟪ξ, limit 𝓛 π A ξ⟫_ℂ = ⟪ξ, limit 𝓛 π (st 𝓛 * (A * st 𝓛)) ξ⟫_ℂ := by
  nth_rw 1 [← h.fix, ← mul_assoc, h.limit_st, limit, inner_alg, star_st]; simp only [limit, map_mul]; rfl

theorem inner {A} (s : Symm C t) (e : st 𝓛 * (A * st 𝓛) = theta 𝓛 t * st 𝓛) : ⟪ξ, limit 𝓛 π A ξ⟫_ℂ = eval χ t := by
  rw [h.inner_st, e, h.limit_st, h.eigen s, inner_smul_right]; simp [h.norm]

theorem ultra_eq (x) : ultra π x ξ = Ultra.alg (op π x * oper 𝓛 π (st 𝓛)) ξ := by rw [map_mul]; exact congrArg _ h.fix.symm

theorem isSteinberg : IsSteinberg (ultra π) ξ := by
  have this (y) := isSteinberg_iff.2 ((oper_oper 𝓛 π (st 𝓛) (st 𝓛) y).trans (by rw [st_st]))
  refine ⟨fun k m => (h.ultra_eq k).trans ((congrArg (Ultra.alg · ξ) (ContinuousLinearMap.ext fun y => (this y).1 k m)).trans h.fix), fun i => ?_⟩
  replace this (y) := (this y).2 i
  simp only [finsum_mem_eq_finite_toFinset_sum _ (Spectrum.finite_cosets _ Ramified.Tempered.isCompact_iwahoriSubgroup Ramified.Tempered.isOpen_iwahoriSubgroup _), h.ultra_eq] at this ⊢
  rw [← LinearMap.sum_apply, ← map_sum]
  exact (congrArg (Ultra.alg · ξ) (a₂ := -oper 𝓛 π (st 𝓛)) (ContinuousLinearMap.ext (by simpa using this))).trans (by rw [map_neg]; exact congrArg (-·) h.fix)

theorem inner_heckeT {y} (m : y ∈ fixed (ultra π) (IwahoriSubgroup₂ G v)) (x) : ⟪y, limit 𝓛 π (elementT 𝓛 x) ξ⟫_ℂ = ⟪y, ultra π x ξ⟫_ℂ := by
  have : oper 𝓛 π (elementT 𝓛 x * st 𝓛) = mean (𝓛).I (x : _ ⧸ (𝓛).I) fun p => op π p.out * oper 𝓛 π (st 𝓛) := ContinuousLinearMap.ext fun z => by
    rw [← oper_oper, oper_heckeT, coset_apply, proj_eq_self.2 (oper_mem 𝓛 π _ z), proj_eq_avg (oper_mem 𝓛 π _ z), avg_apply]
    exact (map_mean (F := fun p : _ ⧸ (𝓛).I => op π p.out * oper 𝓛 π (st 𝓛)) (ContinuousLinearMap.apply ℂ H z).1).symm
  rw [← h.limit_st, limit, this]
  refine (map_mean (innerₛₗ ℂ y ∘ₗ LinearMap.applyₗ ξ ∘ₗ Ultra.alg.toLinearMap)).trans (mean_const fun k mem => ?_)
  refine (congrArg (⟪y, Ultra.alg · ξ⟫_ℂ) (a₂ := op π (k * x) * oper 𝓛 π (st 𝓛)) (ContinuousLinearMap.ext fun z => rep_out (oper_mem 𝓛 π _ z) (k * x))).trans ?_
  rw [← h.ultra_eq, map_mul, ← (ultra π k).inner_map_map y (ultra π x ξ), m k (iwahoriSubgroup_eq_iwahori.ge mem)]; rfl

theorem translates_le : translates (ultra π) ξ ⊓ fixed (ultra π) (IwahoriSubgroup₂ G v) ≤ .span ℂ (Set.range fun p => limit 𝓛 π (theta 𝓛 p) ξ) := fun y ⟨m, fix⟩ => by
  obtain ⟨A, e⟩ : ∃ A, ∀ z ∈ fixed (ultra π) (IwahoriSubgroup₂ G v), ⟪z, limit 𝓛 π A ξ⟫_ℂ = ⟪z, y⟫_ℂ := Submodule.span_induction (fun _ ⟨x, e⟩ => ⟨_, fun _ m => (h.inner_heckeT m x).trans (congrArg _ e)⟩)
    ⟨0, by simp [limit]⟩ (fun _ _ _ _ ⟨A, p⟩ ⟨B, q⟩ => ⟨A + B, fun z m => by simp [inner_add_right, ← p z m, ← q z m, limit]⟩)
    (fun c _ _ ⟨A, p⟩ => ⟨c • A, fun z m => by simp [inner_smul_right, ← p z m, limit]⟩) m
  obtain ⟨p, f⟩ := exists_right 𝓛 A
  refine Submodule.subset_span ⟨p, ?_⟩
  dsimp only
  rw [← h.limit_st, ← f, h.limit_st, ← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right, sub_eq_zero]
  exact e _ (Submodule.sub_mem _ (fun k m => congr($(map_mul Ultra.alg (op π k) (oper 𝓛 π A)) ξ).symm.trans
    (congrArg (Ultra.alg · ξ) (ContinuousLinearMap.ext fun z => oper_mem 𝓛 π A z k (iwahoriSubgroup_eq_iwahori.le m)))) fix)

end IsForm

theorem exists_orbit (π : G.points K →* H ≃ₗᵢ[ℂ] H) (ξ) : ∃ f : Poly ι →ₗ[ℂ] Ultra H, (∀ p, f p = limit 𝓛 π (theta 𝓛 p) ξ) ∧ ∀ p r, f (p * r) = limit 𝓛 π (theta 𝓛 p) (f r) :=
  ⟨⟨⟨fun p => limit 𝓛 π (theta 𝓛 p) ξ, by simp [limit]⟩, by simp [limit]⟩, fun _ => rfl, by simp [limit]⟩

theorem exists_size_le (bound : G.HeckeBound) : ∃ N : ℕ, ∀ p : ℕ, p.Prime → ∀ μ, C.IsDominant μ → ∃ c : ℝ, ∀ᶠ q : ℕ in atTop, ∃ r, ∀ (E : Type) [Field E] [NumberField E]
    (v : Place E), (p : 𝓞 E) ∈ v.asIdeal → v.asIdeal.absNorm = q → r ≤ v.asIdeal.ramificationIdx ℤ → ∀ t, Symm C t →
      st _ * (theta _ (X μ) * st _) = theta _ t * st (setting G v) → size (setting G v) (localRep G v) t ≤ c * q ^ N := bound.imp fun N bound p prime μ d => by
  obtain ⟨s, gen⟩ := exists_generators C
  obtain ⟨c, bound⟩ := bound p s.card ⟨μ, 1⟩ prime
  refine ⟨|c|, bound.mono fun q => .imp fun r bound E _ _ v mem e le t sym eq => not_lt.1 fun lt => ?_⟩
  obtain ⟨χ, ξ, h, lt, -⟩ := exists_form sym (by positivity) lt
  refine lt.not_ge (le_of_eq_of_le ?_ ((bound E v mem e le ξ h.isSteinberg ?_ ((setting G v).transl μ) ((pos_eq ..).symm.trans (pos_transl ..))).trans (by
    rw [h.norm, one_pow, mul_one]; gcongr; exact le_abs_self c)))
  · rw [← h.inner sym eq, theta_X _ d, limit, map_smul, map_smul, LinearMap.smul_apply, inner_smul_right, ← limit, h.inner_heckeT h.isSteinberg.1, norm_mul, ← zpow_natCast,
      length_transl d, _root_.zpow_mul, ← e]
    simp [zpow_two, setting]
  classical
  obtain ⟨f, val, mul⟩ := exists_orbit (localRep G v) ξ
  have le := h.translates_le
  simp only [← val] at le
  refine (Submodule.rank_mono (le.trans (Submodule.span_le.2 (Set.range_subset_iff.2 (gen f χ fun p t s => ?_))))).trans ?_
  · rw [mul_comm, mul, val, val, h.eigen s, map_smul]
  rw [← Finset.coe_image]; exact (rank_span_finset_le _).trans (Nat.cast_le.2 Finset.card_image_le)

end ArthurParameters.Change.KatoIdentity.Sign
