import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.Defs
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {ξ x : Qp p} {M r r' : ℝ} {g k : Γ p}

def FixedSubfield (H : Subgroup (Γ p)) : Subfield (Qp p) :=
  (IntermediateField.fixedField H).toSubfield.copy {x | ∀ g ∈ H, g x = x} (Set.ext fun x => (IntermediateField.mem_fixedField_iff H x).symm)

def stab (ξ : Qp p) : Subgroup (Γ p) := (MulAction.stabilizer (Γ p) ξ).copy {g | g ξ = ξ} rfl

theorem stab_open (ξ : Qp p) : IsOpen (stab ξ : Set (Γ p)) := stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) ξ

theorem exists_stab {P : Γ p → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : ∃ ξ : Qp p, ∀ g ∈ stab ξ, P g := by
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) _).1 h
  let b := Field.powerBasisOfFiniteOfSeparable ℚ_[p] E
  exact ⟨b.gen, fun g e => le fun x => DFunLike.congr_fun (b.algHom_ext (f := g.toAlgHom.comp E.val) (g := E.val) e) x⟩

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [CommRing R] {s : Q → Γ p} {e : Q → Qp p}

variable (H ξ s e) in
structure IsBasis : Prop where
  mem : ∀ q, s q ∈ H
  onto : ∀ g ∈ H, ∃ q, s q ξ = g ξ
  fix : ∀ l, e l ∈ FixedSubfield (H ⊓ stab ξ)
  le : ∀ l, ‖e l‖ ≤ 1
  det : (Matrix.of fun q l => s q (e l)).det ≠ 0

structure IsAct (ι : Qp p →+* R) (σ : Γ p → R →+* R) : Prop where
  one : ∀ x, σ 1 x = x
  mul : ∀ g k x, σ g (σ k x) = σ (g * k) x
  alg : ∀ g a, σ g (ι a) = ι (g a)

theorem isAct_id : IsAct (.id (Qp p)) fun g => (g : Qp p →+* Qp p) := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

namespace IsBasis
variable (b : IsBasis H ξ s e) {ι : Qp p →+* R} {σ : Γ p → R →+* R}
include b

theorem isUnit (ι : Qp p →+* R) : IsUnit (Matrix.of fun q l => ι (s q (e l))) :=
  ((Matrix.isUnit_iff_isUnit_det _).2 b.det.isUnit).map ι.mapMatrix

theorem unique (a : IsAct ι σ) {u w : Q → R} (h : ∀ k ∈ H, ∑ l, ι (e l) * σ k (u l) = ∑ l, ι (e l) * σ k (w l)) : u = w :=
  Matrix.mulVec_injective_of_isUnit (b.isUnit ι) (funext fun q => by
    have := congrArg (σ (s q)) (h _ (inv_mem (b.mem q)))
    simp only [map_sum, map_mul, a.alg, a.mul, mul_inv_cancel, a.one] at this
    exact this)

theorem exists_sum (a : IsAct ι σ) (F : Γ p → R) (h : ∀ g ∈ H ⊓ stab ξ, ∀ k ∈ H, σ g (F k) = F (g * k)) :
    ∃ u : Q → R, ∀ k ∈ H, F k = ∑ l, ι (e l) * σ k (u l) := by
  obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.2 (b.isUnit ι) fun q => σ (s q) (F (s q)⁻¹)
  refine ⟨u, fun k hk => ?_⟩
  obtain ⟨q, eq⟩ := b.onto _ (inv_mem hk)
  have m : k * s q ∈ H ⊓ stab ξ := ⟨mul_mem hk (b.mem q), k.eq_symm_apply.1 eq⟩
  have f (l) : k (s q (e l)) = e l := b.fix l _ m
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul, a.alg, a.mul, f, h _ m _ (inv_mem (b.mem q)), mul_inv_cancel_right]
    using congrArg (σ k) (congrFun hu q).symm

theorem exists_fixed {N : Subgroup (Γ p)} (le : N ≤ H) (F : Γ p → Qp p) (h : ∀ g ∈ H ⊓ stab ξ, ∀ k ∈ H, g (F k) = F (g * k))
    (inv : ∀ k ∈ H, ∀ g ∈ N, F (k * g) = F k) : ∃ u : Q → Qp p, (∀ l, u l ∈ FixedSubfield N) ∧ ∀ k ∈ H, F k = ∑ l, e l * k (u l) :=
  (b.exists_sum isAct_id F h).imp fun u hu => ⟨fun l g hg => congrFun (b.unique isAct_id (u := fun l => g (u l)) fun k hk =>
    (hu _ (mul_mem hk (le hg))).symm.trans ((inv k hk g hg).trans (hu k hk))) l, hu⟩

end IsBasis

variable (H ξ) in
theorem exists_frame (hM : 1 < M) : ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (s : Q → Γ p) (e : Q → Qp p), IsBasis H ξ s e ∧
    ∀ c ∈ FixedSubfield H, c ≠ 0 → ∀ x ∈ FixedSubfield (H ⊓ stab ξ), ‖x‖ ≤ ‖c‖ → ∃ u : Q → Qp p, (∀ l, u l ∈ FixedSubfield H ∧ ‖u l‖ ≤ M * ‖c‖) ∧ x = ∑ l, e l * u l := by
  have fin : ((fun g : Γ p => g ξ) '' H).Finite := ((minpoly ℚ_[p] ξ).rootSet_finite (Qp p)).subset <| by
    rintro _ ⟨g, -, rfl⟩
    exact Polynomial.rootSet_mapsTo g.toAlgHom (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ξ), minpoly.aeval _ _⟩)
  obtain ⟨n, v, hv⟩ := fin.fin_embedding
  choose s mem hs using fun q => hv.le (Set.mem_range_self q)
  let W : Set (Fin n → Qp p) := {e | ∀ l, e l ∈ FixedSubfield (H ⊓ stab ξ) ∧ ‖e l‖ ≤ 1}
  let D (e : W) := ‖(Matrix.of fun q l => s q (e.1 l)).det‖
  have bdd : BddAbove (Set.range D) := ⟨_, Set.forall_mem_range.2 fun e =>
    Matrix.det_le (abv := NormedField.toAbsoluteValue (Qp p)) fun q l => (norm_gal (s q) _).trans_le (e.2 l).2⟩
  obtain ⟨e₀, h₀⟩ : ∃ e, 0 < D e := by
    obtain ⟨c, hc⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (P.Log.norm_p_lt (p := p))).mul_const ξ).norm.eventually_le_const (u := 1) (by simp)).exists
    refine ⟨⟨fun l => (p ^ c * ξ) ^ l.1, fun l => ⟨pow_mem (mul_mem (pow_mem (natCast_mem _ _) _) fun _ h => h.2) _, ?_⟩⟩, ?_⟩
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc
    · simp only [D, map_pow, map_mul, map_natCast, hs, norm_pos_iff]
      exact Matrix.det_vandermonde_ne_zero_iff.2 ((mul_right_injective₀ (NeZero.ne _)).comp v.injective)
  have := Nonempty.intro e₀
  have pos := h₀.trans_le (le_ciSup bdd e₀)
  have M0 := one_pos.trans hM
  obtain ⟨⟨e, he⟩, lt⟩ := exists_lt_of_lt_ciSup (div_lt_self pos hM)
  have pos := (div_pos pos M0).trans lt
  have b : IsBasis H ξ s e := ⟨mem, fun g hg => (hv.ge ⟨g, hg, rfl⟩).imp fun q => (hs q).trans, fun l => (he l).1, fun l => (he l).2, norm_pos_iff.1 pos⟩
  refine ⟨_, _, _, s, e, b, fun c hc c0 x hx le => ?_⟩
  have hx := div_mem hx (show c ∈ FixedSubfield _ from fun g h => hc g h.1)
  obtain ⟨u, hu, eq⟩ := b.exists_fixed le_rfl (fun _ => x / c) (fun g hg _ _ => hx g hg) fun _ _ _ _ => rfl
  have eq : x / c = ∑ l, e l * u l := eq 1 H.one_mem
  refine ⟨fun l => u l * c, fun l => ⟨mul_mem (hu l) hc, norm_mul_le_of_le (le_of_mul_le_mul_right ?_ pos) le_rfl⟩, ?_⟩
  · refine le_trans (le_of_eq ?_) ((le_ciSup bdd ⟨fun i => if i = l then x / c else e i, fun i => ?_⟩).trans ((div_lt_iff₀' M0).1 lt).le)
    swap
    · dsimp only; split_ifs
      exacts [⟨hx, by rw [norm_div]; exact div_le_one_of_le₀ le (norm_nonneg _)⟩, he i]
    simp only [D]
    rw [← norm_smul, ← Matrix.det_updateCol_sum]
    congr 2; ext q i
    by_cases o : i = l <;> simp [o, eq, hu _ _ (mem q), mul_comm]
  · simp only [← mul_assoc, ← Finset.sum_mul, ← eq, div_mul_cancel₀ _ c0]

variable (p) in
def kerEps : Subgroup (Γ p) := (⟨⟨chi, chi_one⟩, chi_mul⟩ : Γ p →* ℤ_[p]).ker

theorem root_mem {l : ℕ} (h : ξ ^ p ^ l = 1) : ξ ∈ FixedSubfield (kerEps p) := fun g (hg : chi g = 1) => by
  obtain ⟨k, -, e⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one h)
  exact (fix_iff (e ▸ IsPrimitiveRoot.orderOf ξ) g).2 (by simp [hg])

open PhiModuleTheory.T.CyclotomicFixedFieldTower PhiModuleTheory.T.AlmostSurjectiveTrace

theorem exists_between_norm (r0 : 0 < r) (l : r < r') : ∃ c ∈ FixedSubfield (kerEps p), r < ‖c‖ ∧ ‖c‖ ≤ r' := by
  obtain ⟨k, ζ, h, a, b, c⟩ := root_near (p := p) ((div_lt_one (r0.trans l)).2 l)
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow r0 ((one_lt_inv₀ c).2 b)
  refine ⟨(1 - ζ)⁻¹ ^ (n + 1), zpow_mem (inv_mem (sub_mem (one_mem _) (root_mem h.pow_eq_one))) _, ?_⟩
  rw [norm_zpow, norm_inv]
  exact ⟨h2, by rw [zpow_add_one₀ (inv_ne_zero c.ne'), mul_inv_le_iff₀ c]; exact h1.trans ((div_le_iff₀' (r0.trans l)).1 a)⟩

theorem mem_span_roots (hx : x ∈ FixedSubfield (kerEps p)) (le : ‖x‖ ≤ 1) : x ∈ Submodule.span ℤ_[p] {ζ : Qp p | ∃ l, ζ ^ p ^ l = 1} := by
  obtain ⟨m, hm⟩ := PhiModuleTheory.T.CyclotomicGenerator.tower (H := ⊤) isOpen_univ x fun g h => hx g (chi_inf h)
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) (m + 1)
  obtain ⟨a, rfl⟩ := span_pi (pow_pos hp.out.pos _) hζ x fun g h => hm g ⟨trivial, PhiModuleTheory.T.CyclotomicGenerator.cyclotomicLevelSubgroup_anti m.le_succ ((fix_iff hζ g).1 h)⟩
  have π := norm_pi hζ
  have p1 := PhiModuleTheory.T.CyclotomicGenerator.one_lt_p (p := p)
  refine Submodule.span_mono (s := Submonoid.closure {ζ}) (t := {ζ : Qp p | ∃ l, ζ ^ p ^ l = 1}) (fun y h => ⟨m + 1, ?_⟩) ?_
  · obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.1 h; rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  rw [← Algebra.adjoin_eq_span]
  refine sum_mem fun i hi => ?_
  have l : ‖a i • (1 - ζ) ^ i‖ ≤ 1 := Finset.sup_le_iff.1 ((norm_sum_pi π a).ge.trans (show _ ≤ 1 from le)) i hi
  have lt := pow_lt_pow_right_of_lt_one₀ (norm_sub_pos_iff.2 (hζ.ne_one (one_lt_pow₀ hp.out.one_lt m.succ_ne_zero)).symm)
    (lt_of_not_ge fun h => (inv_lt_one_of_one_lt₀ p1).not_ge (π ▸ one_le_pow₀ h)) (Finset.mem_range.1 hi)
  rw [norm_smul, norm_pow] at l
  rw [π, inv_lt_iff_one_lt_mul₀' (by linarith)] at lt
  have : ‖a i‖ ≤ 1 := by simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one (a i) 0).2 (by simpa using lt_of_mul_lt_mul_right (l.trans_lt lt) (by positivity))
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[p], algebraMap _ _ c = a i := ⟨⟨_, this⟩, rfl⟩
  rw [← hc, algebraMap_smul]
  exact Subalgebra.smul_mem _ (pow_mem (sub_mem (one_mem _) (Algebra.self_mem_adjoin_singleton _ _)) i) c

open Finset in
theorem exists_near_fixed (le : H ≤ kerEps p) (r0 : 0 < r) (l : r < r') {u : ℂ_[p]} (h : ∀ g ∈ H, ‖σC g u - u‖ ≤ r) :
    ∃ a ∈ FixedSubfield H, ‖u - P.toPadicComplex₂ a‖ ≤ r' := by
  classical
  obtain ⟨x, hx⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt u r0
  have hx : dist u (P.toPadicComplex₂ x) ≤ r := hx.le
  have mv (g) (hg : g ∈ H) : ‖x - g x‖ ≤ r := by
    rw [← P.norm_toCp_eq, map_sub, ← P.galois_toCp_comm, ← dist_eq_norm]
    refine (_root_.dist_triangle_max _ u _).trans (max_le (by rwa [dist_comm]) ((_root_.dist_triangle_max _ (σC g u) _).trans (max_le ?_ ?_)))
    · rw [dist_eq_norm']; exact h g hg
    · rwa [dist_eq_norm, ← map_sub, norm_σC, ← dist_eq_norm]
  have := fidx _ (stab_open x)
  obtain ⟨S, h1, h2, h3⟩ := exists_transversal_sum_invariant H (stab x)
  obtain ⟨t, ⟨ht, -⟩, -⟩ := h2 1 (one_mem _)
  have h0 := div_pos r0 (r0.trans l)
  obtain ⟨η, e0, e1, e2⟩ : ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ η ^ ((S.erase t).card + 1) = r / r' :=
    ⟨_, Real.rpow_nonneg h0.le _, Real.rpow_lt_one h0.le ((div_lt_one (r0.trans l)).2 l) (by positivity),
      Real.rpow_inv_natCast_pow h0.le (Nat.succ_ne_zero _)⟩
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := dedekind_independence_norm (fun y : Qp p => ‖y‖ ≤ 1 ∧ y ∈ FixedSubfield (H ⊓ stab x)) (by simp)
    (fun a b ha hb => ⟨by rw [norm_mul]; exact mul_le_one₀ ha.1 (norm_nonneg _) hb.1, mul_mem ha.2 hb.2⟩) (fun a ha => ha.1) S ht e0 (S.erase t)
    (fun r hr => by
      obtain ⟨r1, r2⟩ := mem_erase.1 hr
      obtain ⟨y, y1, y2⟩ := big _ (stab_open x) (s := r⁻¹ * t) (le (mul_mem (inv_mem (h1 r r2)) (h1 t ht)))
        (fun h => r1 ((h2 t (h1 t ht)).unique ⟨r2, h⟩ ⟨ht, by simp⟩)) e0 e1
      refine ⟨y, ⟨y1.1, fun g h => y1.2 g h.2 (le h.1)⟩, y2.trans_eq ?_⟩
      rw [← norm_gal r, map_sub, ← AlgEquiv.mul_apply, mul_inv_cancel_left])
    (fun _ => 1) fun s hs a b => (b (mem_erase.2 ⟨a, hs⟩)).elim
  simp only [one_mul, norm_one, mul_one] at z3
  have t1 := (e2.ge.trans (pow_le_pow_of_le_one e0 e1.le (Nat.le_succ _))).trans z3
  have fx {z} (z2 : z ∈ FixedSubfield (H ⊓ stab x)) : ∑ s ∈ S, s z ∈ FixedSubfield H := fun h hh => by
    rw [map_sum]; exact h3 (Qp p) (fun s => s z) (fun s _ u hu hv => by rw [AlgEquiv.mul_apply, z2 u ⟨hu, hv⟩]) h hh
  refine ⟨_, div_mem (fx (z := z * x) (mul_mem z2 fun _ h => h.2)) (fx z2), ?_⟩
  rw [← dist_eq_norm]
  refine (_root_.dist_triangle_max _ (P.toPadicComplex₂ x) _).trans (max_le (hx.trans l.le) ?_)
  rw [dist_eq_norm, ← map_sub, P.norm_toCp_eq, sub_div' (norm_pos_iff.1 (h0.trans_le t1)), norm_div, div_le_iff₀ (h0.trans_le t1), mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le_of_forall_le_of_nonneg r0.le fun s hs => ?_).trans ((div_le_iff₀' (r0.trans l)).1 t1)
  rw [map_mul, mul_comm, ← mul_sub]; exact (norm_mul_le_of_le ((norm_gal s z).trans_le z1) (mv s (h1 s hs))).trans_eq (one_mul r)

end ArtinSoluble.C.Deep
