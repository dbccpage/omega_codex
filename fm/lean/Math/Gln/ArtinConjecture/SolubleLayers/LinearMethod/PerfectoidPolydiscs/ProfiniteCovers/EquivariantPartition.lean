import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ProfiniteCovers.AlmostPurity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Points.AxLemma
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Tr
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {a t : K} {n : ℕ}

variable (p K) in
def pows (n : ℕ) : Subring K := .closure {a | ‖a‖ ≤ 1 ∧ ∃ y, y ^ p ^ n = a}

theorem pows_le (h : a ∈ pows p K n) : ‖a‖ ≤ 1 := by
  induction h using Subring.closure_induction with
  | mem _ h => exact h.1
  | zero | one => simp
  | neg _ _ a => simpa
  | add _ _ _ _ a b => exact norm_le_of_eq_add a b
  | mul _ _ _ _ a b => simpa using norm_mul_le_of_le a b

theorem pows_split (h : a ∈ pows p K (n + n)) : ∃ y b : pows p K n, a = y.1 ^ p ^ n + p * b := by
  induction h using Subring.closure_induction with
  | mem _ h =>
    obtain ⟨l, y, rfl⟩ := h
    rw [pow_add, pow_mul] at l ⊢
    rw [norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)] at l
    exact ⟨⟨_, Subring.subset_closure ⟨l, y, rfl⟩⟩, 0, by simp⟩
  | zero => exact ⟨0, 0, by simp [hp.out.ne_zero]⟩
  | one => exact ⟨1, 0, by simp⟩
  | add _ _ _ _ i j =>
    obtain ⟨⟨x, a, rfl⟩, y, b, rfl⟩ := And.intro i j
    obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out x y n
    exact ⟨x + y, a + b - x * y * r, by rw [← Subring.coe_pow _ (x + y), e]; push_cast; ring⟩
  | neg _ _ a =>
    obtain ⟨x, a, rfl⟩ := a
    obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out x (-x) n
    rw [add_neg_cancel, zero_pow (NeZero.ne _), Subtype.ext_iff] at e
    exact ⟨-x, -a - x * x * r, by push_cast at e ⊢; linear_combination e⟩
  | mul _ _ _ _ i j =>
    obtain ⟨⟨x, a, rfl⟩, y, b, rfl⟩ := And.intro i j
    exact ⟨x * y, a * y ^ p ^ n + b * x ^ p ^ n + p * a * b, by push_cast; ring⟩

theorem root_of_closure (t2 : t * t = p) (t0 : t ≠ 0) (t1 : ‖t‖ < 1) (ht : ∀ n : ℕ, ∃ y, y ^ p ^ n = t)
    (h : a ∈ Subring.closure {a : K | ∀ n : ℕ, ∃ y, y ^ p ^ n = a}) : ∃ y, ‖y ^ p - a‖ ≤ ‖t‖ * ‖a‖ := by
  have tm n : t ∈ pows p K n := Subring.subset_closure ⟨t1.le, ht n⟩
  have sc (s a : K) : (∃ y, ‖y ^ p - a‖ ≤ ‖t‖ * ‖a‖) → ∃ y, ‖y ^ p - s ^ p * a‖ ≤ ‖t‖ * ‖s ^ p * a‖ := fun ⟨y, h⟩ =>
    ⟨s * y, by rw [mul_pow, ← mul_sub, norm_mul, norm_mul, mul_left_comm]; gcongr⟩
  obtain ⟨s, hs⟩ := ht 1
  rw [pow_one] at hs
  have key (m : ℕ) (a : K) (h : ∀ n, a ∈ pows p K n) (l : ‖t‖ ^ m < ‖a‖) : ∃ y, ‖y ^ p - a‖ ≤ ‖t‖ * ‖a‖ := by
    induction m generalizing a with
    | zero => exact ((pows_le (h 0)).not_gt (by simpa using l)).elim
    | succ m ih =>
      rcases le_total ‖t‖ ‖a‖ with k | k
      · obtain ⟨y, b, e⟩ := pows_split (h (1 + 1))
        exact ⟨y, by rw [norm_sub_rev, show a - y ^ p = t * (t * b) by rw [e, ← t2]; ring]
                     simpa only [mul_one] using norm_mul_le_of_le (le_refl ‖t‖) (norm_mul_le_of_le k (pows_le b.2))⟩
      obtain ⟨a, rfl⟩ := mul_left_surjective₀ t0 a
      simp only [norm_mul, pow_succ', mul_lt_mul_iff_right₀ (norm_pos_iff.2 t0), mul_le_iff_le_one_right (norm_pos_iff.2 t0)] at k l
      suffices ∀ n, a ∈ pows p K n by simpa only [hs] using sc s a (ih a this l)
      intro n
      obtain ⟨y, b, e⟩ := pows_split (h (n + n))
      obtain ⟨u, hu⟩ := ht n
      have m := mul_mem (tm n) b.2
      rw [← sub_add_cancel a (t * b)]
      exact add_mem (Subring.subset_closure ⟨usub k (pows_le m), y / u, by rw [div_pow, hu, div_eq_iff t0]; linear_combination b.1 * t2 - e⟩) m
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ n, t ^ m * a ∈ pows p K n := by
    induction h using Subring.closure_induction with
    | mem a h =>
      obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one t1).mul_const a).norm.eventually_le_const (u := 1) (by simp)).exists
      refine ⟨m, fun n => Subring.subset_closure ⟨hm, ?_⟩⟩
      obtain ⟨⟨u, hu⟩, y, hy⟩ := And.intro (ht n) (h n)
      exact ⟨u ^ m * y, by rw [mul_pow, pow_right_comm, hu, hy]⟩
    | zero | one => exact ⟨0, by simp⟩
    | neg _ _ h => simpa using h
    | add _ _ _ _ a b =>
      obtain ⟨⟨i, a⟩, j, b⟩ := And.intro a b
      exact ⟨i + j, fun n => by convert add_mem (mul_mem (pow_mem (tm n) j) (a n)) (mul_mem (pow_mem (tm n) i) (b n)) using 1; ring⟩
    | mul _ _ _ _ a b =>
      obtain ⟨⟨i, a⟩, j, b⟩ := And.intro a b
      exact ⟨i + j, fun n => by rw [pow_add, mul_mul_mul_comm]; exact mul_mem (a n) (b n)⟩
  rcases eq_or_ne a 0 with rfl | a0
  · exact ⟨0, by simp [hp.out.ne_zero]⟩
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (mul_ne_zero (pow_ne_zero m t0) a0)) t1
  have := sc (s ^ m)⁻¹ _ (key j _ hm hj)
  rwa [inv_pow, pow_right_comm, hs, inv_mul_cancel_left₀ (pow_ne_zero m t0)] at this

theorem root_closed {c : ℝ} (c0 : 0 < c) (c1 : c < 1) : IsClosed {a : K | ∃ y, ‖y ^ p - a‖ ≤ c * ‖a‖} := isClosed_of_closure_subset fun a h => by
  rcases eq_or_ne a 0 with rfl | a0
  · exact ⟨0, by simp [hp.out.ne_zero]⟩
  obtain ⟨b, ⟨y, h⟩, k⟩ := Metric.mem_closure_iff.1 h (c * ‖a‖) (by positivity)
  rw [dist_eq_norm'] at k
  exact ⟨y, norm_le_of_eq_add (h.trans (mul_le_mul_of_nonneg_left (root_le c1 k.le) c0.le)) k.le⟩
end

variable {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]

def IsPerf (x : Pt p R) : Prop := ∃ c < 1, ∀ a : x.H, ∃ y, ‖y ^ p - a‖ ≤ c * ‖a‖

theorem norm_p (x : Pt p R) : ‖(p : x.H)‖ < 1 := by
  rw [← map_natCast (algebraMap ℂ_[p] _), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one

open C.Rec in
theorem isPerf_spec {ι X : Type} [Fintype ι] {D : Disc p ι X} {x} (hx : x ∈ spec D) : IsPerf x := by
  have cr (c : ℂ_[p]) (n : ℕ) : ∃ y, y ^ p ^ n = algebraMap _ x.H c :=
    (IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.out.pos n)).elim fun y h => ⟨algebraMap _ _ y, by rw [← h, map_pow]⟩
  obtain ⟨t, t2, ht⟩ : ∃ t : x.H, t * t = p ∧ ∀ n : ℕ, ∃ y, y ^ p ^ n = t :=
    (IsAlgClosed.exists_eq_mul_self (p : ℂ_[p])).elim fun t h => ⟨_, by rw [← map_mul, ← h, map_natCast], cr t⟩
  have t0 : t ≠ 0 := left_ne_zero_of_mul (t2.trans_ne (Nat.cast_ne_zero.2 hp.out.ne_zero))
  have t1 : ‖t‖ < 1 := by have := norm_p x; rw [← t2, norm_mul] at this; nlinarith
  have cl := root_closed (p := p) (K := x.H) (norm_pos_iff.2 t0) t1
  have le : D.poly ⊤ ≤ ((Subring.closure {a | ∀ n : ℕ, ∃ y, y ^ p ^ n = a}).comap x.ev.toRingHom).map
      (Pi.ringHom fun z => (Hol.ev D z).toRingHom) := Subring.closure_le.2 <| by
    have e i a z : Hol.ev D z (Hol.coord D i a) = D.T z i a := Hol.ev_mk (Disc.T_mem i a) z
    rintro _ (⟨c, -, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨algebraMap _ _ c, Subring.subset_closure (by simpa using cr c), rfl⟩
    refine Set.mem_of_eq_of_mem (Finset.prod_fn .univ fun i z => D.T z i (a i)).symm (Subring.prod_mem _ fun i _ => ?_)
    generalize a i = a
    refine ⟨Hol.coord D i a, Subring.subset_closure fun n => ⟨x.ev (Hol.coord D i (ppow p (-n) * a)), ?_⟩, funext (e i a)⟩
    rw [← map_pow]; refine congrArg x.ev (Hol.ext fun z => ?_)
    rw [map_pow, e, e, ← AddChar.map_nsmul_eq_pow]
    exact congrArg _ (Subtype.ext (by simp [ppow, hp.out.ne_zero, show ((p : PInvertedNaturals p) : ℚ) = p from rfl]))
  obtain ⟨ρ, hρ, hx⟩ := Set.mem_iUnion₂.1 hx
  have (g : Hol D) := cl.closure_subset (a := x.ev g) <| Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨P, m, h⟩ := Disc.mem_holIn.1 (Hol.mem D g) ρ hρ.2 _ (half_pos hε)
    obtain ⟨P, k, rfl⟩ := le m
    exact ⟨x.ev P, root_of_closure t2 t0 t1 ht k, by rw [dist_eq_norm, ← map_sub, x.norm_ev]; exact (hx _ _ h).trans_lt (half_lt_self hε)⟩
  refine ⟨_, t1, fun a => x.denseRange_ev.induction_on a cl fun ⟨a, b⟩ => ?_⟩
  by_cases b0 : x.ev b = 0
  · exact ⟨0, by simp [b0, hp.out.ne_zero]⟩
  obtain ⟨y, h⟩ := this (a * b ^ (p - 1))
  rw [map_mul, map_pow] at h
  refine ⟨y / x.ev b, ?_⟩
  rw [← mul_div_mul_right (x.ev a) _ (pow_ne_zero (p - 1) b0), mul_pow_sub_one hp.out.ne_zero, div_pow, ← sub_div, norm_div, norm_div, ← mul_div_assoc]
  gcongr

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {ρ : Γ →* S →ₐ[ℂ_[p]] S}
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {y : Pt p S}

variable (ρ y) in
def stab : Subgroup Γ where
  carrier := {γ | y.comap (ρ γ) = y}
  one_mem' := Desc.act_one y
  mul_mem' (a : _ = _) b := by rwa [Set.mem_setOf, ← Desc.act_act, a]
  inv_mem' {γ} (a : _ = _) := (congrArg _ a).symm.trans (by rw [Desc.act_act, mul_inv_cancel, Desc.act_one])

instance : MulSemiringAction (stab ρ y) y.H := .compHom (M := y.H →+* y.H) _
  { toFun σ := (Pt.mapH (ρ σ) y σ.2).toRingHom
    map_one' := congrArg AlgHom.toRingHom (Pt.H_ext (j := .id _ _) (by simp) (by simp) (by simp))
    map_mul' σ τ := congrArg AlgHom.toRingHom (Pt.H_ext (j := (Pt.mapH (ρ σ) y σ.2).comp (Pt.mapH (ρ τ) y τ.2)) (by simp) (by simp) (by simp)) }

theorem stab_smul (σ : stab ρ y) (z : y.H) : σ • z = Pt.mapH (ρ σ) y σ.2 z := rfl
@[simp] theorem smul_ev (σ : stab ρ y) (a) : σ • y.ev a = y.ev (ρ σ a) := Pt.liftH_ev _ _ a
instance : IsIsometricSMul (stab ρ y) y.H := ⟨fun _ => Pt.isometry_liftH _ _⟩

variable (h : IsCover ρ f Z' Z)
include h

theorem smul_base (σ : stab ρ y) (z) : σ • Pt.mapH f y rfl z = Pt.mapH f y rfl z :=
  DFunLike.congr_fun (Pt.H_ext (i := (Pt.mapH (ρ σ) y σ.2).comp (Pt.mapH f y rfl)) (by simp) (by simp)
    fun a => by simpa using congrArg y.ev (DFunLike.congr_fun (h.fix σ) a)) z

variable (hy : y ∈ Z')
include hy

theorem cover_ax {z : y.H} {ε : ℝ} (hε : 0 < ε) (k : ∀ σ : stab ρ y, ‖σ • z - z‖ ≤ ε) : ∃ w, ‖z - Pt.mapH f y rfl w‖ < p ^ 3 * ε := by
  obtain ⟨a, b, l⟩ := Pt.ax (f := y.ev.comp f) (.of (.id ℂ_[p] y.H)) (s := z) hε fun Ω i j hi hj e => by
    replace hi : ∀ z, ‖i z‖ = ‖z‖ := DFunLike.congr_fun hi
    replace hj : ∀ z, ‖j z‖ = ‖z‖ := DFunLike.congr_fun hj
    have a : Pt.of (i.comp y.ev) = y := by ext; simp [hi]
    have b : Pt.of (j.comp y.ev) = y := by ext; simp [hj]
    obtain ⟨γ, e, -⟩ := h.orbit Ω (i.comp y.ev) (j.comp y.ev) (by rwa [a]) (by rwa [b]) e
    rw [← e, ← Pt.comap_of, a] at b
    rw [← Pt.H_ext (i := i.comp (Pt.mapH _ y b)) (by simp [hi]) hj (by simpa using DFunLike.congr_fun e), AlgHom.comp_apply, ← map_sub, hi, norm_sub_rev]
    exact k ⟨γ, b⟩
  change ‖y.ev (f b) * z - y.ev (f a)‖ < _ * ‖y.ev (f b)‖ at l
  have b0 : y.ev (f b) ≠ 0 := fun e => l.not_ge (by rw [e, norm_zero, mul_zero]; positivity)
  refine ⟨Pt.ev _ a / Pt.ev _ b, ?_⟩
  rwa [map_div₀, Pt.liftH_ev, Pt.liftH_ev, AlgHom.comp_apply, AlgHom.comp_apply, sub_div' b0, norm_div, div_lt_iff₀ (norm_pos_iff.2 b0), mul_comm z]

theorem stab_cont (z : y.H) : Continuous fun σ : stab ρ y => σ • z := by
  have (a : S) : Continuous fun γ => y.ev (ρ γ a) := Metric.continuous_iff'.2 fun g ε hε =>
    (((continuous_mul_const g⁻¹).tendsto' g 1 (by simp)).eventually (h.cont {y} (by simpa) isCompact_singleton (ρ g a) ε hε)).mono fun γ k => by
      rw [← AlgHom.mul_apply, ← map_mul, inv_mul_cancel_right] at k
      rw [dist_eq_norm, ← map_sub, y.norm_ev]; exact k y rfl
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨a, b, b0, l⟩ := y.exists_frac_near z hε
  refine ⟨(· • (y.ev a / y.ev b)), ?_, fun σ => hu (by rwa [dist_smul, dist_eq_norm])⟩
  simp only [div_eq_mul_inv, smul_mul', smul_inv'']
  refine .mul ?_ (.inv₀ ?_ fun σ => (smul_ne_zero_iff_ne σ).2 (mt y.ev_eq_zero.1 b0)) <;> simp only [smul_ev] <;> exact (this _).comp continuous_subtype_val

open Polynomial in
theorem stab_sep {σ : stab ρ y} (k : ∀ z : y.H, (MulAction.orbit (stab ρ y) z).Finite → σ • z = z) : σ = 1 := by
  obtain ⟨Ω, _, _, dn⟩ := Geo.exists_closure p (y.comap f).H
  have e : Pt.of ((IsScalarTower.toAlgHom ℂ_[p] _ Ω).comp (y.comap f).ev) = y.comap f := by ext; simp
  obtain ⟨ψ, hψ, e⟩ : ∃ ψ : S →ₐ[ℂ_[p]] Ω, .of ψ = y ∧ ψ.comp f = (IsScalarTower.toAlgHom ℂ_[p] _ Ω).comp (y.comap f).ev := by
    obtain ⟨ψ, m, k⟩ := h.lift Ω _ (Set.mem_of_eq_of_mem e (h.maps hy))
    obtain ⟨γ, e⟩ := h.fibre m hy (by rw [Pt.comap_of, k, e])
    exact ⟨ψ.comp (ρ γ), e, by rw [AlgHom.comp_assoc, h.fix, k]⟩
  suffices ∀ z : y.H, σ • z = z from Subtype.ext ((h.orbit Ω ψ ψ (hψ ▸ hy) (hψ ▸ hy) rfl).unique
    (AlgHom.ext fun a => by simpa using congrArg (Pt.liftH ψ hψ) (this (y.ev a))) (by ext; simp))
  let _ := Pt.algebraH ψ hψ
  let _ := (Pt.mapH f y rfl).toRingHom.toAlgebra
  have : IsScalarTower (y.comap f).H y.H Ω := .of_algebraMap_eq (DFunLike.congr_fun (Pt.H_ext (i := IsScalarTower.toAlgHom ℂ_[p] _ Ω)
    (j := (Pt.liftH ψ hψ).comp (Pt.mapH f y rfl)) (by simp) (by simp) (by simpa using DFunLike.congr_fun e.symm)))
  replace k (z : y.H) (i : IsIntegral (y.comap f).H z) := k z <| ((minpoly (y.comap f).H z).rootSet_finite y.H).subset <|
    Set.range_subset_iff.2 fun τ => rootSet_mapsTo (⟨MulSemiringAction.toRingHom _ _ τ, smul_base h τ⟩ : y.H →ₐ[(y.comap f).H] y.H)
      (mem_rootSet.2 ⟨minpoly.ne_zero i, minpoly.aeval _ _⟩)
  intro z
  suffices ∀ α, dist (algebraMap _ Ω (σ • z)) α = dist (algebraMap _ Ω z) α from
    (algebraMap y.H Ω).injective (dist_eq_zero.1 ((this _).trans (dist_self _)))
  refine dn.induction (fun α a => ?_) (isClosed_eq (by fun_prop) (by fun_prop))
  replace a := IsAlgebraic.isIntegral a
  have i : IsIntegral y.H α := a.tower_top
  have (z : y.H) : ‖(minpoly y.H α).eval z‖ = dist (algebraMap _ Ω z) α ^ (minpoly y.H α).natDegree := by
    rw [← norm_algebraMap' Ω, ← aeval_algebraMap_apply_eq_algebraMap_eval, BerkovichPoints.norm_aeval, minpoly.monic i, norm_one, one_mul,
      Multiset.map_congr (g := fun _ => dist (algebraMap _ Ω z) α) rfl fun b m => by
        have := BerkovichPoints.norm_conj i (mem_aroots.1 m).2 (Polynomial.C z - X)
        rwa [aeval_sub, aeval_sub, aeval_C, aeval_C, aeval_X, aeval_X, ← dist_eq_norm, ← dist_eq_norm, eq_comm] at this,
      Multiset.map_const', Multiset.prod_replicate, IsAlgClosed.card_aroots_eq_natDegree]
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg (minpoly.natDegree_pos i).ne', ← this, ← this, ← norm_act σ (eval z _)]
  simp only [eval_eq_sum_range, Finset.smul_sum, smul_mul', smul_pow',
    k _ (isIntegral_coeff_of_dvd _ _ (minpoly.monic a) (minpoly.monic i) (minpoly.dvd_map_of_isScalarTower _ _ α) _)]

theorem partition (P : IsPerf (y.comap f)) (G : Subgroup Γ) {V : Set Γ} (hV : V ∈ 𝓝 1) :
    ∃ (Q : Type) (_ : Fintype Q) (g : Q → G) (e : Q → y.H), (∀ q, ‖e q‖ < 1) ∧ ∑ q, e q = p ∧
      ∀ σ : stab ρ y, σ.1 ∈ G → ∃ π : Q ≃ Q, ∀ q, σ • e q = e (π q) ∧ (σ.1 * g q)⁻¹ * g (π q) ∈ V := by
  classical
  have : CompactSpace (stab ρ y) := isCompact_iff_compactSpace.1
    (show IsCompact {γ | y.comap (ρ γ) = y} by simpa using h.proper {y} (by simpa) isCompact_singleton)
  obtain ⟨s, hs⟩ := (isOpen_interior (s := V) |>.preimage continuous_subtype_val).isClosed_compl.isCompact.elim_finite_subcover
    (fun z : {z : y.H // (MulAction.orbit (stab ρ y) z).Finite} => {σ : stab ρ y | σ • z.1 ≠ z})
    (fun _ => isOpen_ne_fun (stab_cont h hy _) continuous_const) fun σ m => by_contra fun n => m (by
      rw [stab_sep h hy (σ := σ) (by simpa using n)]; exact mem_interior_iff_mem_nhds.2 hV)
  obtain ⟨N, _, _, NV, sep⟩ : ∃ N : Subgroup (stab ρ y), N.Normal ∧ N.FiniteIndex ∧ (∀ σ ∈ N, σ.1 ∈ V) ∧
      ∀ σ, (∀ z : Fix y.H N, σ • Fix.val z = Fix.val z) → σ ∈ N := by
    have (z : s) := z.1.2.to_subtype
    let φ := MulAction.toPermHom (stab ρ y) (∀ z : s, MulAction.orbit (stab ρ y) z.1.1)
    have m σ : σ ∈ φ.ker ↔ ∀ (u : ∀ z : s, MulAction.orbit (stab ρ y) z.1.1) z, σ • (u z).1 = u z :=
      Equiv.ext_iff.trans (forall_congr' fun _ => funext_iff.trans (forall_congr' fun _ => Subtype.ext_iff))
    refine ⟨φ.ker, inferInstance, inferInstance, fun σ k => interior_subset (by_contra fun n => ?_),
      fun σ k => (m σ).2 fun u z => k ⟨u z, fun τ => (m τ).1 τ.2 u z⟩⟩
    obtain ⟨z, hz, ne⟩ := Set.mem_iUnion₂.1 (hs n)
    exact ne ((m σ).1 k (fun _ => ⟨_, MulAction.mem_orbit_self _⟩) ⟨z, hz⟩)
  let _ : Fintype (stab ρ y ⧸ N) := .ofFinite _
  have : FaithfulSMul (stab ρ y ⧸ N) (Fix y.H N) := faithfulSMul_iff.2 (QuotientGroup.forall_mk.2 fun σ k =>
    (QuotientGroup.eq_one_iff σ).2 (sep σ fun z => congrArg Fix.val (k z)))
  obtain ⟨c, c1, P⟩ := P
  have p0 := hp.out.pos
  have w := purity (p := p) (G := stab ρ y ⧸ N) (L := Fix y.H N) (by rw [← Fix.norm_val, map_natCast]; exact norm_p y)
    ((algebraMap ℂ_[p] y.H).codRestrict (FixedPoints.subfield N y.H) fun c σ => AlgHom.commutes _ c)
    (QuotientGroup.forall_mk.2 fun σ c => Fix.val.injective ((Pt.mapH (ρ σ) y σ.2).commutes c)) <| (eventually_ge_nhds c1).mono fun d hd z hz => by
      obtain ⟨w, hw⟩ : Fix.val z ∈ Set.range (Pt.mapH f y rfl) := (Pt.isometry_liftH _ _).isClosedEmbedding.isClosed_range.closure_subset <|
        Metric.mem_closure_range_iff.2 fun ε hε => (cover_ax h hy (z := Fix.val z) (ε := ε / p ^ 3) (by positivity)
          fun σ => by rw [← Fix.val_smul, hz, sub_self, norm_zero]; positivity).imp fun w k => by
            rwa [mul_div_cancel₀ _ (by positivity), ← dist_eq_norm] at k
      obtain ⟨u, hu⟩ := P w
      refine ⟨⟨_, fun σ => smul_base h σ.1 u⟩, QuotientGroup.forall_mk.2 fun σ => Fix.val.injective (smul_base h σ u), ?_⟩
      show ‖Pt.mapH f y rfl u ^ p - Fix.val z‖ ≤ d * ‖Fix.val z‖
      rw [← hw, ← map_pow, ← map_sub, Pt.norm_liftH, Pt.norm_liftH]; exact hu.trans (by gcongr)
  obtain ⟨C, C1, lt⟩ := (((tendsto_id (x := 𝓝 (1 : ℝ))).const_mul ‖(p : y.H)‖).eventually_lt_const (u := 1) (by simpa using norm_p y)).exists_gt
  let Q := (G.subgroupOf (stab ρ y)).map (QuotientGroup.mk' N)
  obtain ⟨e, le, tr⟩ := exists_trace (G := Q) (L := Fix y.H N) (eq_bot_iff.2 fun σ k => Subtype.ext (w.le k)) C1
  choose g m hg using fun q : Q => Subgroup.mem_map.1 q.2
  refine ⟨Q, inferInstance, fun q => ⟨g q, m q⟩, fun q => p • Fix.val (q • e), fun q => ?_, by rw [← Finset.smul_sum, ← map_sum, tr]; simp,
    fun σ k => ⟨.mulLeft ⟨_, σ, k, rfl⟩, fun q => ⟨?_, NV ((σ * g q)⁻¹ * g _) (QuotientGroup.eq.1 ?_)⟩⟩⟩
  · dsimp only; rw [nsmul_eq_mul, norm_mul, Fix.norm_val, norm_act]; exact lt_of_le_of_lt (by rw [id]; gcongr) lt
  · dsimp only; rw [smul_comm, Equiv.coe_mulLeft, mul_smul]; rfl
  · exact Eq.trans (congrArg (_ * ·) (hg q) : (σ : _ ⧸ N) * _ = _) (hg (⟨_, σ, k, rfl⟩ * q)).symm

end ArtinSoluble.L.BerkovichSpaces.Tr
