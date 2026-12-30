import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.DistributionDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.FreeSmoothCompact
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.RationalConjugates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TameCharactersFactor
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K)

theorem circles (ι : Type) [Finite ι] (j : ℕ) : ∃ a : ℕ, ∀ (Q : MvPolynomial ι ℂ_[p]) (e : ℕ), (∀ x : ι → ℂ_[p], (∀ i, ‖x i‖ ≤ 1) → ‖Q.eval x‖ ≤ 1) →
    (∀ n : ι → ℕ, ‖Q.eval fun i => (p : ℂ_[p]) ^ j * n i‖ ≤ (p : ℝ)⁻¹ ^ (a * e)) → ∀ x : ι → ℂ_[p], (∀ i, ‖x i‖ ≤ (p : ℝ)⁻¹) → ‖Q.eval x‖ ≤ (p : ℝ)⁻¹ ^ e :=
  Circ.circles_poly ι j

structure IsBox (h : ℕ) (W : Set (GL (Fin N) K × GL (Fin N) K)) : Prop where
  le : W ⊆ Vec.cpt K N ×ˢ Vec.cpt K N
  mem : ∀ k ∈ W, ∀ z, ∀ u ∈ lev K N h, ∀ u' ∈ lev K N h, (Vec.cen N F z * k.1 * u, Vec.cen N F z⁻¹ * k.2 * u') ∈ W

def monom (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (x : GL (Fin N) K) : ℂ_[p] :=
  algHom D x.det * ∏ σ, ∏ i, ∏ j, embIn ℂ_[p] σ (x⁻¹ i j) ^ m σ i j

variable (N) in
def base (h : ℕ) : Set (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) :=
  {f | ∃ W m D, ∃ g ∈ Vec.cpt K N, IsBox F h W ∧ f = W.indicator fun k => monom m D (k.1 * g * k.2)}

variable (N) in
def nearCen (h : ℕ) : Set (GL (Fin N) K) := {x | ∃ z, Vec.cen N F z * x ∈ lev K N h}

def Par.Holds (P : Par N) (h a : ℕ) : Prop := ∀ (d : GL (Fin N) K × GL (Fin N) K →₀ ℤ) (e : ℕ),
  (∀ g ∈ base N F h, ‖d.sum fun k n => n * g k‖ ≤ (p : ℝ)⁻¹ ^ (a * e)) →
  ∀ f ω, ‖d.sum fun k n => n * (P.coef f ω k.1 * (nearCen N F h).indicator (P.hi ω.w) k.2)‖ ≤ (p : ℝ)⁻¹ ^ e

namespace Circ
open Vec.OverconvergentVectorExistence (compactSubgroupGL)
variable {h : ℕ} {x g : GL (Fin N) K}

inductive Reg : (GL (Fin N) K → ℂ_[p]) → Prop
  | mon {φ} (c : ℂ_[p]) (m D) : ‖c‖ ≤ 1 → (∀ x, φ x = c * monom m D x) → Reg φ
  | add {φ ψ} : Reg φ → Reg ψ → Reg fun x => φ x + ψ x

namespace Reg
variable {φ ψ : GL (Fin N) K → ℂ_[p]} {J : Type}
theorem const {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : Reg fun _ : GL (Fin N) K => c := mon c 0 0 h (by simp [monom, algHom_apply])
theorem det (D : Emb p K → ℤ) : Reg fun x : GL (Fin N) K => algHom D x.det := mon 1 0 D norm_one.le (by simp [monom])

theorem mul (h : Reg φ) (k : Reg ψ) : Reg fun x => φ x * ψ x := by
  induction h with
  | add _ _ a b => simpa only [add_mul] using a.add b
  | mon c m D c1 e =>
    induction k with
    | add _ _ a b => simpa only [mul_add] using a.add b
    | mon c' m' D' c1' e' =>
      refine mon (c * c') (m + m') (D + D') (mul_le c1 c1') fun x => ?_
      simp only [e, e', monom, algHom_apply, Pi.add_apply, pow_add, fun σ => zpow_add₀ ((map_ne_zero (embIn ℂ_[p] σ)).2 x.det.ne_zero), Finset.prod_mul_distrib]
      ring

theorem sum {S : Finset J} {φ : J → GL (Fin N) K → ℂ_[p]} (h : ∀ j, Reg (φ j)) : Reg fun x => ∑ j ∈ S, φ j x :=
  Finset.sum_fn S φ ▸ Finset.sum_induction φ Reg (fun _ _ => add) (const (c := 0) (by simp)) fun j _ => h j
theorem prod {S : Finset J} {φ : J → GL (Fin N) K → ℂ_[p]} (h : ∀ j, Reg (φ j)) : Reg fun x => ∏ j ∈ S, φ j x :=
  Finset.prod_fn S φ ▸ Finset.prod_induction φ Reg (fun _ _ => mul) (const norm_one.le) fun j _ => h j
theorem pow (h : Reg φ) (n : ℕ) : Reg fun x => φ x ^ n := by simpa using prod (S := .range n) fun _ => h

variable (σ : Emb p K) (i j : Fin N)

theorem inv : Reg fun x : GL (Fin N) K => embIn ℂ_[p] σ (x⁻¹ i j) :=
  mon 1 (fun τ a b => if b = j then if a = i then if τ = σ then 1 else 0 else 0 else 0) 0 norm_one.le (by simp [monom, algHom_apply])

theorem entry : Reg fun x : GL (Fin N) K => embIn ℂ_[p] σ (x i j) := by
  have e (x : GL (Fin N) K) : x i j = x.det * (x⁻¹).val.adjugate i j := by
    have := Matrix.inv_def (x⁻¹).val
    rw [← Matrix.coe_units_inv, inv_inv, show (x⁻¹).val.det = (x.det⁻¹ : Kˣ) from rfl, Ring.inverse_unit, inv_inv] at this
    exact congrFun₂ this i j
  rw [funext fun x => congrArg (embIn ℂ_[p] σ) (e x)]
  simp only [Matrix.adjugate_apply, Matrix.det_apply', map_mul, map_sum, map_prod, map_intCast, Matrix.updateRow_apply]
  refine mul ?_ (sum fun π => mul (const (IsUltrametricDist.norm_intCast_le_one _ _)) (prod fun a => ?_))
  · simpa only [algHom_apply, pow_ite, zpow_one, zpow_zero, Fintype.prod_ite_eq'] using det (N := N) fun τ => if τ = σ then 1 else 0
  by_cases h : π a = j <;> simp only [h, if_true, if_false]
  exacts [const (by rw [Pi.single_apply]; split_ifs <;> simp), inv σ _ _]

theorem conj (o : Bool) {a b : GL (Fin N) K} (ha : a ∈ compactSubgroupGL K N) (hb : b ∈ compactSubgroupGL K N) : Reg fun x : GL (Fin N) K => (mats (a * idOrInverseTranspose o x * b).val σ - 1) i j := by
  simp only [Matrix.sub_apply]
  simp only [sub_eq_add_neg, mats, Matrix.map_apply, Units.val_mul, Matrix.mul_apply, map_sum, map_mul]
  refine add (sum fun c => mul (sum fun d => mul (const ((Vec.FarTwistSite.norm_embIn _ _).trans_le (ha.1 _ _))) ?_)
    (const ((Vec.FarTwistSite.norm_embIn _ _).trans_le (hb.1 _ _)))) (const ((norm_neg _).trans_le (Bd.one i j)))
  cases o
  exacts [inv σ c d, entry σ d c]

theorem le (h : Reg φ) {T : Finset J} {c : J → ℂ_[p]} {π : J → GL (Fin N) K} {ε : ℝ} (H : ∀ m D, ‖∑ x ∈ T, c x * monom m D (π x)‖ ≤ ε) :
    ‖∑ x ∈ T, c x * φ (π x)‖ ≤ ε := by
  induction h with
  | add _ _ a b => simpa only [mul_add, Finset.sum_add_distrib] using add_le a b
  | mon a m D c1 e => simpa only [e, Finset.mul_sum, mul_left_comm a] using mul_le c1 (H m D)
end Reg

theorem orient_orient₂ (o) (x : GL (Fin N) K) : idOrInverseTranspose o (idOrInverseTranspose o x) = x := by cases o <;> rfl

theorem ori_mem_cptG (o) (m : x ∈ compactSubgroupGL K N) : idOrInverseTranspose o x ∈ compactSubgroupGL K N := by
  cases o
  exacts [⟨fun i j => (inv_mem m).1 j i, (congrArg norm (Matrix.det_transpose (x⁻¹).val)).trans (inv_mem m).2⟩, m]

theorem ori_mem_lev (o) (m : x ∈ lev K N h) : idOrInverseTranspose o x ∈ lev K N h := by
  cases o
  · exact mem_lev.2 fun i j => by rw [← Matrix.transpose_one]; exact mem_lev.1 (inv_mem m) j i
  · exact m

theorem iw_le_cptG : iwahoriSubgroup₈ K N ≤ compactSubgroupGL K N := fun _ m => (mem_iwahori_iff₆.1 m).1

theorem conj_lev (hg : g ∈ compactSubgroupGL K N) (m : x ∈ lev K N h) : g * x * g⁻¹ ∈ lev K N h := by
  rw [mem_lev, Units.val_mul, Matrix.coe_units_inv]
  exact Bd.conj₁ (A := g.val) (B := x.val) hg.1 hg.2 (mem_lev.1 m)

theorem bd_lev (m : x ∈ lev K N h) (σ : Emb p K) : Bd ((p : ℝ)⁻¹ ^ (h + 1)) (mats x.val σ - 1) := fun i j => by
  have := mem_lev.1 m i j
  rwa [← Vec.FarTwistSite.norm_embIn σ, Matrix.sub_apply, map_sub, Matrix.one_apply, apply_ite (embIn ℂ_[p] σ), map_one, map_zero] at this

theorem cen_comm (z) (x : GL (Fin N) K) : Vec.cen N F z * x = x * Vec.cen N F z := Units.ext (Algebra.commutes (Vec.ofUnramifiedQuadraticIntegers F z.1) x.val)

theorem centralElement_mem_iwahori (z) : Vec.cen N F z ∈ iwahoriSubgroup₈ K N := mem_iwahori_iff₆.2 ⟨Vec.GroupRingFactorisation.cen_mem F z, fun i j l => by
  rw [show Vec.cen N F z i j = 0 from Matrix.diagonal_apply_ne _ l.ne']; simp⟩

theorem ori_mem_nearCen (o) (m : x ∈ nearCen N F h) : idOrInverseTranspose o x ∈ nearCen N F h := by
  cases o
  swap; · exact m
  obtain ⟨z, m⟩ := m
  refine ⟨z⁻¹, ?_⟩
  rw [← show idOrInverseTranspose false (Vec.cen N F z) = Vec.cen N F z⁻¹ from Units.ext (Matrix.diagonal_transpose _), ← map_mul]
  exact ori_mem_lev _ m

theorem mem_iwahori_of_mem_nearCen (m : x ∈ nearCen N F h) : x ∈ iwahoriSubgroup₈ K N := m.elim fun z m => (mul_mem_cancel_left (centralElement_mem_iwahori F z)).1 (lev_le m)

def box (o : Bool) (h : ℕ) (a : GL (Fin N) K) : Set (GL (Fin N) K × GL (Fin N) K) := {k | k.2 ∈ nearCen N F h ∧ a⁻¹ * idOrInverseTranspose o (k.1 * k.2) ∈ lev K N h}

theorem idOrInverseTranspose_mem_iwahori_of_mem_box {o k} (hg : g ∈ iwahoriSubgroup₈ K N) (m : k ∈ box F o h g) : idOrInverseTranspose o k.1 ∈ iwahoriSubgroup₈ K N := by
  have := lev_le m.2
  rwa [mul_mem_cancel_left (inv_mem hg), map_mul, mul_mem_cancel_right (mem_iwahori_of_mem_nearCen F (ori_mem_nearCen F o m.1))] at this

theorem isBox (o) (hg : g ∈ iwahoriSubgroup₈ K N) : IsBox F h (box F o h g) := by
  refine ⟨fun k m => ⟨orient_orient₂ o k.1 ▸ ori_mem_cptG o (iw_le_cptG (idOrInverseTranspose_mem_iwahori_of_mem_box F hg m)), iw_le_cptG (mem_iwahori_of_mem_nearCen F m.1)⟩, fun k m z u hu v hv => ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht⟩ := m.1
    exact ⟨t * z, by simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left] using mul_mem ht hv⟩
  have e : Vec.cen N F z * k.1 * u * (Vec.cen N F z⁻¹ * k.2 * v) = k.1 * k.2 * (k.2⁻¹ * u * k.2⁻¹⁻¹ * v) := by
    rw [mul_assoc _ _ u, cen_comm F z]; simp only [map_inv, mul_assoc, mul_inv_cancel_left, inv_inv]
  dsimp only
  rw [e, map_mul, ← mul_assoc]
  exact mul_mem m.2 (ori_mem_lev o (mul_mem (conj_lev (inv_mem (iw_le_cptG (mem_iwahori_of_mem_nearCen F m.1))) hu) hv))

include F in
theorem hasQuad : HasQuad K := ⟨fun x e => by
  obtain rfl | x0 := eq_or_ne x 0
  · exact zero_mem _
  have : 1 < p ^ 2 := one_lt_pow₀ (Fact.out : p.Prime).one_lt two_ne_zero
  refine F.le (IntermediateField.subset_adjoin _ _ ((Polynomial.mem_nthRootsFinset (by omega) _).2 (mul_right_cancel₀ x0 ?_)))
  rw [← pow_succ, Nat.sub_add_cancel this.le, e, one_mul]⟩

theorem mats_scalar (z : K) (σ : Emb p K) : mats (algebraMap K (Matrix (Fin N) (Fin N) K) z) σ = algebraMap ℂ_[p] _ (embIn ℂ_[p] σ z) :=
  Matrix.diagonal_map (map_zero _)

variable [HasQuad K] (hp : 2 < p) {s : Bool} {𝒱 : Weight N}
include hp

theorem apply_cen (f : Crit K s 𝒱) (ω : AffinoidPoint K N) (z) (m : x ∈ iwahoriSubgroup₈ K N) :
    f (ω.mul (Vec.cen N F z * x)) = chi s 𝒱 ω.w (mats (Vec.cen N F z).val) * f (ω.mul x) := by
  have e : ∀ σ, mats (Vec.cen N F z).val σ = _ := mats_scalar (Vec.ofUnramifiedQuadraticIntegers F z.1)
  rw [← ω.mul_mul (iwahori_le_monoid (centralElement_mem_iwahori F z)) (iwahori_le_monoid m), ← ω.mul_w x]
  refine Crit.apply_mul hp f (fun σ => by rw [e]; exact Matrix.blockTriangular_diagonal _) (AffinoidPoint.mul_w _ _) ((AffinoidPoint.mul_y _ (iwahori_le_monoid (centralElement_mem_iwahori F z))).trans (funext fun σ => ?_))
  rw [Pi.mul_apply, Pi.mul_apply, e, Algebra.commutes]

theorem exists_inIdentityComponent_crit_eq (f : Crit K s 𝒱) (ω : AffinoidPoint K N) : ∃ (f' : Crit K s 𝒱) (y : Mats K N) (hy : InIdentityComponent y), ∀ x ∈ iwahoriSubgroup₈ K N, f (ω.mul x) = f' ((hy.om ω.le).mul x) := by
  obtain ⟨z, z1, b, m⟩ := ω.mem
  have hy : InIdentityComponent (K := K) fun σ => .of fun i j => ω.y σ i j / embIn ℂ_[p] σ z :=
    ⟨fun σ i j => by rw [Matrix.of_apply, norm_div, Vec.FarTwistSite.norm_embIn]; exact div_le_one_of_le₀ (b σ i j) (norm_nonneg _), m⟩
  have e : (dg N 0 z).val = algebraMap K _ z.1 := rfl
  have d : dg N 0 z ∈ mon K N := stepDiagonal_mem_monoid z1
  refine ⟨Crit.act s 𝒱 (dg N 0 z) f, _, hy, fun x hx => ?_⟩
  rw [Crit.act_apply hp d, AffinoidPoint.mul_mul _ d (iwahori_le_monoid hx), show dg N 0 z * x = x * dg N 0 z from Units.ext (Algebra.commutes z.1 x.val), ← AffinoidPoint.mul_mul _ (iwahori_le_monoid hx) d,
    show (hy.om ω.le).mul (dg N 0 z) = ω from AffinoidPoint.ext (AffinoidPoint.mul_w _ _) ?_]
  ext σ i j
  rw [AffinoidPoint.mul_y _ d, Pi.mul_apply, e, mats_scalar, ← Algebra.smul_def]
  exact mul_div_cancel₀ _ ((map_ne_zero _).2 z.ne_zero)

theorem sl_act (f : Crit K s 𝒱) {w : ℂ_[p]} (hw : ‖w‖ ≤ 1) {y} (hy : InIdentityComponent y) (hg : g ∈ iwahoriSubgroup₈ K N) (m : x ∈ lev K N h) (le : deep K ≤ h) :
    sl (Crit.act s 𝒱 g f) hw (mats x.val * y) = f ((hy.om hw).mul (g * x)) := by
  have o := hy.mul fun σ => (bd_lev m σ).mono (qle (a := deep K) (by omega))
  rw [sl, dif_pos o, Crit.act_apply hp (iwahori_le_monoid hg), ← AffinoidPoint.mul_mul _ (iwahori_le_monoid hg) (iwahori_le_monoid (lev_le m)),
    show (hy.om hw).mul x = o.om hw from AffinoidPoint.ext (AffinoidPoint.mul_w _ _) (AffinoidPoint.mul_y _ (iwahori_le_monoid (lev_le m)))]

variable (P : Par N) (d : GL (Fin N) K × GL (Fin N) K →₀ ℤ)

def supp (h : ℕ) : Finset (GL (Fin N) K × GL (Fin N) K) := {k ∈ d.support | idOrInverseTranspose P.o k.1 ∈ iwahoriSubgroup₈ K N ∧ k.2 ∈ nearCen N F h}
def mass (k : GL (Fin N) K × GL (Fin N) K) : ℂ_[p] := d k * (P.cut k.1 * P.cut k.2)

omit hp in
theorem norm_alg (m : x ∈ compactSubgroupGL K N) (D) : ‖(algHom D x.det : ℂ_[p])‖ = 1 := by
  simp only [algHom_apply, norm_prod, norm_zpow, Vec.FarTwistSite.norm_embIn, m.2, one_zpow, Finset.prod_const_one]

omit hp in
theorem norm_mass (k) : ‖mass P d k‖ ≤ 1 := by
  have (x : GL (Fin N) K) : ‖P.cut x‖ ≤ 1 := by
    unfold Par.cut; split_ifs with m
    exacts [(norm_alg (orient_orient₂ P.o x ▸ ori_mem_cptG _ (iw_le_cptG m)) _).le, by simp]
  exact mul_le (IsUltrametricDist.norm_intCast_le_one _ _) (mul_le (this _) (this _))

omit hp in
theorem sum_le_of {X : Type} {T : Finset X} {a b : X → ℂ_[p]} {ε : ℝ} (e : ∀ k ∈ T, a k = b k) (l : ‖∑ k ∈ T, b k‖ ≤ ε) : ‖∑ k ∈ T, a k‖ ≤ ε := by
  rwa [Finset.sum_congr rfl e]

set_option maxHeartbeats 400000 in
theorem rational (le : deep K ≤ h) {e : ℕ} (H : ∀ g ∈ base N F h, ‖d.sum fun k n => n * g k‖ ≤ (p : ℝ)⁻¹ ^ ((deep K + 1) * e))
    (f : Crit K s 𝒱) {w : ℂ_[p]} (hw : ‖w‖ ≤ 1) {y} (hy : InIdentityComponent y) (hg : g ∈ compactSubgroupGL K N) :
    ‖∑ k ∈ supp F P d h, mass P d k * f ((hy.om hw).mul (idOrInverseTranspose P.o k.1 * (g * idOrInverseTranspose P.o k.2 * g⁻¹)))‖ ≤ (p : ℝ)⁻¹ ^ e := by
  let π (k : GL (Fin N) K × GL (Fin N) K) : GL (Fin N) K ⧸ lev K N h := idOrInverseTranspose P.o (k.1 * k.2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) fun _ => Finset.mem_image_of_mem π]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (qe _).le fun c hc => ?_
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ iwahoriSubgroup₈ K N, (a : GL (Fin N) K ⧸ lev K N h) = c := by
    obtain ⟨k, hk, e⟩ := Finset.mem_image.1 hc
    obtain ⟨-, a, b⟩ := Finset.mem_filter.1 hk
    exact ⟨idOrInverseTranspose P.o (k.1 * k.2), by rw [map_mul]; exact mul_mem a (mem_iwahori_of_mem_nearCen F (ori_mem_nearCen F P.o b)), e⟩
  rw [show {k ∈ supp F P d h | π k = a} = {k ∈ d.support | k ∈ box F P.o h a} by
    rw [supp, Finset.filter_filter]
    exact Finset.filter_congr fun k _ => ⟨fun m => ⟨m.1.2, QuotientGroup.eq.1 m.2.symm⟩, fun m => ⟨⟨idOrInverseTranspose_mem_iwahori_of_mem_box F ha m, m.1⟩, (QuotientGroup.eq.2 m.2).symm⟩⟩]
  set T := {k ∈ d.support | k ∈ box F P.o h a}
  have mem (k) (hk : k ∈ T) : a⁻¹ * idOrInverseTranspose P.o (k.1 * idOrInverseTranspose P.o g * k.2) * g⁻¹ ∈ lev K N h := by
    obtain ⟨-, m, m'⟩ := Finset.mem_filter.1 hk
    obtain ⟨z, hz⟩ := ori_mem_nearCen F P.o m
    have := mul_mem (mul_mem m' (inv_mem hz)) (conj_lev hg hz)
    rw [← mul_assoc g, ← cen_comm F z g] at this
    simpa only [map_mul, orient_orient₂, mul_inv_rev, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] using this
  refine sum_le_of (fun k hk => ?_) (step1 (e := e) (T := T) (nice hp hw (Crit.act s 𝒱 a f)) hy (norm_mass P d)
    (u := fun k => mats (a⁻¹ * idOrInverseTranspose P.o (k.1 * idOrInverseTranspose P.o g * k.2) * g⁻¹).val) (fun k hk σ => (bd_lev (mem k hk) σ).mono (qle (by omega))) fun m => ?_)
  · rw [sl_act hp f hw hy ha (mem k hk) le]
    simp only [map_mul, orient_orient₂, mul_assoc, mul_inv_cancel_left]
  have := ((Reg.det (N := N) fun _ : Emb p K => P.k).mul (Reg.prod (S := .univ) fun t : Emb p K × Fin N × Fin N => (Reg.conj t.1 t.2.1 t.2.2 P.o (inv_mem (iw_le_cptG ha)) (inv_mem hg)).pow (m t))).le
    (T := T) (c := fun k => d k) (π := fun k => k.1 * idOrInverseTranspose P.o g * k.2) (ε := (p : ℝ)⁻¹ ^ ((deep K + 1) * e)) fun m D => by
      simpa only [T, Finsupp.sum, Finset.sum_filter, Set.indicator_apply, mul_ite, mul_zero] using H _ ⟨_, m, D, _, ori_mem_cptG P.o hg, isBox F P.o ha, rfl⟩
  rw [← one_mul ‖_‖, ← norm_alg (ori_mem_cptG P.o hg) fun _ => P.k, ← norm_mul, Finset.mul_sum]
  refine sum_le_of (fun k hk => ?_) this
  have b := (Finset.mem_filter.1 hk).2
  rw [mass, Par.cut, Par.cut, if_pos (idOrInverseTranspose_mem_iwahori_of_mem_box F ha b), if_pos (mem_iwahori_of_mem_nearCen F (ori_mem_nearCen F _ b.1))]
  generalize Finset.prod (M := ℂ_[p]) _ _ = r
  simp only [map_mul, Units.val_mul]; ring

set_option maxHeartbeats 800000 in
theorem holder : ∃ h a, P.Holds F h a := by
  obtain ⟨h₀, a, S⟩ := steps K P.s P.𝒱 hp
  obtain ⟨h, h1, h2⟩ := exists_ge_ge h₀ (deep K)
  refine ⟨h, (deep K + 1) * a, fun d e H f₀ ω => ?_⟩
  obtain ⟨f, y, hy, ef⟩ := exists_inIdentityComponent_crit_eq hp f₀ ω
  have (k : GL (Fin N) K × GL (Fin N) K) : ∃ z, ∃ κ ∈ iwahoriSubgroup₈ K N, k ∈ supp F P d h → Vec.cen N F z * idOrInverseTranspose P.o k.2 ∈ lev K N h ∧ idOrInverseTranspose P.o k.1 = Vec.cen N F z * κ := by
    by_cases hk : k ∈ supp F P d h
    · obtain ⟨-, a, b⟩ := Finset.mem_filter.1 hk
      exact (ori_mem_nearCen F P.o b).imp fun z hz => ⟨_, mul_mem (inv_mem (centralElement_mem_iwahori F z)) a, fun _ => ⟨hz, (mul_inv_cancel_left _ _).symm⟩⟩
    · exact ⟨1, 1, one_mem _, hk.elim⟩
  choose z κ hκ hz eκ using this
  refine le_of_eq_of_le (congrArg _ ?_) (S (h + 1) (by omega) e ω.w _ (supp F P d h) (fun k y => mass P d k * sl (Crit.act P.s P.𝒱 (κ k) f) ω.le y)
    (fun k => mats (Vec.cen N F (z k) * idOrInverseTranspose P.o k.2).val) ω.le ⟨fun k => (nice hp _ _).smul (norm_mass P d k), fun k hk => bd_lev (hz k hk), fun y hy g hg => ?_⟩ y hy)
  · rw [supp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    split_ifs with m
    · have t {x} (m : x ∈ iwahoriSubgroup₈ K N) : top P.s P.𝒱 ω.w (mats x.val) = Crit.of P.s P.𝒱 (top P.s P.𝒱) ((InIdentityComponent.one.om ω.le).mul x) := by
        rw [Crit.of_top hp, AffinoidPoint.mul_w, AffinoidPoint.mul_y _ (iwahori_le_monoid m)]; exact congrArg _ (mul_one _).symm
      have i := mem_iwahori_of_mem_nearCen F (ori_mem_nearCen F P.o m.2)
      rw [Set.indicator_of_mem m.2, Par.coef, Par.hi, ef _ m.1, eκ k (Finset.mem_filter.2 ⟨hk, m⟩), t (mul_mem (centralElement_mem_iwahori F _) i), t i,
        apply_cen F hp _ _ _ i, apply_cen F hp _ _ _ (hκ k), sl, dif_pos hy, Crit.act_apply hp (iwahori_le_monoid (hκ k)), mass]
      simp only [show ∀ (y : Mats K N) (h : InIdentityComponent y), (h.om ω.le).w = ω.w from fun _ _ => rfl]; ring
    obtain m | m := not_and_or.1 m
    · rw [Par.coef, Par.cut, if_neg m, zero_mul, zero_mul, mul_zero]
    · rw [Set.indicator_of_notMem m, mul_zero, mul_zero]
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun k hk => ?_)) (rational F hp P d h2 (e := a * e) (by rwa [← mul_assoc]) f ω.le hy hg)
  have c (x : GL (Fin N) K) : cj (mats g.val) (mats x.val) = mats (g * x * g⁻¹).val := by
    rw [Units.val_mul, Units.val_mul, mats_mul, mats_mul]
    funext σ
    have : mats g.val σ * mats g⁻¹.val σ = 1 := by rw [← Pi.mul_apply, ← mats_mul, g.mul_inv, mats_one, Pi.one_apply]
    rw [cj, Pi.mul_apply, Pi.mul_apply, Matrix.inv_eq_right_inv this]
  rw [c, sl_act hp f ω.le hy (hκ k) (conj_lev hg (hz k hk)) h2, eκ k hk, ← mul_assoc g, ← cen_comm F _ g, cen_comm F _ (κ k)]
  simp only [mul_assoc]
end Circ

theorem Par.holder (hp : 2 < p) (P : Par N) : ∃ h a, P.Holds F h a := have := Circ.hasQuad F; Circ.holder F hp P

end ArtinAllFields.EF.An
