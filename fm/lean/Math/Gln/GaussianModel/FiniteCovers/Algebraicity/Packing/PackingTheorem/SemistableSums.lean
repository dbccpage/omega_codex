import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.GradedPieces
import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.PathToFit

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag Filter Real Finset
variable {E : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [CompleteSpace E] {ι : Type} [Fintype ι] {u η σ w w₁ : ℝ} {n N : ℕ}

omit [CompleteSpace E] in
theorem Within.shrink {F : Flag E} {c : ℝ} (h : Within 1 F) (k : c ∈ Set.Icc 0 1) : Within 1 (c • F) := (h.smul k.1).mono (by simpa using k.2)

theorem Term.sum {κ T : Type*} [Fintype κ] [Lattice T] [BoundedOrder T] {U : κ → Type*} [∀ p, Lattice (U p)] [∀ p, BoundedOrder (U p)]
    (φ : ∀ p, BoundedLatticeHom T (U p)) {j : E → T} (copy : IsCopy j) (one : rk (⊤ : E) = 1) {ν : ∀ p, U p → ℝ} {L : ∀ p, Flag E → U p → ℝ}
    (h : ∀ p, Term (fun e => φ p (j e)) (ν p) (L p)) {c : ℝ} (c0 : 0 ≤ c) :
    Term j (fun A => c * ∑ p, ν p (φ p A)) fun F A => c * ∑ p, L p F (φ p A) := by
  have le {f g : κ → ℝ} (l : ∀ p, f p ≤ g p) := mul_le_mul_of_nonneg_left (sum_le_sum fun p (_ : p ∈ univ) => l p) c0
  refine ⟨one, copy, fun _ _ l => le fun p => (h p).mono (OrderHomClass.mono _ l), fun e => ?_, by simp [(h _).bot], fun f g k l => ?_,
    fun A a b => ?_, fun l f => ?_, fun {m F G} A l f g => ?_, fun A l f a b => ?_⟩
  · simp only [fun p => (h p).fresh e, TopHomClass.map_top, ← sum_mul, mul_assoc]
  · simpa only [sum_sub_distrib, mul_sub] using le fun p => (h p).incr f g k (OrderHomClass.mono (φ p) l)
  · have x := le fun p => (abs_le.1 ((h p).level (φ p A) a b)).1
    have y := le fun p => (abs_le.1 ((h p).level (φ p A) a b)).2
    simp only [sum_sub_distrib, sum_neg_distrib, ← mul_sum] at x y
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have := le fun p => (h p).top l f
    simp only [sum_add_distrib, ← mul_sum, TopHomClass.map_top] at this ⊢
    linarith
  · have := le fun p => (h p).add (φ p A) l f g
    simp only [sum_add_distrib, ← mul_sum, TopHomClass.map_top, dot, MeasureTheory.integral_const_mul, InfHomClass.map_inf] at this ⊢
    rw [MeasureTheory.integral_finsetSum _ fun p _ => ((h p).falls (g.mono (by linarith)) _).integrableOn 0]
    linarith
  · have := le fun p => (h p).concave (φ p A) l f a b
    simp only [sum_add_distrib, ← mul_sum, TopHomClass.map_top] at this ⊢
    linarith

variable (E ι) in
structure Segments (η : ℝ) where
  R : Flag E
  F : ι → Flag E
  v : ℝ
  one : rk (⊤ : E) = 1
  withinOneSegments : Within 1 R
  wF (x) : Within 1 (F x)
  mean (x) : (F x).mean = R.mean
  mem : v ∈ Set.Icc 0 2
  far (x) : v - η ≤ d2 R (F x) ^ 2

variable (E ι) in
structure Family (u : ℝ) where
  κ : Type
  [fintype : Fintype κ]
  P : κ → Piece E ι
  σ : κ → ℝ
  stable (p) : (P p).Stable u (σ p)

attribute [instance] Family.fintype

abbrev Piece.Sub (P : Piece E ι) := {A // P.T.InvolvesFinitelyManyFactors A}

instance (P : Piece E ι) : Lattice P.Sub := Subtype.lattice (fun _ _ => P.T.isLat.sup) fun _ _ => P.T.isLat.inf
instance (P : Piece E ι) : BoundedOrder P.Sub := Subtype.boundedOrder P.T.isLat.bot P.T.isLat.top

namespace Family
variable (Q : Family E ι u) (D : Segments E ι η)

def mass : ℝ := ∑ p, (Q.P p).ν₀ u ⊤

structure Good (w₁ σ : ℝ) : Prop where
  pos : 0 < Q.mass
  small : ∑ p, Q.σ p ≤ Q.mass * σ
  fits : ∀ᶠ n in atTop, ∀ w ∈ Set.Icc σ w₁, ∑ p, (Q.P p).marked u n (w • D.R) (w • D.F ·) ≤ Q.mass * exp (D.v / 2 * w ^ 2 + σ)

abbrev Sub := ∀ p, (Q.P p).Sub

def proj (p) : BoundedLatticeHom Q.Sub (Q.P p).L := ⟨⟨⟨fun A => A p, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩

def copy (n : ℕ) (e : E) : Q.Sub := fun p => ⟨(Q.P p).T.copy n e, ((Q.P p).T.eventually_copy_mem_stage n).mono fun _ h => h e⟩

variable {Q D} (h : Q.Good D w₁ σ) (hu : u ∈ Set.Ioo 0 1) (r : ∀ p, (Q.P p).Ready N) (mesh : Mesh η n)

omit [CompleteSpace E] in
include r in
theorem isCopy : IsCopy (Q.copy N) :=
  ⟨funext fun _ => Subtype.ext (Map.bot _), funext fun _ => Subtype.ext (Map.top _), fun _ _ => funext fun p => Subtype.ext ((r p).fresh.inf ..)⟩

def Good.setup : Setup E Q.Sub ι where
  j := Q.copy N
  ν₀ A := Q.mass⁻¹ * ∑ p, (Q.P p).ν₀ u (A p)
  L₀ F A := Q.mass⁻¹ * ∑ p, -1 * (val (-u⁻¹) ((Q.P p).X + (u • F).map ((Q.P p).T.copy N)) (A p) - (Q.P p).ν₀ u (A p))
  ν x A := Q.mass⁻¹ * ∑ p, (Q.P p).ν u x (A p)
  L x F A := Q.mass⁻¹ * ∑ p, 1 * (val (1 - u)⁻¹ ((Q.P p).F x + ((1 - u) • F).map ((Q.P p).T.copy N)) (A p) - (Q.P p).ν u x (A p))
  R := (1 - u) • D.R
  F x := u • D.F x
  σ := σ
  η := η
  n := n
  mesh := mesh
  term₀ := Term.sum Q.proj (isCopy r) D.one (fun p => (r p).fresh.term_smul (r p).x D.one (Q.P p).x.bdd hu.1 (.inr rfl) (neg_one_mul _))
    (inv_pos.2 h.pos).le
  terms x := Term.sum Q.proj (isCopy r) D.one
    (fun p => (r p).fresh.term_smul ((r p).f x) D.one ((Q.P p).f x).bdd (sub_pos.2 hu.2) (.inl rfl) (one_mul _)) (inv_pos.2 h.pos).le
  super₀ g A B := by
    have := mul_le_mul_of_nonneg_left (sum_le_sum fun p (_ : p ∈ univ) =>
      ((Q.P p).x.bdd.add ((g.bdd.smul u).map ((Q.P p).T.copy N))).val_root hu.1 (A p) (B p)) (inv_pos.2 h.pos).le
    simp only [sum_add_distrib] at this
    simp only [← mul_sum, sum_sub_distrib, show ∀ p, ((A ⊔ B) p).1 = (A p).1 ⊔ B p from fun _ => rfl,
      show ∀ p, ((A ⊓ B) p).1 = (A p).1 ⊓ B p from fun _ => rfl]
    linarith
  super x _ g A B := by
    have := mul_le_mul_of_nonneg_left (sum_le_sum fun p (_ : p ∈ univ) =>
      (((Q.P p).f x).bdd.add ((g.bdd.smul (1 - u)).map ((Q.P p).T.copy N))).val_end (sub_pos.2 hu.2) (A p) (B p)) (inv_pos.2 h.pos).le
    simp only [sum_add_distrib] at this
    simp only [← mul_sum, sum_sub_distrib, show ∀ p, ((A ⊔ B) p).1 = (A p).1 ⊔ B p from fun _ => rfl,
      show ∀ p, ((A ⊓ B) p).1 = (A p).1 ⊓ B p from fun _ => rfl]
    linarith
  total := inv_mul_cancel₀ h.pos.ne'
  stable A := by
    rw [← mul_sum, sum_comm, inv_mul_le_iff₀ h.pos, mul_add, mul_inv_cancel_left₀ h.pos.ne']
    grw [← h.small, ← sum_add_distrib]
    exact sum_le_sum fun p _ => (Q.stable p).le (A p).2
  full := by
    rw [← mul_sum, sum_comm, le_inv_mul_iff₀ h.pos, mul_one_sub]
    grw [← h.small, mass, ← sum_sub_distrib]
    exact sum_le_sum fun p _ => (Q.stable p).full
  withinOne := D.withinOneSegments.shrink ⟨sub_nonneg.2 hu.2.le, sub_le_self _ hu.1.le⟩
  wF x := (D.wF x).shrink (Set.Ioo_subset_Icc_self hu)

theorem Good.exists_fit_of_semistable_sum (w0 : 0 < w) (deep : 10 ^ 4 * (n * w) ≤ u * (1 - u) * η) (cube : 4 * σ ≤ w ^ 3) (mem : u * (1 - u) * w ∈ Set.Icc σ w₁)
    (fits : ∀ w ∈ Set.Icc σ w₁, ∑ p, (Q.P p).marked u N (w • D.R) (w • D.F ·) ≤ Q.mass * exp (D.v / 2 * w ^ 2 + σ)) :
    ∃ S, (h.setup hu r mesh).Fit w S := by
  have u0 := hu.1
  have θ0 := sub_pos.2 hu.2
  have m0 := h.pos
  have η0 := mesh.pos
  have uθ : u * (1 - u) ≤ 1 := by nlinarith only [u0, θ0]
  have σ0 : 0 ≤ σ := (h.setup hu r mesh).σ_nonneg
  have n1 : (1 : ℝ) ≤ n := (h.setup hu r mesh).one_le_n
  have d : (h.setup hu r mesh).Depth w := ⟨w0, deep.trans (mul_le_of_le_one_left η0.le uθ), by change σ ≤ _; linarith⟩
  replace fits := fits _ mem
  obtain ⟨γ, γ0, hγ⟩ := exists_pos_mul_lt (show 0 < Q.mass * (w ^ 3 / 4) by positivity) (Fintype.card Q.κ)
  let X (p) := (Q.P p).X + (u • w • (1 - u) • D.R).map ((Q.P p).T.copy N)
  let F (p x) := (Q.P p).F x + ((1 - u) • w • u • D.F x).map ((Q.P p).T.copy N)
  have pick (p) : ∃ Z, (Q.P p).T.Holds Z ∧ price u (X p) (F p) univ Z ≤ (Q.P p).T.least u (X p) (F p) + γ := by
    by_contra! k
    linarith [Tower.le_least fun Z z => (k Z z).le]
  choose Z z cheap using pick
  have hV : (u * (1 - u)) ^ 2 * D.v ∈ Set.Icc 0 2 :=
    ⟨mul_nonneg (sq_nonneg _) D.mem.1, (mul_le_of_le_one_left D.mem.1 (pow_le_one₀ (by positivity) uθ)).trans D.mem.2⟩
  refine d.exists_fit_of_path_bound hu (Z := fun s p => ⟨Z p s, (z p).step s⟩) (fun _ _ l p => (Z p).antitone l)
    (((Integrates.sum univ fun p => price_integrates_layer (X := X p) (F := F p) hu ((Q.P p).x.bdd.add ((d.within_smul_baseFlag.bdd.smul _).map _))
      (fun x => ((Q.P p).f x).bdd.add (((d.wF x).bdd.smul _).map _)) (z p).bdd univ).mul Q.mass⁻¹).congr (fun s => ?_) rfl) ?_ hV
    (le_trans (by nlinarith only [n1, w0]) deep) ?_ (fun x => ?_) (fun x => ?_) fun x => ?_
  · simp only [layer, Setup.α, Setup.β, setup, X, F, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_comm (s := (univ : Finset ι)),
      show ∀ p, ((⊤ : Q.Sub) p).1 = ⊤ from fun _ => rfl]
    ring
  · have e (p) : (Q.P p).T.least u (X p) (F p) = (Q.P p).marked u N ((u * (1 - u) * w) • D.R) ((u * (1 - u) * w) • D.F ·) := by
      simp (disch := positivity) only [X, F, Piece.marked, Flag.smul_smul]
      ring_nf
    obtain ⟨y, hy⟩ : ∃ y, y = D.v / 2 * (u * (1 - u) * w) ^ 2 + σ := ⟨_, rfl⟩
    have w1 : w ≤ 1 / 8 := by linarith only [d.small.trans mesh.le]
    have y0 : 0 ≤ y := by have := D.mem.1; rw [hy]; positivity
    have y1 : y ≤ 2 * w ^ 2 := by nlinarith only [hy, cube, mul_le_mul_of_nonneg_left hV.2 (sq_nonneg w), w1, sq_nonneg w]
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_nonneg y0]; nlinarith only [y1, w1, w0]))).2
    rw [inv_mul_le_iff₀ m0]
    grw [sum_le_sum fun p _ => cheap p]
    simp only [e, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [← hy] at fits
    linear_combination fits + hγ.le + Q.mass * (this + hy + pow_le_pow_left₀ y0 y1 2 + cube / 4 + 4 * w ^ 3 * w1)
  · have := d.within_smul_baseFlag.le_exp D.one d.le_one (.inr rfl)
    have e (f : Flag E) := congrFun (val_smul (X := f) (r := -u⁻¹) u0.le) ⊤
    simp only [val_top, neg_mul u⁻¹ u, inv_mul_cancel₀ u0.ne'] at e
    rw [mean_smul _ w0.le, Flag.norm_smul _ w0.le] at this
    simp only [Setup.α, setup, show ∀ p, ((⊤ : Q.Sub) p).1 = ⊤ from fun _ => rfl, (r _).fresh.val_add_top (r _).x, e, ← Piece.ν₀.eq_1,
      ← mul_sum, sum_sub_distrib, ← sum_mul, ← mass.eq_1] at this ⊢
    refine le_of_eq_of_le (by ring) (this.trans_eq ?_)
    generalize (∫ y, _ ∂_ : ℝ) = c
    field_simp; ring
  · have := mul_le_mul_of_nonneg_left ((d.wF x).le_exp D.one d.le_one (.inl rfl)) (((h.setup hu r mesh).terms x).nonneg ⊤)
    have e (f : Flag E) := congrFun (val_smul (X := f) (r := (1 - u)⁻¹) θ0.le) ⊤
    simp only [val_top, inv_mul_cancel₀ θ0.ne'] at e
    rw [mean_smul _ w0.le, Flag.norm_smul _ w0.le] at this
    simp only [setup, show ∀ p, ((⊤ : Q.Sub) p).1 = ⊤ from fun _ => rfl, (r _).fresh.val_add_top ((r _).f x), e, Piece.ν,
      ← mul_sum, sum_sub_distrib, ← sum_mul] at this ⊢
    linarith only [this]
  · simp only [setup, mean_smul _ u0.le, mean_smul _ θ0.le, D.mean]; ring
  · have := D.far x
    rw [d2_sq, Flag.pair_comm] at this
    simp only [setup, Setup.G, Flag.one_smul, Flag.norm_add_sq, Flag.norm_smul _ u0.le, Flag.norm_smul _ θ0.le, pair_smul_left _ _ u0.le,
      pair_smul_right _ _ θ0.le]
    linear_combination (u * (1 - u)) ^ 2 * this + u * (1 - u) * η * uθ

end Family
end FiniteCoverTheory.Pack
