import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Exponent.Zeros
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Exponent.BlockRank
noncomputable section
namespace ArtinSoluble.G.Can.Exp.SliceExponent₂
open Charts R.Setting.Layer
open ArtinSoluble.L.SliceTheory (Meas lnK lay)
variable {p : ℕ} [Fact p.Prime] {D : ArtinSoluble.L.Setting p} {X : R.Slice D.toR} {M : Meas X} {L L' : D.Layer} {χ : ArtinSoluble.L.SliceTheory.Gen X}
  {Q Q' : Finset D.Probe} {G : Ker D.toR χ.Ω}

variable (M L χ Q) in
structure Gen : Prop extends Fit M L χ Q where
  card : enough (rk D.toR D.K) ≤ Fintype.card Q
  base : M.Universal χ Q
  sep : ∀ x : Bool → L.Gal →* χ.V.Oˣ, (∀ b, x b (sg L) = 1) → x false ≠ x true →
    ¬ InC (rk D.toR D.K) (fun e => χ.V.inc ∘ pol M χ Q e (x e)).uncurry ∧
      ∀ e, χ.V.inc ∘ pol M χ Q e (x false) ≠ χ.V.inc ∘ pol M χ Q e (x true)

variable (M L χ Q G) in
def Has (t : Bool) (x η : L.Gal →* χ.V.Oˣ) : Prop :=
  pminor (L.block Q (G t L) fun g => χ.V.inc (x g)) = χ.V.inc ∘ pol M χ Q t η

theorem Has.down {t} {x η : L.Gal →* χ.V.Oˣ} (ft : Fit M L' χ Q') (s : Shape G L' Q') (le : L' ≤ L) (sub : Q ⊆ Q')
    (h : Has M L' χ Q' G t (x.comp (res le)) (η.comp (res le))) : Has M L χ Q G t x η := by
  let f : Q → Q' := fun q => ⟨q, sub q.2⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
  have := congrArg (part f) h
  rw [part_pminor_eq_pminor_submatrix inj] at this
  refine (congrArg pminor (funext₂ fun q q' => ?_)).trans (this.trans ?_)
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_fiberwise .univ (res le) _)
    rw [← map_one (res le), s.push t L le q (sub q.2) q' (sub q'.2), Finset.sum_mul]
    exact Finset.sum_congr rfl fun g hg => by rw [← (Finset.mem_filter.1 hg).2]; rfl
  · obtain ⟨z, b, e, rfl⟩ := exists_branch η
    have e' : z.comp (res le) (sg L') = 1 := e
    rw [comp_branch, pol_mul e, pol_mul e']
    exact congrArg (χ.V.inc ∘ ·) (ft.laws.A_comp χ.near (ft.atK e' b) t inj).symm

namespace Gen
variable (h : Gen M L χ Q)
include h

theorem nontrivial : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.1 (by have := h.card; unfold enough at this; omega)

theorem inj {x y : L.Gal →* χ.V.Oˣ} (hx : x (sg L) = 1) (hy : y (sg L) = 1) {t}
    (e : χ.V.inc ∘ pol M χ Q t x = χ.V.inc ∘ pol M χ Q t y) : x = y :=
  by_contra fun ne => (h.sep (cond · y x) (Bool.forall_bool.2 ⟨hx, hy⟩) ne).2 t e

variable {U : Pair Q χ.V.κ} (hU : IsUniv id (rk D.toR D.K) U)

include hU in
theorem full (x : L.Gal →* χ.V.Oˣ) : Spec (fun k : Bool × Finset Q => χ.V.red (pol M χ Q k.1 x k.2)) (polys U) := by
  obtain ⟨y, b, e, rfl⟩ := exists_branch x
  exact ((h.base (fun _ => U) fun _ => hU.toSkewPair).comp (Prod.mk b)).congr
    (fun k => (congrFun (h.red_eq e k.1 b) k.2).symm) fun _ => rfl

include hU in
theorem toArtin (t) : letI : CommGroup L.Gal := { mul_comm := h.abelian.mul_comm }
    Artin χ.V (omG χ.V.O L) (sg L) (pol M χ Q t) (M.LayerPolynomials (lay h.safe) χ.x Q t) := by
  let _ : CommGroup L.Gal := { mul_comm := h.abelian.mul_comm }
  obtain ⟨k, hk⟩ := exists_pow χ.V.O L
  have nz : ∀ i j, i ≠ j → br (pminor (U t)) i j ≠ 0 := fun i j e => by
    simp [bracket_principalMinor _ e, hU.ne_zero (fun _ => rfl) t (a := j) e, hU.ne_zero (fun _ => rfl) t (a := i) e.symm]
  refine ⟨quadraticCharacter_sigma, involution_mul_self, quadraticCharacter_eq_one_or_mul_sigma _, fun x g e => sub_eq_zero.1 (IsNilpotent.eq_zero ⟨p ^ k, ?_⟩),
    h.pol_empty t, fun x => ?_, fun x y => ?_, fun x y hx hy e => h.inj hx hy (t := t) (congrArg (χ.V.inc ∘ ·) e), h.artin t⟩
  · rw [sub_pow_char_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hk g e]; simp
  · exact (connected_of_bracket_ne_zero (pminor_empty _) fun X ⟨i, hi⟩ ⟨j, hj⟩ => ⟨i, hi, j, Finset.mem_compl.1 hj,
      nz i j (by rintro rfl; exact Finset.mem_compl.1 hj hi)⟩).of_spec ((h.full hU x).comp (Prod.mk t))
  · have ne : χ.V.red ∘ M.BaseFieldPolynomials false χ.x Q t ≠ χ.V.red ∘ M.BaseFieldPolynomials true χ.x Q t := fun e => by
      have s := h.base (cond · 0 U) (Bool.forall_bool.2 ⟨hU.toSkewPair, fun _ _ _ => by simp, by simp [diff]⟩)
      obtain ⟨i, j, ne⟩ := h.nontrivial
      refine nz i j ne ?_
      rw [show pminor (U t) = pminor 0 from funext fun J => spec_eq s (false, t, J) (true, t, J) (congrFun e J),
        bracket_principalMinor _ ne]
      simp
    obtain ⟨x, b, e, rfl⟩ := exists_branch x
    obtain ⟨y, b', e', rfl⟩ := exists_branch y
    rw [h.red_eq e, h.red_eq e', branch_apply_sigma_eq_iff e e']
    exact ((Bool.injective_iff (f := fun b => χ.V.red ∘ M.BaseFieldPolynomials b χ.x Q t)).2 ne).eq_iff

variable (s : M.Solves χ G ⟨L, Q, h.safe, h.splits⟩)
include s

theorem toSol (t) : letI : CommGroup L.Gal := { mul_comm := h.abelian.mul_comm }
    Sol (Δ := L.Gal) χ.V (pol M χ Q t (1 : L.Gal →* χ.V.Oˣ)) (M.LayerPolynomials (lay h.safe) χ.x Q t) (L.on Q (G t L)) := by
  let _ : CommGroup L.Gal := { mul_comm := h.abelian.mul_comm }
  refine ⟨fun q q' => s.inv t q q.2 q' q'.2, s.poly t, ?_, fun i j => ?_⟩
  · rw [pol_even rfl, inflatedCharacter_one]; exact s.base t
  · simp only [blk, Matrix.of_apply, MonoidHom.one_apply, Units.val_one, map_one, mul_one, ← Finset.sum_neg_distrib]
    refine (Fintype.sum_bijective (fun g => (L.cGal g)⁻¹) (Function.Involutive.bijective fun g => by simp) _ _ fun g => ?_).symm
    rw [← s.skew t (i, 1) (j, g)]
    refine (s.inv t j j.2 i i.2 (L.cGal g)⁻¹ (L.cGal g) (L.cGal 1)).symm.trans ?_
    rw [inv_mul_cancel, map_one, mul_one]; rfl

theorem exists_exp {n : ℕ} [NeZero n] {τ : L.Gal} {y : L.Gal →* χ.V.Oˣ}
    (e : y (sg L) = 1) (hτ : IsPrimitiveRoot (y τ) n) (hn : ∀ g, y g ^ n = 1) :
    ∃ m : ℕ, m.Coprime n ∧ Has M L χ Q G false y (y ^ m) ∧ ∀ x : L.Gal →* χ.V.Oˣ, x (sg L) = 1 → x τ = 1 → (∀ g, x g ^ n = 1) →
      ∀ t b, Has M L χ Q G t (x * cond b (omG χ.V.O L) 1) (x ^ m * cond b (omG χ.V.O L) 1) := by
  let _ : CommGroup L.Gal := { mul_comm := h.abelian.mul_comm }
  have := h.nontrivial
  have h2 : (2 : χ.V.κ) ≠ 0 := Ring.two_ne_zero ((ringChar.eq _ p).trans_ne D.p_ne_two)
  obtain ⟨U, hU⟩ := exists_univ (c := (id : Q → Q)) h2 (fun _ => rfl) (rk D.toR D.K)
  have ar := h.toArtin hU
  have sol := h.toSol s
  choose m cop hy hx using fun t => (ar t).exists_exp (sol t) e hτ hn
  have rank := rank_blk_le ar sol (hU.general h2 (fun _ => rfl) (even_rk le_rfl) (by simpa using h.card)) (h.full hU) (by
    by_contra! k
    obtain ⟨a, b, hab⟩ := (le_rank_iff _ _).1 k
    refine hab (s.rank _ a b ((rk_eq le_rfl L.le_K).trans_lt ?_))
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact Nat.lt_succ_self _) y
  have eq : y ^ m false = y ^ m true := by_contra fun ne =>
    (h.sep (y ^ m ·) (by simp [e]) ne).1 fun f hf => by
      have : (fun e => χ.V.inc ∘ pol M χ Q e (y ^ m e)).uncurry = polys fun t => blk (L.on Q (G t L)) y :=
        funext fun k => (congrFun (hy k.1) k.2).symm
      rw [this]; exact hf _ _ rank
  refine ⟨m false, cop _, hy _, fun x h1 h2 h3 t b => ?_⟩
  rw [show x ^ m false = x ^ m t by
    cases t
    exacts [rfl, MonoidHom.ext fun g => pow_eq_pow_of_modEq (hτ.eq_orderOf ▸ pow_eq_pow_iff_modEq.1 congr($eq τ)) (h3 g)]]
  cases b
  · rw [cond_false, mul_one, mul_one]; exact hx t x h1 h2 h3
  · exact (ar t).mul_ω (sol t) h1 (hx t x h1 h2 h3)

end Gen
end ArtinSoluble.G.Can.Exp.SliceExponent₂
