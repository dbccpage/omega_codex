import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.TameInertiaGenerator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Tame
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists

noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k l : GQ → ℤ}
  {L : LimitField p} [B.Over L.toSubgroup] {A R : Type} [CommRing A] [IsLocalRing A] {X : Z.Family B.toZ L A}
open Ultra IsUltrametricDist IsLocalRing

theorem char_iff {v} : Place.ofSeq p v ∈ pPlaces p ↔ ∀ᶠ m in NatHyperfilter, (v m).char = p := by
  refine ⟨fun h => ?_, fun h => by_contra fun n => h.frequently (Cheb.ae_char_ne (g := 1) (by rwa [one_smul]))⟩
  exact Germ.coe_eq.1 (Eq.trans (Eq.symm (Place.char_ofSeq (p := p) v)) h)

theorem char_ne {v} (h : Place.ofSeq p v ∉ pPlaces p) : ∀ᶠ m in NatHyperfilter, (v m).char ≠ p := NatHyperfilter.eventually_not.2 (mt char_iff.2 h)

theorem norm_char {G : Subgroup GQ} (cl : IsClosed (G : Set GQ)) {S} {χ : GQ → ℂ_[p]} (c : Z.IsChar G S χ) {g} (h : g ∈ G) : ‖χ g‖ = 1 := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 cl.isCompact
  let f : G →* ℂ_[p] := ⟨⟨(χ ·), c.one⟩, fun a b => c.mul _ a.2 _ b.2⟩
  obtain ⟨M, hM⟩ := cl.isCompact.exists_bound_of_continuousOn c.cont
  have le (g) : ‖f g‖ ≤ 1 := not_lt.1 fun h => (pow_unbounded_of_one_lt M h).elim fun n h => h.not_ge (by rw [← norm_pow, ← map_pow]; exact hM _ (g ^ n).2)
  refine (le ⟨g, h⟩).antisymm (le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (le ⟨g, h⟩⁻¹)))
  rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]

theorem tail_le {P : Polynomial ℂ_[p]} (le : ∀ n, ‖P.coeff n‖ ≤ 1) {z} (h : ‖z‖ ≤ 1) (N) : ‖P.eval z - ∑ n ∈ .range N, P.coeff n * z ^ n‖ ≤ ‖z‖ ^ N := by
  rw [P.eval_eq_sum_range' (n := N + (P.natDegree + 1)) (by omega), Finset.sum_range_add, add_sub_cancel_left]
  exact norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n _ => (norm_mul_le_of_le (le _) ((norm_pow _ _).trans_le
    (pow_le_pow_of_le_one (norm_nonneg _) h (N.le_add_right n)))).trans (one_mul _).le

variable (W X) in
def AllLims : Prop := ∀ x ∈ X.pts, ∃ y : Pt p A, y.x = x ∧ IsLim B W L (X.π x) X.S₀ y.C

variable (X) in
theorem exists_gauss [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [Algebra A R] {g : ℕ → Polynomial ℂ_[p]}
    (h : ∀ᶠ m in NatHyperfilter, (∀ i, (g m).coeff i ∈ Z.WittSubring p) ∧ (g m).eval 1 = -1) {y : R} (hy : y - 1 ∈ maximalIdeal R) :
    ∃ u : R, IsUnit u ∧ ∀ x ∈ X.pts, ∀ f : R →+* Ultra ℂ_[p], IsPoint f → (∀ a, f (algebraMap A R a) = x a) →
      ∀ z, HasLim z (f y) → HasLim (fun m => (g m).eval (z m)) (f u) := by
  have int : ∀ᶠ m in NatHyperfilter, ∃ P : ℕ → Z.WittSubring p, ∀ i, P i = ((g m).taylor 1).coeff i := h.mono fun m h => by
    obtain ⟨P, e⟩ := (Polynomial.mem_lifts (f := (Z.WittSubring p).subtype) _).1 ((g m).lifts_iff_coeff_lifts.2 fun i => ⟨⟨_, h.1 i⟩, rfl⟩)
    exact ⟨(P.taylor 1).coeff, fun i => by rw [← e, ← (Z.WittSubring p).subtype.map_one, ← Polynomial.map_taylor, Polynomial.coeff_map]; rfl⟩
  obtain ⟨P, int⟩ := int.choice
  choose b hb using fun i => X.consts (P · i)
  have hb (i x hx) := (hb i x hx).congr (int.mono fun _ h => h i)
  obtain ⟨u, hu⟩ := IsPrecomplete.prec' (I := maximalIdeal R) (fun N => ∑ i ∈ .range N, algebraMap A R (b i) * (y - 1) ^ i) fun le => .symm (by
    rw [SModEq.sub_mem, ← Finset.sum_Ico_eq_sub _ le, smul_eq_mul, Ideal.mul_top]
    exact sum_mem fun i h => Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Finset.mem_Ico.1 h).1 (Ideal.pow_mem_pow hy i)))
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hu
  refine ⟨u, notMem_maximalIdeal.1 fun m => ?_, fun x hx f ⟨M, ρ, r0, r1, pt⟩ e z hz => .of_approx fun ε pos => ?_⟩
  · have : b 0 = -1 := sub_eq_zero.1 (X.dense _ fun x hx => by
      simp [((hb 0 x hx).congr (h.mono fun m h => (Polynomial.taylor_coeff_zero _ _).trans h.2)).unique HasLim.one.neg])
    simpa [this] using add_mem (Ideal.pow_le_self one_ne_zero (hu 1)) m
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul M
  rw [mul_zero] at lim
  obtain ⟨r, lt, r1⟩ := exists_between ((tendsto_pow_atTop_nhds_zero_iff_norm_lt_one (x := f y - 1)).1
    (squeeze_zero_norm (fun n => by simpa using pt n _ (Ideal.pow_mem_pow hy n)) lim))
  obtain ⟨N, N1, N2⟩ := ((lim.eventually_le_const pos).and ((tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg _).trans lt.le) r1).eventually_le_const pos)).exists
  refine ⟨_, _, .sum (.range N) fun i _ => (hb i x hx).mul ((hz.sub .one).pow i), ?_, ?_⟩
  · rw [norm_sub_rev]; simpa [e] using (pt N _ (hu N)).trans N1
  filter_upwards [int, (hz.sub .one).eventually_lt lt] with m int lt
  rw [← Polynomial.taylor_eval_sub 1]
  exact (tail_le (fun i => int i ▸ Z.wittSubring_le_integers (P m i).2) (lt.trans r1).le N).trans ((pow_le_pow_left₀ (norm_nonneg _) lt.le _).trans N2)

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
