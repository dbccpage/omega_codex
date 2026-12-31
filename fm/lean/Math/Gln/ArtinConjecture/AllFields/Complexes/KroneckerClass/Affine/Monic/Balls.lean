import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
noncomputable section
namespace ArtinAllFields.Kron.MonicAffineCocycles
open NumberField Topology
open ArtinSoluble.Z.K (Af Pl idem box)
open ArtinSoluble.Z.K.Ad (ev val ev_ext ev_idem val_eq val_alg)
variable {E M : Type} [Field E] [NumberField E] [AddCommGroup M] {P : Set (Pl E)} {w : Pl E} {a b a' b' : E} {e e' g x y z : Af E}
  {O : Set (Af E)} {μ : Set (Af E) → M} {p : ℕ}

def sp (P : Set (Pl E)) (a b : E) : Af E := idem P * algebraMap E _ a + idem Pᶜ * algebraMap E _ b

open Classical in
theorem ev_piecewiseAdele : ev w (sp P a b) = ev w (algebraMap E _ (if w ∈ P then a else b)) := by
  by_cases h : w ∈ P <;> simp [sp, ev_idem, h]

open Classical in
theorem val_piecewiseAdele : val w (sp P a b) = w.valuation E (if w ∈ P then a else b) := by rw [val_eq, ev_piecewiseAdele, ← val_eq, val_alg]

theorem piecewiseAdele_self : sp P a a = algebraMap E _ a := by rw [sp, ← add_mul, idem_add_compl, one_mul]
theorem piecewiseAdele_mul : sp P a b * sp P a' b' = sp P (a * a') (b * b') := ev_ext fun w => by by_cases h : w ∈ P <;> simp [ev_piecewiseAdele, h]
theorem piecewiseAdele_add : sp P a b + sp P a' b' = sp P (a + a') (b + b') := by simp only [sp, map_add]; ring
theorem piecewiseAdele_sub : sp P a b - sp P a' b' = sp P (a - a') (b - b') := by simp only [sp, map_sub]; ring

theorem isUnit_piecewiseAdele (ha : a ≠ 0) (hb : b ≠ 0) : IsUnit (sp P a b) :=
  .of_mul_eq_one (sp P a⁻¹ b⁻¹) (by simp [piecewiseAdele_mul, ha, hb, piecewiseAdele_self])

open Classical in
theorem val_sub_piecewiseAdele : val w (y - sp P a b) = val w (y - algebraMap E _ (if w ∈ P then a else b)) := by
  simp only [val_eq, map_sub, ev_piecewiseAdele]

theorem idem_mul_ne (h : w ∈ P) (n : ev w y ≠ 0) : idem P * y ≠ 0 := fun e => n (by simpa [ev_idem, h] using congrArg (ev w) e)

def lat (e : Af E) : AddSubgroup (Af E) where
  carrier := {z | ∀ w, val w z ≤ val w e}
  zero_mem' := by simp
  add_mem' a b w := (val w).map_add_le (a w) (b w)
  neg_mem' a w := by simpa using a w

theorem mem_lat : z ∈ lat e ↔ ∀ w, val w z ≤ val w e := .rfl
theorem lat_le (h : e' ∈ lat e) : lat e' ≤ lat e := fun _ k w => (k w).trans (h w)

def ball (e y : Af E) : Set (Af E) := {z | z - y ∈ lat e}

theorem mem_ball : z ∈ ball e y ↔ z - y ∈ lat e := .rfl
theorem self_mem_ball : y ∈ ball e y := by simp [ball]
theorem ball_mono (h : e' ∈ lat e) : ball e' y ⊆ ball e y := fun _ k => lat_le h k

theorem ball_eq (h : z - y ∈ lat e) : ball e z = ball e y := Set.ext fun x => by
  rw [mem_ball, mem_ball, ← (lat e).add_mem_cancel_right h, sub_add_sub_cancel]

theorem ball_congr (h : ∀ w, val w e = val w e') : ball e y = ball e' y := by simp only [ball, mem_lat, h]

theorem ball_subset (h : e' ∈ lat e) (k : z ∈ lat e) : ball e' (y + z) ⊆ ball e y :=
  (ball_mono h).trans (ball_eq (by simpa)).le

theorem add_ball : (z + ·) '' ball e y = ball e (z + y) := by
  ext x; rw [Set.image_add_left, Set.mem_preimage, mem_ball, mem_ball, neg_add_eq_sub, sub_sub]

theorem val_pos (h : IsUnit g) : 0 < val w g := zero_lt_iff.2 (h.map (val w)).ne_zero

theorem mul_ball (h : IsUnit g) : (g * ·) '' ball e y = ball (g * e) (g * y) := by
  ext x
  obtain ⟨x, rfl⟩ := h.dvd (a := x)
  rw [h.mul_right_injective.mem_set_image]
  simp only [mem_ball, ← mul_sub, mem_lat, map_mul, mul_le_mul_iff_right₀ (val_pos h)]

theorem isTest_ball (h : IsUnit e) (y : Af E) : IsTest .univ (ball e y) := by
  have : IsTest .univ (ball (1 : Af E) 0) := by
    convert IsTest.mk (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles (k := E)) ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂ (Set.subset_univ _)
    simp only [ball, mem_lat, sub_zero, map_one]; rfl
  have : IsTest .univ ((y + ·) '' ((e * ·) '' ball 1 0)) :=
    (this.image (Homeomorph.smul h.unit) (Set.mapsTo_univ _ _)).image (Homeomorph.addLeft y) (Set.mapsTo_univ _ _)
  rwa [mul_ball h, add_ball, mul_one, mul_zero, add_zero] at this

theorem isTest_lat (h : IsUnit e) : IsTest .univ (lat e : Set (Af E)) := by
  simpa only [ball, sub_zero, SetLike.setOf_mem_eq] using isTest_ball h 0

theorem exists_radius {U : Set (Af E)} (t : IsTest O U) : ∃ e, IsUnit e ∧ ∀ y ∈ U, ball e y ⊆ U := by
  obtain ⟨V, hV, s⟩ := compact_open_separated_add_right t.compact t.isOpen le_rfl
  obtain ⟨m, m0, hm⟩ := (ArtinSoluble.Z.K.hasBasis_box (0 : Unit → Af E)).mem_iff.1 ((continuous_apply ()).continuousAt.preimage_mem_nhds hV)
  refine ⟨algebraMap E _ (m : E), (Nat.cast_ne_zero.2 m0).isUnit.map _, fun y hy z hz => s ⟨y, hy, z - y, ?_, add_sub_cancel ..⟩⟩
  exact hm (a := fun _ => z - y) (ArtinSoluble.Z.K.Ad.mem_box.2 fun _ w _ => by simpa only [Pi.zero_apply, sub_zero, val_alg] using hz w)

theorem ball_split (h : IsDist O μ) (u : IsUnit e) (u' : IsUnit e') (le : e' ∈ lat e) (s : ball e y ⊆ O) :
    μ (ball e y) = μ (ball e' y) + μ (ball e y \ ball e' y) := by
  rw [← h.inter_add_diff ((isTest_ball u y).of_sub s) (isTest_ball u' y).isClopen, Set.inter_eq_right.2 (ball_mono le)]

theorem ball_diff {S : Set (Pl E)} (out : ∀ w ∉ S, val w e = val w e') (ins : ∀ w ∈ S, val w y ≤ val w e')
    (h : x ∈ ball e y \ ball e' y) : ∃ w ∈ S, ev w x ≠ 0 := by
  by_contra! z
  refine h.2 fun w => ?_
  by_cases m : w ∈ S
  · simpa [val_eq, z w m] using ins w m
  · exact (h.1 w).trans (out w m).le

theorem val_nat_le (n : ℕ) : w.valuation E n ≤ 1 := by simpa using w.valuation_le_one (K := E) n

theorem val_nat_lt {n : ℕ} : w.valuation E n < 1 ↔ (n : 𝓞 E) ∈ w.asIdeal := by
  simpa using w.valuation_lt_one_iff_mem (K := E) n

theorem partition (hp : p.Prime) (h : IsDist O μ) (u : IsUnit e) (u' : IsUnit e') (le : e' ∈ lat e) (s : ball e y ⊆ O) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q) (π : lat e →+ Q) (f : Q → M), Function.Surjective π ∧
      (∀ (t : lat e) (w : Pl E), w.valuation E p < 1 → val w e' < val w t → p ∣ addOrderOf (π t)) ∧
      (∀ t, f (π t) = μ (ball e' (y + t))) ∧ μ (ball e y) = ∑ q, f q := by
  let N := (lat e').addSubgroupOf (lat e)
  have : CompactSpace (lat e) := isCompact_iff_compactSpace.1 (isTest_lat u).compact
  have := N.quotient_finite_of_isOpen ((isTest_lat u').isOpen.preimage continuous_subtype_val)
  let _ := Fintype.ofFinite (lat e ⧸ N)
  have eq (s t : lat e) : (s : lat e ⧸ N) = t ↔ s.1 - t.1 ∈ lat e' := QuotientAddGroup.eq_iff_sub_mem
  have out (t : lat e) : ball e' (y + (t : lat e ⧸ N).out.1) = ball e' (y + t) :=
    ball_eq (by rw [add_sub_add_left_eq_sub, ← eq, QuotientAddGroup.out_eq'])
  refine ⟨lat e ⧸ N, inferInstance, inferInstance, QuotientAddGroup.mk' N, fun q => μ (ball e' (y + q.out.1)),
    QuotientAddGroup.mk'_surjective N, fun t w hw lt => ?_, fun t => congrArg μ (out t), ?_⟩
  · have z := addOrderOf_nsmul_eq_zero (QuotientAddGroup.mk' N t)
    generalize addOrderOf (QuotientAddGroup.mk' N t) = n at z ⊢
    have m : val w (n • t.1) ≤ val w e' := (QuotientAddGroup.eq_zero_iff (N := N) (n • t)).1 z w
    rw [nsmul_eq_mul, map_mul, ArtinSoluble.Z.K.Ad.val_nat] at m
    have hn := val_nat_lt.1 ((val_nat_le (w := w) n).lt_of_ne fun k => lt.not_ge (by rwa [k, one_mul] at m))
    by_contra nd
    obtain ⟨a, b, k⟩ := (hp.coprime_iff_not_dvd.2 nd).cast (R := 𝓞 E)
    exact w.isPrime.one_notMem (k ▸ add_mem (Ideal.mul_mem_left _ a (val_nat_lt.1 hw)) (Ideal.mul_mem_left _ b hn))
  rw [← h.biUnion fun (q : lat e ⧸ N) _ => (isTest_ball u' _).of_sub ((ball_subset le q.out.2).trans s)]
  · refine congrArg μ (subset_antisymm (fun z hz => Set.mem_iUnion₂.2 ⟨((⟨z - y, hz⟩ : lat e) : lat e ⧸ N), Finset.mem_univ _, ?_⟩)
      (Set.iUnion₂_subset fun q _ => ball_subset le q.out.2))
    rw [out]; simp [self_mem_ball]
  · refine fun q _ r _ ne => Set.disjoint_left.2 fun z hq hr => ne ?_
    rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' r, eq]
    convert sub_mem (mem_ball.1 hr) (mem_ball.1 hq) using 1; ring

structure Wild (p : ℕ) (P : Set (Pl E)) : Prop where
  prime : p.Prime
  ne : P.Nonempty
  lt : ∀ w ∈ P, w.valuation E p < 1

theorem Wild.p_ne (h : Wild p P) : (p : E) ≠ 0 := Nat.cast_ne_zero.2 h.prime.ne_zero
theorem succ_ne : (1 + p : E) ≠ 0 := by rw [add_comm]; exact Nat.cast_add_one_ne_zero p

theorem succ_mem_lat : sp P a (1 + p) ∈ lat (sp P a 1) := fun w => by
  by_cases h : w ∈ P <;> simp [val_piecewiseAdele, h, (w.valuation E).map_add_le (map_one _).le (val_nat_le p)]

theorem shell_ne (h : x ∈ ball (sp P a 1) (sp P a' 0) \ ball (sp P a b) (sp P a' 0)) : idem Pᶜ * x ≠ 0 :=
  let ⟨_, m, n⟩ := ball_diff (S := Pᶜ) (by simp +contextual [val_piecewiseAdele]) (by simp +contextual [val_piecewiseAdele]) h
  idem_mul_ne m n

theorem Wild.ev_ne (h : Wild p P) (m : x ∈ ball (sp P p b) (sp P 1 0)) (hw : w ∈ P) : ev w x ≠ 0 := fun z => by
  have := m w
  rw [val_sub_piecewiseAdele, val_piecewiseAdele, if_pos hw, if_pos hw] at this
  exact (h.lt w hw).not_ge (by simpa [val_eq, z] using this)

theorem Wild.idem_ne (h : Wild p P) (m : x ∈ ball (sp P p b) (sp P 1 0)) : idem P * x ≠ 0 :=
  let ⟨_, hw⟩ := h.ne; idem_mul_ne hw (h.ev_ne m hw)

def shell (p : ℕ) (P : Set (Pl E)) : Set (Af E) := ball (sp P p 1) (sp P 1 0) \ ball (sp P p (1 + p)) (sp P 1 0)

theorem Wild.isTest (h : Wild p P) : IsTest (punct P) (shell p P) :=
  ((isTest_ball (isUnit_piecewiseAdele h.p_ne one_ne_zero) _).diff (isTest_ball (isUnit_piecewiseAdele h.p_ne succ_ne) _).isClopen).of_sub
    fun _ m => ⟨h.idem_ne m.1, shell_ne m⟩

theorem shell_eq : {y | (fun _ : Unit => y) ∈ box P 1 (p : E) ∩ (box Pᶜ 0 (1 : E) \ box Pᶜ 0 (1 + p : E))} = shell p P := by
  ext y
  have (a b : E) : y ∈ ball (sp P a b) (sp P 1 0) ↔ (fun _ : Unit => y) ∈ box P 1 a ∧ (fun _ : Unit => y) ∈ box Pᶜ 0 b := by
    simp only [ArtinSoluble.Z.K.Ad.mem_box, Unique.forall_iff, ← forall_and, mem_ball, mem_lat]
    exact forall_congr' fun w => by by_cases h : w ∈ P <;> simp [val_sub_piecewiseAdele, val_piecewiseAdele, h]
  simp only [shell, Set.mem_diff, this, Set.mem_setOf_eq, Set.mem_inter_iff]; tauto

end ArtinAllFields.Kron.MonicAffineCocycles
