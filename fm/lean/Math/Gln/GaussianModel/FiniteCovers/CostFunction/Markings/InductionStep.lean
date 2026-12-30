import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.InductionInvariants
import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.Main

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Plane.Band Entropy Equiv Filter

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} {G : Gauss P.c.C} [Fact (G.sites ⊆ P.sitesᶜ)] {T : Target P}
  {Ω I : Type} {a n n₀ : ℕ} {M : Model G Ω} {R : Pair Ω I a n n₀} {c b : ℝ} {X : T.B.BandFlag}

variable (M R X) in
def Linked (Y : T.B.BandFlag) : Prop := ∀ Q : T.B.BandFlag → Prop, (∀ X X', Q X → Q X' → Q (mid X X')) →
  (∀ (S : Type) [Fintype S] [Nonempty S] (N : Model G (Ω × S)), N.restrict .fst = M →
    ∀ q : S → I → Move a, (∀ s i, Below (69 * n₀) (amount n₀ (q s i))) → Q (shift N R.link (.const (Z := Z) q) • X)) → Q Y

variable [Fintype Ω] [Nonempty Ω] [Fintype I]

theorem Ready.force_link {x : ℕ} (h : Ready T M R x c b X) (sc : T.Scale x) (l : c ≤ x ∧ b ≤ x) (big : (x : ℝ) ^ 228 ≤ 2 ^ (n₀ : ℤ))
    (d : dim a + 4 ≤ n₀) (up : n₀ ≤ n) : ∃ (Ω' : Type) (_ : Fintype Ω') (_ : Nonempty Ω') (M' : Model G Ω') (l : _) (Y : _), M'.restrict l = M ∧
      M'.Uses Y ∧ T.FunctionalBoundedBy c Y ∧ Size b Y ∧ Linked M R X Y ∧
      Tight T M' (adds (l.trans R.top)) x (fun p z => {m | Harmless n n₀ (p.1 ^ (2 * a)) (T.χ z) (amount n m)}) ((b + 1) / x) Y ∧
      Steady M' (adds (l.trans R.top)) (fun _ => {0}) (2 * 2 ^ (-64 * n : ℤ)) (b * 2 ^ (-2 * n : ℤ)) Y ∧
      Steady M' (fun m : I → Move a => adds (l.trans R.top) (lift n n₀ ∘ m)) (fun z => {m | Thin (T.χ z) n₀ (-151 * n₀) (amount n₀ m)}) 0
        (7 * b / x ^ 114) Y := by
  have two := sc.two_le; have pos : 0 < x := by exact_mod_cast two_pos.trans_le two
  have := h.size.nonneg
  obtain ⟨r, pr, hr⟩ : ∃ r : ℕ, 0 < r ∧ (r : ℝ) = x ^ 228 := ⟨_, pow_pos pos _, Nat.cast_pow ..⟩
  obtain ⟨Ω', _, _, M', m, Y, rfl, f⟩ := exists_forced' R.link h.uses (.const (Cube.move (K := fun _ => 267 * n₀))) pr
  have top (q q') : Commute (adds R.top q') (R.link q) := (commute_char ..).mul_right (R.commute ..).symm.inv_right
  have low (q q') : Commute (R.low q') (R.link q) := (R.commute ..).mul_right (commute_char ..).inv_right
  have cheap : T.FunctionalBoundedBy c Y := f.induction (Q := T.FunctionalBoundedBy c) (fun _ _ => .mid) fun _ _ _ _ _ _ _ => h.cheap.bounded_smul_of_gate_const fun _ _ => by simp only [shift_apply]
  have tight := f.tight (β := adds R.top) (fun _ _ => rfl) sc (h.cheap.mono l.1) (h.size.mono l.2) top h.tight
  have rare := f.keeps (β := adds R.top) top (h.rare n ⟨up, le_rfl⟩)
  have trans (q) : m.perm (adds R.top q) = adds (m.trans R.top) q := rfl
  simp only [trans] at tight rare
  refine ⟨Ω', inferInstance, inferInstance, M', m, Y, rfl, f.uses, cheap, f.size h.size,
    fun Q m k => f.induction (Q := Q) m fun S _ _ N e s len => k S N e (fun u i => ((s u i).map Cube.move).sum) fun u i => ?_, tight.mono ?_, rare, ?_⟩
  · rw [map_list_sum, List.map_map]
    exact (Below.list_sum (e := n₀) (by grw [List.length_map, len, hr, big])
      (List.forall_mem_map.2 fun y _ => below_amount (n := n₀) (e := (267 * n₀ : ℕ)) (Cube.below y))).mono
  · rw [add_div, div_eq_mul_inv, add_le_add_iff_left, hr]
    grw [pow_le_pow_of_le_one (by positivity) (Nat.cast_inv_le_one x) (by norm_num : 229 ≤ 300)]
    apply le_of_eq; rw [inv_pow]; field_simp
  have r₁ : Steady (M'.restrict m) (fun q => adds R.top fun i => lift n n₀ (q i)) (fun _ => {0}) (2 * 2 ^ (-65 * n₀ : ℤ)) (b * 2 ^ (-2 * n₀ : ℤ)) X :=
    ((h.rare n₀ ⟨le_rfl, up⟩).comap id (fun _ => lift n n₀) (fun _ => rfl) (by simp)).mono (mul_le_mul_of_nonneg_left two_le_two two_pos.le) le_rfl
  have r₂ : Steady (M'.restrict m) R.low (fun _ => {0}) (2 * 2 ^ (-65 * n₀ : ℤ)) (b * 2 ^ (-n₀ : ℤ)) X :=
    (h.low.subset fun _ _ => singleton_subset_iff.2 ⟨by simp, by simp⟩).mono (by rw [← zpow_one_add₀ two_ne_zero]; exact two_le_two) le_rfl
  have s := f.steady (ρ := 2 ^ (-65 * n₀ : ℤ)) (V := fun z => {m | Thin (T.χ z) n₀ (-151 * n₀) (amount n₀ m)})
    (fun _ _ v t => (folner_cube t.1 d).imp fun _ => Below.le') ((r₁.mul r₂.inv).comap id (fun _ => id) R.link_apply fun _ _ _ _ => id)
  have := (s.mono (ρ' := 0) (by positivity) le_rfl).mul ((f.keeps low h.low).mono (by positivity) le_rfl)
  simp only [← map_mul, R.link_apply, inv_mul_cancel_right, trans] at this
  refine this.mono le_rfl ?_
  have e : (2 : ℝ) ^ (-n₀ : ℤ) ≤ (x ^ 114 : ℝ)⁻¹ := by
    rw [zpow_neg]; exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ (by linarith) (by norm_num)).trans big)
  grw [h.size.norm_le, two_le_two (e := -2 * n₀) (f := -n₀), e, hr, show (x : ℝ) ^ 228 = (x ^ 114) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  apply le_of_eq; ring

variable (G T a) [P.HasInfinity]

theorem step : ∃ C : ℕ, ∀ {y j n n₀ : ℕ}, C * n ≤ y → y < 2 ^ j → C * (j + 1) ≤ n₀ → 2 * n₀ ≤ n → T.Scale (y ^ 20) ∧
    ∀ {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] {M : Model G Ω} {R : Pair Ω I a n n₀} {c b X}, Ready T M R (y ^ 20) c b X → c ≤ y → b ≤ y →
      ∃ (Ω' : Type) (_ : Fintype Ω') (_ : Nonempty Ω') (M' : Model G Ω') (l : _) (Y : _), M'.restrict l = M ∧ M'.Uses Y ∧
        T.FunctionalBoundedBy (c + (y : ℝ)⁻¹) Y ∧ Size b Y ∧ NearlyFixedByThinTranslations T M' (l.trans R.top) Y ∧ ∃ X', Linked M R X X' ∧ d2 Y X' ≤ (y : ℝ)⁻¹ := by
  obtain ⟨A, rounds⟩ := exists_rounds T a
  obtain ⟨K, pK, gate⟩ := T.functionalBoundedBy_gate_smul
  obtain ⟨x₀, scale⟩ := eventually_atTop.1 (T.eventually_scale.and T.eventually_primes)
  obtain ⟨B, hB⟩ := exists_nat_ge (max K x₀)
  obtain ⟨E, hE⟩ : ∃ E, E = 20 * T.reach * (2 * a) := ⟨_, rfl⟩
  refine ⟨200 * (A + E) + B + dim a + 5000, fun {y j n n₀} hy hj hn two => ?_⟩
  have n₁ : 100 * (A * 2 + j * E + 1) ≤ n₀ ∧ dim a + 4 ≤ n₀ ∧ 5000 * (j + 1) ≤ n₀ := by refine ⟨?_, ?_, ?_⟩ <;> exact le_trans (by ring_nf; omega) hn
  have y₁ : 500 * n + A * 2 ≤ y ∧ B + 5000 ≤ y := by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    constructor <;> exact le_trans (by ring_nf; omega) hy
  have y₂ : (B + 5000 : ℝ) ≤ y := mod_cast y₁.2
  have y₃ : (5000 : ℝ) ≤ y := by linarith [B.cast_nonneg (α := ℝ)]
  have yx : (y : ℝ) ≤ y ^ 20 := le_self_pow₀ (by linarith) (by simp)
  have yj : (y : ℝ) ≤ 2 ^ j := mod_cast hj.le
  rw [max_le_iff] at hB
  obtain ⟨sc, primes⟩ := scale (y ^ 20) (by linarith)
  refine ⟨sc, fun {Ω I _ _ _ M R c b X} h lc lb => ?_⟩
  have := Ready.force_link (T := T) (M := M) (R := R) (c := c) (b := b) (X := X) (x := y ^ 20)
  rw [Nat.cast_pow] at this
  obtain ⟨Ω₁, _, _, M₁, l₁, X₁, rfl, uses, cheap, size, goal, tight, rare, small⟩ := this h sc ⟨lc.trans yx, lb.trans yx⟩
    (by grw [yj, ← pow_mul, ← pow_mul, ← zpow_natCast]; exact two_le_two) n₁.2.1 (by omega)
  clear this
  obtain ⟨ζ, fine, r⟩ := rounds 2 n two_pos
  replace fine : Fine 2 y ζ := fine.mono (by simp) (Nat.cast_le.2 y₁.1)
  replace r (z) (p : T.B.ψ z ≠ 0) := r (A * 2 + j * E) (by omega) z (mem_target p).1 ((mem_target p).2.trans (by simp))
  obtain ⟨Ω₂, _, _, M₂, l₂, Y, rfl, f⟩ := exists_forced' (adds (l₁.trans R.top)) uses (fine.1.comp (thinVectorSet n)) (r := (2 ^ (2 * n)) ^ 2) (by positivity)
  have pb := size.nonneg
  have main : T.FunctionalBoundedBy (c + (y : ℝ)⁻¹) Y ∧ d2 Y X₁ ≤ (y : ℝ)⁻¹ := by
    refine f.induction (Q := fun Y => T.FunctionalBoundedBy (c + (y : ℝ)⁻¹) Y ∧ d2 Y X₁ ≤ (y : ℝ)⁻¹) (fun _ _ p q => ⟨p.1.mid q.1, d2_mid_le p.2 q.2⟩)
      fun S _ _ N e s len => ?_
    let q (k u i) := ((s u i).map (thinVectorSet n k)).sum
    have cost (η) (p : 0 < η) (m) : T.FunctionalBoundedBy (c + y ^ 3 * η) (shift N (adds (l₁.trans R.top)) (fine.1.comp q) • X₁) :=
      (gate c y y η (shift N (adds (l₁.trans R.top)) (fine.1.comp q)) X₁ cheap (size.norm_le.trans lb) (by linarith) (by linarith)
        (fine.comp fun k => N.gate (controlledGate fun u => adds (l₁.trans R.top) (q k u))) p m).mono (by grw [show K ≤ y by linarith, pow_three'])
    have mv : moves (shift N (adds (l₁.trans R.top)) (fine.1.comp q)) X₁ ≤ (y ^ 4 : ℝ)⁻¹ ^ 4 := by
      refine (Tight.moves_le sc (cheap.mono (lc.trans yx)) (size.mono (lb.trans yx)) tight small (by positivity) e (fine.mono le_rfl yx) q
        ((cost 1 one_pos (by simp)).mono ?_) fun p m k u i => ?_).trans ?_
      · grw [← pow_mul, ← pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 20 * 3)]
        have : (y : ℝ) ≤ y ^ 3 := le_self_pow₀ (by linarith) (by simp)
        nlinarith only [this, y₃, lc]
      · by_cases ex : ∃ z, T.B.ψ z ≠ 0 ∧ ζ z = k
        swap; · exact ⟨0, fun z p e => (ex ⟨z, p, e⟩).elim⟩
        obtain ⟨z, o, rfl⟩ := ex
        have t := thin_amount_slab (n := n) (r z o).right (by omega)
        have len : ((s u i).length : ℝ) ≤ 2 ^ (2 * n * 2 : ℤ) := by have := len u i; rw [← pow_mul] at this; exact_mod_cast this
        have thin : Thin (ζ z) (2 * n * 2 + 68 * n) (2 * n * 2 + -83 * n) (amount n (q (ζ z) u i)) := by
          constructor <;> simp only [q, map_list_sum, List.map_map] <;> refine Below.list_sum (by simpa using len) (List.forall_mem_map.2 fun y _ => ?_)
          exacts [(t y).1, (t y).2]
        obtain ⟨v, spec⟩ := exists_remainder (n := n) (n₀ := n₀) (r z o).right thin.mono (pow_pos p.2.pos (2 * a)) (.of_le (by positivity) (by
          grw [Nat.cast_pow, primes p m, ← pow_mul _ 20, ← pow_mul, ← hE, yj, ← pow_mul, ← zpow_natCast]; exact two_le_two)) (by omega) two
        exact ⟨v, fun z' o e => by simpa only [mem_ofPred, map_sub, amount_lift (by omega : n₀ ≤ n)] using spec _ (e ▸ r z' o)⟩
      · calc _ ≤ 2 * ((y + y) / y ^ 20 + (y ^ 20) ^ 113 * (7 * y / (y ^ 20) ^ 114)) + y * (y ^ 20 : ℝ)⁻¹ := by
              gcongr
              exacts [by linarith, by linarith, by norm_num, le_mul_of_one_le_left (by positivity) (by linarith)]
          _ = 19 * y / (y ^ 20 : ℝ) := by have : (y : ℝ) ^ 20 ≠ 0 := by positivity
                                          generalize (y : ℝ) ^ 20 = x at this; field_simp; ring
          _ ≤ y ^ 3 * y / (y ^ 20 : ℝ) := by gcongr; grw [← y₃]; norm_num
          _ = _ := by field_simp
    refine ⟨(cost _ (by positivity) fun _ => mv).mono (le_of_eq (by field_simp)), le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
    refine (d2_sq_le_dist (m := y ^ 8) (size.gate _) size (by positivity)).trans ?_
    calc _ ≤ y ^ 8 * (y ^ 4 : ℝ)⁻¹ ^ 4 + 16 * y ^ 8 / (y ^ 8) ^ 2 := by
          gcongr _ * ?_ + _ * ?_ / _
          exacts [mv, by grw [lb]; exact pow_le_pow_right₀ (by linarith) (by simp)]
      _ = 17 / (y : ℝ) ^ 8 := by field_simp; ring
      _ ≤ y ^ 6 / (y : ℝ) ^ 8 := by gcongr; grw [← y₃]; norm_num
      _ = _ := by field_simp
  refine ⟨Ω₂, ‹_›, ‹_›, M₂, l₂.trans l₁, Y, rfl, f.uses, main.1, f.size size, ?_, X₁, goal, main.2⟩
  refine (f.steady (V := fun z => {m | Thin (T.χ z) (2 * n) (-150 * n) (amount n m)})
    (fun z o v t => (exists_perm_folner_slab ((r z o).symm.thin t) (by omega)).imp fun _ => Below.le') rare).mono le_rfl ?_
  have bb : Below j b := .of_le pb (by simpa using lb.trans yj)
  grw [size.norm_le]
  refine Below.le' (((((Below.zpow 2).mul bb).mul (.zpow (-(2 * n : ℕ)))).add (bb.mul (.zpow (-2 * n)))).congr ?_)
  rw [Nat.cast_pow, Real.sqrt_sq (by positivity), zpow_neg, zpow_natCast]; norm_num [div_eq_mul_inv]

end FiniteCoverTheory.Cost.Marks
