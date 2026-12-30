import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {a b c d : F}
def HasSameResidue (v : AbsoluteValue F ℝ) (a b : F) : Prop := v b ≤ 1 ∧ v (a - b) < 1
theorem HasSameResidue.rf (h : v a ≤ 1) : HasSameResidue v a a := ⟨h, by simp⟩
theorem HasSameResidue.z (h : v a < 1) : HasSameResidue v a 0 := ⟨by simp, by simpa⟩
theorem HasSameResidue.neg (h : HasSameResidue v a b) : HasSameResidue v (-a) (-b) := ⟨by simpa using h.1, by rw [neg_sub_neg, v.map_sub]; exact h.2⟩
include na
theorem HasSameResidue.le (h : HasSameResidue v a b) : v a ≤ 1 := K.absoluteValue_le_of_sub_le na h.2.le h.1
theorem HasSameResidue.sy (h : HasSameResidue v a b) : HasSameResidue v b a := ⟨h.le na, v.map_sub a b ▸ h.2⟩
theorem HasSameResidue.tr (h : HasSameResidue v a b) (k : HasSameResidue v b c) : HasSameResidue v a c := ⟨k.1, st_tr na h.2 k.2⟩
theorem HasSameResidue.add (h : HasSameResidue v a b) (k : HasSameResidue v c d) : HasSameResidue v (a + c) (b + d) := ⟨st_le na h.1 k.1, add_sub_add_comm a c b d ▸ st_lt na h.2 k.2⟩
theorem HasSameResidue.mul (h : HasSameResidue v a b) (k : HasSameResidue v c d) : HasSameResidue v (a * c) (b * d) := ⟨st_mul h.1 k.1, by
  rw [show a * c - b * d = c * (a - b) + b * (c - d) by ring]; exact st_lt na ((st_mul (k.le na) le_rfl).trans_lt h.2) ((st_mul h.1 le_rfl).trans_lt k.2)⟩
theorem HasSameResidue.pow (h : HasSameResidue v a b) (n : ℕ) : HasSameResidue v (a ^ n) (b ^ n) := ⟨st_p1 h.1 n, (st_pow na (h.le na) h.1 n).trans_lt h.2⟩
theorem HasSameResidue.one (h : HasSameResidue v a b) (k : v b = 1) : v a = 1 := (abv_eq_of_abv_sub_lt₂ na (h.2.trans_eq k.symm)).trans k
theorem HasSameResidue.inv (h : HasSameResidue v a b) (k : v b = 1) : HasSameResidue v a⁻¹ b⁻¹ := ⟨by simp [k], by
  rw [inv_sub_inv (v.ne_zero_iff.1 (by simp [h.one na k])) (v.ne_zero_iff.1 (by simp [k])), map_div₀, v.map_mul, k, h.one na k, v.map_sub]; simpa using h.2⟩
variable (p1 : v p < 1)
include p1
theorem cg_fr (x : v a ≤ 1) (y : v b ≤ 1) (k : ℕ) : HasSameResidue v ((a + b) ^ p ^ k) (a ^ p ^ k + b ^ p ^ k) := k.rec (by simpa using HasSameResidue.rf (st_le na x y)) fun k q => by
  simp only [pow_succ p, pow_mul]
  exact (q.pow na p).tr na ⟨st_le na (st_p1 (st_p1 x _) _) (st_p1 (st_p1 y _) _), sub_sub (_ : F) _ _ ▸ (abv_add_pow_sub_pow_sub_pow_le_abv_prime na hp.1 (st_p1 x _) (st_p1 y _)).trans_lt p1⟩
theorem cg_nat (i : ℕ) {J : ℕ} (h : J ≡ 1 [MOD p - 1]) (n : J ≠ 0) : HasSameResidue v ((i : F) ^ J) i := by
  obtain ⟨m, e⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 n)).1 h.symm
  obtain ⟨c, w⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((i : ℤ) ^ J - i) p).1 (by
    push_cast
    rw [sub_eq_zero, Nat.eq_add_of_sub_eq (Nat.one_le_iff_ne_zero.2 n) e, pow_succ, pow_mul]
    exact (eq_or_ne (i : ZMod p) 0).elim (fun o => by simp [o]) fun o => by rw [ZMod.pow_card_sub_one_eq_one o, one_pow, one_mul])
  exact ⟨st_nat na i, by rw [show (i : F) ^ J - i = c * p by exact_mod_cast congrArg (Int.cast (R := F)) (w.trans (mul_comm _ _))]; exact (st_mul (intCast_mem (st_O na) c) le_rfl).trans_lt p1⟩
omit p1
variable [Algebra (Qb p) F] {D : Derivation (Qb p) F F} (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (o : p ≠ 2) {L : IntermediateField (Qb p) F} {s u : F} {σ : F ≃+* F} {ζ : Qb p} {k : ℕ}
omit na in
theorem map_const_smul_of_fixes (f : ∀ a ∈ L, σ a = a) (c : Qb p) (a) : σ (c • a) = c • σ a := by rw [Algebra.smul_def, map_mul, f _ (L.algebraMap_mem c), Algebra.smul_def]
omit na in
theorem derivation_pow_eq_mul_logDeriv (u0 : u ≠ 0) (n : ℕ) : D (u ^ n) = u ^ n * (n * D u / u) := by
  rw [D.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  cases n <;> simp [pow_succ]
  field_simp
variable (z : IsPrimitiveRoot ζ (p ^ k)) (sm : IsSmoothWithCoordinate v D L s) (f : ∀ a ∈ L, σ a = a) (e : σ u = ζ • u) (r : ResidueNotPthPower v L (u ^ p ^ k))
include cv o z sm f e r
theorem m2_ex : ∀ a ∈ L⟮u⟯, v a ≤ 1 → a ∈ Subring.closure (insert u {b | b ∈ L ∧ v b ≤ 1}) := by
  induction k generalizing L s σ ζ with
  | zero => exact fun a m l => Subring.subset_closure (.inr ⟨(adjoin_simple_le_iff.2 (show u ∈ extendScalars (le_refl L) from (pow_one u ▸ pow_zero p ▸ r.1 : u ∈ L)) :) m, l⟩)
  | succ k ih =>
    intro a m l
    rw [pow_succ, pow_mul] at r
    have z1 := z.pow (pow_pos hp.1.pos _) (pow_succ p k)
    have s0 := fun L s => s0_holds p F v D L o na cv s
    have g := sub_mem r.1 (one_mem L)
    have it : ∀ n : ℕ, (σ ^ n) u = ζ ^ n • u := fun n => n.rec (by simp) fun n q => by rw [pow_succ', RingAut.mul_apply, q, map_const_smul_of_fixes f, e, smul_smul, pow_succ]
    obtain ⟨a1, -, -, a2⟩ := st_of s0_holds p F v D L o na cv _ 1 _ (u ^ p ^ k) (u ^ p ^ k - 1) (.ofRingEquiv (f := σ) fun x => f x x.2) _ _ ⟨z1, by simpa using (norm_sub_one_pos_and_lt_one z1).2, by simp, ((s0 L s sm).2 _ g).2.2
      ((((s0 L s sm).2 _ g).2.1 (abv_sub_le_of_le_of_le na r.2.1 v.map_one.le)).2 (by rw [map_sub, D.map_one_eq_zero, sub_zero]; exact (((s0 L s sm).2 _ r.1).2.1 r.2.1).1 r)), by simp, by simp, show σ _ = _ by rw [map_pow, e, _root_.smul_pow]⟩ rfl rfl
    have y := mem_adjoin_simple_self L (u ^ p ^ k)
    refine Subring.closure_le.2 (Set.insert_subset (Subring.subset_closure (.inl rfl)) fun b w => ?_) (ih (σ := σ ^ p) (z.pow (pow_pos hp.1.pos _) (pow_succ' p k)) a1 (ringEquiv_fixes_adjoin_of_fixes_generators (F := L) (σ ^ p) _
      (fun c => (show ∀ n : ℕ, (σ ^ n) c.1 = c.1 from fun n => n.rec rfl fun n q => by rw [pow_succ, RingAut.mul_apply, f _ c.2, q]) p) fun x w => by rw [w, map_pow, it, _root_.smul_pow, ← pow_mul, ← pow_succ', z.pow_eq_one, one_smul]) (it p)
      ((((s0 _ _ a1).2 _ y).2.1 (by simpa using st_le na a1.1.2.1 v.map_one.le)).2 (by rw [map_sub, D.map_one_eq_zero, sub_zero])) a
      ((adjoin_simple_le_iff.2 (mem_adjoin_simple_self _ u) : _ ≤ (L⟮u ^ p ^ k⟯.restrictScalars (Qb p))⟮u⟯.toSubfield.toIntermediateField fun c : L => IntermediateField.algebraMap_mem _ (⟨c, L⟮u ^ p ^ k⟯.algebraMap_mem c⟩ : L⟮u ^ p ^ k⟯.restrictScalars (Qb p))) m) l)
    obtain ⟨c, rfl, x⟩ := (a2 b w.1).1
    exact sum_mem fun i _ => mul_mem (Subring.subset_closure (.inr ⟨(c i).2, (x i).trans w.2⟩)) (pow_mem (sub_mem (pow_mem (Subring.subset_closure (.inl rfl)) _) (one_mem _)) _)
theorem m2_b {ω} (hω : ω = p ^ k * D u / u) (m : a ∈ L⟮u⟯) (l : v a ≤ 1) : (∀ c ∈ L, HasSameResidue v (a ^ p ^ k) c → HasSameResidue v ((p ^ k * D a / ω) ^ p ^ k) (D c / ω)) ∧ v (p ^ k * D a / ω) ≤ 1 ∧
    ∀ J, k ≠ 0 → J ≡ 1 [MOD p - 1] → J ≠ 0 → HasSameResidue v (((ζ - 1) ^ J)⁻¹ • (fun x => σ x - x)^[J] a) (p ^ k * D a / ω) := by
  have p1 : v p < 1 := by rw [s0_nat cv]; exact Padic.norm_p_lt_one
  have f1 : v (u ^ p ^ k) = 1 := le_antisymm r.2.1 (by simpa [hp.1.ne_zero, -map_pow] using r.2.2 0 (zero_mem _))
  have q0 := pow_ne_zero k hp.1.ne_zero
  have u1 : v u = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg u) q0).1 (v.map_pow _ _ ▸ f1)
  have u0 : u ≠ 0 := v.ne_zero_iff.1 (by simp [u1])
  have w1 : v ω = v (D s) := by rw [← (((s0_holds p F v D L o na cv s sm).2 _ r.1).2.1 r.2.1).1 r, derivation_pow_eq_mul_logDeriv u0, v.map_mul, f1, one_mul, hω, Nat.cast_pow]
  have w0 := v.pos sm.2.2.2.1
  have dl : ∀ c ∈ L, v (D c / ω) ≤ v c := fun c x => by rw [map_div₀, w1, div_le_iff₀ w0]; exact (sm.2.2.2.2 c x).2
  have dc : ∀ c ∈ L, ∀ d ∈ L, HasSameResidue v c d → HasSameResidue v (D c / ω) (D d / ω) := fun c x d y h => ⟨(dl d y).trans h.1, by rw [← sub_div, ← map_sub]; exact (dl _ (sub_mem x y)).trans_lt h.2⟩
  rcases eq_or_ne k 0 with rfl | k0
  · replace m : a ∈ L := (adjoin_simple_le_iff.2 (show u ∈ extendScalars (le_refl L) from (pow_one u ▸ pow_zero p ▸ r.1 : u ∈ L)) :) m
    simpa using And.intro (dc a m) ((dl a m).trans l)
  let δ : Module.End ℤ F := σ.toAddMonoidHom.toIntLinearMap - 1
  have z1 : ‖ζ - 1‖ < 1 := (show ∀ (k : ℕ) (w : Qb p), ‖w ^ p ^ k - 1‖ < 1 → ‖w - 1‖ < 1 from fun k => k.rec (by simp) fun k q w h => q w (AbsoluteGenusZero.norm_sub_one_lt_one_of_pow_prime₂ (by rwa [← pow_mul, ← pow_succ]))) k ζ (by simp [z.pow_eq_one])
  have z0 := sub_ne_zero.2 (z.ne_one (one_lt_pow₀ hp.1.one_lt k0))
  have od := (hp.1.odd_of_ne_two o).pow (n := k)
  have key : v a ≤ 1 ∧ v (p ^ k * D a / ω) ≤ 1 ∧ (∃ c ∈ L, HasSameResidue v (a ^ p ^ k) c ∧ HasSameResidue v ((p ^ k * D a / ω) ^ p ^ k) (D c / ω)) ∧ ∀ J, J ≡ 1 [MOD p - 1] → J ≠ 0 → HasSameResidue v (((ζ - 1) ^ J)⁻¹ • (δ ^ J) a) (p ^ k * D a / ω) := by
    replace m := Subring.mem_closure_iff.1 (m2_ex na cv o z sm f e r a m l)
    clear l
    induction m using AddSubgroup.closure_induction with
    | zero => exact ⟨by simp, by simp, ⟨0, zero_mem _, by simp [HasSameResidue, zero_pow q0]⟩, by simp [HasSameResidue]⟩
    | neg a _ h =>
      obtain ⟨h1, h2, ⟨c, x, h3, h4⟩, h5⟩ := h
      simp only [map_neg, mul_neg, neg_div, od.neg_pow, smul_neg, v.map_neg]
      exact ⟨h1, h2, ⟨-c, neg_mem x, h3.neg, by rw [map_neg, neg_div]; exact h4.neg⟩, fun J i j => (h5 J i j).neg⟩
    | add a b _ _ h g =>
      obtain ⟨h1, h2, ⟨c, x, h3, h4⟩, h5⟩ := h
      obtain ⟨g1, g2, ⟨d, y, g3, g4⟩, g5⟩ := g
      simp only [map_add, mul_add, add_div, smul_add]
      exact ⟨st_le na h1 g1, st_le na h2 g2, ⟨c + d, add_mem x y, (cg_fr na p1 h1 g1 k).tr na (h3.add na g3), by rw [map_add, add_div]; exact (cg_fr na p1 h2 g2 k).tr na (h4.add na g4)⟩, fun J i j => (h5 J i j).add na (g5 J i j)⟩
    | mem a h =>
      obtain ⟨b, ⟨x, y⟩, i, h⟩ : ∃ b, (b ∈ L ∧ v b ≤ 1) ∧ ∃ i : ℕ, a = b * u ^ i := Submonoid.closure_induction (fun a h => h.elim (fun h => ⟨1, ⟨one_mem _, by simp⟩, 1, by simpa using h⟩) fun h => ⟨a, h, 0, by simp⟩)
        ⟨1, ⟨one_mem _, by simp⟩, 0, by simp⟩ (fun _ _ _ _ ⟨b, x, i, h⟩ ⟨b', y, j, g⟩ => ⟨b * b', ⟨mul_mem x.1 y.1, st_mul x.2 y.2⟩, i + j, by rw [h, g]; ring⟩) h
      have l : v a ≤ 1 := h ▸ st_mul y (st_p1 u1.le i)
      have g : HasSameResidue v (p ^ k * D a / ω) (i * a) := ⟨st_mul (st_nat na i) l, by
        rw [show p ^ k * D a / ω - i * a = u ^ i * (D b / ω * p ^ k) by
          have := v.ne_zero_iff.1 (w0.trans_eq w1.symm).ne'
          rw [h, D.leibniz, derivation_pow_eq_mul_logDeriv u0, smul_eq_mul, smul_eq_mul]
          linear_combination (-(i * b * u ^ i / ω)) * hω + i * b * u ^ i * div_self this]
        exact (st_mul (st_p1 u1.le i) (st_mul ((dl b x).trans y) (v.map_pow _ _).le)).trans_lt (pow_lt_one₀ (v.nonneg _) p1 k0)⟩
      refine ⟨l, g.le na, ⟨_, by rw [h, mul_pow, pow_right_comm]; exact mul_mem (pow_mem x _) (pow_mem r.1 i), .rf (st_p1 l _), (g.pow na _).tr na ?_⟩, fun J j n => HasSameResidue.tr na ?_ (g.sy na)⟩
      · have := ((cg_nat na p1 i (((Nat.modEq_iff_dvd' hp.1.one_le).2 dvd_rfl).symm.pow k |>.trans (by rw [one_pow])) q0).mul na (.rf (st_p1 l (p ^ k)))).tr na
          (show (i : F) * a * a ^ (p ^ k - 1) = i * a ^ p ^ k by rw [mul_assoc, mul_pow_sub_one q0] ▸ (g.mul na (.rf (st_p1 l (p ^ k - 1)))).sy na)
        convert this using 1
        · exact mul_pow _ _ _
        rw [D.leibniz_pow, smul_eq_mul, nsmul_eq_mul]; push_cast; ring
      have t : ∀ J : ℕ, (δ ^ J) a = (ζ ^ i - 1) ^ J • a := fun J => J.rec (by simp) fun J q => by
        rw [pow_succ', Module.End.mul_apply, q]
        show σ _ - _ = _
        rw [map_const_smul_of_fixes f, show σ a = ζ ^ i • a by rw [h, map_mul, map_pow, f b x, e, _root_.smul_pow, mul_smul_comm], pow_succ, mul_smul, sub_smul, one_smul, smul_sub]; rfl
      rw [t, smul_smul, ← mul_geom_sum, mul_pow, inv_mul_cancel_left₀ (pow_ne_zero _ z0), Algebra.smul_def, map_pow]
      refine (((show HasSameResidue v _ i from ⟨st_nat na i, ?_⟩).pow na J).tr na (cg_nat na p1 i j n)).mul na (.rf l)
      simpa using abv_sum_sub_sum_lt_one na (Finset.range i) (algebraMap _ F ζ ^ ·) (1 ^ ·) fun j _ => (HasSameResidue.pow na ⟨v.map_one.le, by rwa [← cv, map_sub, map_one] at z1⟩ j).2
  obtain ⟨-, h2, ⟨c, x, h3, h4⟩, h5⟩ := key
  exact ⟨fun d y h => h4.tr na (dc c x d y ((h3.sy na).tr na h)), h2, fun J _ i j => by have := h5 J i j; rwa [Module.End.pow_apply] at this⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {ξ s y y' : T.KK} {ρ : ℝ} {n : ℕ}
  (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O U : OpenSubgroup Y.Q} {e e' : O.toSubgroup →* Multiplicative ℤ_[p]} {N K : Subgroup Y.Q}
variable (T y) in
def m2S : OpenSubgroup Y.Q := ⟨(MulAction.stabilizer (RingAut T.KK) y).comap T.af, T.lin.2 y⟩
theorem cuspidalMarkPowerSubgroup_le_of_isClosed {γ r a : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} (c : IsClosed (K : Set Y.Q)) (h : ∀ (i : Fin r) q, cu S i.succ q ^ p ^ a ∈ K) : CuspidalMarkPowerSubgroup S a ≤ K := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun x m => by
  obtain ⟨_, ⟨i, rfl⟩, w⟩ := Group.mem_conjugatesOfSet_iff.1 m
  obtain ⟨q, rfl⟩ := isConj_iff.1 w
  exact conj_pow (α := Y.Q) ▸ h i q) c
theorem m2_q (y0 : y ≠ 0) (y1 : y' ≠ 0) (c : T.KK) : c * D (y / y') / (y / y') = c * D y / y - c * D y' / y' := by rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
include z
theorem kummerRoot_pow_mem_and_fixed_by_ker (k : Km T ζ e n y) : y ^ p ^ n ∈ fx (Qb p) T.af O ∧ ∀ d, e d = 1 → T.af d y = y := ⟨(tower_mem_fixedField_iff T _ _).2 fun d o => by
  rw [map_pow, k.2 ⟨d, o⟩, _root_.smul_pow, pow_right_comm, (z n).1.pow_eq_one, one_pow, one_smul], fun d o => by rw [k.2, o, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z n).1.pow_eq_one (by simp), pow_zero, one_smul]⟩
theorem kummerRoot_div (k : Km T ζ e n y) (k' : Km T ζ e' n y') : Km T ζ (e / e') n (y / y') := ⟨div_ne_zero k.1 k'.1, fun d => by
  rw [map_div₀, k.2, k'.2, ← div_mul_cancel (e d) (e' d), toAdd_mul, xa_appr (z n).1.pow_eq_one, mul_smul, smul_div_assoc, Algebra.smul_def _ y, Algebra.smul_def _ y',
    mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (pow_ne_zero _ ((z n).1.ne_zero (pow_ne_zero _ hp.out.ne_zero))))]; rfl⟩
theorem exists_kummerRoot_logDeriv_eq_iterate_diff [m : N.Normal] {g : Y.Q} (h : ∀ d ∈ O, g⁻¹ * d * g ∈ O) (c : ∀ a, D (T.af g a) = T.af g (D a)) (l : ClassKillsSubgroup N e) (k : Km T ζ e n y) (J : ℕ) :
    ∃ (E : O.toSubgroup →* Multiplicative ℤ_[p]) (w : _), ClassKillsSubgroup N E ∧ Km T ζ E n w ∧ p ^ n * D w / w = (fun x => T.af g x - x)^[J] (p ^ n * D y / y) := J.rec ⟨e, y, l, k, rfl⟩ fun J ⟨E, w, l, k, q⟩ => by
  let φ : O.toSubgroup →* O.toSubgroup := .mk' (fun d => ⟨_, h d d.2⟩) fun a b => Subtype.ext (by simp [mul_assoc])
  have w0 := (_root_.map_ne_zero (T.af g)).2 k.1
  refine ⟨E.comp φ / E, _, ⟨l.1, (l.2.1.comp (Continuous.subtype_mk (by fun_prop) _)).div' l.2.1, fun d o => div_eq_one.2 ((l.2.2 _ (m.conj_mem' _ o g)).trans (l.2.2 d o).symm)⟩,
    kummerRoot_div z ⟨w0, fun d => by rw [← fieldAction_smul, MonoidHom.comp_apply, ← k.2]; simp [φ]⟩ k, by rw [m2_q w0 k.1, Function.iterate_succ_apply', ← q, c]; simp⟩
variable (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af O) s)
include na cv sm
theorem abv_logDeriv_kummerRoot_sub_lead_lt (l : IsLeadApproximation T v D ζ e ξ ρ) (k : Km T ζ e n y) (h : v (p ^ n * D s) < ρ) : v (p ^ n * D y / y - ξ) < ρ := by
  obtain ⟨m, a, b⟩ := (l.2.and (((K.lu_holds₂ p Y T v D ζ O s na cv z sm).2.2.2 e n l.1).2 ρ y k h).2).exists
  obtain ⟨w, c⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z O e l.1 m
  simpa using K.absoluteValue_sub_lt_of_lt₂ na (a w c) (b w c)
omit na cv in
theorem logDeriv_kummerRoot_mem_and_abv_le (k : Km T ζ e n y) : p ^ n * D y / y ∈ fx (Qb p) T.af O ∧ v (p ^ n * D y / y) ≤ v (D s) := by
  rw [← Nat.cast_pow, ← mul_div_cancel_left₀ (_ / y) (pow_ne_zero (p ^ n) k.1), ← derivation_pow_eq_mul_logDeriv k.1]
  exact ⟨div_mem (sm.2.2.2.2 _ (kummerRoot_pow_mem_and_fixed_by_ker z k).1).1 (kummerRoot_pow_mem_and_fixed_by_ker z k).1, by simpa using kummerBound_le sm (kummerRoot_pow_mem_and_fixed_by_ker z k).1 (pow_ne_zero _ k.1) 1⟩
theorem exists_lead_killing_sup_range_inf {t : Y.Q →* Y.Q} {g x} (rt : IsRetractionOfRank g t) (kU : t.ker ≤ U.toSubgroup) (ur : ∀ V : OpenSubgroup Y.Q, t.ker ≤ V.toSubgroup → IsSmoothWithCoordinate v D (fx (Qb p) T.af V) x) (le : O.toSubgroup ≤ U.toSubgroup) (h : t.range ⊓ U.toSubgroup ≤ O.toSubgroup)
    (k : N ≤ t.ker) (l : ClassKillsSubgroup N e) (ld : IsLeadApproximation T v D ζ e ξ ρ) : ∃ E : O.toSubgroup →* Multiplicative ℤ_[p], ClassKillsSubgroup (N ⊔ t.range ⊓ U.toSubgroup) E ∧ IsLeadApproximation T v D ζ E ξ ρ := by
  let φ : U.toSubgroup →* O.toSubgroup := (t.comp U.toSubgroup.subtype).codRestrict _ fun u => h ⟨⟨u, rfl⟩, by simpa using mul_mem u.2 (kU (show t (u.1⁻¹ * t u) = 1 by simp [rt.2.1]))⟩
  have c : Continuous (e.comp φ) := l.2.1.comp ((rt.1.comp continuous_subtype_val).subtype_mk _)
  have c' : Continuous (e / (e.comp φ).comp (Subgroup.inclusion le) :) := l.2.1.div' (c.comp (continuous_subtype_val.subtype_mk _))
  have f1 : ∀ u : U.toSubgroup, t u = 1 → e.comp φ u = 1 := fun u o => (congrArg e (Subtype.ext o)).trans (map_one e)
  obtain ⟨m, r⟩ := ld.2.exists
  obtain ⟨w, r0⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z O e ld.1 m
  refine ⟨_, ⟨sup_le l.1 h, c', fun d o => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 ((sup_le (fun a b => ⟨⟨a, l.1 b⟩, div_eq_one.2 ((l.2.2 _ b).trans (f1 _ (k b)).symm), rfl⟩)
    fun a b => ⟨⟨a, h b⟩, div_eq_one.2 (congrArg e (Subtype.ext (b.1.elim fun q i => i ▸ (rt.2.1 q).symm : a = t a))), rfl⟩ : _ ≤ (e / (e.comp φ).comp (Subgroup.inclusion le)).ker.map O.toSubgroup.subtype) o)⟩,
    w_ex na cv z sm c' ((ld.2.and (K.eventually_pow_mul_lt ((K.absoluteValue_prime_pos_le_half cv).2.trans_lt two_inv_lt_one) (D x) ((v.nonneg _).trans_lt (r w r0)))).mono fun n a => ?_)⟩
  obtain ⟨y, b⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z O e ld.1 n
  obtain ⟨y', b'⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z U _ c n
  refine ⟨_, kummerRoot_div z b ⟨b'.1, fun d => b'.2 (Subgroup.inclusion le d)⟩, ?_⟩
  rw [m2_q b.1 b'.1, sub_right_comm]
  exact K.absoluteValue_sub_lt_of_lt₂ na (a.1 y b) ((kummerBound_le (ur (m2S T y') fun d o => (kummerRoot_pow_mem_and_fixed_by_ker z b').2 ⟨d, kU o⟩ (f1 _ o)) ((tower_mem_fixedField_iff T _ _).2 fun _ => id) b'.1 _).trans_lt a.2)
theorem m2_st (mi : NormLiftsInCyclicLayer) (fk : EveryKillingClassIsNorm p N ⊤) (nk : N ≤ K) (kO : K ≤ O.toSubgroup) (yK : y ∈ fx (Qb p) T.af K) (yO : y ^ p ^ n ∈ fx (Qb p) T.af O) {ω} (hω : ω = p ^ n * D y / y) (h : v ω = v (D s)) :
    ∃ B ≤ O, ∃ g ∈ O, K ≤ B.toSubgroup ∧ (∀ d ∈ B, g⁻¹ * d * g ∈ B) ∧ (∀ a ∈ fx (Qb p) T.af B, v a ≤ 1 → (∀ c ∈ fx (Qb p) T.af O, HasSameResidue v (a ^ p ^ n) c → HasSameResidue v ((p ^ n * D a / ω) ^ p ^ n) (D c / ω)) ∧ v (p ^ n * D a / ω) ≤ 1 ∧
      ∀ J, n ≠ 0 → J ≡ 1 [MOD p - 1] → J ≠ 0 → HasSameResidue v (((ζ n - 1) ^ J)⁻¹ • (fun x => T.af g x - x)^[J] a) (p ^ n * D a / ω)) ∧ ∀ (e : O.toSubgroup →* Multiplicative ℤ_[p]) G, ClassKillsSubgroup N e → IsLeadApproximation T v D ζ e G (v ω) → v G ≤ v ω →
        ∃ (E : B.toSubgroup →* Multiplicative ℤ_[p]) (μ : _), ClassKillsSubgroup N E ∧ IsLeadApproximation T v D ζ (E ^ p ^ n) μ (v ω) ∧ HasSameResidue v ((μ / ω) ^ p ^ n) (G / ω) := by
  have w0 := (v.pos sm.2.2.2.1).trans_eq h.symm
  have y0 : y ≠ 0 := fun o => by simp [hω, o] at w0
  have q0 := pow_ne_zero n hp.1.ne_zero
  obtain ⟨M, ϖ, -, m1, -, m2⟩ := sm.2.1 {⟨_, yO⟩}
  obtain ⟨j, m2⟩ := (m2 _ (m1 _ (Finset.mem_singleton_self _))).1 (pow_ne_zero _ y0)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ j)⁻¹ (Nat.pos_of_ne_zero q0)
  have u1 : v ((c • y) ^ p ^ n) = 1 := by rw [_root_.smul_pow, abv_smul_eq_norm_mul cv, hc, norm_inv, norm_zpow, ← m2, inv_mul_cancel₀ (v.pos (pow_ne_zero _ y0)).ne']
  have u0 : c • y ≠ 0 := fun o => by rw [o, zero_pow q0, v.map_zero] at u1; exact zero_ne_one u1
  have uO : (c • y) ^ p ^ n ∈ fx (Qb p) T.af O := _root_.smul_pow c y _ ▸ SMulMemClass.smul_mem _ yO
  replace hω : ω = p ^ n * D (c • y) / (c • y) := by rw [hω, D.map_smul, mul_smul_comm, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (left_ne_zero_of_smul u0))]
  replace yK := SMulMemClass.smul_mem c yK
  generalize c • y = u at u1 u0 uO hω yK
  have rd := (((s0_holds p T.KK v D _ Y.odd na cv s sm).2 _ uO).2.1 u1.le).2 (by rw [derivation_pow_eq_mul_logDeriv u0, v.map_mul, u1, one_mul, Nat.cast_pow, ← hω, h])
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have hO : ∀ z, IsOpen {f | T.af.comp O.toSubgroup.subtype f z = z} := fun z => (T.lin.2 z).preimage continuous_subtype_val
  have hF : ∀ z, (∀ f, T.af.comp O.toSubgroup.subtype f z = z) → z ∈ Set.range (algebraMap (fx (Qb p) T.af O) T.KK) := fun z o => ⟨⟨z, (tower_mem_fixedField_iff T _ _).2 fun d m => o ⟨d, m⟩⟩, rfl⟩
  have := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser hO hF
  have ar := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_group_element_eq_algEquiv hO hF fun f m => (tower_mem_fixedField_iff T _ _).1 m.2 _ f.2
  have ir := X_pow_sub_C_irreducible_of_prime_pow hp.1 Y.odd n (a := (⟨_, uO⟩ : fx (Qb p) T.af O)) fun b o => (rd.2.2 _ b.2).not_gt (by rw [show b.1 ^ p = _ from congrArg Subtype.val o, sub_self, v.map_zero]; exact one_pos)
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (x := u) (Algebra.IsAlgebraic.isAlgebraic (R := fx (Qb p) T.af O) (ζ n • u)) (by
    rw [← minpoly.eq_of_irreducible_of_monic ir (by simp [_root_.smul_pow, (z n).1.pow_eq_one]) (monic_X_pow_sub_C _ q0)]; simp)
  obtain ⟨g, hg⟩ := ar σ
  replace hg : T.af g u = ζ n • u := (hg u).trans hσ
  let A := (m2S T u).toSubgroup.subgroupOf O.toSubgroup
  have := A.quotient_finite_of_isOpen (hO u)
  have := A.finiteIndex_of_finite_quotient
  refine ⟨⟨A.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ (hO u)⟩, Subgroup.map_subtype_le _, g, g.2, fun d o => ⟨⟨d, kO o⟩, (tower_mem_fixedField_iff T _ _).1 yK d o, rfl⟩, ?_, fun a m => m2_b na cv Y.odd (z n).1 sm
    (fun a o => (tower_mem_fixedField_iff T _ _).1 o _ g.2) hg rd hω ((InfiniteGalois.fixedField_fixingSubgroup _).le ((mem_fixedField_iff _ _).2 fun δ o => (ar δ).elim fun d i => (i a).symm.trans ((tower_mem_fixedField_iff T _ _).1 m _
      ⟨d, (i u).trans (o ⟨u, mem_adjoin_simple_self _ u⟩), rfl⟩))), fun e G l ld le => ?_⟩
  · rintro _ ⟨d, o, rfl⟩
    refine ⟨g⁻¹ * d * g, show T.af (g.1⁻¹ * d * g) u = u from ?_, rfl⟩
    rw [map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, hg, fieldAction_smul, show T.af d u = u from o, ← hg]; simp
  obtain ⟨c, c1, mi⟩ := mi p
  have c2 := mul_le_of_le_one_left w0.le c1.le
  have l1 := norm_sub_one_pos_and_lt_one (pow_one p ▸ (z 1).1)
  obtain ⟨-, -, -, E, μ, -, -, a1, a2, a3⟩ := mi p Y T v D ζ O s na cv z sm rfl N n e ω G _ _ A u ((tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 yK d (nk o)) (fun V _ => fk V le_top) uO hω (fun _ => .rfl) l ld le c2 c2
    (h ▸ mul_le_of_le_one_left w0.le ((mul_le_of_le_one_left l1.1.le c1.le).trans l1.2.le)) w0 (pow_sub_one_mul q0 _).symm
  refine ⟨E, μ, a1, a2, by rwa [map_div₀, div_le_one w0], ?_⟩
  rwa [div_pow, ← mul_div_mul_left G ω (pow_ne_zero (p ^ n - 1) (v.pos_iff.1 w0)), pow_sub_one_mul q0, ← sub_div, map_div₀, v.map_pow, div_lt_one (pow_pos w0 _)]
end
end ProPGrothendieck.CurveTowers.W
