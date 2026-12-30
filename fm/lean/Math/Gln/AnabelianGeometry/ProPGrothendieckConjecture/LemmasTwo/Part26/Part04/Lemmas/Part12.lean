import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.SL

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T.K
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} {hv : IsNonarchimedean v} {p : ℕ} [hp : Fact p.Prime]
def dZ (N : Subfield F) (z : abvIntegerSubring hv) : Prop := ∃ f : (subfieldValuationIntegers hv N)[X], aeval z f = 0 ∧ ¬ v (aeval z (derivative f)).1 < 1
theorem d_sep {κ : Type} [Field κ] [CharP κ p] {ρ : abvIntegerSubring hv →+* κ} (hρ : ∀ x, ρ x = 0 ↔ v x < 1) {N : Subfield F} {z : abvIntegerSubring hv} (hz : dZ N z) : IsSeparable (slk hρ N) (ρ z) ∧ ∃ Q : (subfieldValuationIntegers hv N)[X], ρ (aeval (z ^ p) Q) = ρ z := by
  obtain ⟨f, h0, h1⟩ := hz
  let σ : subfieldValuationIntegers hv N →+* slk hρ N := (ρ.comp (subfieldValuationIntegers hv N).subtype).codRestrict _ fun x => ⟨x.1, x.2, rfl⟩
  have key : ∀ z (g : (subfieldValuationIntegers hv N)[X]), aeval (ρ z) (g.map σ) = ρ (aeval z g) := fun z g => by rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]; rfl
  rw [← hρ, ← key, ← derivative_map] at h1
  replace h0 : aeval (ρ z) (f.map σ) = 0 := by rw [key, h0, map_zero]
  have i := (show IsAlgebraic (slk hρ N) (ρ z) from ⟨_, fun c => h1 (by simp [c]), h0⟩).isIntegral
  obtain ⟨g, e⟩ := minpoly.dvd _ _ h0
  have s : IsSeparable (slk hρ N) (ρ z) := (separable_iff_derivative_ne_zero (minpoly.irreducible i)).2 fun c => h1 (by simp [e, c])
  have := ExpChar.prime (R := slk hρ N) hp.out
  have m := mem_adjoin_simple_self (slk hρ N) (ρ z)
  rw [adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable _ _ s p, ← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic (i.pow p).isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨q, m⟩ := m
  obtain ⟨Q, rfl⟩ := map_surjective σ (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩) q
  exact ⟨s, Q, by rw [← key, map_pow]; exact m⟩
omit hp in
theorem d_frac {N : Subfield F} {ϖ : F} (vp : v p < 1) (p0 : (p : F) ≠ 0) (h : ϖ ∈ N) (h1 : ∀ a ∈ N, a ≠ 0 → ∃ n : ℤ, v a = v ϖ ^ n) {z : abvIntegerSubring hv} (hz : dZ N z)
    (a : F) (ha : a ∈ Subfield.closure (insert z.1 (N : Set F))) : slD N z a := by
  obtain ⟨π, p1, hπ⟩ := sl_unif (hv := hv) h h1 (natCast_mem N p) p0 vp
  obtain ⟨f, f0, f1⟩ := hz
  have key := sl_dec p1 hπ f0 f1
  let T := ((abvIntegerSubring hv).subtype.comp (aeval (R := subfieldValuationIntegers hv N) z).toRingHom).range
  have iT : ∀ x ∈ N, v x ≤ 1 → x ∈ Subfield.closure (T : Set F) := fun x a b => Subfield.subset_closure ⟨C ⟨⟨x, b⟩, a⟩, by simp; rfl⟩
  have : a ∈ Subfield.closure (T : Set F) := by
    refine Subfield.closure_le.2 ?_ ha
    rintro x (rfl | hx)
    · exact Subfield.subset_closure ⟨X, by simp⟩
    rcases le_total (v x) 1 with c | c
    · exact iT x hx c
    · exact inv_inv x ▸ inv_mem (iT _ (inv_mem hx) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ c))
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at this
  obtain ⟨_, ⟨g, rfl⟩, _, ⟨g', rfl⟩, rfl⟩ := this
  obtain ⟨c, cN, x, y, hx, hy, e1⟩ := key g
  obtain ⟨c', cN', x', y', hx', hy', e2⟩ := key g'
  refine ⟨c / c', div_mem cN cN', x * y', y * x', by simp [hx, hy'], by simp [hx', hy], ?_⟩
  show (aeval z g).1 / (aeval z g').1 = _
  rw [e1, e2, map_mul, map_mul, Subring.coe_mul, Subring.coe_mul]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring
theorem d_exp {N N' : Subfield F} (vp : v p < 1) {z : abvIntegerSubring hv} (hz : dZ N z) (le : N ≤ N') (zN : z.1 ∈ N') (s : abvIntegerSubring hv)
    (h : ∀ a : subfieldValuationIntegers hv N, ∃ b : Fin p → subfieldValuationIntegers hv N, v (a.1.1 - ∑ i, s.1 ^ i.1 * (b i).1.1 ^ p) < 1) {a : F} (ha : slD N z a) (va : v a ≤ 1) :
    ∃ b : Fin p → N', v (a - ∑ i, s.1 ^ i.1 * (b i).1 ^ p) < 1 := by
  obtain ⟨κ, _, ρ, hρ⟩ := sl_res hv
  have : CharP κ p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast ρ, hρ]; exact vp)
  let P : κ → Prop := fun x => ∃ b : Fin p → subfieldValuationIntegers hv N', x = ∑ i, ρ s ^ i.1 * ρ (b i) ^ p
  have P1 : ∀ x, P x → ∀ w ∈ subfieldValuationIntegers hv N', P (x * ρ w ^ p) := by
    rintro _ ⟨b, rfl⟩ w hw
    exact ⟨fun i => b i * ⟨w, hw⟩, by simp [Finset.sum_mul, mul_pow, mul_assoc]⟩
  have P2 : ∀ Q : (subfieldValuationIntegers hv N)[X], P (ρ (aeval (z ^ p) Q)) := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add x y hx hy =>
      obtain ⟨b, e⟩ := hx
      obtain ⟨b', e'⟩ := hy
      exact ⟨b + b', by simp [e, e', add_pow_char, mul_add, Finset.sum_add_distrib]⟩
    | monomial n c =>
      obtain ⟨b, e⟩ := h c
      have e' := (hρ (c.1 - ∑ i, s ^ i.1 * (b i).1 ^ p)).2 (by simpa using e)
      rw [aeval_monomial, map_mul, pow_right_comm, map_pow]
      refine P1 _ ⟨fun i => ⟨(b i).1, le (b i).2⟩, ?_⟩ _ (pow_mem (show z ∈ subfieldValuationIntegers hv N' from zN) n)
      simpa [sub_eq_zero, sl_am] using e'
  obtain ⟨c, cN, x, y, hx, hy, e1⟩ := ha
  have vc : v c ≤ 1 := by simpa [e1, hx, hy] using va
  obtain ⟨Q, hQ⟩ := sl_ind ((ρ.comp (aeval (R := subfieldValuationIntegers hv N) (z ^ p)).toRingHom).range.comap ρ) (fun x hx => ⟨C ⟨x, hx⟩, by simp; rfl⟩)
    (z := z) (d_sep hρ hz).2 (C ⟨⟨c, vc⟩, cN⟩ * x * y ^ (p - 1))
  have y0 : (aeval z y).1 ≠ 0 := fun c => by simp [c] at hy
  obtain ⟨b, eb⟩ := P1 _ (P2 Q) ⟨(aeval z y).1⁻¹, show v _ ≤ 1 by simp [hy]⟩ (N'.inv_mem (sl_ind (subfieldValuationIntegers hv N') (fun x hx => le hx) zN y))
  refine ⟨fun i => ⟨(b i).1.1, (b i).2⟩, ?_⟩
  have := (hρ (⟨a, va⟩ - ∑ i, s ^ i.1 * (b i).1 ^ p)).1 (by
    simp only [map_sub, map_sum, map_mul, map_pow, ← eb]
    rw [show ρ (aeval (z ^ p) Q) = _ from hQ, ← map_pow, ← map_mul, sub_eq_zero]
    congr 1
    ext
    have hc : (algebraMap (subfieldValuationIntegers hv N) (abvIntegerSubring hv) ⟨⟨c, vc⟩, cN⟩).1 = c := rfl
    simp [e1, hc]
    rw [← pow_sub_one_mul hp.out.ne_zero (aeval z y).1]
    field_simp)
  simpa using this
theorem d_const {k : Type} [Field k] [IsAlgClosed k] [Algebra k F] {L : Subfield F} (vp : v p < 1) {z : abvIntegerSubring hv} (hz : dZ L z)
    (c3 : ∀ a, v a ≤ 1 → (∀ n, ∃ b ∈ L, v (a - b ^ p ^ n) < 1) → ∃ c, v (a - algebraMap k F c) < 1) (a : abvIntegerSubring hv)
    (h : ∀ n, ∃ N ≤ L, ∃ b, slD N z b ∧ v (a - b ^ p ^ n) < 1) : ∃ c, v (a - algebraMap k F c) < 1 := by
  classical
  obtain ⟨κ, _, ρ, hρ⟩ := sl_res hv
  have : CharP κ p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast ρ, hρ]; exact vp)
  have zs : ρ z ∈ separableClosure (slk hρ L) κ := (d_sep hρ hz).1
  have iL : ∀ x ∈ subfieldValuationIntegers hv L, ρ x ∈ separableClosure (slk hρ L) κ := fun x hx => IntermediateField.algebraMap_mem _ (⟨ρ x, x, hx, rfl⟩ : slk hρ L)
  have h' : ∀ n, ∃ b, IsSeparable (slk hρ L) b ∧ ρ a = iterateFrobenius κ p n b := fun n => by
    obtain ⟨N, le, b, ⟨c, cN, x, y, hx, hy, e1⟩, hb⟩ := h n
    have vb : v b ≤ 1 := et_le1 (pow_ne_zero n hp.out.ne_zero) (et_int hv hb a.2)
    have vc : v c ≤ 1 := by simpa [e1, hx, hy] using vb
    have w := sl_ind (N := N) ((separableClosure (slk hρ L) κ).toSubring.comap ρ) (fun x hx => iL x (le hx)) zs
    have y0 : (aeval z y).1 ≠ 0 := fun c => by simp [c] at hy
    refine ⟨ρ ⟨b, vb⟩, ?_, ?_⟩
    · have : ρ ⟨b, vb⟩ = ρ ⟨c, vc⟩ * ρ (aeval z x) / ρ (aeval z y) := by
        rw [eq_div_iff (by rw [Ne, hρ, hy]; simp), ← map_mul, ← map_mul]
        congr 1
        exact Subtype.ext ((eq_div_iff y0).1 e1)
      rw [this]
      exact mem_separableClosure_iff.1 (div_mem (mul_mem (iL _ (le cN)) (w x)) (w y))
    · rw [iterateFrobenius_def, ← map_pow, ← sub_eq_zero, ← map_sub, hρ]
      exact hb
  have mo : (minpoly (slk hρ L) (ρ a)).Monic := by
    obtain ⟨b, hb, e⟩ := h' 0
    exact minpoly.monic (e ▸ hb.isIntegral.pow _)
  have : ∀ i, ∃ (x : abvIntegerSubring hv) (c : k), ρ x = (minpoly (slk hρ L) (ρ a)).coeff i ∧ v (x - algebraMap k F c) < 1 := fun i => by
    obtain ⟨x, -, hx⟩ := ((minpoly (slk hρ L) (ρ a)).coeff i).2
    refine ⟨x, (c3 x x.2 fun n => ?_).imp fun c hc => ⟨hx, hc⟩⟩
    obtain ⟨b, hb, e⟩ := h' n
    obtain ⟨y, yL, hy⟩ := ((minpoly (slk hρ L) b).coeff i).2
    rw [e, minpoly.iterateFrobenius_of_isSeparable p n hb, coeff_map, iterateFrobenius_def] at hx
    refine ⟨y, yL, (hρ (x - y ^ p ^ n)).1 ?_⟩
    rw [map_sub, map_pow, sub_eq_zero]
    exact hx.trans (congrArg (· ^ p ^ n) hy.symm)
  choose x c hx hc using this
  have e0 := minpoly.aeval (slk hρ L) (ρ a)
  rw [mo.as_sum, Finset.sum_range] at e0
  generalize (minpoly (slk hρ L) (ρ a)).natDegree = d at e0
  have e1 := (hρ (a ^ d + ∑ i : Fin d, x i * a ^ i.1)).1 (by simpa [hx, algebraMap_subfield_apply] using e0)
  have gm := monic_X_pow_add (degree_sum_fin_lt fun i : Fin d => c i)
  have b : v (aeval a.1 (X ^ d + ∑ i : Fin d, C (c i) * X ^ i.1)) < 1 := by
    have := abv_sum_lt_one_of_forall_lt_one hv (s := Finset.univ) fun (i : Fin d) _ => abv_mul_lt_of_lt_of_le_one (hc i) (a ^ i.1).2
    rw [← v.map_neg] at this
    convert et_alt hv e1 this using 2
    simp [sub_mul]
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic gm, map_multiset_prod] at b
  by_contra! n
  refine b.not_ge (Multiset.prod_induction (fun x => 1 ≤ v x) _ (fun x y s t => by simpa using one_le_mul_of_one_le_of_one_le s t) (by simp) ?_)
  simp only [Multiset.mem_map]
  rintro _ ⟨_, ⟨r, -, rfl⟩, rfl⟩
  simpa using n r
end
theorem sl_holds : SL := by
  classical
  intro p hp F _ _ v D L p2 hv hc s y f hs mo vf f0 f1
  rw [show adjoin (Qb p) (insert y (L : Set F)) = L⟮y⟯.restrictScalars (Qb p) by rw [restrictScalars_adjoin, Set.union_singleton]]
  have h0 := (s0_holds p F v D L p2 hv hc s hs).1
  obtain ⟨⟨sL, vs, -⟩, c2, c3, d0, c4⟩ := hs
  have vp : v p < 1 := by
    rw [← map_natCast (algebraMap (Qb p) F), hc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  have p0 : (p : F) ≠ 0 := by rw [← map_natCast (algebraMap (Qb p) F), _root_.map_ne_zero]; exact_mod_cast hp.out.ne_zero
  have iL : ∀ x ∈ L, x ∈ L⟮y⟯ := fun x hx => L⟮y⟯.algebraMap_mem ⟨x, hx⟩
  obtain ⟨z, rfl⟩ : ∃ z : abvIntegerSubring hv, z.1 = y := ⟨⟨y, show v y ≤ 1 from not_lt.1 fun c => by
    have y0 := zero_lt_one.trans c
    rw [mo.as_sum, map_add, map_sum, add_eq_zero_iff_neg_eq, aeval_X_pow] at f0
    have := abv_sum_lt_one_of_forall_lt_one hv (s := Finset.range f.natDegree) (f := fun i => aeval y (C (f.coeff i) * X ^ i) / y ^ f.natDegree) fun i o => by
      rw [map_div₀, map_pow, div_lt_one (pow_pos y0 _), map_mul, map_mul, aeval_X_pow, map_pow, aeval_C]
      exact (mul_le_of_le_one_left (pow_pos y0 _).le (vf i)).trans_lt (pow_lt_pow_right₀ c (Finset.mem_range.1 o))
    rw [← Finset.sum_div, ← f0, neg_div, v.map_neg, div_self (pow_ne_zero _ (v.pos_iff.1 y0)), map_one] at this
    exact this.false⟩, rfl⟩
  have zL := mem_adjoin_simple_self L z.1
  have hZ : ∀ N : Subfield F, (∀ x ∈ f.coeffs, x.1 ∈ N) → dZ N z := fun N a => by
    obtain ⟨g, e⟩ := (lifts_iff_coeff_lifts (f := (abvIntegerSubring hv).subtype.comp (subfieldValuationIntegers hv N).subtype) (f.map (algebraMap L F))).2 fun i => ⟨⟨⟨_, vf i⟩, (em _).elim (fun o : f.coeff i = 0 => show (f.coeff i).1 ∈ N from o ▸ zero_mem N) fun o => a _ (coeff_mem_coeffs o)⟩, (coeff_map (algebraMap L F) i).symm⟩
    have k : ∀ (g : (subfieldValuationIntegers hv N)[X]) (f : L[X]), g.map ((abvIntegerSubring hv).subtype.comp (subfieldValuationIntegers hv N).subtype) = f.map (algebraMap L F) → (aeval z g).1 = aeval z.1 f := fun g f e =>
      (hom_eval₂ g _ (abvIntegerSubring hv).subtype z).trans (by rw [aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, ← e]; rfl)
    exact ⟨g, Subtype.ext ((k g f e).trans f0), by rw [k _ (derivative f) (by rw [← derivative_map, ← derivative_map]; exact congrArg _ e), f1]; exact lt_irrefl _⟩
  have Dz : D z ∈ L⟮z.1⟯ ∧ v (D z) ≤ v (D s) := by
    have e : D z = -(∑ i ∈ f.support, z.1 ^ i * D (f.coeff i)) / aeval z.1 (derivative f) := by
      rw [eq_div_iff (fun c => by simp [c] at f1), eq_neg_iff_add_eq_zero, ← D.map_zero, ← f0, derivative_apply, Polynomial.sum, aeval_def _ f, eval₂_eq_sum, Polynomial.sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [D.leibniz_pow]; ring
    rw [e, map_div₀, f1, div_one, v.map_neg]
    refine ⟨div_mem (neg_mem (sum_mem fun i _ => mul_mem (pow_mem zL i) (iL _ (c4 _ (f.coeff i).2).1))) (algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _)),
      Finset.sum_induction _ (v · ≤ _) (fun _ _ a b => (hv _ _).trans (max_le a b)) (by simp) fun i _ => ?_⟩
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (z ^ i).2).trans ((c4 _ (f.coeff i).2).2.trans (mul_le_of_le_one_left (v.nonneg _) (vf i)))
  have pk : ∀ A : Finset (L⟮z.1⟯.restrictScalars (Qb p)), ∃ (N N' : Subfield F) (ϖ : Qb p), N ≤ L.toSubfield ∧ N' = Subfield.closure (insert z.1 (N : Set F)) ∧ (∀ a ∈ A, a.1 ∈ N') ∧
      algebraMap _ F ϖ ∈ N ∧ dZ N z ∧ (∀ a ∈ N', slD N z a) ∧ ∀ a ∈ N, (a ≠ 0 → ∃ n : ℤ, v a = ‖ϖ‖ ^ n) ∧ (v a ≤ 1 → ∃ b : Fin p → N, v (a - ∑ i, s ^ i.1 * (b i).1 ^ p) < 1) := fun A => by
    choose β eβ using fun a : L⟮z.1⟯.restrictScalars (Qb p) => sl_fin L z.1 a.1 a.2
    obtain ⟨N, ϖ, n1, n2, n3, n4⟩ := c2 (f.coeffs ∪ A.biUnion β)
    have Z := hZ N fun x o => n2 x (Finset.mem_union_left _ o)
    exact ⟨N, _, ϖ, n1, rfl, fun a ha => eβ a _ (fun x hx => Subfield.subset_closure (.inr (n2 x (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, hx⟩))))) (Subfield.subset_closure (.inl rfl)), n3, Z,
      d_frac vp p0 n3 (fun a ha => hc ϖ ▸ (n4 a ha).1) Z, n4⟩
  have pd : ∀ a ∈ L⟮z.1⟯, ∃ N ≤ L.toSubfield, slD N z a := fun a ha => by
    obtain ⟨N, N', -, a1, -, a2, -, -, a3, -⟩ := pk {⟨a, ha⟩}
    exact ⟨N, a1, a3 _ (a2 _ (Finset.mem_singleton_self _))⟩
  have e4 : ∀ a ∈ L⟮z.1⟯, D a ∈ L⟮z.1⟯ ∧ v (D a) ≤ v a * v (D s) := fun a ha => by
    obtain ⟨N, le, h⟩ := pd a ha
    exact sl_der D (M := L⟮z.1⟯.toSubfield) (v.nonneg _) (fun x hx => iL x (le hx)) zL (fun x hx => ⟨iL _ (c4 x (le hx)).1, (c4 x (le hx)).2⟩) Dz h
  refine ⟨⟨iL _ sL, vs, fun b hb => ?_⟩, fun A => ?_, fun a va h => ?_, d0, e4⟩
  · by_contra! c
    have vb := et_le1 hp.out.ne_zero (et_int hv c vs)
    have ds := v.pos d0
    have a1 := (e4 _ (sub_mem (iL _ sL) (pow_mem hb p))).2.trans_lt (mul_lt_of_lt_one_left ds c)
    have a2 : v (D (b ^ p)) < v (D s) := by
      rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, map_mul]
      exact (mul_le_mul_of_nonneg_left ((e4 b hb).2.trans (mul_le_of_le_one_left ds.le vb)) (v.nonneg _)).trans_lt
        (mul_lt_of_lt_one_left ds (abv_mul_lt_of_lt_of_le_one vp (pow_mem (show b ∈ abvIntegerSubring hv from vb) _)))
    have := et_alt hv a1 a2
    rw [map_sub, sub_add_cancel] at this
    exact this.false
  · obtain ⟨N, N', ϖ, n1, e, n2, n3, Z, hD, n4⟩ := pk A
    have le : N ≤ N' := fun x hx => e ▸ Subfield.subset_closure (.inr hx)
    refine ⟨N', ϖ, ?_, n2, le n3, fun a ha => ⟨fun a0 => ?_, fun va => ?_⟩⟩
    · rw [e, Subfield.closure_le]
      rintro x (rfl | hx)
      · exact zL
      · exact iL _ (n1 hx)
    · obtain ⟨c, cN, x, w, hx, hw, e1⟩ := hD a ha
      rw [show v a = v c by simp [e1, hx, hw]]
      exact (n4 c cN).1 fun d => a0 (by simp [e1, d])
    · refine d_exp vp Z le (e ▸ Subfield.subset_closure (.inl rfl)) ⟨s, vs⟩ (fun x => ?_) (hD a ha) va
      obtain ⟨m, hm⟩ := (n4 _ x.2).2 x.1.2
      refine ⟨fun j => ⟨⟨m j, et_le1 hp.out.ne_zero ?_⟩, (m j).2⟩, hm⟩
      rw [map_pow]
      exact (h0 (fun j => ⟨m j, n1 (m j).2⟩) j).trans (et_int hv hm x.1.2)
  · refine d_const vp (hZ L.toSubfield fun x _ => x.2) c3 ⟨a, va⟩ fun n => ?_
    obtain ⟨b, hb, e⟩ := h n
    obtain ⟨N, le, d⟩ := pd b hb
    exact ⟨N, le, b, d, e⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.D
