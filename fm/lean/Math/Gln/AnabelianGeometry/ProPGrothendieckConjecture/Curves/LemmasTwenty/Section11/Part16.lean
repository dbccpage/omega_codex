import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Polynomial ProPGrothendieck.CurveTowers.F

variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} {hv : IsNonarchimedean v} {p : ℕ} [hp : Fact p.Prime]

theorem sl_am {N : Subfield F} (x : subfieldValuationIntegers hv N) : algebraMap (subfieldValuationIntegers hv N) (abvIntegerSubring hv) x = x.1 := rfl

theorem algebraMap_subfield_apply {κ : Type} [Field κ] {N : Subfield κ} (x : N) : algebraMap N κ x = x.1 := rfl

variable (p) in
def isRootWithUnitDerivative (N : Subfield F) (z : abvIntegerSubring hv) : Prop := ∃ (u μ G : subfieldValuationIntegers hv N) (W : (subfieldValuationIntegers hv N)[X]), v μ < 1 ∧ z = u * z ^ p + μ * aeval z W + G

def slD (N : Subfield F) (z : abvIntegerSubring hv) (a : F) : Prop :=
  ∃ c ∈ N, ∃ g h : (subfieldValuationIntegers hv N)[X], v (aeval z g).1 = 1 ∧ v (aeval z h).1 = 1 ∧ a = c * (aeval z g).1 / (aeval z h).1

theorem sl_z {N : Subfield F} {l G : F} (z : abvIntegerSubring hv) (p0 : (p : F) ≠ 0) (l0 : l ≠ 0) (l1 : v l < 1) (l2 : v l ^ (p - 1) = v p) (hl : l ∈ N) (hG : G ∈ N) (vG : v G ≤ 1)
    (e : (1 + l * z) ^ p = 1 + l ^ p * G) : isRootWithUnitDerivative p N z := by
  let a : subfieldValuationIntegers hv N := ⟨⟨l, l1.le⟩, hl⟩
  let u : subfieldValuationIntegers hv N := ⟨⟨l ^ (p - 1) / p, show v _ ≤ 1 by simp [l2, p0]⟩, N.div_mem (pow_mem hl _) (natCast_mem _ _)⟩
  obtain ⟨r, h⟩ := sl_bin hp.out (C a * X)
  have h' := congrArg (fun g => (aeval z g).1) h
  refine ⟨-u, -a, u * ⟨⟨G, vG⟩, hG⟩, X ^ 2 * r, by simpa using l1, Subtype.ext ?_⟩
  have ha : (algebraMap (subfieldValuationIntegers hv N) (abvIntegerSubring hv) a).1 = l := rfl
  simp [ha] at h' ⊢
  simp only [u, a]
  rw [e, mul_pow, ← pow_sub_one_mul hp.out.ne_zero l] at h'
  field_simp
  exact mul_left_cancel₀ l0 (by linear_combination -h')

omit hp in
theorem sl_frac {N : Subfield F} {ϖ : F} (vp : v p < 1) (p0 : (p : F) ≠ 0) (h : ϖ ∈ N) (h1 : ∀ a ∈ N, a ≠ 0 → ∃ n : ℤ, v a = v ϖ ^ n) {z : abvIntegerSubring hv} (hz : isRootWithUnitDerivative p N z)
    (a : F) (ha : a ∈ Subfield.closure (insert z.1 (N : Set F))) : slD N z a := by
  obtain ⟨π, p1, hπ⟩ := sl_unif (hv := hv) h h1 (natCast_mem N p) p0 vp
  obtain ⟨u, μ, G, W, m, e⟩ := hz
  have key := sl_dec p1 hπ (z := z) (f := X - (C u * X ^ p + C μ * W + C G)) (by simpa [sub_eq_zero, sl_am] using e) fun c => by
    have := et_alt hv c (et_alt hv (abv_mul_lt_of_lt_of_le_one vp (u.1 * z ^ (p - 1)).2) (abv_mul_lt_of_lt_of_le_one m (aeval z (derivative W)).2))
    refine this.ne ?_
    rw [← map_one v]
    congr 1
    have hu : (algebraMap (subfieldValuationIntegers hv N) (abvIntegerSubring hv) u).1 = u := rfl
    have hm : (algebraMap (subfieldValuationIntegers hv N) (abvIntegerSubring hv) μ).1 = μ := rfl
    simp [derivative_X_pow, hu, hm]
    ring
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

theorem sl_exp {N N' : Subfield F} (vp : v p < 1) {z : abvIntegerSubring hv} (hz : isRootWithUnitDerivative p N z) (le : N ≤ N') (zN : z.1 ∈ N') (s : abvIntegerSubring hv)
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
  obtain ⟨u, μ, G, W, m, e⟩ := hz
  obtain ⟨c, cN, x, y, hx, hy, e1⟩ := ha
  have vc : v c ≤ 1 := by simpa [e1, hx, hy] using va
  obtain ⟨Q, hQ⟩ := sl_ind ((ρ.comp (aeval (R := subfieldValuationIntegers hv N) (z ^ p)).toRingHom).range.comap ρ) (fun x hx => ⟨C ⟨x, hx⟩, by simp; rfl⟩)
    (z := z) ⟨C u * X + C G, by
      have := congrArg ρ e
      rw [map_add, map_add, map_mul ρ μ.1, (hρ _).2 m] at this
      simpa [sl_am] using this.symm⟩ (C ⟨⟨c, vc⟩, cN⟩ * x * y ^ (p - 1))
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

theorem sl_const {k : Type} [Field k] [IsAlgClosed k] [Algebra k F] {L : Subfield F} (vp : v p < 1) {z : abvIntegerSubring hv} (hz : isRootWithUnitDerivative p L z)
    (c3 : ∀ a, v a ≤ 1 → (∀ n, ∃ b ∈ L, v (a - b ^ p ^ n) < 1) → ∃ c, v (a - algebraMap k F c) < 1) (a : abvIntegerSubring hv)
    (h : ∀ n, ∃ N ≤ L, ∃ b, slD N z b ∧ v (a - b ^ p ^ n) < 1) : ∃ c, v (a - algebraMap k F c) < 1 := by
  classical
  obtain ⟨κ, _, ρ, hρ⟩ := sl_res hv
  have : CharP κ p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast ρ, hρ]; exact vp)
  obtain ⟨u, μ, G, W, m, e⟩ := hz
  have zs : ρ z ∈ separableClosure (slk hρ L) κ := by
    refine Separable.of_dvd (f := X - (C ⟨ρ u, u.1, u.2, rfl⟩ * X ^ p + C ⟨ρ G, G.1, G.2, rfl⟩)) ?_ (minpoly.dvd _ _ ?_)
    · rw [separable_def]
      simpa [derivative_X_pow] using isCoprime_one_right
    · have := congrArg ρ e
      rw [map_add, map_add, map_mul ρ μ.1, (hρ _).2 m] at this
      simpa [sub_eq_zero, algebraMap_subfield_apply] using this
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
end ProPGrothendieck.CurveTowers.T.K
