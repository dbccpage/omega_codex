import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part16
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)

theorem sl_fin {k F : Type} [Field k] [Field F] [Algebra k F] (L : IntermediateField k F) (y a : F) (ha : a ∈ L⟮y⟯) :
    ∃ A : Finset L, ∀ M : Subfield F, (∀ x ∈ A, x.1 ∈ M) → y ∈ M → a ∈ M := by
  classical
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff _ _).1 ha
  have key : ∀ (r : L[X]) (M : Subfield F), (∀ x ∈ r.coeffs, x.1 ∈ M) → y ∈ M → aeval y r ∈ M := fun r M h hy => by
    rw [aeval_def, eval₂_eq_sum]
    exact sum_mem fun i hi => mul_mem (h _ (coeff_mem_coeffs (mem_support_iff.1 hi))) (pow_mem hy i)
  exact ⟨r.coeffs ∪ s.coeffs, fun M h hy => div_mem (key r M (fun x hx => h x (Finset.mem_union_left _ hx)) hy) (key s M (fun x hx => h x (Finset.mem_union_right _ hx)) hy)⟩

theorem sl_der {k F : Type} [Field k] [Field F] [Algebra k F] {v : AbsoluteValue F ℝ} {hv : IsNonarchimedean v} (D : Derivation k F F) {N M : Subfield F} {z : abvIntegerSubring hv} {r : ℝ} (r0 : 0 ≤ r)
    (le : N ≤ M) (zM : z.1 ∈ M) (h : ∀ a ∈ N, D a ∈ M ∧ v (D a) ≤ v a * r) (hz : D z ∈ M ∧ v (D z) ≤ r) {a : F} (ha : slD N z a) : D a ∈ M ∧ v (D a) ≤ v a * r := by
  have ml : ∀ (x : abvIntegerSubring hv) y, v y ≤ r → v (x * y) ≤ r := fun x y h => by
    rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) x.2).trans h
  let S : Subring (abvIntegerSubring hv) :=
    { carrier := {x | x.1 ∈ M ∧ D x ∈ M ∧ v (D x) ≤ r}
      mul_mem' := fun {x y} a b => ⟨mul_mem a.1 b.1, by
        rw [Subring.coe_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
        exact ⟨add_mem (mul_mem a.1 b.2.1) (mul_mem b.1 a.2.1), (hv _ _).trans (max_le (ml _ _ b.2.2) (ml _ _ a.2.2))⟩⟩
      one_mem' := ⟨one_mem M, by simpa using r0⟩
      add_mem' := fun {x y} a b => ⟨add_mem a.1 b.1, by
        rw [Subring.coe_add, map_add]
        exact ⟨add_mem a.2.1 b.2.1, (hv _ _).trans (max_le a.2.2 b.2.2)⟩⟩
      zero_mem' := ⟨zero_mem M, by simpa using r0⟩
      neg_mem' := fun {x} a => ⟨neg_mem a.1, by simpa using a.2⟩ }
  have w := sl_ind (N := N) S (fun x hx => ⟨le hx, (h _ hx).1, (h _ hx).2.trans (mul_le_of_le_one_left r0 x.2)⟩) ⟨zM, hz⟩
  obtain ⟨c, cN, x, y, hx, hy, e⟩ := ha
  obtain ⟨x1, x2, x3⟩ := w x
  obtain ⟨y1, y2, y3⟩ := w y
  generalize (aeval z x).1 = X at *
  generalize (aeval z y).1 = Y at *
  have y0 : Y ≠ 0 := fun c => by simp [c] at hy
  have e' : D a = D c * X / Y + (c * D X / Y + -(c * D Y * X / Y ^ 2)) := by
    rw [e, D.leibniz_div, D.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have va : v a = v c := by simp [e, hx, hy]
  rw [e', va]
  refine ⟨add_mem (div_mem (mul_mem (h c cN).1 x1) y1) (add_mem (div_mem (mul_mem (le cN) x2) y1) (neg_mem (div_mem (mul_mem (mul_mem (le cN) y2) x1) (pow_mem y1 2)))),
    (hv _ _).trans (max_le ?_ ((hv _ _).trans (max_le ?_ ?_)))⟩
  · simpa [hx, hy] using (h c cN).2
  · simpa [hx, hy] using mul_le_mul_of_nonneg_left x3 (v.nonneg c)
  · simpa [hx, hy] using mul_le_mul_of_nonneg_left y3 (v.nonneg c)

theorem sl_of : SL := by
  classical
  intro p hp F _ _ v D L p2 hv hc s ζ G y hs hζ hG vG hy
  have h0 := (s0_holds p F v D L p2 hv hc s hs).1
  obtain ⟨⟨sL, vs, -⟩, c2, c3, d0, c4⟩ := hs
  have vp : v p < 1 := by
    rw [← map_natCast (algebraMap (Qb p) F), hc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  have p0 : (p : F) ≠ 0 := by rw [← map_natCast (algebraMap (Qb p) F), _root_.map_ne_zero]; exact_mod_cast hp.out.ne_zero
  have hω := hζ.map_of_injective (algebraMap (Qb p) F).injective
  rw [Algebra.smul_def, map_pow, map_sub, map_one] at hy
  have Dω : D (algebraMap (Qb p) F ζ) = 0 := D.map_algebraMap ζ
  have ωL := L.algebraMap_mem ζ
  generalize algebraMap (Qb p) F ζ = ω at *
  have l0 : ω - 1 ≠ 0 := hω.sub_one_ne_zero hp.out.one_lt
  have l1 : 0 < v (ω - 1) := v.pos l0
  have l2 : v (ω - 1) < 1 := by
    by_contra! c
    exact vp.not_ge ((abv_primitiveRoot_sub_one_pow_eq_abv_prime hv hω) ▸ one_le_pow₀ c)
  have y1 := et_y hv hω vG hy
  have vy : v y = 1 := by simpa using hv.add_eq_right_of_lt (a := y - 1) (b := 1) v.map_neg (by simpa using y1.trans_lt l2)
  have y0 : y ≠ 0 := fun c => by simp [c] at vy
  have iL : ∀ x ∈ L, x ∈ L⟮y⟯ := fun x hx => L⟮y⟯.algebraMap_mem ⟨x, hx⟩
  have yL := mem_adjoin_simple_self L y
  have lL : ω - 1 ∈ L := sub_mem ωL (one_mem _)
  obtain ⟨z, dz⟩ : ∃ z : abvIntegerSubring hv, z.1 = (y - 1) / (ω - 1) := ⟨⟨_, show v _ ≤ 1 by rw [map_div₀]; exact div_le_one_of_le₀ y1 l1.le⟩, rfl⟩
  have zL : z.1 ∈ L⟮y⟯ := dz ▸ div_mem (sub_mem yL (one_mem _)) (iL _ lL)
  have yz : y = 1 + (ω - 1) * z := by rw [dz]; field_simp; ring
  have hZ : ∀ N : Subfield F, ω - 1 ∈ N → G ∈ N → isRootWithUnitDerivative p N z := fun N a b => sl_z z p0 l0 l2 (abv_primitiveRoot_sub_one_pow_eq_abv_prime hv hω) a b vG (yz ▸ hy)
  have Dz : D z = (ω - 1) ^ (p - 1) / p * D G / y ^ (p - 1) := by
    have a := congrArg D hy
    have b := congrArg D yz
    simp only [D.leibniz_pow, map_add, D.leibniz, map_sub, Dω, D.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, sub_self, mul_zero, add_zero, zero_add] at a b
    rw [b, ← pow_sub_one_mul hp.out.ne_zero (ω - 1)] at a
    field_simp
    exact mul_left_cancel₀ l0 (by linear_combination a)
  have pk : ∀ A : Finset (L⟮y⟯.restrictScalars (Qb p)), ∃ (N N' : Subfield F) (ϖ : Qb p), N ≤ L.toSubfield ∧ N' = Subfield.closure (insert z.1 (N : Set F)) ∧ (∀ a ∈ A, a.1 ∈ N') ∧
      algebraMap _ F ϖ ∈ N ∧ isRootWithUnitDerivative p N z ∧ (∀ a ∈ N', slD N z a) ∧ ∀ a ∈ N, (a ≠ 0 → ∃ n : ℤ, v a = ‖ϖ‖ ^ n) ∧ (v a ≤ 1 → ∃ b : Fin p → N, v (a - ∑ i, s ^ i.1 * (b i).1 ^ p) < 1) := fun A => by
    choose β eβ using fun a : L⟮y⟯.restrictScalars (Qb p) => sl_fin L y a.1 a.2
    obtain ⟨N, ϖ, n1, n2, n3, n4⟩ := c2 (insert ⟨_, hG⟩ (insert ⟨_, lL⟩ (A.biUnion β)))
    have lN : ω - 1 ∈ N := n2 ⟨_, lL⟩ (by simp)
    have Z := hZ N lN (n2 ⟨_, hG⟩ (by simp))
    refine ⟨N, _, ϖ, n1, rfl, fun a ha => eβ a _ (fun x hx => Subfield.subset_closure (.inr (n2 x ?_))) ?_, n3, Z, sl_frac vp p0 n3 (fun a ha => hc ϖ ▸ (n4 a ha).1) Z, n4⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, ha, hx⟩))
    · rw [yz]
      exact add_mem (one_mem _) (mul_mem (Subfield.subset_closure (.inr lN)) (Subfield.subset_closure (.inl rfl)))
  have pd : ∀ a ∈ L⟮y⟯, ∃ N ≤ L.toSubfield, slD N z a := fun a ha => by
    obtain ⟨N, N', -, a1, -, a2, -, -, a3, -⟩ := pk {⟨a, ha⟩}
    exact ⟨N, a1, a3 _ (a2 _ (Finset.mem_singleton_self _))⟩
  have e4 : ∀ a ∈ L⟮y⟯, D a ∈ L⟮y⟯ ∧ v (D a) ≤ v a * v (D s) := fun a ha => by
    obtain ⟨N, le, h⟩ := pd a ha
    refine sl_der D (M := L⟮y⟯.toSubfield) (v.nonneg _) (fun x hx => iL x (le hx)) zL (fun x hx => ⟨iL _ (c4 x (le hx)).1, (c4 x (le hx)).2⟩) ⟨?_, ?_⟩ h
    · exact Dz ▸ L⟮y⟯.div_mem (iL _ (mul_mem (div_mem (pow_mem lL _) (_root_.natCast_mem _ _)) (c4 G hG).1)) (pow_mem yL _)
    · rw [Dz]
      simpa [vy, abv_primitiveRoot_sub_one_pow_eq_abv_prime hv hω, p0] using (c4 G hG).2.trans (mul_le_of_le_one_left (v.nonneg _) vG)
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
    · refine sl_exp vp Z le (e ▸ Subfield.subset_closure (.inl rfl)) ⟨s, vs⟩ (fun x => ?_) (hD a ha) va
      obtain ⟨m, hm⟩ := (n4 _ x.2).2 x.1.2
      refine ⟨fun j => ⟨⟨m j, et_le1 hp.out.ne_zero ?_⟩, (m j).2⟩, hm⟩
      rw [map_pow]
      exact (h0 (fun j => ⟨m j, n1 (m j).2⟩) j).trans (et_int hv hm x.1.2)
  · refine sl_const vp (hZ L.toSubfield lL hG) c3 ⟨a, va⟩ fun n => ?_
    obtain ⟨b, hb, e⟩ := h n
    obtain ⟨N, le, d⟩ := pd b hb
    exact ⟨N, le, b, d, e⟩
end ProPGrothendieck.CurveTowers.T.K
