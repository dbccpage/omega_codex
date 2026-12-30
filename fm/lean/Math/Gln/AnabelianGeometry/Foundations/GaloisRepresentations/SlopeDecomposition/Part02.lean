import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.Main
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.PowerSumQuotient
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands
open HE SlopeDecompositionMain TraceDivisibilityCharacters.KOfF
private theorem de {N M b : ℕ} {D : Fin N → ℕ} (be : (i : Fin N) → Fin M → Fin (D i) → HR.Qbˣ) (s : Fin N → Fin M) (hs : Function.Injective s) (hb : 2 * N ≤ b) (hD : ∀ i, b < D i)
    (h : ∀ u : (i : Fin N) → Fin M → Fin (D i) → ℤ, (∑ i, ∑ k, ∑ a, |u i k a|) ≤ b → u ≠ 0 → ¬ IsOfFinOrder (∏ i, ∏ k, ∏ a, be i k a ^ u i k a)) :
    ∃ De : HR.UnitsGroupRing₂, IsUnitCoeffTorsionSeparated De ∧ ∀ m, (De.coeff.sum fun x c => (c : HR.Qb) * (x : HR.Qb) ^ m) = (Matrix.of fun k i => ∑ a, (be i (s k) a : HR.Qb) ^ m).det := by
  let κ := Equiv.Perm (Fin N) × ((i : Fin N) → Fin (D i))
  have : Nonempty κ := ⟨1, fun i => ⟨b, hD i⟩⟩
  let v : κ → (i : Fin N) → Fin M → Fin (D i) → ℤ := fun x i k a => if k = s (x.1 i) then if a = x.2 i then 1 else 0 else 0
  let y : κ → HR.Qbˣ := fun x => ∏ i, be i (s (x.1 i)) (x.2 i)
  have v1 : ∀ x, ∏ i, ∏ k, ∏ a, be i k a ^ v x i k a = y x := fun x => by simp [v, y, Finset.prod_ite_eq']
  have v2 : ∀ x, ∑ i, ∑ k, ∑ a, |v x i k a| = N := fun x => by simp [v, apply_ite abs]
  obtain ⟨h1, h2⟩ := psi y (fun x => (Equiv.Perm.sign x.1 : ℤ)) (fun x => Units.isUnit _) (fun x x' H => by
    by_contra hne
    refine h (v x - v x') ?_ (fun e => hne ?_) (by simpa only [Pi.sub_apply, _root_.zpow_sub, ← div_eq_mul_inv, Finset.prod_div_distrib, v1] using H)
    · calc _ ≤ ∑ i, ∑ k, ∑ a, (|v x i k a| + |v x' i k a|) := by gcongr; exact abs_sub _ _
        _ ≤ _ := by simp only [Finset.sum_add_distrib, v2]; omega
    · have : ∀ i, x.1 i = x'.1 i ∧ x.2 i = x'.2 i := fun i => by
        have := congrFun (congrFun (congrFun (sub_eq_zero.1 e) i) (s (x.1 i))) (x.2 i)
        simp only [v, hs.eq_iff, if_true] at this
        split_ifs at this with a b <;> first | exact ⟨a, b⟩ | omega
      exact Prod.ext (Equiv.ext fun i => (this i).1) (funext fun i => (this i).2)) 1 le_rfl _ rfl
  refine ⟨MonoidAlgebra.ofCoeff _, ⟨fun e => h1 (congrArg MonoidAlgebra.coeff e), h2⟩, fun m => ?_⟩
  refine (finsupp_sum_single_mul _ _ _ (Int.castRingHom HR.Qb) fun x : HR.Qbˣ => x.1 ^ m).trans ?_
  rw [det_apply', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Finset.prod_univ_sum, Finset.mul_sum, y, Finset.prod_pow]
theorem j8a_holds : J8a := by
  rintro ks hR hI hB l _ ka K _ _ _ C _ S j W ok hl hc hS hd
  obtain ⟨⟨E, b, hE, hA⟩, S₁, N, n₀, R, h, u, s1, s1f, hL, r0, hRP, hh⟩ := hI l ka K C S j W ok hl hc hS hd
  choose! A a1 a2 a3 using hA
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq ((C.p ^ C.f : ℕ) : PadicAlgCl l) two_pos
  have ok1 := okm ok s1 s1f
  obtain ⟨S', e₀, s2, s2f, hB⟩ := hB l ka K C S₁ j (N + 1) (N + 1) (2 * (N + 1)) R ok1 hl hL
  have av := ks.2.1 l ka K C S j sq ok hl hsq
  have av1 := ks.2.1 l ka K C S₁ j sq ok1 hl hsq
  have av2 := ks.2.1 l ka K C S' j sq (okm ok1 s2 s2f) hl hsq
  have inj := Multiset.map_injective j.injective
  refine ⟨b, e₀, A, ⟨⟨E, hE, fun n _ => a2 n⟩, fun n hn z hz => ?_⟩, fun n _ => a1 n, fun e he he' => ?_⟩
  · obtain ⟨c1, c2, c3, c4⟩ := ((av.2.2.2.2 W).1 n hn z hz).1 (by simp [hc])
    obtain ⟨d1, d2, -⟩ := (av.1 n hn).2 z hz
    rw [a1 n z hz] at c1 c2 c3 c4
    refine ⟨by simpa using c1, inj ?_, fun i hi => inj ?_, fun a ha => ⟨?_, a3 n z hz a ha⟩⟩
    · rw [← a1 n _ d1, ← c3, hc]
    · rw [← a1 _ _ (d2 i), c4 i hi]; simp
    · rintro rfl; exact c2 (Multiset.mem_map.2 ⟨0, ha, map_zero j⟩)
  obtain ⟨ta, tv, N', o, ka', D, be, ho, ho', hta, hD, hsum, hrel⟩ := hB e he he'
  obtain ⟨s, hs⟩ := ho.hasRightInverse
  obtain ⟨De, gD, hDe⟩ := de be s hs.injective (by have := Fintype.card_le_of_surjective o ho; simp at this; omega) hD hrel
  obtain ⟨k1, k2⟩ := hR ka K C S₁ S' e ok1 s2 s2f he.pos
  have cy : ∀ a : HR.Qb, a ^ 2 = 1 → Cyc a := fun a ha => Subring.subset_closure ⟨2, one_le_two, ha⟩
  let Mu : Subring (ℕ → HR.Qb) :=
    { carrier := {φ | ∀ h, IsFiniteSumOfTermsOnPoints C S' e 1 h → IsFiniteSumOfTermsOnPoints C S' e 1 fun n x => φ n * h n x}
      one_mem' := fun h a => by simpa using a
      zero_mem' := fun h a => by simp only [Pi.zero_apply, zero_mul]; exact (k1 1 h h).1
      mul_mem' := fun a b h c => by simpa only [Pi.mul_apply, mul_assoc] using a _ (b h c)
      add_mem' := fun a b h c => by simp only [Pi.add_apply, add_mul]; exact ((k1 1 _ _).2.2 (a h c)).1 (b h c)
      neg_mem' := fun a h c => by simpa using ((k1 1 _ h).2.2 (a h c)).2 (-1) 1 (cy _ (by simp)) }
  let g : HR.Qbˣ → Mu := fun y => ⟨fun n => y.1 ^ (n / e), fun h c => by simpa using ((k1 1 _ h).2.2 c).2 1 y (cy _ (by simp))⟩
  let G : Matrix (Fin N') (Fin N') Mu := Matrix.of fun k i => ∑ a, g (be i (s k) a)
  let H : Fin N' → ℕ → (Fin 1 → ClosureCoordinateTuple C) → HR.Qb := fun k n x => ∑ᶠ y ∈ RationalChartPoints C S' n, h n ![x 0, y] * tv (s k) n fun _ => y
  have hH : ∀ k, IsFiniteSumOfTermsOnPoints C S' e 1 (H k) := fun k => k2 h _ (((hR ka K C S₁ S' 1 ok1 s2 s2f le_rfl).1 2 h h).2.1 hRP) (hta _).2.2.2.1
  refine ⟨S', De, ∑ k, fun n x => (-g (ka' 0)⁻¹ * G.adjugate (o 0) k).1 n * H k n x, n₀ + 1, s1.trans s2, s2f, gD,
    Finset.sum_induction _ _ (fun a b x y => ((k1 1 a b).2.2 x).1 y) (k1 1 0 0).1 fun k _ => (-g (ka' 0)⁻¹ * G.adjugate (o 0) k).2 _ (hH k), fun n hn en z hz => j.injective ?_⟩
  let φ : Mu →+* PadicAlgCl l := j.comp ((Pi.evalRingHom _ n).comp Mu.subtype)
  let w : Fin (N + 1) → PadicAlgCl l := Fin.cons (W.tr n z) fun i => u i n z
  let c : Fin N' → PadicAlgCl l := fun i' => ∑ i with o i = i', if (R i).c ∣ n then -w i * φ (g (ka' i)) else 0
  have fin := (av2.1 n (by omega)).1
  have h1 : G.map φ *ᵥ c = fun k => j (H k n fun _ => z) := funext fun k => by
    have : ∀ i, ∑ y ∈ fin.toFinset, w i * (R i).tr n y * (ta (s k)).tr n y = φ (G k (o i)) * if (R i).c ∣ n then -w i * φ (g (ka' i)) else 0 := fun i => by
      simp only [mul_assoc, ← Finset.mul_sum]
      split_ifs with hi
      · rw [← finsum_mem_eq_finite_toFinset_sum _ fin, hsum i _ n (by omega) en hi]
        simp [G, φ, g, mul_pow, ← Finset.mul_sum]; ring
      · rw [Finset.sum_eq_zero fun y hy => by rw [Sys.tr, ((av1.2.2.2.2 (R i)).1 n (by omega) y (mem_rationalChartPoints_of_subset s2 (by simpa using hy))).2 hi]; simp]; simp
    simp only [H, finsum_mem_eq_finite_toFinset_sum _ fin, map_sum, map_mul]
    rw [Finset.sum_congr rfl (g := fun y => ∑ i, w i * (R i).tr n y * (ta (s k)).tr n y) fun y hy => by
      have hy : y ∈ RationalChartPoints C S' n := by simpa using hy
      rw [hh n (by omega) z (mem_rationalChartPoints_of_subset s2 hz) y (mem_rationalChartPoints_of_subset s2 hy), ← (hta _).2.2.2.2 n (by omega) en y hy, ← Finset.sum_mul, Fin.sum_univ_succ]; rfl,
      Finset.sum_comm, Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_fiberwise _ o]
    change ∑ i', φ (G k i') * c i' = _
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  have h2 := congrFun (congrArg ((G.map φ).adjugate *ᵥ ·) h1) (o 0)
  have h3 : c (o 0) = -W.tr n z * φ (g (ka' 0)) := by
    simp only [c]
    rw [Finset.sum_eq_single 0 (fun i hi hne => (hne (ho' 0 i r0 (Finset.mem_filter.1 hi).2.symm).symm).elim) (by simp), if_pos (by simp [r0])]; rfl
  have h4 : φ (g (ka' 0)⁻¹) * φ (g (ka' 0)) = 1 := by simp [φ, g]
  have h5 : (G.map φ).det = j (De.coeff.sum fun x c => (c : HR.Qb) * (x : HR.Qb) ^ (n / e)) := by
    rw [hDe, RingHom.map_det]; congr 1; ext; simp [G, φ, g]
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, h3, h5] at h2
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate] at h2
  rw [map_mul, map_multiset_sum, ← a1 n z (mem_rationalChartPoints_of_subset (s1.trans s2) hz), ← Sys.tr]
  calc _ = -φ (g (ka' 0)⁻¹) * ∑ k, φ (G.adjugate (o 0) k) * j (H k n fun _ => z) := by
        simp [Finset.mul_sum, Finset.sum_apply, φ, mul_assoc]
    _ = _ := by
        rw [show ∑ k, φ (G.adjugate (o 0) k) * j (H k n fun _ => z) = _ from h2.symm]
        linear_combination (j (De.coeff.sum fun x c => (c : HR.Qb) * (x : HR.Qb) ^ (n / e)) * W.tr n z) * h4
end PadicSections.G.FunctionFieldLanglands
