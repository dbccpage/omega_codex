import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.B Topology Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {ζ : ℕ → Qb p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {V : Fin (r + 1) → ValuationSubring T.KK}
  {v w : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {W : ResidueDisc₂ T.KK} {s x : T.KK} {ρ : ℝ} {t : Y.Q →* Y.Q}
theorem kummerRoot_pow_mem_fixedField (z1 : IsPrimitiveRoot (ζ 1) p) {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {y} (k : Km T ζ e 1 y) : y ^ p ∈ fx (Qb p) T.af O :=
  (tower_mem_fixedField_iff T _ _).2 fun d o => by rw [map_pow, k.2 ⟨d, o⟩, smul_pow, ← pow_mul, mul_comm, pow_mul, z1.pow_eq_one, one_pow, one_smul]
theorem d0_dp {y : T.KK} (y0 : y ≠ 0) : D (y ^ p) / y ^ p = p * D y / y := by
  have : y ^ p = y ^ (p - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  rw [Derivation.leibniz_pow, this]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
theorem exists_class_simple_pole_unit_residue (K : d0K T v D W s x t) (hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (c : AreCuspPlaces T S V)
    (m1 : ∀ i k W, IsSpecialFibrePoint₂ p v W → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V i) → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V k) → k = i) (z0 : PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W.W (V 0)) (re : RetractsOnUnramifiedPart S t)
    (un : ∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → IsParameterAt (fx (Qb p) T.af U) W.W s) (rc : ClassesWithTwoPoles₂) (b0 : A.P.B0) {y} (hy : y ∈ W.W) (ey : y = x ∨ y = x⁻¹) :
    ∃ (U₀ : OpenSubgroup Y.Q) (y₀ : T.KK) (β : ℤ) (b' : T.KK), DistinguishedElements T v ⊆ U₀ ∧ y₀ ≠ 0 ∧ y₀ ^ p ∈ fx (Qb p) T.af U₀ ∧
      (∀ q V', IsPlaceTrivialOnConstants (Qb p) V' → (∀ a ∈ chartLocalRing (fx (Qb p) T.af U₀) y W.W, a ∈ V') → (∀ a, T.af q a ∈ V' ↔ a ∈ V 0) → T.af (cu S 0 q) y₀ = ζ 1 • y₀) ∧
      b' ∈ chartLocalRing (fx (Qb p) T.af U₀) y W.W ∧ W.valuation b' < 1 ∧ v (β * (p * D y₀ / y₀ * (s / D s)) - 1 - b') < 1 := by
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (hz 1).1
  obtain ⟨l, cl, kl, l1⟩ : ∃ l : Y.Q →* Multiplicative (ZMod p), Continuous l ∧ t.ker ≤ l.ker ∧ l ≠ 1 := by
    have o : 1 < Nat.card {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker} := re.2.2.2 ▸ Nat.one_lt_pow (by have := re.1; omega) hp.out.one_lt
    have := Nat.finite_of_card_ne_zero (by omega : Nat.card {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker} ≠ 0)
    have := Finite.one_lt_card_iff_nontrivial.1 o
    obtain ⟨⟨l, a, b⟩, n⟩ := exists_ne (⟨1, continuous_const, by simp⟩ : {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker})
    exact ⟨l, a, b, fun e => n (Subtype.ext e)⟩
  let U₀ : OpenSubgroup Y.Q := ⟨l.ker, (isOpen_discrete ({1} : Set (Multiplicative (ZMod p)))).preimage cl⟩
  have iU : DistinguishedElements T v ⊆ U₀ := fun q h => kl (K.tk.ge h)
  obtain ⟨g, hg⟩ : ∃ g, g ∉ U₀ := by_contra fun n => l1 (MonoidHom.ext fun g => by_contra fun o => n ⟨g, o⟩)
  obtain ⟨H, eL⟩ := K.ch U₀ iU hy ey
  obtain ⟨H1, eL1⟩ := K.ch ⊤ (Set.subset_univ _) hy ey
  have sA : s ∈ chartLocalRing (fx (Qb p) T.af ⊤) y W.W := eL1.ge (K.hA.le K.dk.sA)
  have up : ∀ {a}, a ∈ chartLocalRing (fx (Qb p) T.af ⊤) y W.W → a ∈ chartLocalRing (fx (Qb p) T.af U₀) y W.W := chartLocalRing_mono (fixedField_antitone₂ le_top)
  have hs := up sA
  have hu := un U₀ iU
  obtain ⟨c₀, hc, c1⟩ := z0.2 s (K.hA.le K.dk.sA)
  replace c1 := c1 K.dk.2.1.2.1
  obtain ⟨Vs, pl, hV, hcs⟩ := H.exists_place_containing_chartLocalRing (sub_mem hs ((chartLocalRing _ y W.W).algebraMap_mem ⟨c₀, c1.le⟩)) (H.un1 (H.unc hu c1)) (H.unc hu c1).2.1
  replace hcs : Vs.valuation (s - algebraMap _ _ c₀) < 1 := hcs
  have hV0 : ∀ a ∈ chartLocalRing (fx (Qb p) T.af ⊤) y W.W, a ∈ V 0 := fun a m => let ⟨_, o, _⟩ := z0.2 a (eL1.le m); mem_of_valuation_sub_algebraMap_lt_one z0.1 o
  obtain ⟨q₀, -, hq⟩ := section02_lemma2 T ⊤ isClosed_univ (V 0) Vs fun a m => mem_place_iff_of_same_parameter_value H1 sA K.dk.2.1 z0.1 pl hV0 (fun a m => hV a (up m)) hc hcs m
  have cU : ∀ i q, cu S i q ∈ U₀ := fun i q => kl (re.2.2.1 i q)
  obtain ⟨e₀, ce, he⟩ := ((rc p Y γ r S U₀ (by have := re.1; omega)).2 cU).2 0 q₀ 0 (g⁻¹ * q₀) (fun o => hg (by simpa [mul_assoc] using o.2)) l.normal_ker
  obtain ⟨y₀, ky⟩ := U.exists_km_of_continuous_openSubgroup (T := T) hz U₀ e₀ ce 1
  have yp := kummerRoot_pow_mem_fixedField z1 ky
  have tv : ∀ q (V' : ValuationSubring T.KK), (∀ a, T.af q a ∈ V' ↔ a ∈ V 0) → V'.valuation (s - algebraMap _ _ c₀) < 1 := fun q V' h => by
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem] at hc ⊢
    rwa [← h, (tower_mem_fixedField_iff T ⊤ _).1 (inv_mem (sub_mem K.dk.2.1.1 (IntermediateField.algebraMap_mem _ c₀))) q trivial] at hc
  have R3 : ∀ q V', IsPlaceTrivialOnConstants (Qb p) V' → (∀ a ∈ chartLocalRing (fx (Qb p) T.af U₀) y W.W, a ∈ V') → (∀ a, T.af q a ∈ V' ↔ a ∈ V 0) → T.af (cu S 0 q) y₀ = ζ 1 • y₀ := fun q V' pl' hV' hq' => by
    obtain ⟨d', hd', k'⟩ := section02_lemma2 T U₀ U₀.isClosed V' Vs fun a m => mem_place_iff_of_same_parameter_value H hs hu pl' pl hV' hV (tv q V' hq') hcs m
    obtain ⟨e, he'⟩ := ((c.1 0).2 (q₀⁻¹ * d' * q)).1 fun a => by
      rw [← hq, ← RingAut.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply, k', hq']
    have a1 : l (q₀⁻¹ * d' * q) = 1 := he' ▸ (by simpa using conj_cusp_mem_of_cuspGenerator_mem U₀.isClosed (cU 0 1) e : S.c 0 e ∈ U₀)
    rw [map_mul, map_mul, (hd' : l d' = 1), mul_one, map_inv] at a1
    have := (he 0 q ⟨cu S 0 q, cU 0 q⟩ rfl).1 ⟨rfl, (by rw [map_mul, map_inv, mul_comm]; exact a1 : l (q * q₀⁻¹) = 1)⟩
    simpa using kummerRoot_action_eq_zpow_smul z1 ky ⟨_, cU 0 q⟩ (n := 1) (by rw [this]; simp)
  have kv : Kv (T.af (cu S 0 q₀)) Vs := fun a => by
    have h0 := ((c.1 0).2 (S.c 0 (ofAdd 1))).2 ⟨_, rfl⟩ (T.af q₀⁻¹ a)
    have h1 := hq (T.af (S.c 0 (ofAdd 1)) (T.af q₀⁻¹ a))
    have h2 := hq (T.af q₀⁻¹ a)
    rw [show T.af q₀ (T.af (S.c 0 (ofAdd 1)) (T.af q₀⁻¹ a)) = T.af (cu S 0 q₀) a by simp [cu, map_mul, RingAut.mul_apply]] at h1
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply] at h2
    exact h1.trans (h0.trans h2.symm)
  have dn : ∀ {V'}, PlaceLiesInResidueDisc (fx (Qb p) T.af U₀) x W.W V' → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W.W V' := fun z' => ⟨z'.1, fun a m => z'.2 a (eL.le (up (eL1.ge m)))⟩
  have hVz : ∀ {V'}, PlaceLiesInResidueDisc (fx (Qb p) T.af U₀) x W.W V' → ∀ a ∈ chartLocalRing (fx (Qb p) T.af U₀) y W.W, a ∈ V' := fun z' a m => let ⟨_, o, _⟩ := z'.2 a (eL.le m); mem_of_valuation_sub_algebraMap_lt_one z'.1 o
  have B := b0 p Y T v D x K.fl K.na K.vc K.hx K.dx U₀ (K.gd U₀ iU) y₀ W.W Vs s (cu S 0 q₀) (cU 0 q₀) yp K.dk.1 hu ⟨pl, fun a m => let ⟨e, o⟩ := H.sz pl hV (eL.ge m); ⟨e, o, (H.loc pl hV (eL.ge m) o).2⟩⟩ kv
    (fun o => z1.ne_one hp.out.one_lt (by
      rw [R3 q₀ Vs pl hV hq] at o
      have : (ζ 1 - 1) • y₀ = 0 := by rw [sub_smul, o, one_smul, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right ky.1)))
    fun V' z' => by
      by_cases ex : ∃ d, d ≠ 1 ∧ Kv (T.af d) V'
      · obtain ⟨d, d1, k⟩ := ex
        obtain ⟨q, -, h, -⟩ := d0_cc c m1 K.dk.1 z0 (dn z') d1 k
        exact .inl fun a m => mem_place_iff_of_same_parameter_value H hs hu z'.1 pl (hVz z') hV (tv q V' h) hcs m
      · exact .inr fun d _ k => by
          obtain rfl : d = 1 := by_contra fun n => ex ⟨d, n, k⟩
          simp
  obtain ⟨k₀, hk⟩ := exists_int_residue_logDeriv H hs hu yp (pow_ne_zero p ky.1)
  rw [d0_dp ky.1] at hk
  have B' : W.valuation (p * D y₀ / y₀ * (s / D s)) = 1 := by rw [← B]; congr 1; ring
  have vp : W.valuation (p : T.KK) < 1 := valuation_lt_one_of_absoluteValue_lt_one K.dk.1 ((ProPGrothendieck.CurveTowers.T.K.absoluteValue_prime_pos_le_half K.vc).2.trans_lt (by norm_num))
  have nd : ¬ (p : ℤ) ∣ k₀ := fun ⟨j, e⟩ => by
    have : W.valuation (k₀ : T.KK) < 1 := by rw [e]; push_cast; exact valuation_mul_lt_one_of_lt_one_of_mem vp (intCast_mem _ j)
    have := W.valuation.map_add_lt hk this
    rw [sub_add_cancel, B'] at this
    exact lt_irrefl _ this
  obtain ⟨α, β, e⟩ := (Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd.2 nd
  have lt : W.valuation (β * (p * D y₀ / y₀ * (s / D s)) - 1) < 1 := by
    have e' : (α : T.KK) * p + β * k₀ = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → T.KK) e
    rw [show (β : T.KK) * (p * D y₀ / y₀ * (s / D s)) - 1 = (p * D y₀ / y₀ * (s / D s) - k₀) * β - p * α by linear_combination e']
    exact W.valuation.map_sub_lt (valuation_mul_lt_one_of_lt_one_of_mem hk (intCast_mem _ β)) (valuation_mul_lt_one_of_lt_one_of_mem vp (intCast_mem _ α))
  obtain ⟨b', mb, hb⟩ := H.nor _ (sub_mem (mul_mem (intCast_mem _ β) (mul_mem (d0_dp (D := D) ky.1 ▸ div_mem (H.sm.2.2.2.2 _ yp).1 yp) (div_mem hu.1 (H.sm.2.2.2.2 _ hu.1).1))) (one_mem _)) ((W.W.valuation_le_one_iff _).1 lt.le)
  exact ⟨U₀, y₀, β, b', iU, ky.1, yp, R3, mb, by simpa using W.valuation.map_sub_lt lt (valuation_lt_one_of_absoluteValue_lt_one K.dk.1 hb), hb⟩
end ProPGrothendieck.CurveTowers.W
