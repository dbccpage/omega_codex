import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.OffCentresStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.BoundedSeries.Summability
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.IntegralCoefficients
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.ReductionMap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem val_unique_at_place {B L : Type} [Field B] [Field L] [Algebra B L] (W : HPlace B L) {f : L} {s s' : B}
    (h : Val W f s) (h' : Val W f s') : s = s' := by
  by_contra hne
  have hc : s' - s ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hu : IsUnit (⟨algebraMap B L (s' - s), W.2.1 _⟩ : W.1) := by
    refine IsUnit.of_mul_eq_one (⟨algebraMap B L (s' - s)⁻¹, W.2.1 _⟩ : W.1) ?_
    apply Subtype.ext
    show algebraMap B L (s' - s) * algebraMap B L (s' - s)⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have h1 : W.1.valuation (algebraMap B L (s' - s)) = 1 := (ValuationSubring.valuation_eq_one_iff W.1 _).1 hu
  have e : algebraMap B L (s' - s) = (f - algebraMap B L s) - (f - algebraMap B L s') := by rw [map_sub]; ring
  have h2 : W.1.valuation (f - algebraMap B L s) < 1 := h
  have h3 : W.1.valuation (f - algebraMap B L s') < 1 := h'
  have h4 := Valuation.map_sub W.1.valuation (f - algebraMap B L s) (f - algebraMap B L s')
  rw [← e, h1] at h4
  exact absurd (lt_of_le_of_lt h4 (max_lt h2 h3)) (lt_irrefl 1)

theorem val_cast_index {n : ℕ} {B : Type} [Field B] {G : Fin n → Type} [∀ i, Field (G i)] (L : Fin n → Type)
    [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (G i) (L i)] (g : ∀ i, G i) {i i' : Fin n} (h : i = i')
    (W : HPlace B (L i)) {s : B} (hv : Val W (algebraMap _ _ (g i)) s) : Val (h ▸ W : HPlace B (L i')) (algebraMap _ _ (g i')) s := by
  subst h; exact hv

theorem disc_points_distinct_holds (hM2 : M2) : DiscPointsDistinct := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hXt rd h1 Q hQ j j' z z' hz hz' h hQQ
  have : CompleteSpace B := Y.tt.1.ul.1.2.1
  have : IsUltrametricDist B := Y.tt.1.ul.1.1
  have hkb : ∀ c : κ, ‖Y.sh (algebraMap κ B c)‖ = ‖algebraMap κ B c‖ := fun c => (Y.tt.1.iv.1 _).1
  have hk : ∀ c : κ, ‖algebraMap κ B c‖ ≤ 1 := by
    intro c
    obtain ⟨c', rfl⟩ := b.ok.2.1 c
    have e2 := (Y.tt.1.ul.2.2.2.2 c').1
    have e3 : ‖b.j c'‖ ≤ 1 := (b.ok.2.2.1 c').1 c'.2
    rw [← hkb]
    calc ‖Y.sh (algebraMap κ B (b.r c'))‖ = ‖(Y.sh (algebraMap κ B (b.r c')) - b.j c') + b.j c'‖ := by rw [sub_add_cancel]
      _ ≤ max ‖Y.sh (algebraMap κ B (b.r c')) - b.j c'‖ ‖b.j c'‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le e2.le e3
  have hk1 : ∀ c : κ, c ≠ 0 → ‖algebraMap κ B c‖ = 1 := by
    intro c hc
    obtain ⟨c', rfl⟩ := b.ok.2.1 c
    have e2 := (Y.tt.1.ul.2.2.2.2 c').1
    have e3 : ‖b.j c'‖ = 1 := le_antisymm ((b.ok.2.2.1 c').1 c'.2) (not_lt.1 fun h => hc ((UnitCoefficientShift.r_eq_zero_iff b c').2 h))
    refine le_antisymm (hk _) ?_
    rw [← hkb]
    have : ‖b.j c'‖ ≤ max ‖b.j c' - Y.sh (algebraMap κ B (b.r c'))‖ ‖Y.sh (algebraMap κ B (b.r c'))‖ := by
      have := IsUltrametricDist.norm_add_le_max (b.j c' - Y.sh (algebraMap κ B (b.r c'))) (Y.sh (algebraMap κ B (b.r c')))
      rwa [sub_add_cancel] at this
    rw [e3, norm_sub_rev] at this
    rcases le_max_iff.1 this with h | h
    · exact absurd h (not_le.2 e2)
    · exact h
  have hclose : ∀ (jj : Fin (r + 1)) (x : F), x ∈ M.V (X.w jj).1 → ∀ c : b.O, ‖S.C.co (X.ex x) jj 0 - b.j c‖ < 1 →
      ∀ y : B, ‖y‖ < 1 → ‖(∑' n : ℕ, rd (S.C.co (X.ex x) jj n) * y ^ n) - algebraMap κ B (b.r c)‖ < 1 := by
    intro jj x hx c hc y hy
    obtain ⟨k', hk'⟩ := (X.xp.2.2 x).2.1
    have hb : ∀ n : ℤ, ‖S.C.co (X.ex x) jj n‖ ≤ 1 := ((X.xp.2.2 x).2.2.2 jj).1.1 hx
    choose cn hcn using fun n : ℤ => residueSeriesEmbedding_int b k' (hk' jj n) (hb n)
    have hrd : ∀ n : ℤ, rd (S.C.co (X.ex x) jj n) = algebraMap κ B (b.r (cn n)) := fun n => by rw [← hcn n, h1]
    have hnb : ∀ n : ℕ, ‖rd (S.C.co (X.ex x) jj n) * y ^ n‖ ≤ ‖y‖ ^ n := fun n => by
      rw [hrd, norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hk _)
    have hsum : Summable fun n : ℕ => rd (S.C.co (X.ex x) jj n) * y ^ n :=
      Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hy) hnb
    rw [hsum.tsum_eq_zero_add]
    have h0 : rd (S.C.co (X.ex x) jj ((0 : ℕ) : ℤ)) * y ^ 0 = algebraMap κ B (b.r c) := by
      simp only [Nat.cast_zero, pow_zero, mul_one]
      rw [hrd]
      congr 1
      have e : b.r (cn 0 - c) = 0 := (UnitCoefficientShift.r_eq_zero_iff b _).2 (by
        rw [show ((cn 0 - c : b.O) : Ω) = (cn 0 : Ω) - c from rfl, map_sub, hcn]; exact hc)
      rwa [map_sub, sub_eq_zero] at e
    rw [h0, add_sub_cancel_left]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg y) (fun n => ?_)) hy
    exact (hnb (n + 1)).trans (pow_le_of_le_one (norm_nonneg _) hy.le (Nat.succ_ne_zero n))
  have hval : ∀ (jj : Fin (r + 1)) (x : F) (c : b.O), x ∈ M.V (X.w jj).1 → Val (X.w jj).2 (M.red _ x) (b.r c) →
      ∀ y : B, ‖y‖ < 1 → ∃ s, Val (Q jj y) (algebraMap _ _ (M.red (X.w jj).1 x)) s ∧ ‖s - algebraMap κ B (b.r c)‖ < 1 := by
    intro jj x c hx hv y hy
    have hh := (((X.xp.2.2 x).2.2.2 jj).2.2 hx c).1 hv
    exact ⟨_, hQ jj y hy x hx hh.2, hclose jj x hx c hh.1 y hy⟩
  have hjj : j = j' := by
    by_contra hne
    have hw : X.w j ≠ X.w j' := fun e => hne (X.pl.2.2.1 e)
    obtain ⟨-, -, hall⟩ := hM2 l Ω κ F b M
    have hnsm : ¬ M.SameChartValues (X.w j) (X.w j') := fun hs => hw ((X.pl.2.2.2.2 j).1.1 _ hs).symm
    have hch : ∀ jj, M.ch (X.w jj) = M.t⁻¹ := fun jj => by
      have : M.red (X.w jj).1 M.t ∉ (X.w jj).2.1 := (X.pl.2.2.2.1 (X.w jj)).2 ⟨jj, rfl⟩
      simp only [GaussModel.ch, if_neg this]
    have hex : ∃ x ∈ IntegralOverChart b (M.ch (X.w j)), ¬ ∃ c, Val (X.w j).2 (M.red (X.w j).1 x) c ∧ Val (X.w j').2 (M.red (X.w j').1 x) c := by
      by_contra hc
      push Not at hc
      exact hnsm (fun a ha => by
        obtain ⟨c, hc1, hc2⟩ := hc a ha
        exact ⟨c, hc1, hc2⟩)
    obtain ⟨x, hxI, hx⟩ := hex
    obtain ⟨Q0, hQ0⟩ := (hall (X.w j)).1
    obtain ⟨Q1, hQ1⟩ := (hall (X.w j')).1
    obtain ⟨c0, -, hc0⟩ := hQ0 x hxI
    obtain ⟨c1, -, hc1⟩ := hQ1 x (by rw [hch j']; rw [hch j] at hxI; exact hxI)
    have hxV : x ∈ M.V (X.w j).1 := by
      by_contra hxv
      have e1 : M.red (X.w j).1 x = 0 := by simp [GaussModel.red, hxv]
      have hxv' : x ∉ M.V (X.w j').1 := by rw [← h]; exact hxv
      have e2 : M.red (X.w j').1 x = 0 := by simp [GaussModel.red, hxv']
      exact hx ⟨0, by rw [e1]; exact placeVal_zero _, by rw [e2]; exact placeVal_zero _⟩
    have hxV' : x ∈ M.V (X.w j').1 := by rw [← h]; exact hxV
    obtain ⟨s, hs, hs1⟩ := hval j x c0 hxV hc0 z hz
    obtain ⟨s', hs', hs1'⟩ := hval j' x c1 hxV' hc1 z' hz'
    have htr := val_cast_index L (fun i => M.red i x) h (Q j z) hs
    rw [hQQ] at htr
    have hss : s = s' := val_unique_at_place (Q j' z') htr hs'
    have hcc : b.r c0 = b.r c1 := by
      by_contra hne'
      have hlt : ‖algebraMap κ B (b.r c0 - b.r c1)‖ < 1 := by
        rw [map_sub]
        calc ‖algebraMap κ B (b.r c0) - algebraMap κ B (b.r c1)‖
            = ‖(s - algebraMap κ B (b.r c1)) - (s - algebraMap κ B (b.r c0))‖ := by congr 1; ring
          _ ≤ max ‖s - algebraMap κ B (b.r c1)‖ ‖s - algebraMap κ B (b.r c0)‖ := by rw [sub_eq_add_neg, ← norm_neg (s - algebraMap κ B (b.r c0))]; exact IsUltrametricDist.norm_add_le_max _ _
          _ < 1 := max_lt (by rw [hss]; exact hs1') hs1
      rw [hk1 _ (sub_ne_zero.2 hne')] at hlt
      exact lt_irrefl _ hlt
    exact hx ⟨b.r c0, hc0, by rw [hcc]; exact hc1⟩
  subst hjj
  refine ⟨rfl, ?_⟩
  have hQQ' : Q j z = Q j z' := hQQ
  have hco : S.C.co (X.ex (X.ta j)) j = Pi.single 1 1 := (X.pl.2.2.2.2 j).2.2.2
  have htV : X.ta j ∈ M.V (X.w j).1 := ((X.xp.2.2 _).2.2.2 j).1.2 (fun n => by
    rw [hco]; by_cases hn : n = 1 <;> simp [hn])
  have polarization_condition : ∀ n < (0 : ℤ), ‖S.C.co (X.ex (X.ta j)) j n‖ < 1 := fun n hn => by
    rw [hco, Pi.single_apply, if_neg (by omega)]; simp
  have hr1 : rd 1 = 1 := by have := h1 1; simpa using this
  have hr0 : rd 0 = 0 := by have := h1 0; simpa using this
  have hsum : ∀ y : B, (∑' n : ℕ, rd (S.C.co (X.ex (X.ta j)) j n) * y ^ n) = y := by
    intro y
    rw [tsum_eq_single 1]
    · rw [hco]; simp [hr1]
    · intro n hn
      rw [hco, Pi.single_apply, if_neg (by exact_mod_cast hn), hr0, zero_mul]
  have e1 := hQ j z hz _ htV polarization_condition
  have e2 := hQ j z' hz' _ htV polarization_condition
  rw [hsum] at e1 e2
  rw [hQQ'] at e1
  exact val_unique_at_place _ e1 e2
end PadicSections.G.LocalCurveModels
