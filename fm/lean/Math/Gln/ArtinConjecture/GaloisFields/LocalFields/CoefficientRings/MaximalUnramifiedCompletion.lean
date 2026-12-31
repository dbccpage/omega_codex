import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.CompletedGroupRings
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.FiniteExtensionIntegers
set_option autoImplicit false
open Filter Topology ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.F8R_O
open DworkFamily.St (Ql)

abbrev UnramifiedClosureSubring {K : Type} [NormedField K] (p : ℕ) (A : Set K) : Subring K :=
  (Subring.closure (A ∪ {z | ∃ m : ℕ, Nat.Coprime m p ∧ z ^ m = 1})).topologicalClosure

theorem cl_good {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {p : ℕ} (hp : p.Prime) (hcop : p.Coprime 2) {A : Set K} {π : K} (h0 : π ≠ 0) (hn1 : ‖π‖ < 1)
    (hπQ : π ∈ UnramifiedClosureSubring p A) (hpQ : (p : K) / π ∈ UnramifiedClosureSubring p A) (hA1 : ∀ x ∈ A, ‖x‖ ≤ 1)
    (hA : ∀ x ∈ A, ∃ t, IsTeichmuellerElement p t ∧ ∃ y ∈ UnramifiedClosureSubring p A, x = t + π * y)
    (hball : ∀ z : K, ‖z‖ ≤ 1 → ∃ t, IsTeichmuellerElement p t ∧ ‖z - t‖ < 1) : Good (UnramifiedClosureSubring p A) π := by
  set Q := UnramifiedClosureSubring p A with hQ
  set S := Subring.closure (A ∪ {z : K | ∃ m : ℕ, Nat.Coprime m p ∧ z ^ m = 1}) with hS
  have hcl : IsClosed (Q : Set K) := Subring.isClosed_topologicalClosure _
  have hSQ : S ≤ Q := Subring.le_topologicalClosure _
  have hTQ : ∀ t, IsTeichmuellerElement p t → t ∈ Q := by
    rintro t (rfl | ht)
    · exact zero_mem _
    · exact hSQ (Subring.subset_closure (.inr ht))
  have hT1 : ∀ t : K, IsTeichmuellerElement p t → ‖t‖ ≤ 1 := fun t ht => by
    rcases eq_or_ne t 0 with rfl | e
    · simp
    · exact (ht.norm_eq hp e).le
  have hle : ∀ x ∈ Q, ‖x‖ ≤ 1 := fun x hx => by
    refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_norm continuous_const) hx
    induction hy using Subring.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact hA1 y hy
      · exact hT1 y (.inr hy)
    | zero => simp
    | one => simp
    | add a b _ _ ha hb => exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
    | neg a _ ha => simpa using ha
    | mul a b _ _ ha hb => simpa using mul_le_one₀ ha (norm_nonneg b) hb
  let ϖ : Q := ⟨π, hπQ⟩
  have hd : ϖ ∣ (p : Q) := ⟨⟨_, hpQ⟩, Subtype.ext (by push_cast; exact (mul_div_cancel₀ _ h0).symm)⟩
  let G : Set K := {x | ∃ t, IsTeichmuellerElement p t ∧ ∃ y ∈ Q, x = t + π * y}
  have hadd : ∀ s t, IsTeichmuellerElement p s → IsTeichmuellerElement p t → s + t ∈ G := by
    intro s t hs ht
    by_cases es : s = 0
    · exact ⟨t, ht, 0, zero_mem _, by simp [es]⟩
    by_cases et : t = 0
    · exact ⟨s, hs, 0, zero_mem _, by simp [et]⟩
    obtain ⟨m, hm, hsm⟩ := hs.resolve_left es
    obtain ⟨k, hk, htk⟩ := ht.resolve_left et
    have hM : Nat.Coprime p (m * k) := (hm.mul_left hk).symm
    have hM0 : m * k ≠ 0 := fun e => hp.ne_one (by simpa [e] using hM)
    have hf : (m * k).totient ≠ 0 := (Nat.totient_pos.2 (Nat.pos_of_ne_zero hM0)).ne'
    have fix : ∀ z : K, z ^ (m * k) = 1 → z ^ p ^ (m * k).totient = z := fun z hz => by
      rw [pow_eq_pow_mod _ hz, Nat.ModEq.pow_totient hM, ← pow_eq_pow_mod _ hz, pow_one]
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (⟨s, hTQ s hs⟩ : Q) ⟨t, hTQ t ht⟩ (m * k).totient
    have e1 : (⟨s, hTQ s hs⟩ : Q) ^ p ^ (m * k).totient = ⟨s, hTQ s hs⟩ :=
      Subtype.ext (fix s (by rw [pow_mul, hsm, one_pow]))
    have e2 : (⟨t, hTQ t ht⟩ : Q) ^ p ^ (m * k).totient = ⟨t, hTQ t ht⟩ :=
      Subtype.ext (fix t (by rw [pow_mul', htk, one_pow]))
    rw [e1, e2] at hr
    obtain ⟨w, hw, y, hy⟩ := teich hp hf hcl.isComplete hle ϖ h0 hn1 hd
      ((⟨s, hTQ s hs⟩ : Q) + ⟨t, hTQ t ht⟩) (by rw [hr, add_sub_cancel_left]; exact ((hd.mul_right _).mul_right _).mul_right r)
    exact ⟨w, hw, y, y.2, by rw [← sub_eq_iff_eq_add']; exact congrArg Subtype.val hy⟩
  let GS : Subring K :=
    { carrier := G
      mul_mem' := by
        rintro _ _ ⟨s, hs, a, ha, rfl⟩ ⟨t, ht, b, hb, rfl⟩
        exact ⟨s * t, hs.mul ht, s * b + a * t + π * a * b, add_mem (add_mem (mul_mem (hTQ s hs) hb)
          (mul_mem ha (hTQ t ht))) (mul_mem (mul_mem (hπQ) ha) hb), by ring⟩
      one_mem' := ⟨1, .inr ⟨1, Nat.coprime_one_left _, one_pow _⟩, 0, zero_mem _, by simp⟩
      add_mem' := by
        rintro _ _ ⟨s, hs, a, ha, rfl⟩ ⟨t, ht, b, hb, rfl⟩
        obtain ⟨w, hw, y, hy, e⟩ := hadd s t hs ht
        exact ⟨w, hw, y + a + b, add_mem (add_mem hy ha) hb, by linear_combination e⟩
      zero_mem' := ⟨0, .inl rfl, 0, zero_mem _, by simp⟩
      neg_mem' := by
        rintro _ ⟨s, hs, a, ha, rfl⟩
        exact ⟨-s, hs.neg hcop, -a, neg_mem ha, by ring⟩ }
  have hSG : S ≤ GS := Subring.closure_le.2 (by
    rintro z (hz | hz)
    · obtain ⟨t, ht, y, hy, e⟩ := hA z hz
      exact ⟨t, ht, y, hy, e⟩
    · exact ⟨z, .inr hz, 0, zero_mem _, by simp⟩)
  have hdiv : ∀ x ∈ Q, ‖x‖ < 1 → x / π ∈ Q := fun x hx h1 => by
    have hop : IsOpen {z : K | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
    have := hop.inter_closure (t := (S : Set K)) ⟨h1, hx⟩
    refine closure_minimal (fun z hz => ?_) (hcl.preimage (continuous_id.div_const (π))) this
    obtain ⟨t, ht, y, hy, rfl⟩ := hSG hz.2
    have e : t = 0 := by
      by_contra e
      have e1 := ht.norm_eq hp e
      have e2 : ‖π * y‖ < 1 := by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hle y hy)).trans_lt hn1
      have := IsUltrametricDist.norm_add_le_max (t + π * y) (-(π * y))
      rw [add_neg_cancel_right, norm_neg, e1] at this
      exact this.not_gt (max_lt hz.1 e2)
    simpa [e, mul_div_cancel_left₀ _ h0] using hy
  refine ⟨hcl.isComplete, hle, hπQ, norm_pos_iff.2 h0, hn1, fun x hx h1 => ?_, hdiv⟩
  obtain ⟨t, ht, hxt⟩ := hball x h1.le
  have et : t ≠ 0 := by rintro rfl; simp [h1] at hxt
  have hti : t⁻¹ ∈ Q := hTQ _ (by
    obtain ⟨m, hm, e⟩ := ht.resolve_left et
    exact .inr ⟨m, hm, by rw [inv_pow, e, inv_one]⟩)
  have ez : ‖1 - x * t⁻¹‖ < 1 := by
    rw [show 1 - x * t⁻¹ = (t - x) * t⁻¹ by field_simp, norm_mul, norm_inv, ht.norm_eq hp et, inv_one, mul_one, norm_sub_rev]
    exact hxt
  have hs : (1 - (1 - x * t⁻¹))⁻¹ ∈ Q := by
    refine hcl.mem_of_tendsto ((hasSum_geometric_of_norm_lt_one ez).tendsto_sum_nat)
      (.of_forall fun n => sum_mem fun i _ => pow_mem (sub_mem (one_mem _) (mul_mem hx hti)) i)
  rw [sub_sub_cancel, mul_inv, inv_inv] at hs
  have := mul_mem hs hti
  rwa [mul_assoc, mul_inv_cancel₀ et, mul_one] at this


theorem Obr_good {B : Base} {Ep : IntermediateField ℚ_[B.p] (Ql B.p)} [FiniteDimensional ℚ_[B.p] Ep]
    {π : Ql B.p} (h : Good (Oof B Ep) π) : Good (Obr (Oof B Ep)) (algebraMap (Ql B.p) ℂ_[B.p] π) := by
  have hOQ : ∀ x ∈ Oof B Ep, algebraMap (Ql B.p) ℂ_[B.p] x ∈
      UnramifiedClosureSubring B.p (algebraMap (Ql B.p) ℂ_[B.p] '' (Oof B Ep : Set (Ql B.p))) := fun x hx =>
    Subring.le_topologicalClosure _ (Subring.subset_closure (.inl ⟨x, hx, rfl⟩))
  refine cl_good (K := ℂ_[B.p]) (A := algebraMap (Ql B.p) ℂ_[B.p] '' (Oof B Ep : Set (Ql B.p))) B.fp.out
    ((Nat.coprime_primes B.fp.out Nat.prime_two).2 (by have := B.h7; omega))
    ((map_ne_zero _).2 h.ne) (by rw [norm_aC]; exact h.lt_one) (hOQ π h.mem) ?_ ?_ ?_ fun z hz => ball_teich hz
  · rw [← map_natCast (algebraMap (Ql B.p) ℂ_[B.p]), ← map_div₀]
    exact hOQ _ (h.div _ (natCast_mem _ B.p) p_lt_one)
  · rintro _ ⟨a, ha, rfl⟩
    rw [norm_aC]; exact (mem_Oof.1 ha).2
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨t, ht, c, hc⟩ := Oof_teich h ⟨a, ha⟩
    refine ⟨_, ht.aC, _, hOQ _ c.2, ?_⟩
    rw [← map_mul, ← map_add]
    congr 1
    exact sub_eq_iff_eq_add'.1 (congrArg Subtype.val hc)

end ArtinGaloisProofs.F8R_O
