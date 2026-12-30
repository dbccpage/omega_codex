import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PlacesAndPoints
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear.WeightsPart03
open HE HR FunctionFieldLanglands
section
variable {E : Type} [Field E]
def ExponentialSequenceSpan (S : Set E) : Submodule E (ℕ → E) := Submodule.span E ((fun (x : E) (j : ℕ) => x ^ j) '' S)
theorem li : LinearIndependent E fun (x : E) (j : ℕ) => x ^ j :=
  (linearIndependent_monoidHom (Multiplicative ℕ) E).comp (powersHom E) (powersHom E).injective
theorem dj (S : Set E) {u : ℕ → E} (h : u ∈ ExponentialSequenceSpan S) (h' : u ∈ ExponentialSequenceSpan Sᶜ) : u = 0 :=
  Submodule.disjoint_def.1 (li.disjoint_span_image disjoint_compl_right) u h h'
def sh (B : Multiset E) (j : ℕ) : E := psm B (j + 1)
theorem powerSum_add₈ (A B : Multiset E) (n : ℕ) : psm (A + B) n = psm A n + psm B n := by simp [psm]
theorem mem {S : Set E} (B : Multiset E) (h : ∀ b ∈ B, b ∈ S) : sh B ∈ ExponentialSequenceSpan S := by
  induction B using Multiset.induction_on with
  | empty => have : sh (0 : Multiset E) = 0 := by ext; simp [sh, psm]
             rw [this]; exact zero_mem _
  | cons a B ih =>
    have : sh (a ::ₘ B) = a • (fun j : ℕ => a ^ j) + sh B := by ext; simp [sh, psm, pow_succ']
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, h a (by simp), rfl⟩)) (ih fun b hb => h b (by simp [hb]))
theorem supp [CharZero E] {S : Set E} {B : Multiset E} (h : sh B ∈ ExponentialSequenceSpan S) (h0 : 0 ∉ B) : ∀ b ∈ B, b ∈ S := by
  intro b hb
  by_contra hn
  have e : sh (B.filter (· = b)) = sh B - sh (B.filter (¬ · = b)) := by
    ext j; simp only [sh, Pi.sub_apply]; rw [eq_sub_iff_add_eq, ← powerSum_add₈, Multiset.filter_add_not]
  have := dj {b} (mem (B.filter (· = b)) (by simp)) (by
    rw [e]; exact sub_mem (Submodule.span_mono (Set.image_mono (by simpa using hn)) h) (mem _ (by simp)))
  have h1 := congrFun this 0
  rw [show B.filter (· = b) = Multiset.replicate (B.count b) b by convert Multiset.filter_eq' B b] at h1
  have hb0 : b ≠ 0 := fun e => h0 (e ▸ hb)
  simp [sh, psm, hb0, hb] at h1
theorem mid [CharZero E] (io : E →+* ℂ) {ι : Type} (s t : Finset ι) (c : ι → E) (M : ι → Multiset E) (B : Multiset E) (Q : ℝ) (hQ : 0 < Q)
    (h : ∀ j, 1 ≤ j → -psm B j = ∑ i ∈ s, c i * psm (M i) j + ∑ i ∈ t, c i * psm (M i) j) (hs : ∀ i ∈ s, ∀ x ∈ M i, ‖io x‖ ^ 2 = Q) (ht : ∀ i ∈ t, ∀ x ∈ M i, ‖io x‖ ^ 2 < Q)
    (h0 : 0 ∉ B) (sy : B.map io = B.map fun b => (Q : ℂ) / star (io b)) : ∑ i ∈ t, c i * psm (M i) 1 = 0 := by
  have e : -sh B = ∑ i ∈ s, c i • sh (M i) + ∑ i ∈ t, c i • sh (M i) := by
    ext j; simpa [sh, Finset.sum_apply] using h (j + 1) (by omega)
  have k (S : Set E) (s : Finset ι) (h : ∀ i ∈ s, ∀ x ∈ M i, x ∈ S) : ∑ i ∈ s, c i • sh (M i) ∈ ExponentialSequenceSpan S :=
    sum_mem fun i hi => Submodule.smul_mem _ _ (mem _ (h i hi))
  have le : ∀ b ∈ B, ‖io b‖ ^ 2 ≤ Q := supp (S := {x | ‖io x‖ ^ 2 ≤ Q}) (by
    rw [← neg_mem_iff, e]; exact add_mem (k _ _ fun i hi x hx => (hs i hi x hx).le) (k _ _ fun i hi x hx => (ht i hi x hx).le)) h0
  have ge : ∀ b ∈ B, Q ≤ ‖io b‖ ^ 2 := fun b hb => by
    have : io b ∈ B.map fun b => (Q : ℂ) / star (io b) := sy ▸ Multiset.mem_map_of_mem io hb
    obtain ⟨b', hb', e⟩ := Multiset.mem_map.1 this
    have p : 0 < ‖io b'‖ := by simpa using fun e : b' = 0 => h0 (e ▸ hb')
    have := le b' hb'
    rw [← e, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ, div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have := dj {x | ‖io x‖ ^ 2 < Q} (k _ t ht) (by
    rw [← sub_eq_iff_eq_add'] at e; rw [← e]
    exact sub_mem (neg_mem (mem _ fun b hb => by simpa using ge b hb)) (k _ _ fun i hi x hx => by simpa using (hs i hi x hx).ge))
  simpa [sh, Finset.sum_apply] using congrFun this 0
theorem root [CharZero E] [IsAlgClosed E] {d : ℕ} (hd : 1 ≤ d) (A : Multiset E) : ∃ R : Multiset E, (∀ b ∈ R, b ^ d ∈ A) ∧ ∀ n, psm R n = if d ∣ n then d * psm A (n / d) else 0 := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, by simp [psm]⟩
  | cons γ A ih =>
    obtain ⟨R, hm, hR⟩ := ih
    have : NeZero ((d : ℕ) : E) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E d
    obtain ⟨δ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq γ hd
    refine ⟨(Finset.range d).val.map (fun i => ζ ^ i * δ) + R, fun b hb => ?_, fun n => ?_⟩
    · rcases Multiset.mem_add.1 hb with hb | hb
      · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hb
        rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hζ.pow_eq_one]; simp
      · simp [hm b hb]
    have e : psm ((Finset.range d).val.map fun i => ζ ^ i * δ) n = (∑ i ∈ Finset.range d, (ζ ^ n) ^ i) * δ ^ n := by
      rw [psm, Multiset.map_map, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp, mul_pow, ← pow_mul, mul_comm i n]
    rw [powerSum_add₈, hR, e]
    split_ifs with h
    · rw [(hζ.pow_eq_one_iff_dvd n).2 h]
      simp [psm, ← pow_mul, Nat.mul_div_cancel' h, mul_add]
    · have := mul_geom_sum (ζ ^ n) d
      rw [← pow_mul, mul_comm n, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at this
      rw [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun t => h ((hζ.pow_eq_one_iff_dvd n).1 t))]; simp
open Function in
theorem orb [CharZero E] [IsAlgClosed E] (io : E →+* ℂ) (q : ℝ) (hq : 0 ≤ q) {α : Type} (φ : α → α) (hφ : Injective φ) (F : ℕ → α → E)
    (hF : ∀ n, 1 ≤ n → ∀ t, φ^[n] t = t → F n (φ t) = F n t)
    (h5 : ∀ e t, 1 ≤ e → φ^[e] t = t → ∃ B B' : Multiset E, (∀ b ∈ B, ‖io b‖ < q ^ e) ∧ (∀ b ∈ B', ‖io b‖ = q ^ e) ∧ ∀ j, 1 ≤ j → F (e * j) t = psm B' j - psm B j)
    (Z : Finset α) (hZ : ∀ t ∈ Z, φ t ∈ Z ∧ t ∈ periodicPts φ) : ∃ Y Y' : Multiset E, (∀ b ∈ Y, ‖io b‖ < q) ∧ (∀ b ∈ Y', ‖io b‖ = q) ∧
      ∀ n, 1 ≤ n → ∑ t ∈ Z, (if φ^[n] t = t then F n t else 0) = psm Y' n - psm Y n := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
  rcases Z.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · exact ⟨0, 0, by simp [psm]⟩
  have he : 0 < minimalPeriod φ t := minimalPeriod_pos_of_mem_periodicPts (hZ t ht).2
  set e := minimalPeriod φ t with ee
  set O := (Finset.range e).image fun k => φ^[k] t with eO
  have mO (k) : φ^[k] t ∈ O := Finset.mem_image.2 ⟨k % e, Finset.mem_range.2 (Nat.mod_lt _ he), iterate_mod_minimalPeriod_eq⟩
  have mZ (k) : φ^[k] t ∈ Z := by
    induction k with
    | zero => exact ht
    | succ k ih => rw [iterate_succ_apply']; exact (hZ _ ih).1
  have sub : O ⊆ Z := fun s hs => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs; exact mZ k
  have pe : φ^[e] t = t := iterate_minimalPeriod
  obtain ⟨Y, Y', y1, y2, y3⟩ := ih (Z \ O) (Finset.sdiff_ssubset sub ⟨t, mO 0⟩) fun s hs => by
    rw [Finset.mem_sdiff] at hs ⊢
    refine ⟨⟨(hZ s hs.1).1, fun h => hs.2 ?_⟩, (hZ s hs.1).2⟩
    obtain ⟨k, -, h⟩ := Finset.mem_image.1 h
    have : φ (φ^[k + e - 1] t) = φ s := by
      rw [← iterate_succ_apply' φ, show (k + e - 1).succ = k + e by omega, iterate_add_apply, pe]; exact h
    exact hφ this ▸ mO _
  obtain ⟨B, B', b1, b2, b3⟩ := h5 e t he pe
  obtain ⟨R, r1, r2⟩ := root he B
  obtain ⟨R', r1', r2'⟩ := root he B'
  refine ⟨Y + R, Y' + R', fun b hb => (Multiset.mem_add.1 hb).elim (y1 b) fun h => ?_, fun b hb => (Multiset.mem_add.1 hb).elim (y2 b) fun h => ?_, fun n hn => ?_⟩
  · exact lt_of_pow_lt_pow_left₀ e hq (by simpa using b1 _ (r1 b h))
  · exact (pow_left_inj₀ (norm_nonneg _) hq he.ne').1 (by simpa using b2 _ (r1' b h))
  have cm (k) : φ^[n] (φ^[k] t) = φ^[k] t ↔ e ∣ n := by
    rw [← iterate_add_apply, add_comm, iterate_add_apply, (hφ.iterate k).eq_iff]; exact isPeriodicPt_iff_minimalPeriod_dvd
  rw [← Finset.sum_sdiff sub, y3 n hn, powerSum_add₈, powerSum_add₈, r2, r2', eO, Finset.sum_image (by simpa using iterate_injOn_Iio_minimalPeriod)]
  simp only [cm]
  split_ifs with h
  · have c (k) : F n (φ^[k] t) = F n t := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', hF n hn _ ((cm k).2 h), ih]
    obtain ⟨j, rfl⟩ := h
    simp only [c]
    rw [b3 j (Nat.pos_of_mul_pos_left hn), Nat.mul_div_cancel_left _ he]; simp; ring
  · simp
end
theorem psi (l : ℕ) [Fact l.Prime] (ka kb : Type) [Field ka] [Finite ka] [Field kb] [Algebra ka kb] :
    ∃ ψ : AddChar kb (LadicAlgebraicClosure₂ l), ∃ c : ka, ψ (algebraMap ka kb c) ≠ 1 := by
  have hne : ringChar (PadicAlgCl l) ≠ ringChar ka := by
    rw [ringChar.eq_zero]; exact (CharP.ringChar_ne_zero_of_finite ka).symm
  let ch := AddChar.FiniteField.primitiveChar ka (PadicAlgCl l) hne
  have : Module.Finite (PadicAlgCl l) (CyclotomicField ch.n (PadicAlgCl l)) :=
    IsCyclotomicExtension.finite {(ch.n : ℕ)} (PadicAlgCl l) (CyclotomicField ch.n (PadicAlgCl l))
  have : Algebra.IsAlgebraic (PadicAlgCl l) (CyclotomicField ch.n (PadicAlgCl l)) :=
    Algebra.IsAlgebraic.of_finite (PadicAlgCl l) _
  let f : CyclotomicField ch.n (PadicAlgCl l) →ₐ[PadicAlgCl l] PadicAlgCl l := IsAlgClosed.lift
  have hp : (f.toMonoidHom.compAddChar ch.char).IsPrimitive :=
    AddChar.IsPrimitive.compMulHom_of_isPrimitive ch.prim f.toRingHom.injective
  have := hp (a := 1) one_ne_zero
  rw [AddChar.mulShift_one] at this
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 this
  obtain ⟨g, hg⟩ := (Algebra.linearMap ka kb).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ka kb).injective)
  refine ⟨(f.toMonoidHom.compAddChar ch.char).compAddMonoidHom g.toAddMonoidHom, c, ?_⟩
  have : g (algebraMap ka kb c) = c := LinearMap.congr_fun hg c
  rwa [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, this]
end PadicSections.G.PurityGeneralLinear.WeightsPart03
