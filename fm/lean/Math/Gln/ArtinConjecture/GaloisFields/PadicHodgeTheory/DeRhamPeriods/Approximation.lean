import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.LevelMaps
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AcrisMap.AdicCompletion
set_option autoImplicit false
open PadicHodge PadicHodge.G ArtinGalois.BdRPlusMapByLevels
namespace ArtinGaloisProofs.annulusLayerToBdRPlus_of_level_of_limit
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem p_dvd_iff (x : Ainf p) : (p : Ainf p) ∣ x ↔ c0 x = 0 := by
  rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]

theorem p_dvd_of_xi (k : ℕ) (e : Ainf p) (h : (p : Ainf p) ∣ xi p ^ k * e) : (p : Ainf p) ∣ e := by
  rw [p_dvd_iff, map_mul, map_pow, c0_xi] at h
  rw [p_dvd_iff]
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (neg_eq_zero.1 (pow_eq_zero_iff'.1 h).1) ArtinGaloisProofs.beta178.pflat_ne
  · exact h

theorem p_ne : (p : Ainf p) ≠ 0 := p_ne_A

theorem dvd_of_xi (k n : ℕ) (e : Ainf p) (h : (p : Ainf p) ^ n ∣ xi p ^ k * e) : (p : Ainf p) ^ n ∣ e := by
  induction n generalizing e with
  | zero => simp
  | succ n ih =>
    obtain ⟨e1, rfl⟩ := p_dvd_of_xi k e (dvd_trans (dvd_pow_self _ n.succ_ne_zero) h)
    rw [pow_succ'] at h ⊢
    rw [mul_left_comm] at h
    exact mul_dvd_mul_left _ (ih e1 ((mul_dvd_mul_iff_left p_ne).1 h))

theorem xi_dvd_of_p (c : Ainf p) (h : xi p ∣ (p : Ainf p) * c) : xi p ∣ c := by
  rw [xi_dvd] at h ⊢
  rw [map_mul, map_natCast] at h
  rcases mul_eq_zero.1 h with h | h
  · exfalso
    have h2 : ((p : PadicComplexIntegers₃ p) : ℂ_[p]) = 0 := by rw [h]; simp
    have hp : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact hp (by simpa using h2)
  · exact h

theorem dvd_of_p (k : ℕ) (c : Ainf p) (h : xi p ^ k ∣ (p : Ainf p) * c) : xi p ^ k ∣ c := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    obtain ⟨c1, rfl⟩ := ih c (dvd_trans (pow_dvd_pow _ k.le_succ) h)
    rw [pow_succ, mul_left_comm] at h
    rw [pow_succ]
    exact mul_dvd_mul_left _ (xi_dvd_of_p c1 ((mul_dvd_mul_iff_left (pow_ne_zero k xi_ne)).1 h))

theorem mk_eq_zero (k : ℕ) (a : Ainf p) : Ideal.Quotient.mk (Ideal.span {xi p ^ k}) a = 0 ↔ xi p ^ k ∣ a := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem exists_eq_pow_mul_add_of_pow_dvd_mk (k n : ℕ) (a : Ainf p) (h : (p : AinfTruncation p k) ^ n ∣ Ideal.Quotient.mk _ a) :
    ∃ c d, a = (p : Ainf p) ^ n * c + xi p ^ k * d := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  have : Ideal.Quotient.mk (Ideal.span {xi p ^ k}) (a - (p : Ainf p) ^ n * c) = 0 := by
    rw [map_sub, map_mul, map_pow, map_natCast, hy, sub_self]
  obtain ⟨d, hd⟩ := (mk_eq_zero k _).1 this
  exact ⟨c, d, by linear_combination hd⟩

theorem Ainf_isAdicComplete : IsAdicComplete (Ideal.span {(p : Ainf p)}) (Ainf p) := inferInstance

theorem chain {R : Type} [CommRing R] (a : R) (s : ℕ → R) (h : ∀ n, a ^ n ∣ s n - s (n + 1)) :
    ∀ m n, m ≤ n → a ^ m ∣ s m - s n := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have := dvd_trans (pow_dvd_pow a hmn) (h n)
    have e : s m - s (n + 1) = (s m - s n) + (s n - s (n + 1)) := by ring
    rw [e]; exact dvd_add ih this

theorem haus (k : ℕ) (a : Ainf p) (h : ∀ n, (p : AinfTruncation p k) ^ n ∣ Ideal.Quotient.mk _ a) : xi p ^ k ∣ a := by
  choose c d hcd using fun n => exists_eq_pow_mul_add_of_pow_dvd_mk k n a (h n)
  have hstep : ∀ n, (p : Ainf p) ^ n ∣ d n - d (n + 1) := fun n => by
    refine dvd_of_xi k n _ ⟨(p : Ainf p) * c (n + 1) - c n, ?_⟩
    have e1 := hcd n
    have e2 := hcd (n + 1)
    rw [pow_succ] at e2
    linear_combination e2 - e1
  obtain ⟨L, hL⟩ := ArtinGaloisProofs.beta178.lim_of Ainf_isAdicComplete d (chain _ d hstep)
  have : a - xi p ^ k * L = 0 := ArtinGaloisProofs.beta178.haus_of Ainf_isAdicComplete _ fun n => by
    obtain ⟨t, ht⟩ := hL n
    exact ⟨c n + xi p ^ k * t, by linear_combination hcd n + xi p ^ k * ht⟩
  exact ⟨L, by linear_combination this⟩

theorem Lk_eq_zero_of_forall_pow_dvd (k : ℕ) (x : AinfTruncation p k) (h : ∀ n, (p : AinfTruncation p k) ^ n ∣ x) : x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (mk_eq_zero k a).2 (haus k a h)

theorem Lk_exists_limit_of_pow_dvd_sub (k : ℕ) (F : ℕ → AinfTruncation p k) (hF : ∀ m n, m ≤ n → (p : AinfTruncation p k) ^ m ∣ F m - F n) :
    ∃ L, ∀ n, (p : AinfTruncation p k) ^ n ∣ F n - L := by
  have step : ∀ n (b : Ainf p), Ideal.Quotient.mk _ b = F n →
      ∃ b', Ideal.Quotient.mk (Ideal.span {xi p ^ k}) b' = F (n + 1) ∧ (p : Ainf p) ^ n ∣ b - b' := by
    intro n b hb
    obtain ⟨y, hy⟩ := hF n (n + 1) n.le_succ
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨b - (p : Ainf p) ^ n * c, ?_, ⟨c, by ring⟩⟩
    rw [map_sub, map_mul, map_pow, map_natCast, hb, ← hy]; ring
  choose g hg using step
  obtain ⟨a0, h0⟩ := Ideal.Quotient.mk_surjective (F 0)
  let s : ∀ n, {b : Ainf p // Ideal.Quotient.mk (Ideal.span {xi p ^ k}) b = F n} := fun n =>
    Nat.rec (motive := fun n => {b : Ainf p // Ideal.Quotient.mk (Ideal.span {xi p ^ k}) b = F n})
      ⟨a0, h0⟩ (fun n t => ⟨g n t.1 t.2, (hg n t.1 t.2).1⟩) n
  have hs : ∀ n, (p : Ainf p) ^ n ∣ (s n).1 - (s (n + 1)).1 := fun n => (hg n (s n).1 (s n).2).2
  obtain ⟨L, hL⟩ := ArtinGaloisProofs.beta178.lim_of Ainf_isAdicComplete (fun n => (s n).1) (chain _ _ hs)
  refine ⟨Ideal.Quotient.mk _ L, fun n => ?_⟩
  rw [← (s n).2, ← map_sub]
  obtain ⟨t, ht⟩ := hL n
  exact ⟨Ideal.Quotient.mk _ t, by rw [ht, map_mul, map_pow, map_natCast]⟩

theorem Lk_isAdicComplete (k : ℕ) : IsAdicComplete (Ideal.span {(p : AinfTruncation p k)}) (AinfTruncation p k) where
  haus' x hx := Lk_eq_zero_of_forall_pow_dvd k x fun n => by
    have := (ArtinGaloisProofs.beta178.smod_iff (p : AinfTruncation p k) x 0 n).1 (hx n)
    rwa [sub_zero] at this
  prec' F hF := by
    obtain ⟨L, hL⟩ := Lk_exists_limit_of_pow_dvd_sub k F fun m n hmn => (ArtinGaloisProofs.beta178.smod_iff _ _ _ m).1 (hF hmn)
    exact ⟨L, fun n => (ArtinGaloisProofs.beta178.smod_iff _ _ _ n).2 (hL n)⟩

theorem Lk_eq_zero_of_p_mul_eq_zero (k : ℕ) (a : AinfTruncation p k) (h : (p : AinfTruncation p k) * a = 0) : a = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {xi p ^ k})), ← map_mul, mk_eq_zero] at h
  exact (mk_eq_zero k c).2 (dvd_of_p k c h)

theorem filtrationIdeal_eq_span_pow (k : ℕ) : ThetaKernelPower p k = Ideal.span {xiBdRPlus p ^ k} := by
  have e : (kerP p).map (algebraMap (AinfP p) (BdRPlus p)) = Ideal.span {xiBdRPlus p} := by
    rw [kerP_eq, Ideal.map_span, Set.image_singleton]; rfl
  rw [ThetaKernelPower, e, Ideal.span_singleton_pow]

theorem approx (k : ℕ) (b : BdRPlus p) : ∃ (m : ℕ) (a : Ainf p), (p : BdRPlus p) ^ m * b - ainfToBdRPlus p a ∈ ThetaKernelPower p k := by
  obtain ⟨r, d, hrd⟩ := D_dense b k
  obtain ⟨m, a, hma⟩ := ainfP_exists_p_pow_mul_eq_algebraMap r
  refine ⟨m, a, ?_⟩
  rw [filtrationIdeal_eq_span_pow, Ideal.mem_span_singleton]
  refine ⟨(p : BdRPlus p) ^ m * d, ?_⟩
  have e : ainfToBdRPlus p a = algebraMap (AinfP p) (BdRPlus p) ((p : AinfP p) ^ m * r) := by
    rw [hma]; rfl
  rw [e, map_mul, map_pow, map_natCast, hrd]; ring

end
end ArtinGaloisProofs.annulusLayerToBdRPlus_of_level_of_limit
