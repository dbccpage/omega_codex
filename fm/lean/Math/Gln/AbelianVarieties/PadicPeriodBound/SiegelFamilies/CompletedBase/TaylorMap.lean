import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.DiscEquation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.Completions

open MvPowerSeries
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.K
variable {L Λ : Type} [CommRing L] [CommRing Λ] {n q : ℕ} [Fact q.Prime]

theorem Et.der' {i : MP (Fin n) ℤ →+* L} (h : Et i) {B : Type} [CommRing B] (σ : L →+* B) (δ : L →+ B)
    (hm : ∀ x y, δ (x * y) = σ x * δ y + σ y * δ x) (h0 : ∀ ν, δ (i (MvPolynomial.X ν)) = 0) (x) : δ x = 0 := by
  refine h.der σ δ hm (fun r => ?_) x
  induction r using MvPolynomial.induction_on with
  | C a =>
    have : δ 1 = 0 := by simpa using hm 1 1
    rw [eq_intCast, map_intCast, ← zsmul_one, map_zsmul, this, smul_zero]
  | add p q a b => rw [map_add, map_add, a, b, add_zero]
  | mul_X p k a => rw [map_mul, hm, a, h0, mul_zero, mul_zero, add_zero]

theorem ext_self (ρ : L →+* Λ) (hs : ∀ (N : ℕ) x, ∃ x', (q : Λ) ^ N ∣ x - ρ x') [IsAdicComplete (Ideal.span {(q : Λ)}) Λ]
    (f : L →+* Λ) (hf : ∀ N x, (q : Λ) ^ N ∣ ρ x → (q : Λ) ^ N ∣ f x) : ∃ g : Λ →+* Λ, ∀ x, g (ρ x) = f x := by
  obtain ⟨g, hg⟩ := S.ext_fun ρ q hs (fun N => (Ideal.span {(q : Λ) ^ N}).toAddSubgroup) (fun u hu => by
    simp only [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hu ⊢
    obtain ⟨m, hm⟩ := IsPrecomplete.prec (I := Ideal.span {(q : Λ)}) inferInstance (f := u) (fun {a b} hab => by
      rw [SModEq.sub_mem, S.mem_pow]
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have := ih.sub ((pow_dvd_pow _ hk).trans (hu k))
        convert this using 1; ring)
    exact ⟨m, fun N => (S.mem_pow q N _).1 (SModEq.sub_mem.1 (hm N).symm)⟩)
    f.toAddMonoidHom fun N x h => Ideal.mem_span_singleton.2 (hf N x h)
  replace hg : ∀ N x x', (q : Λ) ^ N ∣ x - ρ x' → (q : Λ) ^ N ∣ g x - f x' := fun N x x' h =>
    Ideal.mem_span_singleton.1 (hg N x x' h)
  let G : Λ →+ Λ := AddMonoidHom.mk' g fun x y => sub_eq_zero.1 (S.haus q _ fun N => by
    obtain ⟨x', hx⟩ := hs N x
    obtain ⟨y', hy⟩ := hs N y
    convert ((hg N (x + y) (x' + y') (by convert hx.add hy using 1; rw [map_add]; ring)).sub (hg N y y' hy)).sub (hg N x x' hx) using 1
    rw [map_add]; ring)
  have G1 : ∀ x, G (ρ x) = f x := fun x => sub_eq_zero.1 (S.haus q _ fun N => hg N _ _ (by simp))
  let H : Λ → Λ →+ Λ := fun x => AddMonoidHom.mk' (fun y => G (x * y) - G x * G y) fun a b => by
    rw [mul_add, map_add, map_add]; ring
  have H1 : ∀ x y, H x y = G (x * y) - G x * G y := fun _ _ => rfl
  have H2 : ∀ x y, H (ρ x) y = 0 := fun x => S.add_ext ρ q hs _ fun y => by
    rw [H1, ← map_mul, G1, G1, G1, map_mul, sub_self]
  refine ⟨{ G with
    map_one' := by simpa using G1 1
    map_mul' := fun x y => sub_eq_zero.1 (S.add_ext ρ q hs (H x) (fun y => ?_) y) }, G1⟩
  rw [← H2 y x, H1, H1, mul_comm x, mul_comm (G x)]

def pw (Λ : Type) [CommRing Λ] (q : ℕ) [Fact q.Prime] : Λ →+* Λ ⧸ Ideal.span {(q : Λ)} where
  toFun x := Ideal.Quotient.mk _ (x ^ q)
  map_one' := by simp
  map_mul' x y := by rw [mul_pow, map_mul]
  map_zero' := by simp [q0]
  map_add' x y := by
    obtain ⟨r, e⟩ := exists_add_pow_prime_eq (Fact.out : q.Prime) x y
    rw [← map_add]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨x * y * r, by rw [e]; ring⟩)

structure Lam (q : ℕ) [Fact q.Prime] (ξ : Fin n → L) (δ : Fin n → L →+ L) (τ : L →+* PS n q) (s : ℂ_[q] →+* ℂ_[q]) (ρ : L →+* Λ)
    (D : Fin n → Derivation ℤ Λ Λ) (σ : Λ →+* Λ) (t : Λ →+* PS n q) : Prop where
  flat : ρ.Flat
  cpl : IsAdicComplete (Ideal.span {(q : Λ)}) Λ
  hD : ∀ ν x, D ν (ρ x) = ρ (δ ν x)
  com : ∀ ν μ x, D ν (D μ x) = D μ (D ν x)
  fr : ∀ x, (q : Λ) ∣ σ x - x ^ q
  chain : ∀ ν x, D ν (σ x) = q * ρ (ξ ν) ^ (q - 1) * σ (D ν x)
  ht : ∀ x, t (ρ x) = τ x
  int : ∀ x, t x ∈ IntS q n
  tD : ∀ ν x, t (D ν x) = pderiv (R := ℂ_[q]) ν (t x)
  tσ : ∀ x, t (σ (ρ x)) = fS s (τ x)

def sm (q n : ℕ) [Fact q.Prime] : Ideal (IntS q n) where
  carrier := {f | ‖constantCoeff f.1‖ < 1}
  add_mem' := fun {a b} ha hb => by
    change ‖constantCoeff (a.1 + b.1)‖ < 1
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x h => by
    change ‖constantCoeff (c.1 * x.1)‖ < 1
    rw [map_mul, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (c.2 0) (norm_nonneg _) h

theorem lam {i : MP (Fin n) ℤ →+* L} (et : Et i) (δ : Fin n → L →+ L) (lb : ∀ ν x y, δ ν (x * y) = x * δ ν y + y * δ ν x)
    (com : ∀ ν μ x, δ ν (δ μ x) = δ μ (δ ν x)) (dξ : ∀ ν μ, δ ν (i (MvPolynomial.X μ)) = if ν = μ then 1 else 0)
    (τ : L →+* PS n q) (hτ : ∀ x, τ x ∈ IntS q n) (τξ : ∀ ν, τ (i (MvPolynomial.X ν)) = X ν) {s hs}
    (h0 : ∀ x, constantCoeff (τ x) ∈ frS s hs) : ∃ (Λ : Type) (_ : CommRing Λ) (ρ : L →+* Λ) (D : _) (σ : _) (t : _),
      Lam q (fun ν => i (MvPolynomial.X ν)) δ τ s ρ D σ t := by
  classical
  haveI := et.noe inferInstance
  obtain ⟨Λ, _, ρ, fl, cp, ds, kr, -⟩ := S.compl L (Ideal.span {(q : L)}) q (Ideal.mem_span_singleton_self _)
    fun c hc => ⟨1, by simp, by simpa using Ideal.mem_span_singleton.1 hc⟩
  have kr' : ∀ N x, (q : Λ) ^ N ∣ ρ x → (q : L) ^ N ∣ x := fun N x h => by
    rwa [kr, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  choose D hD using fun ν => S.ext_der ρ q ds _ kr (Derivation.mk' (δ ν).toIntLinearMap (lb ν))
  replace hD : ∀ ν x, D ν (ρ x) = ρ (δ ν x) := hD
  obtain ⟨σ₀, s1, s2⟩ := et.lft Λ _ ((pw Λ q).comp ρ)
    (MvPolynomial.eval₂Hom (Int.castRingHom _) fun ν => ρ (i (MvPolynomial.X ν)) ^ q) (int_ext fun ν => by simp [pw])
  have s3 : ∀ ν, σ₀ (i (MvPolynomial.X ν)) = ρ (i (MvPolynomial.X ν)) ^ q := fun ν => by
    simpa using RingHom.congr_fun s1 (MvPolynomial.X ν)
  obtain ⟨σ, hσ⟩ := ext_self ρ ds σ₀ fun N x h => by simpa using map_dvd σ₀ (kr' N x h)
  have fr : ∀ x, (q : Λ) ∣ σ x - x ^ q := fun x => by
    obtain ⟨x', c, e⟩ := ds 1 x
    refine Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (show ((Ideal.Quotient.mk _).comp σ) x = pw Λ q x from ?_))
    have z : ((q : ℕ) : Λ ⧸ Ideal.span {(q : Λ)}) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [sub_eq_iff_eq_add.1 e, pow_one, map_add, map_add, map_mul, map_mul, map_natCast, map_natCast, z, zero_mul, zero_mul,
      RingHom.comp_apply, hσ]
    exact congrArg _ (RingHom.congr_fun s2 x')
  have r0 : 0 < ‖(q : ℂ_[q])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 q0)
  have nb : ∀ (N : ℕ) (y : S.BoundedPowerSeries ℂ_[q] n), ‖y‖ ≤ 1 → ‖(q : S.BoundedPowerSeries ℂ_[q] n) ^ N * y‖ ≤ ‖(q : ℂ_[q])‖ ^ N := fun N y h => by
    rw [← map_natCast (algebraMap ℂ_[q] _), ← map_pow, ← Algebra.smul_def, norm_smul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) h
  obtain ⟨t, t1, t2⟩ := S.ext_ring ρ q ds r0 q_lt (τ.codRestrict (S.BoundedPowerSeries ℂ_[q] n) fun x => ⟨1, hτ x⟩) fun N x h => by
    obtain ⟨c, rfl⟩ := kr' N x h
    rw [map_mul, map_pow, map_natCast]
    exact nb N _ (S.norm_le (hτ c))
  let t' : Λ →+* PS n q := (S.BoundedPowerSeries ℂ_[q] n).val.toRingHom.comp t
  have t3 : ∀ x, t' (ρ x) = τ x := fun x => congrArg Subtype.val (t1 x)
  have t4 : ∀ x, t' x ∈ IntS q n := fun x d => (S.le_norm _ d).trans (t2 x)
  refine ⟨Λ, _, ρ, D, σ, t', fl, cp, hD, fun ν μ x => sub_eq_zero.1 ?_, fr, fun ν x => sub_eq_zero.1 ?_, t3, t4,
    fun ν x => ?_, fun x => ?_⟩
  · exact S.add_ext ρ q ds (AddMonoidHom.mk' (fun x => D ν (D μ x) - D μ (D ν x)) fun a b => by simp only [map_add]; ring)
      (fun x => by simp [hD, com ν μ]) x
  · let h := AddMonoidHom.mk' (fun x => D ν (σ x) - q * ρ (i (MvPolynomial.X ν)) ^ (q - 1) * σ (D ν x)) fun a b => by
      simp only [map_add]; ring
    refine S.add_ext ρ q ds h (et.der' (σ.comp ρ) (h.comp ρ.toAddMonoidHom) (fun x y => ?_) fun μ => ?_) x
    · simp [h]; ring
    · simp only [h, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        hσ, s3, Derivation.leibniz_pow, hD, dξ]
      split_ifs with k
      · simp [k]
      · simp
  · let h := AddMonoidHom.mk' (fun x => t (D ν x) - S.boundedSeriesPartialDeriv ν (t x)) fun a b => by simp only [map_add]; ring
    have z : ∀ x, h (ρ x) = 0 := et.der' (t.comp ρ) (h.comp ρ.toAddMonoidHom) (fun x y => by simp [h]; ring) fun μ =>
      Subtype.ext (by
        change t' (D ν (ρ _)) - pderiv (R := ℂ_[q]) ν (t' (ρ _)) = 0
        rw [hD, t3, t3, dξ, τξ, pderiv_X, Pi.single_apply]
        by_cases k : ν = μ
        · simp [k]
        · simp [k, Ne.symm k])
    refine congrArg Subtype.val (sub_eq_zero.1 (show h x = 0 from norm_le_zero_iff.1
      (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le q_lt) fun N => ?_)))
    obtain ⟨x', c, e⟩ := ds N x
    rw [sub_eq_iff_eq_add.1 e, map_add, z, add_zero, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
    exact nb N _ (S.norm_le (sub_mem (t4 _) fun d => (S.norm_coeff_pderiv_boundedSeries_le ν _ d).trans (t2 c) : _ ∈ IntS q n))
  · refine congrArg Subtype.val (RingHom.congr_fun (et.unr _ (sm q n) ((t'.codRestrict _ t4).comp (σ.comp ρ))
      (((fS s).comp τ).codRestrict _ fun x => frobeniusSeries_mem_integral s hs (hτ x)) (fun x hx y e => (mul_eq_zero.1 e).resolve_left fun k => ?_)
      (int_ext fun ν => Subtype.ext ?_) fun x => ?_) x)
    · rw [← neg_eq_iff_add_eq_zero.2 k] at hx
      have : ‖constantCoeff (-1 : PS n q)‖ < 1 := hx
      simp at this
    · change t' (σ (ρ _)) = fS s (τ _)
      rw [hσ, s3, map_pow, t3, τξ, frobeniusSeries_X]
    · obtain ⟨c, e⟩ := fr (ρ x)
      change ‖constantCoeff (t' (σ (ρ x)) - fS s (τ x))‖ < 1
      rw [sub_eq_iff_eq_add.1 e, map_sub, show constantCoeff (fS s (τ x)) = s (constantCoeff (τ x)) from coeff_zero_frobeniusSeries s _]
      simp only [map_add, map_mul, map_pow, map_natCast, t3, add_sub_assoc]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (by rw [norm_sub_rev]; exact (h0 x).2))
      rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) q_lt (t4 c 0)

end MumfordTateTateForms.LG.LevelRing.K
