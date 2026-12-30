import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.GroupRingAugmentation₂
variable {S A Δ : Type} [CommRing S] [CommRing A] [CommGroup Δ]

theorem coeff_mem {I : Ideal S} {y : MonoidAlgebra S Δ} (h : y ∈ I.map (algebraMap S (MonoidAlgebra S Δ))) (d : Δ) :
    y.coeff d ∈ I := by
  have : y ∈ I • (⊤ : Submodule S (MonoidAlgebra S Δ)) := by rwa [Ideal.smul_top_eq_map]
  refine Submodule.smul_induction_on this (fun a ha z _ => ?_) fun a b ha hb => ?_
  · simpa using I.mul_mem_right _ ha
  · simpa using I.add_mem ha hb

theorem mem_of_coeff [Finite Δ] {I : Ideal S} {y : MonoidAlgebra S Δ} (h : ∀ d, y.coeff d ∈ I) :
    y ∈ I.map (algebraMap S (MonoidAlgebra S Δ)) := by
  classical
  have := Fintype.ofFinite Δ
  have e : y = ∑ d, algebraMap S (MonoidAlgebra S Δ) (y.coeff d) * MonoidAlgebra.of S Δ d := by
    ext d; simp
  rw [e]
  exact Ideal.sum_mem _ fun d _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h d))

theorem core [Finite Δ] {p n : ℕ} (hp : p.Prime) (hΔ : ∀ d : Δ, d ^ p ^ n = 1) (K : Ideal S) [IsAdicComplete K S]
    (hK : (p : S) ∈ K) (ρ : MonoidAlgebra S Δ →+* A) (ι : A →+* S) (h1 : ∀ d, ρ (MonoidAlgebra.of S Δ d) = 1)
    (h2 : ∀ s ∈ K, ∃ b, ρ (algebraMap S _ s) = p * b) (h3 : ∀ a, ρ (algebraMap S _ (ι a)) = a)
    (h4 : ∀ s, s - ι (ρ (algebraMap S _ s)) ∈ K)
    (P : Ideal (MonoidAlgebra S Δ) → Prop)
    (hP : ∀ 𝔞, P 𝔞 ↔ (∃ k, (p : MonoidAlgebra S Δ) ^ k ∈ 𝔞) ∧ ∃ k, RingHom.ker ρ ^ k ≤ 𝔞)
    (x : ∀ 𝔞 : {𝔞 // P 𝔞}, MonoidAlgebra S Δ ⧸ 𝔞.1)
    (hx : ∀ (𝔞 𝔞' : {𝔞 // P 𝔞}) (h : 𝔞.1 ≤ 𝔞'.1), Ideal.Quotient.factor h (x 𝔞) = x 𝔞') :
    ∃! s, ∀ 𝔞, Ideal.Quotient.mk 𝔞.1 s = x 𝔞 := by
  let am : S →+* MonoidAlgebra S Δ := algebraMap S _
  let J : Ideal (MonoidAlgebra S Δ) := K.map am
  have hpJ : (p : MonoidAlgebra S Δ) ∈ J := by simpa using Ideal.mem_map_of_mem am hK
  let N : Ideal (MonoidAlgebra S Δ) := Ideal.span (Set.range fun d => MonoidAlgebra.of S Δ d - 1)
  have hN : N ≤ J.radical := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨d, rfl⟩
    refine ⟨p ^ n, ?_⟩
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (MonoidAlgebra.of S Δ d - 1) 1 n
    rw [sub_add_cancel, ← map_pow, hΔ, map_one, one_pow, mul_one] at hr
    rw [show (MonoidAlgebra.of S Δ d - 1) ^ p ^ n = (p : MonoidAlgebra S Δ) * -((MonoidAlgebra.of S Δ d - 1) * r) by
      linear_combination -hr]
    exact J.mul_mem_right _ hpJ
  have hker : ∀ y, y - am (ι (ρ y)) ∈ J ⊔ N := by
    intro y
    induction y using MonoidAlgebra.induction_on with
    | of d =>
      rw [h1, map_one, map_one]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨d, rfl⟩)
    | add a b ha hb =>
      simp only [map_add]
      convert add_mem ha hb using 1; ring
    | smul s a ha =>
      rw [Algebra.smul_def, map_mul ρ, map_mul ι, map_mul am]
      have := add_mem ((J ⊔ N).mul_mem_left (am s) ha)
        ((J ⊔ N).mul_mem_right (am (ι (ρ a))) (Ideal.mem_sup_left (Ideal.mem_map_of_mem am (h4 s))))
      rw [map_sub] at this
      convert this using 1; simp only [am]; ring
  obtain ⟨M, hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hN (Submodule.fg_span (Set.finite_range _))
  have hker' : RingHom.ker ρ ^ M ≤ J := by
    refine (Ideal.pow_right_mono (fun y hy => ?_) M).trans (?_ : (J ⊔ N) ^ M ≤ J)
    · have := hker y; rwa [RingHom.mem_ker.1 hy, map_zero, map_zero, sub_zero] at this
    · have e : ((J ⊔ N) ^ M).map (Ideal.Quotient.mk J) = ⊥ := by
        rw [Ideal.map_pow, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, ← Ideal.map_pow]
        exact (Ideal.map_eq_bot_iff_le_ker _).2 (by rwa [Ideal.mk_ker])
      simpa only [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] using e
  have hJo : ∀ m, P (J ^ m) := fun m => (hP _).2
    ⟨⟨m, Ideal.pow_mem_pow hpJ m⟩, M * m, by rw [pow_mul]; exact Ideal.pow_right_mono hker' m⟩
  have hopen : ∀ 𝔞, P 𝔞 → ∃ m, J ^ m ≤ 𝔞 := by
    intro 𝔞 h
    obtain ⟨⟨a, ha⟩, b, hb⟩ := (hP _).1 h
    refine ⟨a + b, (Ideal.pow_right_mono (?_ : J ≤ Ideal.span {(p : MonoidAlgebra S Δ)} ⊔ RingHom.ker ρ) _).trans
      (Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ hb))⟩
    · refine Ideal.map_le_iff_le_comap.2 fun s hs => ?_
      obtain ⟨c, hc⟩ := h2 s hs
      refine Submodule.mem_sup.2 ⟨p * am (ι c), Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _),
        am s - p * am (ι c), ?_, add_sub_cancel _ _⟩
      rw [RingHom.mem_ker, map_sub, map_mul, map_natCast]
      simp only [am]
      rw [hc, h3, sub_self]
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]; exact ha
  choose f hf using fun m => Ideal.Quotient.mk_surjective (x ⟨_, hJo m⟩)
  have hc : ∀ d m, ∀ y : MonoidAlgebra S Δ, y ∈ J ^ m → y.coeff d ∈ K ^ m := fun d m y hy =>
    coeff_mem (by rwa [Ideal.map_pow]) d
  have hfm : ∀ m k, m ≤ k → f m - f k ∈ J ^ m := fun m k h => by
    have := hx ⟨_, hJo k⟩ ⟨_, hJo m⟩ (Ideal.pow_le_pow_right h)
    rw [← hf, Ideal.Quotient.factor_mk, ← hf] at this
    exact Ideal.Quotient.eq.1 this.symm
  choose L hL using fun d => ArtinSoluble.Iwasawa.Adic.exists_lim K (fun m => (f m).coeff d) fun m k h => by
    simpa using hc d m _ (hfm m k h)
  have := Fintype.ofFinite Δ
  let s : MonoidAlgebra S Δ := ∑ d, MonoidAlgebra.single d (L d)
  have hs : ∀ d, s.coeff d = L d := fun d => by classical simp [s, Finsupp.single_apply]
  refine ⟨s, fun 𝔞 => ?_, fun t ht => MonoidAlgebra.ext (Finsupp.ext fun d => ?_)⟩
  · obtain ⟨m, hm⟩ := hopen _ 𝔞.2
    have e : Ideal.Quotient.mk (J ^ m) s = x ⟨_, hJo m⟩ := by
      rw [← hf, Ideal.Quotient.eq, ← neg_mem_iff, neg_sub, ← Ideal.map_pow]
      exact mem_of_coeff fun d => by simpa [hs] using hL d m
    rw [← hx ⟨_, hJo m⟩ 𝔞 hm, ← e, Ideal.Quotient.factor_mk]
  · rw [← sub_eq_zero, hs]
    refine ArtinSoluble.Iwasawa.Adic.eq_zero K fun m => ?_
    have := add_mem (hc d m _ (Ideal.Quotient.eq.1 ((ht ⟨_, hJo m⟩).trans (hf m).symm))) (hL d m)
    simpa using this

end ArtinGaloisProofs.GroupRingAugmentation₂
