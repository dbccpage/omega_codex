import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Part05
import Mathlib.Algebra.QuadraticAlgebra.Basic

noncomputable section
namespace GeneralLinearForms.Proofs₂.Round
open NumberField Ideal UniqueFactorizationMonoid GaussianFoundations.Artin GaussianFoundations.Artin.Cover
open scoped nonZeroDivisors Pointwise IsMulCommutative Classical

namespace RoundPart07
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]

theorem first_ineq [IsCyclic Gal(K/F)] (L : Level F K) : ∃ (B : Type) (_ : CommGroup B) (ψ : Ideal (𝓞 F) → B) (_ : Ray (L.r ^ 6) ψ),
    (∀ 𝔞 : Ideal (𝓞 K), Away (L.r ^ 6) 𝔞 → ψ (relNorm (𝓞 F) 𝔞) = 1) ∧ Nat.card Gal(K/F) ≤ (ψ '' {𝔞 | Away (L.r ^ 6) 𝔞}).ncard := by
  obtain ⟨σ, gen⟩ := IsCyclic.exists_generator (α := Gal(K/F))
  have dvd := (L.card_dvd σ).trans
    (ambiguous σ ideal_smul L.stable_W L.stable_D L.map_W_le L.relIndex_W (L.hilbert90_W gen) (L.herbrand_units gen))
  set T := (L.W ⊓ (dif σ).ker).map ideal ⊔ L.D.map (nrm Gal(K/F))
  let ψ (𝔞 : Ideal (𝓞 F)) := QuotientGroup.mk' T (frac (𝔞.map (algebraMap _ (𝓞 K))))
  have l := L.one_lt_pow
  have h : Ray (L.r ^ 6) ψ := by
    refine ⟨l, fun a b => by simp only [ψ, Ideal.map_mul, frac_mul (a.map.ne_bot l) (b.map.ne_bot l), map_mul], fun d p => ?_⟩
    obtain ⟨w, m, e⟩ := L.exists_invariant σ d p
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ⟨w, m, by rw [map_span, Set.image_singleton]; exact ideal_eq_frac e⟩)
  have one (𝔞 : Ideal (𝓞 K)) (a : Away L.r 𝔞) : ψ (relNorm (𝓞 F) 𝔞) = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.mem_sup_right ⟨_, ⟨𝔞, ⊤, a, away_top, Units.ext (by simp [coe_frac])⟩, L.nrm_frac a⟩)
  refine ⟨_, _, ψ, h, fun 𝔞 a => one 𝔞 (a.dvd (dvd_pow_self _ (by decide))), ?_⟩
  rw [← QuotientGroup.ker_mk' T, Subgroup.relIndex_ker] at dvd
  suffices sub : ((L.D ⊓ (dif σ).ker).map (QuotientGroup.mk' T) : Set _) ⊆ ψ '' {𝔞 | Away (L.r ^ 6) 𝔞} from
    (Nat.le_of_dvd (Nat.card_pos_iff.2 ⟨inferInstance, h.finite.subset sub⟩) dvd).trans (Set.ncard_le_ncard sub h.finite)
  rintro _ ⟨I, ⟨⟨𝔞, 𝔟, a, b, e⟩, k⟩, rfl⟩
  obtain ⟨𝔡, f⟩ := dvd_iff_le.2 (map_le_of_le_comap (relNorm_le_comap (𝓞 F) 𝔟))
  have d := (away_mul.1 (f ▸ (away_relNorm.2 b).map)).2
  have l := L.one_lt
  have e : frac (𝔞 * 𝔡) = I * nrm Gal(K/F) (frac 𝔟) := by
    rw [L.nrm_frac b, f, frac_mul (a.ne_bot l) (d.ne_bot l), frac_mul (b.ne_bot l) (d.ne_bot l), ← e, ← mul_assoc, div_mul_cancel]
  obtain ⟨𝔠, c, f⟩ := L.descent (a.mul d) fun g => by rw [e, smul_mul', smul_nrm, smul_eq_self_of_mem_zpowers (gen g) ((dif_eq_one σ).1 k)]
  exact ⟨𝔠, c.pow_right 6, by
    simp only [ψ, f, e, L.nrm_frac b]; exact QuotientGroup.mk_mul_of_mem _ ((QuotientGroup.eq_one_iff _).1 (one 𝔟 b))⟩

theorem exists_art [IsCyclic Gal(K/F)] (L : Level F K) {t : ℕ} (pos : 0 < t) {f : Ideal (𝓞 F) → Gal(K/F)} (hf : IsFrob t f) :
    ∃ art : Ideal (𝓞 F) → Gal(K/F), Ray (L.r ^ 6 * t) art ∧ ∀ p, Prime p → art p = f p := by
  obtain ⟨B, _, ψ, h₀, norm, card⟩ := first_ineq L
  generalize L.r ^ 6 = s at h₀ norm card ⊢
  have h := h₀.mono (dvd_mul_right s t) (mul_pos h₀.one_lt.pos pos)
  have hf : IsFrob (s * t) f := fun P g m w => hf P g m (w.dvd (dvd_mul_left ..))
  replace norm (𝔞 : Ideal (𝓞 K)) (w : Away (s * t) 𝔞) := norm 𝔞 (w.dvd (dvd_mul_right ..))
  generalize s * t = r at h hf norm ⊢
  replace card := card.trans <| Set.ncard_le_ncard (t := ψ '' {𝔞 | Away r 𝔞}) (ht := h.finite) fun _ ⟨𝔞, w, e⟩ =>
    have ⟨𝔮, p, l, _, k⟩ := h₀.exists_prime w r
    ⟨𝔮, Nat.coprime_of_lt_prime h.one_lt.ne_bot l p, k.trans e⟩
  let art (𝔞 : Ideal (𝓞 F)) := ((normalizedFactors 𝔞).map f).prod
  have mul {𝔞 𝔟} (a : Away r 𝔞) (b : Away r 𝔟) : art (𝔞 * 𝔟) = art 𝔞 * art 𝔟 := by
    simp [art, normalizedFactors_mul (a.ne_bot h.one_lt) (b.ne_bot h.one_lt)]
  have ker {𝔞} (w : Away r 𝔞) (e : art 𝔞 = 1) : ψ 𝔞 = 1 := by
    have P (S : Multiset (Ideal (𝓞 F))) : Away r S.prod → ψ S.prod = (S.map ψ).prod := by
      induction S using Multiset.induction with
      | empty => simp [h.top]
      | cons p S ih => simp +contextual [away_mul, h.mul, ih]
    have m (p : normalizedFactors 𝔞) : p.1 ∈ normalizedFactors 𝔞 := Multiset.coe_mem
    obtain ⟨q, _, a, b, c⟩ := exists_prime_prod hf h
      (fun p => have k := prime_of_normalized_factor _ (m p); (isPrime_of_prime k).isMaximal k.ne_zero)
      fun p => w.mono (le_of_dvd (dvd_of_mem_normalizedFactors (m p)))
    rw [Finset.prod, Multiset.map_univ] at b c
    specialize P (normalizedFactors 𝔞)
    rw [Ideal.prod_normalizedFactors_eq_self (w.ne_bot h.one_lt)] at P
    obtain ⟨Q, _, ⟨rfl⟩⟩ := q.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    obtain ⟨g, k⟩ := exists_frob F Q
    rw [← hf Q g ‹_› a k, b.trans e] at k
    rw [← relNorm_eq_under k] at a c
    rw [P w, ← c, norm _ (away_relNorm.1 a)]
  let T := (fun 𝔞 => (art 𝔞, ψ 𝔞)) '' {𝔞 | Away r 𝔞}
  have inj : T.InjOn Prod.fst := by
    rintro _ ⟨𝔞, a : Away r 𝔞, rfl⟩ _ ⟨𝔟, b : Away r 𝔟, rfl⟩ (e : art 𝔞 = art 𝔟)
    obtain ⟨n, k⟩ := mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers (art 𝔟)))
    have k : art (𝔟 ^ n) = (art 𝔟)⁻¹ := by rw [← k]; simp [art, Multiset.map_nsmul, Multiset.prod_nsmul]
    have x := ker (a.mul (b.pow n)) (by simp [mul a (b.pow n), k, e])
    rw [← ker (b.mul (b.pow n)) (by simp [mul b (b.pow n), k]), h.mul a (b.pow n), h.mul b (b.pow n)] at x
    exact Prod.ext e (mul_right_cancel x)
  have fin : T.Finite := .of_finite_image (Set.toFinite _) inj
  have back : T.InjOn Prod.snd := Set.injOn_of_ncard_image_eq (hs := fin) <| (Set.ncard_image_le fin).antisymm <| by
    rw [← inj.ncard_image, Set.image_image Prod.snd]; exact (Set.ncard_le_card _).trans card
  refine ⟨art, ⟨h.one_lt, mul, fun {a} d p => ?_⟩, fun p k => ?_⟩
  · exact congr($(back ⟨_, away_span d, rfl⟩ ⟨⊤, away_top, rfl⟩ ((h.ray d p).trans h.top.symm)).1).trans (by simp [art, ← one_eq_top])
  · simp [art, normalizedFactors_irreducible k.irreducible]

theorem euler {κ R : Type} [Field κ] [Finite κ] [CommRing R] [IsDomain R] (ι : κ →+* R) {b : κ} {s : R} (h : s ^ 2 = ι b)
    (b0 : b ≠ 0) (o : Odd (Nat.card κ)) : IsSquare b ↔ s ^ Nat.card κ = s := by
  have := Fintype.ofFinite κ
  rw [Nat.card_eq_fintype_card] at o ⊢
  have c : ringChar κ ≠ 2 := fun e => by
    have := FiniteField.even_card_of_char_two e
    rw [Nat.odd_iff] at o; omega
  have s0 : s ≠ 0 := by rintro rfl; exact b0 (ι.injective (by simpa using h.symm))
  rw [FiniteField.isSquare_iff c b0, ← ι.injective.eq_iff, map_pow, map_one, ← h, ← pow_mul]
  conv_rhs => rw [← Nat.two_mul_div_two_add_one_of_odd o, pow_succ, mul_left_eq_self₀]
  simp [s0]

variable {β : 𝓞 F} {s : 𝓞 K} {σ : Gal(K/F)}

theorem exists_level (b0 : β ≠ 0) (hs : s ^ 2 = algebraMap _ _ β) (hσ : σ • s = -s) (ne : σ ≠ 1) (all : ∀ g, g = 1 ∨ g = σ) :
    ∃ L : Level F K, L.r = 2 * absNorm (span {β}) := by
  have n0 : absNorm (span {β}) ≠ 0 := by simpa using b0
  obtain ⟨c, hc⟩ := mem_span_singleton'.1 (absNorm_mem (span {β}))
  generalize absNorm (span {β}) = n at n0 hc
  have hn : (n : 𝓞 K) = algebraMap _ _ c * s ^ 2 := by rw [hs, ← map_mul, hc, map_natCast]
  generalize algebraMap _ (𝓞 K) c = c at hn
  have hn : (n : K) = c * (s : K) ^ 2 := by exact_mod_cast congrArg ((↑) : 𝓞 K → K) hn
  have s0 : (s : K) ≠ 0 := fun e => n0 (by simpa [e] using hn)
  have hσ : σ s = -s := congrArg ((↑) : 𝓞 K → K) hσ
  have u : (Finset.univ : Finset Gal(K/F)) = {1, σ} := by ext g; simpa using all g
  have sq (x : K) : σ (σ x) = x := by
    rcases all (σ * σ) with e | e
    · exact DFunLike.congr_fun e x
    · exact absurd (mul_eq_left.1 e) ne
  have cd : Nat.card Gal(K/F) = 2 := by rw [Nat.card_eq_fintype_card, ← Finset.card_univ, u, Finset.card_pair ne.symm]
  refine ⟨⟨2 * n, (1 + s) / 2, fun g => (1 + (g s)⁻¹) / 2, by omega, ?_, fun x => ?_, ?_, fun g => ?_, ?_⟩, rfl⟩
  · simp [tr, u, Finset.sum_pair ne.symm, hσ, map_ofNat]; ring
  · simp [tr, u, Finset.sum_pair ne.symm, hσ, map_ofNat, sq]; field_simp; ring
  · convert ((n : 𝓞 K) * (1 + s)).isIntegral_coe using 1; simp; ring
  · rcases all g with rfl | rfl
    · convert ((n : 𝓞 K) + c * s).isIntegral_coe using 1; simp [hn]; field_simp
    · convert ((n : 𝓞 K) - c * s).isIntegral_coe using 1; simp [hn, hσ]; field_simp; ring
  · convert (n : 𝓞 K).isIntegral_coe using 1; rw [cd]; simp; ring

theorem isFrob (hs : s ^ 2 = algebraMap _ _ β) (hσ : σ • s = -s) (all : ∀ g, g = 1 ∨ g = σ) :
    IsFrob (2 * absNorm (span {β})) fun p => if ∃ x : 𝓞 F, x ^ 2 - β ∈ p then 1 else σ := by
  intro P g m w k
  replace k := frob_iff.1 k s
  set p := P.under (𝓞 F)
  obtain ⟨w2, wn⟩ := Nat.coprime_mul_iff_right.1 w
  have pm : p.IsMaximal := inferInstance
  have o : Odd (absNorm p) := Nat.coprime_two_right.1 w2
  have bp : β ∉ p := fun h => pm.ne_top (absNorm_eq_one_iff.1
    (wn.eq_one_of_dvd (absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem _).2 h))))
  let _ := Quotient.field p
  have e := euler (algebraMap (𝓞 F ⧸ p) (𝓞 K ⧸ P)) (b := Ideal.Quotient.mk p β) (s := Ideal.Quotient.mk P s)
    (by rw [← map_pow, hs]; rfl) (mt Quotient.eq_zero_iff_mem.1 bp) o
  have e : (∃ x : 𝓞 F, x ^ 2 - β ∈ p) ↔ s ^ absNorm p - s ∈ P := by
    rw [← map_pow, Ideal.Quotient.eq, IsSquare, Ideal.Quotient.mk_surjective.exists] at e
    refine .trans (exists_congr fun x => ?_) e
    rw [← map_mul, eq_comm, Ideal.Quotient.eq, sq]
  rcases all g with rfl | rfl
  · exact ite_eq_left (e.2 (by simpa using P.neg_mem k))
  · refine ite_eq_right fun h => bp ?_
    obtain ⟨j, hj⟩ := o
    have q : ((absNorm p : ℕ) : 𝓞 K) ∈ P := by simpa using mem_comap.1 (absNorm_mem p)
    have := add_mem (mul_mem_left _ (j * s) (add_mem (e.1 h) k)) (mul_mem_left _ (s ^ 2) q)
    refine mem_comap.2 ?_
    convert this using 1
    rw [hσ, ← hs]; generalize s ^ absNorm p = z; rw [hj]; push_cast; ring

theorem quad (two : Module.finrank F K = 2) (b0 : β ≠ 0) (ns : ∀ x : F, x ^ 2 ≠ β) (t : K) (ht : t ^ 2 = algebraMap F K β) :
    ∃ ψ : Ideal (𝓞 F) → ℂ, Ray ((2 * absNorm (span {β})) ^ (6 + 1)) ψ ∧ ∀ v : RamanujanSelberg.Pl F, ψ v.asIdeal = sg β v := by
  have cd : Nat.card Gal(K/F) = 2 := (IsGalois.card_aut_eq_finrank F K).trans two
  have : IsCyclic Gal(K/F) := isCyclic_of_prime_card (p := 2) cd
  obtain ⟨σ, ne, u⟩ := (Nat.card_eq_two_iff' 1).1 cd
  have all (g) : g = 1 ∨ g = σ := or_iff_not_imp_left.2 (u g)
  have hσ : σ t = -t := (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, ht, σ.commutes])).resolve_left fun e => by
    obtain ⟨x, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) t).2 fun g => by rcases all g with rfl | rfl <;> simp [e]
    exact ns x ((algebraMap F K).injective (by rw [map_pow, ht]))
  let s : 𝓞 K := ⟨t, .of_pow two_pos (ht ▸ (algebraMap _ (𝓞 K) β).isIntegral_coe)⟩
  have hs : s ^ 2 = algebraMap _ _ β := RingOfIntegers.ext ht
  have hσ : σ • s = -s := RingOfIntegers.ext hσ
  obtain ⟨L, hL⟩ := exists_level b0 hs hσ ne all
  obtain ⟨art, h, e⟩ := exists_art L (hL ▸ L.one_lt.pos) (isFrob hs hσ all)
  have sq : σ * σ = 1 := (all _).resolve_right fun e => ne (mul_eq_left.1 e)
  let χ : Gal(K/F) →* ℂ := ⟨⟨fun g => if g = 1 then 1 else -1, by simp⟩, fun a b => by
    rcases all a with rfl | rfl <;> rcases all b with rfl | rfl <;> simp [sq, ne]⟩
  refine ⟨_, by rw [pow_succ]; exact (hL ▸ h).comp χ, fun v => ?_⟩
  rw [e _ v.prime, sg]
  split_ifs <;> simp [χ, ne]

end RoundPart07

theorem l_ray : L_ray := by
  intro k _ _ β b0
  by_cases h : ∃ x : k, x ^ 2 = β
  · obtain ⟨x, e⟩ := h
    have n0 : absNorm (span {β}) ≠ 0 := by simpa using b0
    refine ⟨0, fun _ => 1, ⟨by rw [zero_add, pow_one]; omega, by simp, by simp⟩, fun v _ => (ite_eq_left ⟨⟨x, .of_pow two_pos (e ▸ β.isIntegral_coe)⟩, ?_⟩).symm⟩
    convert zero_mem v.asIdeal
    exact sub_eq_zero.2 (RingOfIntegers.ext (by exact e))
  · push Not at h
    have : Fact (∀ r : k, r ^ 2 ≠ β + 0 * r) := ⟨by simpa using h⟩
    have two : Module.finrank k (QuadraticAlgebra k β 0) = 2 := QuadraticAlgebra.finrank_eq_two ..
    have : NumberField (QuadraticAlgebra k β 0) := .of_module_finite k _
    have : Algebra.IsQuadraticExtension k (QuadraticAlgebra k β 0) := ⟨two⟩
    obtain ⟨ψ, r, e⟩ := RoundPart07.quad two b0 h QuadraticAlgebra.omega (by ext <;> simp [sq])
    exact ⟨6, ψ, r, fun v _ => e v⟩

end GeneralLinearForms.Proofs₂.Round
