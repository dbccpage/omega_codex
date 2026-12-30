import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.QuadraticCharacterFactor

open NumberField IsDedekindDomain Filter RamanujanSelberg
open QuaternionForms (WeilGroup)
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

namespace PlaceOfEmbedding₆

theorem norm_le (t : K →+* PadicAlgCl p) (x : 𝓞 K) : ‖t x‖ ≤ 1 :=
  (Valuation.integer.integers (PadicAlgCl.valued p).v).mem_of_integral (map_isIntegral_int t x.isIntegral_coe).tower_top

theorem place (t : K →+* PadicAlgCl p) : ∃ v, PlaceOf t v := by
  let I : Ideal (𝓞 K) := ⟨⟨⟨{x | ‖t x‖ < 1}, fun hx hy => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)⟩, by simp⟩,
    fun c x hx => by simpa using (mul_le_of_le_one_left (norm_nonneg _) (norm_le t c)).trans_lt hx⟩
  have hp : ((p : ℕ) : 𝓞 K) ∈ I := by simpa [← PadicAlgCl.norm_extends, I] using Padic.norm_p_lt_one (p := p)
  refine ⟨⟨I, ⟨I.ne_top_iff_one.2 (by simp [I]), fun {x y} h => ?_⟩, fun h => p.2.ne_zero (by simpa [h] using hp)⟩, fun _ => .rfl⟩
  by_contra! n
  exact (one_le_mul_of_one_le_of_one_le (not_lt.1 n.1) (not_lt.1 n.2)).not_gt (by simpa [I] using h)

theorem fix (w : WeilGroup p) {A B β : PadicAlgCl p} (h : β ^ 2 = B ^ 2 - 4 * A) (hA : ‖A‖ < 1) (hB : ¬ ‖B‖ < 1) (e : w • B = B) : w • β ≠ -β := fun e' => by
  have n : ‖(B - β) / 2‖ = ‖(B + β) / 2‖ := by rw [norm_div, norm_div, ← QuaternionForms.Local.Fields.norm_act w (B + β), smul_add, e, e', sub_eq_add_neg]
  rw [show A = (B - β) / 2 * ((B + β) / 2) by linear_combination h / 4, norm_mul, n, ← sq, sq_lt_one_iff₀ (norm_nonneg _)] at hA
  exact hB (show B = (B - β) / 2 + (B + β) / 2 by ring ▸ (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (n ▸ hA) hA))

theorem tr_leg (M : Model) {d : 𝓞 K} (d0 : d ≠ 0) {δ : Qbar} (h : δ ^ 2 = M.ε K d) :
    ∃ χ : C(M.H K, ℂ), M.Tr χ (ch (leg d)) ∧ ∀ u, χ u = 1 ∨ M.gal u δ = -δ := by
  have ne : -δ ≠ δ := fun e => d0 (by rw [neg_eq_self.1 e] at h; simpa using h.symm)
  have pm : ∀ u : M.H K, M.gal u δ = δ ∨ M.gal u δ = -δ := fun u => sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, h, (M.mem K u).1 u.2])
  have o := stabilizer_isOpen_of_isIntegral (K := ℚ) δ
  have c : Automorphic.IsChar 1 fun u : M.H K => if M.gal u δ = δ then (1 : ℂ) else -1 := by
    refine Automorphic.isChar_one_iff.2 ⟨continuous_if (fun u hu => ?_) continuousOn_const continuousOn_const, fun u => by split_ifs <;> simp, fun u u' => ?_⟩
    · exact ((IsClopen.preimage ⟨Subgroup.isClosed_of_isOpen _ o, o⟩ (M.gal.continuous.comp continuous_subtype_val)).frontier_eq.le hu).elim
    · rcases pm u with a | a <;> rcases pm u' with b | b <;> simp [a, b, ne]
  refine ⟨⟨_, c.continuous⟩, ⟨⟨_, c⟩, ?_⟩, fun u => (pm u).imp_left (ite_eq_left ·)⟩
  obtain ⟨T, hT, -⟩ := number_field_places_third_quadratic_statement K (2 * d) (mul_ne_zero two_ne_zero d0)
  filter_upwards [M.frob K {δ}, T.eventually_cofinite_notMem] with v hv hv' u hu j
  obtain ⟨σ, P, e, hP, hc, fr⟩ := hv u hu
  rw [hT] at hv'
  have h2 : (2 : 𝓞 K) ∉ v.asIdeal := fun x => hv' (Ideal.mul_mem_right _ _ x)
  obtain ⟨s, hs, l, eu⟩ := ((number_field_places_legendre_statement K v).2.2 h2).2.2 d fun x => hv' (Ideal.mul_mem_left _ _ x)
  let x : 𝓞 Qbar := ⟨δ, IsIntegral.of_pow two_pos (h ▸ map_isIntegral_int _ d.isIntegral_coe)⟩
  have hx : RingOfIntegers.mapRingHom (M.ε K) d = x ^ 2 := RingOfIntegers.ext h.symm
  have od : Ideal.absNorm v.asIdeal = 2 * (Ideal.absNorm v.asIdeal / 2) + 1 := (Nat.two_mul_div_two_add_one_of_odd (Nat.odd_iff.2 (Proofs₂.FrobeniusSquareRoot.card_odd v h2))).symm
  rw [← hc, Ideal.mem_comap, map_mul, hx, map_ofNat] at hv'
  have k := fr x
  generalize Ideal.absNorm v.asIdeal / 2 = m at eu od
  rw [← hc, Ideal.mem_comap, map_sub, map_pow, hx, map_intCast] at eu
  have k : σ • x - s * x ∈ P := by convert add_mem k (P.mul_mem_right x eu) using 1; rw [od]; ring
  have n : σ • x ≠ -(s * x) := fun y => hv' (by convert P.mul_mem_right (-(s * x)) k using 1; rw [y]; rcases hs with rfl | rfl <;> push_cast <;> ring)
  have n : M.gal u δ ≠ -(s * δ) := fun y => n (RingOfIntegers.ext ((e δ (by simp)).symm.trans y))
  refine (c.map_pow u j).trans ?_
  rcases hs with rfl | rfl <;> rcases pm u with a | a <;> simp [a, l, ne, FunctorialLifts₂.ps, ch] at n ⊢

theorem eq_of_serves {M : Model} (r : M.Rules) {t : K →+* PadicAlgCl p} {v v₁ : Pl K} (s : M.Serves t v) (h : PlaceOf t v₁) : v = v₁ := by
  by_contra ne
  obtain ⟨b, hb, c, hc, e⟩ := Ideal.isCoprime_iff_exists.1 (HeightOneSpectrum.isCoprime_of_ne v v₁ ne)
  obtain ⟨π, h1, h2⟩ := Ideal.exists_mem_pow_notMem_pow_succ _ v.ne_bot v.isPrime.ne_top 1
  rw [pow_one] at h1
  have ha := Ideal.mul_mem_right c _ h1
  have ha' : π * c ∉ v.asIdeal ^ 2 := fun x => h2 (by rw [← mul_one π, ← e, mul_add]; exact add_mem (sq v.asIdeal ▸ Ideal.mul_mem_mul h1 hb) x)
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (M.ε K (b ^ 2 - 4 * (π * c) : 𝓞 K)) two_pos
  obtain ⟨χ, tχ, pm⟩ := tr_leg M (fun x => not_square ha ha' hb (by simp [x])) hδ
  obtain ⟨L, -, T, R⟩ := r K
  obtain ⟨R, -⟩ := R p
  obtain ⟨x, hx⟩ := R.ex t
  have l : M.loc t χ = M.loc t (1 : C(M.H K, ℂ)) := funext fun g => by
    rw [R.eq x t _ g hx tχ.1.choose_spec.map_conj, R.eq x t _ g hx fun _ _ => rfl]
    refine dite_congr rfl (fun m => (pm _).resolve_right fun y => ?_) fun _ => rfl
    refine fix g.1 (A := t (π * c : 𝓞 K)) (B := t b) (β := M.e p (M.gal x δ)) (by rw [← map_pow, ← map_pow, hδ, hx]; simp [map_ofNat])
      ((h _).1 (Ideal.mul_mem_left _ _ hc)) (fun z => v₁.isPrime.one_notMem (e ▸ add_mem ((h b).2 z) hc)) (Subgroup.mem_iInf.1 ((R.mem x t g hx).1 m) _) ?_
    rw [← M.usual, ← map_neg, ← map_neg, ← y]
    simp
  obtain ⟨g, hg, dg⟩ := s.1.2
  have := ((s.2 _ _ T.one).2 g hg 1 (by simpa using dg)).symm.trans (l ▸ (s.2 _ _ tχ).2 g hg 1 (by simpa using dg))
  rw [lr_leg ha ha' hb (fun K _ _ => (r K).1) M.wt ((M.aut K _).2 ⟨_, T.one⟩) ((M.aut K _).2 ⟨_, tχ⟩), lr_one L] at this
  simp [ch, sp, QuaternionForms.spinChar] at this

end PlaceOfEmbedding₆

theorem descentParameterListMatch_holds₂ : ParameterListMatch := fun M r n K _ _ => by
  refine ⟨fun v => ?_, fun p t => ⟨PlaceOfEmbedding₆.place t, fun v h => ?_⟩⟩
  · obtain ⟨e, he⟩ := rational_places_aux_one
    obtain ⟨p, hp⟩ := e.surjective (v.under (𝓞 ℚ))
    obtain ⟨ν, h, s⟩ := n K p
    obtain ⟨t, rfl⟩ := (h v).1 (((s_deg (dirichletMeanRulesImplication_holds s_chr) K).mem p _ (((he p).2 p).1.2 dvd_rfl) v).2 hp.symm)
    obtain ⟨v, hv⟩ := PlaceOfEmbedding₆.place t
    exact ⟨p, t, PlaceOfEmbedding₆.eq_of_serves r (s t) hv ▸ hv⟩
  · obtain ⟨ν, -, s⟩ := n K p
    exact PlaceOfEmbedding₆.eq_of_serves r (s t) h ▸ s t

end GeneralLinearForms.Local
