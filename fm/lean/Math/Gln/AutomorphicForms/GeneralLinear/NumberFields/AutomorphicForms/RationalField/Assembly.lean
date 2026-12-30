import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.QuadraticExtensions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.JacobiSymbolCharacter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.Patching
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.StronglyIrreducibleParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.FromCyclicAlgebra

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Steinberg
open SteinbergForms.Statement (IsIrreducibleCover)
variable {k : Type} [Field k] [NumberField k] {m ℓ : ℕ} {α : Pl k → Fin m → ℂ}

theorem test_iff : JacquetLanglandsSteinberg.Test m ℓ α ↔ ∃ u, TestAt m ℓ u α :=
  ⟨fun ⟨φ, a, b, c, ⟨u, d⟩, e⟩ => ⟨u, φ, a, b, fun z => c z trivial, d, e⟩, fun ⟨u, φ, a, b, c, d, e⟩ => ⟨φ, a, b, fun z _ => c z, ⟨u, d⟩, e⟩⟩

theorem ev_jac {D : ℤ} (h : D ≠ 0) : ∀ᶠ v : Pl k in cofinite, jac D v ≠ 0 := by
  obtain ⟨T, hT, -⟩ := number_field_places_third_quadratic_statement k (D : 𝓞 k) (Int.cast_ne_zero.2 h)
  refine T.eventually_cofinite_notMem.mono fun v hv e => hv ((hT v).2 ?_)
  obtain ⟨p, pv⟩ := Decomp.below v
  have := (jacobiSym.eq_zero_iff.1 e).2
  rw [((Converse.Quad.above p).2 v pv).1, Int.gcd_natCast_natCast] at this
  obtain ⟨c, rfl⟩ := Int.natCast_dvd.2 (of_not_not (mt p.2.coprime_iff_not_dvd.2 (mt (Nat.Coprime.pow_left _) this)))
  push_cast
  exact v.asIdeal.mul_mem_right _ pv

theorem step (tw : St_twisted) (hk : IsTotallyReal k ∨ IsTotallyComplex k) (hm : 2 ≤ m) {u : Pl k} (t : TestAt m ℓ u α) {D : ℤ} (d8 : D % 8 = 1)
    (sq : ¬IsSquare (D : k)) (c : D < 0 ∨ IsTotallyComplex k) {p : ℕ} (pp : p.Prime) (pl : ℓ.Prime) (hu : (p : 𝓞 k) ∈ u.asIdeal)
    (jp : jacobiSym p D.natAbs = 1) (jl : jacobiSym ℓ D.natAbs = 1) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra k K) (x : K) (u' : Pl K) (α' : _),
      Quad k x D ∧ Law k K D ∧ (p : 𝓞 K) ∈ u'.asIdeal ∧ TestAt m ℓ u' α' ∧ Lift (sysOf α) (sysOf α') := by
  obtain ⟨K, _, _, _, x, Q⟩ := exists_quad sq
  have law := s_law k K D x d8 Q.1 Q.2.1 Q.2.2
  have : Algebra.IsQuadraticExtension k K := ⟨Q.1⟩
  have : IsTotallyComplex K := c.elim (complex_of Q.2.1) fun _ => isTotallyComplex_of_algebra k K
  have ju := jac_one pp jp hu
  obtain ⟨u', α', rfl, t', l⟩ := tw k K hk m hm ℓ u α t (law.splits ju) (fun v hv => law.splits (jac_one pl jl hv)) (s_eta k K D u (by omega) law ju)
  refine ⟨K, _, _, _, x, u', α', Q, law, mem_under.1 hu, t', ?_⟩
  filter_upwards [l, ev_up (K := K) (ev_jac (k := k) (D := D) (by omega))] with w a b e
  rw [sysOf, a (law.splits ((law.2 w b).2.1 e))]; rfl

def JacquetLanglandsAt : Prop := ∀ (F : Type) [Field F] [NumberField F], JacquetLanglandsSteinberg.Biquadratic F → ∀ m ≥ 3, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → Prim m ℓ →
  (∀ v : Pl ℚ, (ℓ : 𝓞 ℚ) ∈ v.asIdeal → Splits F v) → ∀ α : Pl F → Fin m → ℂ, JacquetLanglandsSteinberg.Test m ℓ α → IsIrreducibleCover (sysOf α)

theorem not_isSquare_of_neg₂ {D : ℤ} (h : D < 0) : ¬IsSquare D := fun s => h.not_ge s.nonneg
theorem not_isSquare_prime_mul_prime {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (ne : a ≠ b) : ¬IsSquare ((a : ℤ) * b) := fun s => by
  rw [← Nat.cast_mul, Int.isSquare_natCast_iff] at s
  obtain ⟨c, hc⟩ := s
  have := (Nat.squarefree_mul ((Nat.coprime_primes ha hb).2 ne)).2 ⟨ha.squarefree, hb.squarefree⟩ c hc.symm.dvd
  rw [Nat.isUnit_iff.1 this] at hc
  exact ha.ne_one (Nat.eq_one_of_mul_eq_one_right hc)

variable (tw : St_twisted) (jl : JacquetLanglandsAt) (hm : 3 ≤ m) (pl : ℓ.Prime) (l4 : ℓ % 4 = 1) (pr : Prim m ℓ)
include tw jl hm pl l4 pr

theorem pieces {α : Pl ℚ → Fin m → ℂ} (t : JacquetLanglandsSteinberg.Test m ℓ α) : Pieces (sysOf α) := fun P hP => by
  obtain ⟨u, t⟩ := test_iff.1 t
  obtain ⟨p, hu⟩ := Decomp.below u
  obtain ⟨d, inj, h⟩ := exists_primes_mod_eight_jacobiSym_eq_one (insert ℓ (insert p.1 P)) (by simpa [pl, p.2] using hP)
  have neg : ∀ i, -(d i : ℤ) < 0 := fun i => by have := (h i).1.2; omega
  have d8 : ∀ i, -(d i : ℤ) % 8 = 1 := fun i => by have := (h i).1.2; omega
  have J : ∀ i, ∀ x ∈ insert ℓ (insert p.1 P), jacobiSym x (-(d i : ℤ)).natAbs = 1 := fun i => by simpa using (h i).2
  obtain ⟨K, _, _, a, x, u, α₁, Q, law, hu, t, l⟩ := step tw (.inl inferInstance) (by omega) t (d8 0) (mt Rat.isSquare_intCast_iff.1 (not_isSquare_of_neg₂ (neg 0))) (.inl (neg 0))
    p.2 pl hu (J 0 _ (by simp)) (J 0 _ (by simp))
  obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim ..
  obtain ⟨F, _, _, _, y, u, β, Q', law', -, t, l'⟩ := step tw (.inr (complex_of Q.2.1 (neg 0))) (by omega) t (d8 1)
    (Q.nonsq (not_isSquare_of_neg₂ (neg 1)) (by rw [neg_mul_neg]; exact not_isSquare_prime_mul_prime (h 1).1.1 (h 0).1.1 (inj.ne one_ne_zero))) (.inl (neg 1)) p.2 pl hu (J 1 _ (by simp)) (J 1 _ (by simp))
  have sp : ∀ (r : ℕ) (v : Pl ℚ), r.Prime → (r : 𝓞 ℚ) ∈ v.asIdeal → jacobiSym r (d 0) = 1 → jacobiSym r (d 1) = 1 → Splits F v := fun r v pr hv a b =>
    (law.splits (jac_one pr (by simpa) hv)).tower fun w hw => law'.splits (jac_one pr (by simpa) (mem_under.1 (hw ▸ hv)))
  have ne := mul_ne_zero (h 0).1.1.ne_zero (h 1).1.1.ne_zero
  have := NeZero.mk ne
  have md : ∀ {a b c : ℕ}, c ∣ d 0 * d 1 → (a : ZMod (d 0 * d 1)) = b → jacobiSym a c = jacobiSym b c := fun dv e =>
    jacobiSym.mod_left' (Int.natCast_modEq_iff.2 (((ZMod.natCast_eq_natCast_iff ..).1 e).of_dvd dv))
  let χ (c : ℕ) (dv : c ∣ d 0 * d 1) : ZMod (d 0 * d 1) →* ℤ := ⟨⟨fun x => jacobiSym x.val c, (md (b := 1) dv (by simp)).trans (jacobiSym.one_left _)⟩, fun x y => by
    rw [← jacobiSym.mul_left, ← Nat.cast_mul]; exact md dv (by simp)⟩
  have mem : ∀ c dv (x : (ZMod (d 0 * d 1))ˣ) (a : ℕ), (x : ZMod (d 0 * d 1)) = a → (x ∈ (Units.map (χ c dv)).ker ↔ jacobiSym a c = 1) := fun c dv x a e => by
    rw [MonoidHom.mem_ker, Units.ext_iff, ← md (a := x.val.val) dv (by simpa)]; rfl
  refine ⟨F, _, _, _, _, (Units.map (χ _ (dvd_mul_right ..))).ker ⊓ (Units.map (χ _ (dvd_mul_left ..))).ker,
    jl F (Q.biquadratic_of_quadratic_tower Q' (neg 0)) m hm ℓ pl (by omega) pr (fun v hv => sp ℓ v pl hv ((h 0).2 _ (by simp)) ((h 1).2 _ (by simp))) β (test_iff.2 ⟨u, t⟩),
    l.trans l', ne, fun r hr => ?_, fun w ⟨x, hx, e⟩ => ?_⟩
  · have j := fun i => (h i).2 r (by simp [hr])
    have co : ∀ i, r.Coprime (d i) := fun i => by_contra fun n => by
      have := jacobiSym.eq_zero_iff.2 ⟨(h i).1.1.ne_zero, show (r : ℤ).gcd (d i) ≠ 1 from n⟩
      rw [j] at this; omega
    obtain ⟨x, e⟩ := (ZMod.isUnit_iff_coprime ..).2 ((co 0).mul_right (co 1))
    exact ⟨x, ⟨(mem _ (dvd_mul_right ..) x r e).2 (j 0), (mem _ (dvd_mul_left ..) x r e).2 (j 1)⟩, e⟩
  · exact (sp _ _ (SteinbergRankThree.Full.place_rat _).1 (Ideal.absNorm_mem _) ((mem _ (dvd_mul_right ..) x _ e).1 hx.1) ((mem _ (dvd_mul_left ..) x _ e).1 hx.2) w rfl).2

theorem isIrreducibleCover_of_testOn {α : Pl ℚ → Fin m → ℂ} (t : JacquetLanglandsSteinberg.TestOn {z | ln z = 0} m ℓ α) : IsIrreducibleCover (sysOf α) := by
  obtain ⟨s, hs, t⟩ := JacquetLanglandsSteinberg.untwist ℚ m (by omega) ℓ α t
  obtain ⟨φ, a, b, c, -⟩ := id t
  refine (s_cover ℚ).twist _ s hs ?_
  simpa only [sysOf, Multiset.map_map] using! s_patchQ m hm _ φ a b (fun z => c z trivial) (pieces tw jl hm pl l4 pr t)

theorem fieldsG {α : Pl GaussianRationalField → Fin m → ℂ} (t : JacquetLanglandsSteinberg.TestOn {z | ln z = 0} m ℓ α) : ∃ d : ℕ → ℕ, d.Injective ∧ (∀ i, (d i).Prime ∧ d i % 8 = 7) ∧
    ∀ D : ℤ, (∃ i, D = -d i) ∨ D = d 0 * d 1 → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra GaussianRationalField F) (β : Sys F),
      Law GaussianRationalField F D ∧ IsIrreducibleCover β ∧ (∀ w, (β w).card = m) ∧ Lift (sysOf α) β := by
  obtain ⟨s, hs, t⟩ := JacquetLanglandsSteinberg.untwist GaussianRationalField m (by omega) ℓ α t
  obtain ⟨u, t⟩ := test_iff.1 t
  obtain ⟨p, hu⟩ := Decomp.below u
  obtain ⟨d, inj, h⟩ := exists_primes_mod_eight_jacobiSym_eq_one {ℓ, p.1} (by simp [pl, p.2])
  obtain ⟨x, Q⟩ := gauss_quad
  have c := complex_of Q.2.1 (by norm_num)
  refine ⟨d, inj, fun i => (h i).1, fun D hD => ?_⟩
  obtain ⟨d8, sq, J⟩ : D % 8 = 1 ∧ ¬IsSquare (D : GaussianRationalField) ∧ ∀ r ∈ ({ℓ, p.1} : Finset ℕ), jacobiSym r D.natAbs = 1 := by
    obtain ⟨i, rfl⟩ | rfl := hD
    · have := (h i).1.2
      exact ⟨by omega, Q.nonsq (not_isSquare_of_neg₂ (by omega)) (by simpa using (h i).1.1.not_isSquare), by simpa using (h i).2⟩
    · have a := (h 0).1.2
      have b := (h 1).1.2
      refine ⟨by rw [Int.mul_emod, show (d 0 : ℤ) % 8 = 7 by omega, show (d 1 : ℤ) % 8 = 7 by omega]; rfl,
        Q.nonsq (not_isSquare_prime_mul_prime (h 0).1.1 (h 1).1.1 (inj.ne zero_ne_one)) (not_isSquare_of_neg₂ (mul_neg_of_pos_of_neg (mul_pos (by omega) (by omega)) (by norm_num))), fun r hr => ?_⟩
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, jacobiSym.mul_right' _ (by omega) (by omega), (h 0).2 r hr, (h 1).2 r hr, mul_one]
  obtain ⟨F, _, _, _, y, u, β, Q', law, -, t, l⟩ := step tw (.inr c) (by omega) t d8 sq (.inr c) p.2 pl hu (J _ (by simp)) (J _ (by simp))
  have irr := jl F (Q.biquadratic_of_quadratic_tower Q' (by norm_num)) m hm ℓ pl (by omega) pr (fun v hv => (gauss_splits pl l4 v hv).tower fun w hw =>
    law.splits (jac_one pl (J _ (by simp)) (mem_under.1 (hw ▸ hv)))) β (test_iff.2 ⟨u, t⟩)
  have n0 : ∀ w : Pl F, Arcs.placeNormNegPow w s ≠ 0 := fun w => Complex.cpow_ne_zero_iff.2 (.inl (Nat.cast_ne_zero.2
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w)).ne'))
  refine ⟨F, _, _, _, fun w => (sysOf β w).map ((Arcs.placeNormNegPow w s)⁻¹ * ·), law, (s_cover F).twist _ s hs ?_, fun w => by simp [sysOf], l.mono fun w hw e => ?_⟩
  · simpa [n0] using irr
  · have q : GaussianFoundations.Ideles.pnorm (w.under (𝓞 GaussianRationalField)) = GaussianFoundations.Ideles.pnorm w := Nat.cast_injective (R := ℝ) (by
      have := ((numberFieldPlaces_aux_holds GaussianRationalField F).2.2 w).2
      rw [e, pow_one] at this
      exact this.symm)
    have q' : Arcs.placeNormNegPow (w.under (𝓞 GaussianRationalField)) s = Arcs.placeNormNegPow w s := by rw [Arcs.placeNormNegPow, q]; rfl
    dsimp only
    rw [hw e]
    simp [sysOf, q', n0, -Fin.univ_val_map]

end GeneralLinearForms.NoTransfers
