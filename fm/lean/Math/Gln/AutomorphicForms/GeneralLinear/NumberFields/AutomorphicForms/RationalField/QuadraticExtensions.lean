import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.QuadraticDecompositionLaw

open NumberField IsDedekindDomain Filter RamanujanSelberg Polynomial
open scoped Classical

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Converse.Quad

def Quad (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (x : K) (D : ℤ) : Prop := Module.finrank k K = 2 ∧ x ^ 2 = D ∧ x ∉ Set.range (algebraMap k K)

section
variable {k K F : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Field F] [NumberField F] [Algebra K F]

theorem exists_quad {D : ℤ} (h : ¬IsSquare (D : k)) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra k K) (x : K), Quad k x D := by
  have i : Irreducible (X ^ 2 - C (D : k)) := X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b e => h ⟨b, by rw [← e, sq]⟩
  have := Fact.mk i
  have pb := AdjoinRoot.powerBasis i.ne_zero
  have := pb.finite
  have e : AdjoinRoot.root (X ^ 2 - C (D : k)) ^ 2 = (D : AdjoinRoot (X ^ 2 - C (D : k))) := (root_X_pow_sub_C_pow ..).trans (map_intCast ..)
  refine ⟨AdjoinRoot (X ^ 2 - C (D : k)), inferInstance, .of_module_finite k _, inferInstance, _, ?_, e, fun ⟨y, hy⟩ => h ⟨y, (algebraMap k (AdjoinRoot (X ^ 2 - C (D : k)))).injective ?_⟩⟩
  · rw [(AdjoinRoot.powerBasis i.ne_zero).finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  · rw [map_mul, hy, ← sq, e]; exact map_intCast ..

theorem Quad.span {x : K} {D : ℤ} (h : Quad k x D) (y : K) : ∃ a b : k, y = algebraMap k K a + algebraMap k K b * x := by
  have l : LinearIndependent k ![(1 : K), x] := (LinearIndependent.pair_iff' one_ne_zero).2 fun a e => h.2.2 ⟨a, by rw [← e, Algebra.smul_def, mul_one]⟩
  have t := l.span_eq_top_of_card_eq_finrank' (by simp [h.1])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (t ▸ Submodule.mem_top (x := y))
  exact ⟨c 0, c 1, by simp [← hc, Algebra.smul_def]⟩

theorem Quad.nonsq {x : K} {E D : ℤ} (h : Quad ℚ x E) (h1 : ¬IsSquare D) (h2 : ¬IsSquare (D * E)) : ¬IsSquare (D : K) := by
  rintro ⟨y, hy⟩
  obtain ⟨a, b, rfl⟩ := h.span y
  have e := h.2.1
  simp only [eq_ratCast] at hy
  by_cases b0 : b = 0
  · refine h1 (Rat.isSquare_intCast_iff.1 ⟨a, Rat.cast_injective (α := K) ?_⟩)
    simpa [b0] using hy
  by_cases a0 : a = 0
  · refine h2 (Rat.isSquare_intCast_iff.1 ⟨b * E, Rat.cast_injective (α := K) ?_⟩)
    rw [a0] at hy
    push_cast at hy ⊢
    linear_combination (E : K) * hy + (E : K) * (b : K) ^ 2 * e
  refine h.2.2 ⟨(D - a ^ 2 - b ^ 2 * E) / (2 * a * b), ?_⟩
  have : (a : K) ≠ 0 := by simpa
  have : (b : K) ≠ 0 := by simpa
  simp only [eq_ratCast]
  push_cast
  field_simp
  linear_combination hy + (b : K) ^ 2 * e

theorem complex_of {x : K} {E : ℤ} (h : x ^ 2 = E) (n : E < 0) : IsTotallyComplex K := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun r => by
  have := sq_nonneg (InfinitePlace.embedding_of_isReal r x)
  rw [← map_pow, h, map_intCast] at this
  exact absurd (Int.cast_nonneg_iff.1 this) n.not_ge⟩

theorem Quad.biquadratic_of_quadratic_tower {x : K} {y : F} {E D : ℤ} (h : Quad ℚ x E) (h' : Quad K y D) (n : E < 0) : JacquetLanglandsSteinberg.Biquadratic F := by
  have D0 : D ≠ 0 := fun e => h'.2.2 ⟨0, by rw [map_zero, eq_comm]; simpa [e] using h'.2.1⟩
  have ex : algebraMap K F x ^ 2 = E := by rw [← map_pow, h.2.1, map_intCast]
  have x0 : algebraMap K F x ≠ 0 := fun e => n.ne (by simpa [e, eq_comm] using ex)
  have top : ∀ S : IntermediateField ℚ F, algebraMap K F x ∈ S → y ∈ S → S = ⊤ := fun S a b => eq_top_iff.2 fun z _ => by
    have m : ∀ c, algebraMap K F c ∈ S := fun c => by
      obtain ⟨s, t, rfl⟩ := h.span c
      simp only [eq_ratCast, map_add, map_mul, map_ratCast]
      exact add_mem (SubfieldClass.ratCast_mem S _) (mul_mem (SubfieldClass.ratCast_mem S _) a)
    obtain ⟨s, t, rfl⟩ := h'.span z
    exact add_mem (m s) (mul_mem (m t) b)
  have neg : ∀ {z : F} {c : ℤ}, z ^ 2 = c → c < 0 → z ^ 2 = -(c.natAbs : F) := fun {z c} e l => by
    rw [e, ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos l.le]; simp
  have mx : ∀ z, algebraMap K F x ∈ IntermediateField.adjoin ℚ {algebraMap K F x, z} := fun z => IntermediateField.subset_adjoin _ _ (.inl rfl)
  have mz : ∀ z, z ∈ IntermediateField.adjoin ℚ {algebraMap K F x, z} := fun z => IntermediateField.subset_adjoin _ _ (.inr rfl)
  refine ⟨by rw [← Module.finrank_mul_finrank ℚ K F, h.1, h'.1]; norm_num, algebraMap K F x, ?_⟩
  obtain l | l := D0.lt_or_gt
  · exact ⟨y, _, _, by omega, by omega, neg ex n, neg h'.2.1 l, top _ (mx _) (mz _)⟩
  · have p := mul_neg_of_neg_of_pos n l
    refine ⟨algebraMap K F x * y, _, _, by omega, by omega, neg ex n, neg (by rw [mul_pow, ex, h'.2.1, Int.cast_mul]) p, top _ (mx _) ?_⟩
    simpa [x0] using mul_mem (inv_mem (mx (algebraMap K F x * y))) (mz _)

theorem under_under (w : Pl F) : (w.under (𝓞 K)).under (𝓞 ℚ) = w.under (𝓞 ℚ) := HeightOneSpectrum.ext (Ideal.under_under ..)
theorem deg_tower (w : Pl F) : w.asIdeal.inertiaDeg (𝓞 ℚ) = (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 K) :=
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  Ideal.inertiaDeg_tower ..
theorem Splits.tower {v : Pl ℚ} (h : Splits K v) (h' : ∀ u : Pl K, u.under (𝓞 ℚ) = v → Splits F u) : Splits F v := fun w hw => by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have e := (under_under (K := K) w).trans hw
  rw [deg_tower (K := K), Ideal.ramificationIdx_tower (w.under (𝓞 K)).asIdeal, (h _ e).1, (h _ e).2, (h' _ e w rfl).1, (h' _ e w rfl).2]
  simp
theorem Law.splits {D : ℤ} (h : Law k K D) {v : Pl k} (j : jac D v = 1) : Splits K v := by
  rintro w rfl
  exact (h.2 w (by omega)).imp_right fun i => i.2 j
theorem jac_one {D : ℤ} {p : ℕ} (pp : p.Prime) (j : jacobiSym p D.natAbs = 1) {v : Pl k} (h : (p : 𝓞 k) ∈ v.asIdeal) : jac D v = 1 := by
  rw [jac, ((above ⟨p, pp⟩).2 v h).1, Nat.cast_pow, jacobiSym.pow_left]
  exact (congrArg (· ^ _) j).trans (one_pow _)
theorem mem_under {p : ℕ} {w : Pl K} : (p : 𝓞 k) ∈ (w.under (𝓞 k)).asIdeal ↔ (p : 𝓞 K) ∈ w.asIdeal := by
  change algebraMap (𝓞 k) (𝓞 K) p ∈ w.asIdeal ↔ _
  rw [map_natCast]
theorem ev_up {P : Pl k → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ w : Pl K in cofinite, P (w.under (𝓞 k)) :=
  ((Descent.degs K).up _ ((Descent.degs k).down _ h)).mono fun w hw => hw _ (under_under w)
theorem Lift.trans {α : Sys ℚ} {β : Sys K} {γ : Sys F} (h : Lift α β) (h' : Lift β γ) : Lift α γ := by
  filter_upwards [ev_up (K := F) h, h'] with w a b e
  rw [deg_tower (K := K), mul_eq_one] at e
  rw [b e.2, a e.1, under_under]
end

theorem gauss_quad : ∃ x : GaussianRationalField, Quad ℚ x (-1) := by
  have := FormsAsCovers.Close.cyclotomic
  have z := IsCyclotomicExtension.zeta_spec 4 ℚ GaussianRationalField
  have e : IsCyclotomicExtension.zeta 4 ℚ GaussianRationalField ^ 2 = (-1 : ℤ) := by
    simpa using (z.pow (by norm_num) (show 4 = 2 * 2 from rfl)).eq_neg_one_of_two_right
  refine ⟨_, (IsCyclotomicExtension.Rat.finrank 4 GaussianRationalField).trans rfl, e, fun ⟨y, hy⟩ => ?_⟩
  rw [← hy, ← map_pow, ← map_intCast (algebraMap ℚ GaussianRationalField), (algebraMap ℚ GaussianRationalField).injective.eq_iff] at e
  have := sq_nonneg y
  rw [e] at this
  norm_num at this

theorem gauss_splits {ℓ : ℕ} (pp : ℓ.Prime) (h : ℓ % 4 = 1) (v : Pl ℚ) (hv : (ℓ : 𝓞 ℚ) ∈ v.asIdeal) : Splits GaussianRationalField v := by
  obtain ⟨z, rk, hz, nz⟩ := gauss_quad
  rintro w rfl
  have J : jacobiSym (-1) ℓ = 1 := by rw [jacobiSym.at_neg_one (Nat.odd_iff.2 (by omega)), ZMod.χ₄_nat_one_mod_four h]
  have nd : ¬(ℓ : ℤ) ∣ 2 * -1 := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (Int.natCast_dvd.1 d)
    omega
  obtain ⟨T, hT, -⟩ := number_field_places_third_quadratic_statement ℚ (2 * ((-1 : ℤ) : 𝓞 ℚ)) (by simp)
  have law := number_field_places_sqrt_statement ℚ GaussianRationalField ((-1 : ℤ) : 𝓞 ℚ) z rk (by simpa using hz) (fun ⟨x, hx⟩ => by
    have := mul_self_nonneg x
    rw [← hx] at this
    norm_num at this) T fun v => (hT v).2
  have lg := leg_int ⟨ℓ, pp⟩ (show ℓ % 2 = 1 by omega) nd (.inl J) _ hv
  obtain ⟨e, w₁, w₂, ne, h, -⟩ | ⟨e, -⟩ := law (w.under (𝓞 ℚ)) fun h => nd (((above ⟨ℓ, pp⟩).2 _ hv).2 _ (by exact_mod_cast (hT _).1 h))
  · obtain rfl | rfl := (h w).1 rfl
    exacts [Decomp.two rk ne ((h _).2 (.inr rfl)), Decomp.two rk ne.symm ((h _).2 (.inl rfl))]
  · rw [e, show jacobiSym (-1) ((⟨ℓ, pp⟩ : Nat.Primes) : ℕ) = 1 from J] at lg
    norm_num at lg

theorem exists_primes_mod_eight_jacobiSym_eq_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : ∃ d : ℕ → ℕ, d.Injective ∧ ∀ i, ((d i).Prime ∧ d i % 8 = 7) ∧ ∀ p ∈ P, jacobiSym p (d i) = 1 := by
  have : NeZero (8 * ∏ p ∈ P, p) := ⟨mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.2 fun p h => (hP p h).ne_zero)⟩
  have inf := Nat.infinite_setOfPred_prime_and_eq_mod (q := 8 * ∏ p ∈ P, p) (a := -1) isUnit_one.neg
  refine ⟨fun i => inf.natEmbedding _ i, Subtype.val_injective.comp (inf.natEmbedding _).injective, fun i => ?_⟩
  dsimp only
  obtain ⟨d, pd, e⟩ := inf.natEmbedding _ i
  have dv : 8 * ∏ p ∈ P, p ∣ d + 1 := (ZMod.natCast_eq_zero_iff ..).1 (by push_cast; rw [e]; simp)
  have d8 : d % 8 = 7 := by have := (dvd_mul_right _ _).trans dv; omega
  refine ⟨⟨pd, d8⟩, fun p hp => show jacobiSym p d = 1 from ?_⟩
  obtain rfl | odd := (hP p hp).eq_two_or_odd
  · rw [Nat.cast_ofNat, jacobiSym.at_two (Nat.odd_iff.2 (by omega)), ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega), ite_eq_left (by omega)]
  · have : (p : ℤ) ∣ 1 - -d := by simpa [add_comm] using Int.natCast_dvd_natCast.2 (((Finset.dvd_prod_of_mem _ hp).mul_left 8).trans dv)
    rw [recip odd (by omega), jacobiSym.mod_left' (Int.modEq_iff_dvd.2 this), jacobiSym.one_left]

theorem infinite_prim {m : ℕ} (hm : m ≠ 0) : {ℓ : ℕ | ℓ.Prime ∧ ℓ % 4 = 1 ∧ Prim m ℓ}.Infinite := by
  obtain ⟨r, hr, lr, er⟩ := Nat.exists_prime_gt_modEq_one (k := m) 4 hm
  have := Fact.mk hr
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
  obtain ⟨c, c1, c2⟩ := Nat.chineseRemainder (Nat.coprime_of_lt_prime (by norm_num) lr hr).symm 1 g.val.val
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨ℓ, hl, pl, el⟩ := Nat.forall_exists_prime_gt_and_modEq N (q := 4 * r) (a := c) (by have := hr.pos; positivity)
    (.mul_right (c1.gcd_eq.trans (by simp)) (c2.gcd_eq.trans (ZMod.val_coe_unit_coprime g)))
  exact ⟨ℓ, ⟨pl, (el.of_mul_right _).trans c1, r, g, hr, er, by simpa using (ZMod.natCast_eq_natCast_iff ..).2 ((el.of_mul_left _).trans c2).symm, hg⟩, hl⟩

end GeneralLinearForms.NoTransfers
