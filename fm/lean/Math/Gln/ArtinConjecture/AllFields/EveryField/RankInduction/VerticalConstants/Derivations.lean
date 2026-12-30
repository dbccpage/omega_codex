import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Smoothness.Flat
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Coefficients
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure
namespace ArtinAllFields.EF.VerticalConstants
open IsLocalRing ArtinSoluble.CA Function Smo
variable {P Q R B : Type} [CommRing P] [CommRing Q] [CommRing R] [CommRing B]

def Ext (j : P →+* Q) (φ : Q →+* B) : Prop := ∀ δ l, Der (φ.comp j) δ → Fn φ (RingHom.ker φ) l → (∀ a, φ (j a) = 0 → δ a = l (j a)) →
  ∃ u ≠ 0, ∃ d, Der φ d ∧ (∀ a, d (j a) = u * δ a) ∧ ∀ x, φ x = 0 → d x = u * l x

theorem der_zero {φ : P →+* B} {d} (h : Der φ d) : d 0 = 0 := by simpa using h.add 0 0
theorem der_one {φ : P →+* B} {d} (h : Der φ d) : d 1 = 0 := by simpa using h.mul 1 1

section
open Polynomial TrivSqZeroExt
theorem der_poly (φ : P[X] →+* B) {δ} (h : Der (φ.comp C) δ) (w : B) : ∃ d, Der φ d ∧ (∀ a, d (C a) = δ a) ∧ d X = w := by
  obtain ⟨g, g1, g2⟩ : ∃ g : P →+* DualNumber B, (∀ a, (g a).fst = φ (C a)) ∧ ∀ a, (g a).snd = δ a :=
    ⟨.mk' ⟨⟨fun a => inl (φ (C a)) + inr (δ a), by simp [der_one h]⟩, fun a b => by ext <;> simp [h.mul, mul_comm]⟩
      fun a b => by ext <;> simp [h.add], fun _ => add_zero _, fun _ => zero_add _⟩
  have e : ∀ F, (eval₂ g (inl (φ X) + inr w) F).fst = φ F :=
    RingHom.congr_fun (f := (fstHom B B B).toRingHom.comp (eval₂RingHom g (inl (φ X) + inr w))) (by ext <;> simp [g1])
  exact ⟨fun F => (eval₂ g (inl (φ X) + inr w) F).snd, ⟨by simp, fun x y => by rw [eval₂_mul, DualNumber.snd_mul, e, e, mul_comm (φ y)]⟩, by simpa, by simp⟩

variable [IsDomain B] [CharZero B]
theorem poly_ker (φ : P[X] →+* B) : ∃ F, φ F = 0 ∧ (F = 0 ∨ φ (derivative F) ≠ 0) ∧
    ∀ l, Fn φ (RingHom.ker φ) l → (∀ a, φ (C a) = 0 → l (C a) = 0) → l F = 0 → ∀ G, φ G = 0 → l G = 0 := by
  let Dg (k : ℕ) (G : P[X]) := φ G = 0 ∧ φ (C (G.coeff k)) ≠ 0 ∧ ∀ i > k, G.coeff i = 0
  obtain ⟨F, r, z, s, H⟩ : ∃ F r, φ F = 0 ∧ (F = 0 ∨ φ (derivative F) ≠ 0) ∧ ∀ k G, Dg k G → r ≤ k ∧ Dg r F := by
    classical
    by_cases h : ∃ k G, Dg k G
    swap; · exact ⟨0, 0, φ.map_zero, .inl rfl, fun k G d => (h ⟨k, G, d⟩).elim⟩
    obtain ⟨r, ⟨F, d⟩, min⟩ := Nat.findX h
    refine ⟨F, r, d.1, .inr fun e => ?_, fun k G g => ⟨not_lt.1 fun l => min k l ⟨G, g⟩, d⟩⟩
    rcases r with _ | r
    · exact d.2.1 (by rw [← eq_C_of_natDegree_le_zero (natDegree_le_iff_coeff_eq_zero.2 d.2.2), d.1])
    · exact min r r.lt_succ_self ⟨_, e, by simpa [coeff_derivative, Nat.cast_add_one_ne_zero] using d.2.1,
        fun i l => by rw [coeff_derivative, d.2.2 _ (by omega), zero_mul]⟩
  refine ⟨F, z, s, fun l hl c f G => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, ∀ i ≥ k, G.coeff i = 0 := ⟨G.natDegree + 1, fun _ => coeff_eq_zero_of_natDegree_lt⟩
  induction k generalizing G with
  | zero => rw [show G = 0 from Polynomial.ext fun i => hk i i.zero_le]; exact fun _ => hl.ker.zero_mem.2
  | succ k ih =>
  intro g
  obtain ⟨a, ha, K, m, e⟩ : ∃ a, φ (C a) ≠ 0 ∧ ∃ K ∈ hl.ker, ∀ i ≥ k, a * G.coeff i = K.coeff i := by
    by_cases h : φ (C (G.coeff k)) = 0
    · refine ⟨1, by simp, C (G.coeff k) * X ^ k, Ideal.mul_mem_right _ _ ⟨h, c _ h⟩, fun i l => ?_⟩
      rcases l.eq_or_lt with rfl | l
      · simp
      · simp [hk i l, l.ne']
    obtain ⟨le, d⟩ := H k G ⟨g, h, hk⟩
    refine ⟨_, d.2.1, C (G.coeff k) * (X ^ (k - r) * F), Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ⟨z, f⟩), fun i l => ?_⟩
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
    rcases l.eq_or_lt with rfl | l
    · rw [Nat.sub_sub_self le, mul_comm]
    · rw [hk i l, d.2.2 (i - (k - r)) (by omega), mul_zero, mul_zero]
  have o : φ (C a * G - K) = 0 := by simpa [g] using m.1
  have := ((hl.ker.sub_mem_iff_left m).1 ⟨o, ih _ (fun i l => by simp [e i l]) o⟩).2
  rw [hl.mul _ _ g] at this
  exact (mul_eq_zero.1 this).resolve_left ha

theorem ext_poly (φ : P[X] →+* B) : Ext C φ := fun δ l hδ hl c => by
  obtain ⟨F, -, s, H⟩ := poly_ker φ
  obtain ⟨d, hd, dc, -⟩ := der_poly φ hδ 0
  obtain ⟨u, hu, w, e⟩ : ∃ u ≠ 0, ∃ w, u * l F = u * d F + w * φ (derivative F) := by
    rcases s with rfl | s
    · exact ⟨1, one_ne_zero, 0, by simpa [der_zero hd] using hl.ker.zero_mem.2⟩
    · exact ⟨_, s, l F - d F, by ring⟩
  have D : Der φ fun x => u * d x + w * φ (derivative x) := hd.lin (der_of derivative' φ) u w
  exact ⟨u, hu, _, D, by simp [dc], fun x h => (sub_eq_zero.1 (H _ ((hl.smul u).sub D) (fun a h => by simp [dc, c a h]) (sub_eq_zero.2 e) x h)).symm⟩

theorem ext_of_gen (j : P →+* Q) (φ : Q →+* B) {k} (x : Fin k → Q) (h : ∀ r, ∃ (a : P) (c : Fin k → P), φ r = φ (j a + ∑ i, j (c i) * x i)) : Ext j φ := by
  intro δ l hδ hl c
  induction k generalizing P l with
  | zero => exact ⟨1, one_ne_zero, by simpa using glue j (by simpa [sub_eq_zero] using h) hδ hl c⟩
  | succ k ih =>
    obtain ⟨u, hu, d, hd, a, b⟩ := ext_poly (φ.comp (eval₂RingHom j (x 0))) δ _ (hδ.comp (.id _) (by simp))
      (hl.comp (eval₂RingHom j (x 0)) (fun _ => rfl) fun _ m => m) (by simpa using c)
    obtain ⟨v, hv, d', hd', a', b'⟩ := ih (eval₂RingHom j (x 0)) (x ·.succ) (fun r => let ⟨a, c, e⟩ := h r
      ⟨C a + C (c 0) * X, fun i => C (c i.succ), by simp [e, Fin.sum_univ_succ, add_assoc]⟩) d _ hd (hl.smul u) b
    exact ⟨v * u, mul_ne_zero hv hu, d', hd', fun r => by simpa [a, mul_assoc] using a' (C r), by simpa only [mul_assoc] using b'⟩

theorem ext_of_finite (j : P →+* Q) (φ : Q →+* B) (π : Q →+* R) (s : Surjective π) (k : RingHom.ker π ≤ RingHom.ker φ) (h : (π.comp j).Finite) :
    Ext j φ := by
  algebraize [π.comp j]
  obtain ⟨n, x, e⟩ := Module.Finite.exists_fin (R := P) (M := R)
  obtain ⟨x, rfl⟩ := s.comp_left x
  refine ext_of_gen j φ x fun r => ?_
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun P).1 (e.ge (x := π r) trivial)
  exact ⟨0, c, (RingHom.sub_mem_ker_iff φ).1 (k (by simp [← hc, Algebra.smul_def, RingHom.algebraMap_toAlgebra]))⟩

theorem der_algebraic [IsDomain P] [CharZero P] [Algebra P B] {d} (h : Der (.id B) d) (c : ∀ a, d (algebraMap P B a) = 0) {x : B}
    (inj : Injective (algebraMap P B)) (hx : IsAlgebraic P x) : d x = 0 := by
  let D : Derivation P B B := .mk' ⟨⟨d, h.add⟩, by simp [Algebra.smul_def, h.mul, c]⟩ h.mul
  obtain ⟨F, ne, z⟩ := hx
  induction e : F.natDegree using Nat.strong_induction_on generalizing F with | _ k ih
  have pos := (natDegree_pos_of_aeval_root ne z ((injective_iff_map_eq_zero _).1 inj)).ne'
  exact (mul_eq_zero.1 ((D.map_aeval F x).symm.trans (by rw [z, map_zero]))).elim
    (fun z => ih _ (e ▸ natDegree_derivative_lt pos) _ (mt natDegree_eq_zero_of_derivative_eq_zero pos) z rfl) id
end

variable (O : Type) [CommRing O]
def Res (R : Type) [CommRing R] [Algebra O R] : Prop := ∀ r : R, ∃ a, ¬ IsUnit (r - algebraMap O R a)
variable {O} [Algebra O R] [Algebra O B]

theorem Res.map [IsLocalRing R] [Nontrivial B] (h : Res O R) (f : R →ₐ[O] B) (s : Surjective f) : Res O B := s.forall.2 fun r =>
  (h r).imp fun a n u => n ((IsLocalHom.of_surjective f.toRingHom s).1 _ (by simpa using u))
theorem res_ser [IsCNL O] {σ} : Res O (Ser O σ) := fun r => ⟨_, Ser.sub_const_mem_max r⟩
theorem Res.surj [IsLocalRing R] (h : Res O R) : Surjective ((residue R).comp (algebraMap O R)) :=
  residue_surjective.forall.2 fun r => (h r).imp fun _ m => (Ideal.Quotient.eq.2 m).symm
theorem Res.loc [IsLocalRing O] [IsLocalRing R] (h : Res O R) : IsLocalHom (algebraMap O R) :=
  ⟨fun a u => (IsLocalHom.of_surjective _ h.surj).1 a (u.map (residue R))⟩

theorem max_le [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] {z : R} (z0 : z ≠ 0) (h : ∀ 𝔮 : Ideal R, 𝔮.IsPrime → 𝔮 ≠ ⊥ → z ∈ 𝔮)
    (𝔮 : Ideal R) [q : 𝔮.IsPrime] (ne : 𝔮 ≠ ⊥) : maximalIdeal R ≤ 𝔮 := by
  simp only [← Ideal.span_singleton_le_iff_mem] at h
  obtain ⟨𝔰, m, l⟩ := (Ideal.subset_union_prime_finite (Ideal.finite_minimalPrimes_of_isNoetherianRing R (.span {z})) (f := id) ⊥ ⊥
      (fun _ m _ _ => m.1.1) (I := maximalIdeal R)).1 fun y hy => by
    rcases eq_or_ne y 0 with rfl | y0
    · obtain ⟨𝔰, m, -⟩ := Ideal.exists_minimalPrimes_le (h 𝔮 q ne); exact Set.mem_biUnion m 𝔰.zero_mem
    obtain ⟨𝔯, r, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).2 hy)
    have yr := r.1.2 (Ideal.mem_span_singleton_self y)
    have := r.1.1
    obtain ⟨𝔰, m, l⟩ := Ideal.exists_minimalPrimes_le (h 𝔯 this fun e => y0 (e.le yr))
    have := m.1.1
    rcases l.eq_or_lt with rfl | l
    · exact Set.mem_biUnion m yr
    have a := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.2 fun e : 𝔰 = ⊥ => z0 (e.le (m.1.2 (Ideal.mem_span_singleton_self z))))
    exact absurd (((add_le_add (le_add_self.trans a) le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime l)).trans
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ r)) (by decide)
  exact l.trans (m.2 ⟨q, h 𝔮 q ne⟩ ((le_maximalIdeal q.ne_top).trans l))

open MvPowerSeries in
theorem eq_zero_of_stable [IsDomain O] [CharZero O] {n} {s : Set (PS n O)} (st : ∀ x ∈ s, ∀ i, CompatibilityTheory.MvPowerSeries.pderiv O i x ∈ s) (c : ∀ x ∈ s, constantCoeff x = 0)
    {x} (m : x ∈ s) : x = 0 := by
  ext d
  obtain ⟨d, rfl⟩ := Multiset.toFinsupp.surjective d
  induction d using Multiset.induction generalizing x with
  | empty => simpa using c x m
  | cons i d ih =>
    rw [← Multiset.singleton_add, add_comm, map_add, Multiset.toFinsupp_singleton]
    simpa [coeff_pderiv, Nat.cast_add_one_ne_zero] using ih (st x m i)

variable (p : ℕ) [Fact p.Prime] [IsScal p O]
include p

theorem Res.noether [IsCNL R] [IsDomain R] [CharZero R] (h : Res O R) :
    ∃ (n : ℕ) (f : PS n O →ₐ[O] R), f.toRingHom.Finite ∧ Injective f ∧ ∀ i, f (.X i) ∈ maximalIdeal R := by
  have := h.loc
  have hle := map_maximalIdeal_le (algebraMap O R)
  obtain ⟨n, x, hd, hx, hr⟩ := exists_system_of_parameters hle
  obtain ⟨f, hX⟩ := exists_eval (R := O) _ x hx
  have hC : f.toRingHom.comp MvPowerSeries.C = algebraMap O R := RingHom.ext f.commutes
  have hf : f.toRingHom.Finite := by
    refine finite_of_radical (maximalIdeal _) _ ?_ (h.surj.forall.2 fun a => ⟨algebraMap O _ a, by simp⟩)
    rw [(maximalIdeal_mvPowerSeries (σ := Fin n) (R := O)).trans (comap_constantCoeff _), Ideal.map_sup, map_span_range, Ideal.map_map, hC]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX]
    exact le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (sup_le hle (span_range_le.2 hx))) hr
  refine ⟨n, f, hf, (injective_iff_map_eq_zero f).2 fun a ha => by_contra fun h => ?_, by simpa only [hX]⟩
  have h0 := (add_le_add (hd.ge.trans (dim_quot_anti ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.le_radical
    (Ideal.mem_map_of_mem (algebraMap O R) IsScal.p_mem))))) le_rfl).trans
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero (by simpa using NeZero.ne p)))
  have h1 := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (RingHom.ker f.toRingHom)) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero h) (Ideal.Quotient.eq_zero_iff_mem.2 ha)
  have h2 := ringKrullDim_le_of_isIntegral f.toRingHom.kerLift (.tower_top (Ideal.Quotient.mk _) _ hf.to_isIntegral)
  have := (add_le_add (h0.trans h2) le_rfl).trans h1
  rw [ringKrullDim_mvPowerSeries, IsDiscreteValuationRing.ringKrullDim_eq_one, Fintype.card_fin] at this
  norm_cast at this; omega

theorem Res.normal [IsLocalRing R] [AnalyticLocalRing O R] (h : Res O R) [IsDomain Q] [CharZero Q] (φ : R →+* Q) [IsCNL (R ⧸ RingHom.ker φ)] {l}
    (hl : Fn φ (RingHom.ker φ) l) : ∃ u ≠ 0, ∃ d, Der φ d ∧ (∀ a, d (algebraMap O R a) = 0) ∧ ∀ x, φ x = 0 → d x = u * l x := by
  have := RingHom.ker_isPrime φ
  have := φ.kerLift.charZero
  obtain ⟨n, f, fin, inj, m⟩ := (h.map _ (Ideal.Quotient.mkₐ_surjective O (RingHom.ker φ))).noether p
  choose x hx using fun i => Ideal.Quotient.mk_surjective (f (.X i))
  obtain ⟨j, hj⟩ : ∃ j : PS n O →ₐ[O] R, ∀ i, j (.X i) = x i := by
    obtain ⟨j, hj⟩ := AnalyticLocalRing.ex (O := O) x fun i u => m i (hx i ▸ u.map _)
    obtain ⟨e, he⟩ := Ser.exists_equiv (O := O) (σ := Fin n)
    exact ⟨j.comp e.symm, by simpa [← he]⟩
  obtain rfl : f = (Ideal.Quotient.mkₐ O _).comp j := SerAux.alg_ext _ m (by simp [hj, hx])
  obtain ⟨u, hu, d, hd, a, b⟩ := ext_of_finite j.toRingHom φ _ Ideal.Quotient.mk_surjective Ideal.mk_ker.le fin _ l .zero hl fun a z => by
    rw [(map_eq_zero_iff _ inj).1 (Ideal.Quotient.eq_zero_iff_mem.2 z), map_zero, hl.ker.zero_mem.2]
  exact ⟨u, hu, d, hd, fun c => by simpa using a (algebraMap O _ c), b⟩

theorem rel_const [IsDomain B] {n} (f : PS n O →ₐ[O] B) (inj : Injective f) {k} (x : Fin k → B)
    (H : ∀ m, ∃ u ≠ 0, ∃ d, Der (.id B) d ∧ (∀ a, d (f a) = u * f (CompatibilityTheory.MvPowerSeries.pderiv O m a)) ∧ ∀ i, d (x i) = 0)
    (ind : LinearIndependent O x) (c : Fin k → PS n O) (z : ∑ i, f (c i) * x i = 0) : ∀ i, c i = 0 := by
  induction k with
  | zero => exact fun i => i.elim0
  | succ k ih =>
  let N : Set (Fin (k + 1) → PS n O) := {c | ∑ i, f (c i) * x i = 0}
  replace ih (c) (z : c ∈ N) (o : c 0 = 0) : ∀ i, c i = 0 :=
    Fin.cases o (ih (x ·.succ) (fun m => let ⟨u, h, d, a, b, e⟩ := H m; ⟨u, h, d, a, b, fun _ => e _⟩) (ind.comp _ (Fin.succ_injective _)) (c ·.succ)
      (by simpa [N, Fin.sum_univ_succ, o] using z))
  have st (a b : O) (i) (h : ∀ c ∈ N, (a • c i - b • c 0).constantCoeff = 0) {c} (z : c ∈ N) : a • c i = b • c 0 := by
    refine sub_eq_zero.1 (eq_zero_of_stable (s := (fun c => a • c i - b • c 0) '' N) ?_ (Set.forall_mem_image.2 h) ⟨c, z, rfl⟩)
    rintro _ ⟨c, z : _ = _, rfl⟩ m
    obtain ⟨u, hu, d, hd, e, o⟩ := H m
    exact ⟨fun i => CompatibilityTheory.MvPowerSeries.pderiv O m (c i), mul_left_cancel₀ hu (by
      simpa [hd.sum, hd.mul, e, o, der_zero hd, Finset.mul_sum, mul_comm (x _), mul_assoc] using congrArg d z), by simp⟩
  suffices h : ∀ c ∈ N, (c 0).constantCoeff = 0 from ih c z (by simpa using st 1 0 0 (by simpa using h) z)
  intro c (z : _ = _)
  have e (i) := st (c 0).constantCoeff (c i).constantCoeff i (fun g (w : _ = _) => by
    simpa [mul_comm] using congrArg MvPowerSeries.constantCoeff (ih (fun i => c 0 * g i - g 0 * c i)
      (by simp [N, sub_mul, mul_assoc, ← Finset.mul_sum, z, w]) (by ring) i)) z
  by_cases o : f (c 0) = 0
  · rw [(map_eq_zero_iff f inj).1 o, map_zero]
  refine Fintype.linearIndependent_iff.1 ind (fun i => (c i).constantCoeff) (mul_left_cancel₀ o ?_) 0
  rw [mul_zero, ← smul_zero (A := B) (c 0).constantCoeff, ← z, Finset.mul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← smul_mul_assoc, ← map_smul, e]; simp

theorem Res.algebraic [IsCNL R] [IsDomain R] [CharZero R] (h : Res O R) (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra O K]
    [IsScalarTower O R K] {a b : R} (H : ∀ d, Der (.id R) d → (∀ a, d (algebraMap O R a) = 0) → b * d a = a * d b) :
    IsAlgebraic O (algebraMap R K a / algebraMap R K b) := by
  by_cases b0 : algebraMap R K b = 0
  · rw [b0, div_zero]; exact isAlgebraic_zero
  have e := div_mul_cancel₀ (algebraMap R K a) b0
  generalize algebraMap R K a / algebraMap R K b = x at e
  obtain ⟨n, f, fin, inj, -⟩ := h.noether p
  obtain ⟨F, ne, z⟩ : ∃ F ≠ 0, Polynomial.eval₂ ((algebraMap R K).comp f.toRingHom) x F = 0 := by
    algebraize [f.toRingHom, (algebraMap R K).comp f.toRingHom]
    have : IsScalarTower (PS n O) R K := .of_algebraMap_eq' rfl
    exact ((IsLocalization.isAlgebraic K (nonZeroDivisors R)).1 x).restrictScalars (PS n O)
  by_contra tr
  have li : LinearIndependent O fun i : ℕ => x ^ i := by
    simpa [comp_def] using (Polynomial.basisMonomials O).linearIndependent.map_injOn (Polynomial.aeval x).toLinearMap (transcendental_iff_injective.1 tr).injOn
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range] at z
  refine Polynomial.leadingCoeff_ne_zero.2 ne (rel_const p ((IsScalarTower.toAlgHom O R K).comp f) ((IsFractionRing.injective R K).comp inj) _ (fun m => ?_)
    (li.comp _ Fin.val_injective) (fun i => F.coeff i) z (.last _))
  obtain ⟨u, hu, d, hd, q, -⟩ := ext_of_finite f.toRingHom (.id R) (.id R) surjective_id le_rfl fin _ (fun _ => 0)
    (der_of (CompatibilityTheory.MvPowerSeries.pderiv O m) _) ⟨by simp, by simp, by simp⟩ fun a z => by simp [(map_eq_zero_iff f inj).1 z]
  replace q : ∀ a, d (f a) = u * f (CompatibilityTheory.MvPowerSeries.pderiv O m a) := q
  obtain ⟨D, hD, r⟩ := Der.loc (nonZeroDivisors R) (.id K) (δ := fun r => algebraMap R K (d r)) ⟨by simp [hd.add], by simp [hd.mul]⟩
  have o : D x = 0 := by
    have := congrArg (algebraMap R K) (H d hd fun a => by rw [← f.commutes, q]; simp)
    simp only [map_mul, ← r, ← e, hD.mul, RingHom.id_apply] at this
    apply mul_left_cancel₀ (mul_ne_zero b0 b0); linear_combination this
  have pw (i : ℕ) : D (x ^ i) = 0 := by
    induction i with
    | zero => rw [pow_zero, der_one hD]
    | succ i ih => simp [pow_succ, hD.mul, o, ih]
  exact ⟨algebraMap R K u, by simpa, D, hD, by simp [r, q], fun i => pw i⟩

omit [Algebra O R] in
theorem inj_scal [IsDomain B] [CharZero B] : Injective (algebraMap O B) := (RingHom.injective_iff_ker_eq_bot _).2 <| by_contra fun h =>
  NeZero.ne p (by simpa using (eq_maximalIdeal ((RingHom.ker_isPrime _).isMaximal h)).ge (IsScal.p_mem (O := O)))

theorem Res.exists_point [IsCNL R] [IsDomain R] [CharZero R] (h : Res O R) {z : R} (z0 : z ≠ 0) : ∃ (K : Type) (_ : Field K) (_ : Algebra O K)
    (ψ : R →ₐ[O] K), IsAlgClosed K ∧ CharZero K ∧ Algebra.IsAlgebraic O K ∧ ψ z ≠ 0 := by
  obtain ⟨C, _, _, _, f, s, ne, H⟩ : ∃ (C : Type) (_ : CommRing C) (_ : Algebra O C) (_ : IsDomain C) (f : R →ₐ[O] C), Surjective f ∧ f (p * z) ≠ 0 ∧
      ∀ 𝔮 : Ideal C, 𝔮.IsPrime → 𝔮 ≠ ⊥ → f (p * z) ∈ 𝔮 := by
    obtain ⟨P, ⟨_, m⟩, max⟩ := exists_maximal_of_wellFoundedGT (fun P : Ideal R => P.IsPrime ∧ p * z ∉ P) ⟨⊥, inferInstance, by simp [z0, NeZero.ne p]⟩
    exact ⟨R ⧸ P, _, _, inferInstance, _, Ideal.Quotient.mkₐ_surjective O P, mt Ideal.Quotient.eq_zero_iff_mem.1 m, fun 𝔮 q ne => by_contra fun n =>
      ne (eq_bot_iff.2 (Ideal.Quotient.mk_surjective.forall.2 fun x m => Ideal.Quotient.eq_zero_iff_mem.2
        (max ⟨q.comap (Ideal.Quotient.mk P), n⟩ (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)) m)))⟩
  have := isCNL_of_surjective_of_nontrivial f.toRingHom s
  replace h := h.map f s
  have := h.loc
  obtain ⟨p0, z0⟩ : algebraMap O C p ≠ 0 ∧ f z ≠ 0 := by simpa using ne
  have : Module.Finite O C := RingHom.finite_algebraMap.1 <| finite_of_radical (maximalIdeal O) _
    (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (map_maximalIdeal_le _)) (by
      rw [Ideal.radical_eq_sInf]
      exact le_sInf fun 𝔮 ⟨l, _⟩ => max_le ne H 𝔮 fun e => p0 (e.le (l (Ideal.mem_map_of_mem _ IsScal.p_mem))))) h.surj
  have : CharZero C := charZero_of_injective_algebraMap (R := O) ((RingHom.injective_iff_ker_eq_bot _).2 <| by_contra fun h =>
    p0 ((eq_maximalIdeal ((RingHom.ker_isPrime _).isMaximal h)).ge (IsScal.p_mem (O := O))))
  have := IsLocalization.isAlgebraic (FractionRing C) (nonZeroDivisors C)
  have := Algebra.IsAlgebraic.trans O C (FractionRing C)
  exact ⟨AlgebraicClosure (FractionRing C), _, _, (IsScalarTower.toAlgHom O (FractionRing C) _).comp ((IsScalarTower.toAlgHom O C _).comp f),
    inferInstance, inferInstance, .trans O (FractionRing C) _, by simpa⟩

end ArtinAllFields.EF.VerticalConstants
