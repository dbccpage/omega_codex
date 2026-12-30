import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Frames
import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
namespace ArtinAllFields.EisensteinContinuation₃.Glue
open IsLocalRing RegAux ArtinSoluble.CA
variable {B X R ι : Type} [CommRing B] [CommRing X] [CommRing R] [Fintype ι]

structure Over (φ : B →+* X) (τ : ι → B) (I : Ideal B) : Prop where
  frame : IsFrame (φ ∘ τ)
  comap : (ideal (φ ∘ τ)).comap φ = I
  gen : ∀ b ∈ I, ∃ r ∈ ideal τ, φ b = φ r

variable {φ : B →+* X} {τ : ι → B} {I z : Ideal B} {x y : X}

omit [Fintype ι] in
theorem Over.smooth (o : Over φ τ I) [h : z.IsPrime] (b : B) (hb : φ b ∈ ideal (φ ∘ τ)) :
    InAt φ (ideal (φ ∘ τ)) z (ideal τ) (φ b) := fun _ =>
  let ⟨r, hr, e⟩ := o.gen b (o.comap.le hb); ⟨1, h.one_notMem, r, hr, by simp [e]⟩

theorem Over.regAt [IsNoetherianRing B] (o : Over φ τ I) [IsIntegrallyClosed (B ⧸ I)] [z.IsPrime] (le : I ≤ z)
    (h : ∀ y : Ideal B, y.IsPrime → I ≤ y → y ≤ z → (y.map (Ideal.Quotient.mk I)).height ≤ 1 → RegAt φ (ideal (φ ∘ τ)) y x) :
    RegAt φ (ideal (φ ∘ τ)) z x := by
  have prime : I.IsPrime := o.comap ▸ o.frame.prime.comap φ
  have one : (1 : B) ∉ z := Ideal.IsPrime.one_notMem inferInstance
  intro n
  induction n with
  | zero => exact ⟨1, one, 0, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, r, e⟩ := ih
    refine regMod_of_congr (Subring.add_mem _ (x := φ s * x - φ r) ?_ (map_mem_regMod r)) hs (by simp)
    have ex (𝔤 : Ideal B) (hg : 𝔤.IsPrime) a l c := exists_initial (𝔤 := 𝔤) o.frame o.smooth
      (Subring.sub_mem _ (Subring.mul_mem _ (map_mem_regMod s) (h 𝔤 hg a l c _)) (map_mem_regMod r)) e
    generalize φ s * x - φ r = y at ex ⊢
    obtain ⟨a, ha, c, e⟩ := ex _ prime le_rfl le (by simp)
    obtain ⟨t, ht, r, hr, e⟩ : InMod φ (ideal (φ ∘ τ) ^ (n + 1)) z (Ideal.span {a}) (φ a * y) := by
      refine .of_congr (.sum fun d hd => ?_) one (by rw [map_one, one_mul]; exact e)
      obtain ⟨t, ht, r, m⟩ := hartogs_quotient (𝔤 := z) (b := c d) ha fun 𝔤 hg h1 h2 h3 => by
        obtain ⟨t, ht, c', e'⟩ := ex 𝔤 hg h1 h2 h3
        refine ⟨t, ht, c' d, o.comap.le (coeff_mem o.frame le_rfl (c := fun d => φ (t * c d - a * c' d)) ?_ hd)⟩
        convert sub_mem (Ideal.mul_mem_left _ (φ a) e') (Ideal.mul_mem_left _ (φ t) e) using 1
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; ring
      refine ⟨t, ht, a * (r * mon τ d), Ideal.mem_span_singleton.2 (dvd_mul_right _ _), ?_⟩
      convert mul_mon_mem (Ideal.mem_comap.1 (o.comap.ge m)) hd using 1
      simp only [map_sub, map_mul, map_mon]; ring
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hr
    exact ⟨t, ht, r, primary o.frame (y := φ a) (fun m => ha (o.comap.le m)) (by convert e using 1; rw [map_mul]; ring)⟩

theorem Over.glue [IsCNL B] [IsNoetherianRing X] [IsLocalRing X] (o : Over φ τ I) [IsIntegrallyClosed (B ⧸ I)]
    (h : ∀ z : Ideal B, z.IsPrime → I ≤ z → (z.map (Ideal.Quotient.mk I)).height ≤ 1 → RegAt φ (ideal (φ ∘ τ)) z x) :
    ∃ b, φ b = x :=
  ((regAt_iff_inAt.1 (o.regAt (le_maximalIdeal (o.comap ▸ (o.frame.prime.comap φ).ne_top)) fun y a c _ => h y a c)).exists_eq
    (Ideal.iInf_pow_eq_bot_of_isLocalRing _ o.frame.prime.ne_top)).imp fun _ => And.right

theorem primary_facet (h : ∀ s, (I ⊔ Ideal.span (τ '' s)).IsPrime ∧ ∀ i ∉ s, τ i ∉ I ⊔ Ideal.span (τ '' s)) (o : ι) {K : Ideal B}
    (hK : K = I ⊔ .span {τ o}) {s : B} (hs : s ∉ K ⊔ ideal τ) {x : B ⧸ K} {k : ℕ}
    (m : Ideal.Quotient.mk K s * x ∈ (ideal τ).map (Ideal.Quotient.mk K) ^ k) : x ∈ (ideal τ).map (Ideal.Quotient.mk K) ^ k := by
  classical
  let σ (i : {i // i ≠ o}) := Ideal.Quotient.mk K (τ i)
  have key (T) (a : B) : Ideal.Quotient.mk K a ∈ Ideal.span (σ '' T) ↔ a ∈ I ⊔ Ideal.span (τ '' insert o (Subtype.val '' T)) := by
    rw [Set.image_insert_eq, Ideal.span_insert, ← sup_assoc, ← hK, ← Ideal.comap_map_quotientMk, Ideal.map_span, Set.image_image, Set.image_image]; rfl
  have all : insert o (Subtype.val '' (.univ : Set {i // i ≠ o})) = .univ := by ext; simp [em]
  have sup : K ⊔ ideal τ = I ⊔ Ideal.span (τ '' .univ) := by
    rw [hK, sup_assoc, Set.image_univ]; exact congrArg _ (sup_eq_right.2 (Ideal.span_mono (by simp)))
  have e : (ideal τ).map (Ideal.Quotient.mk K) = ideal σ := Ideal.ext (Ideal.Quotient.mk_surjective.forall.2 fun a => by
    rw [← Ideal.mem_comap, Ideal.comap_map_quotientMk, sup, ← all, ← key, Set.image_univ])
  rw [← Ideal.comap_map_quotientMk] at hs
  have : (K ⊔ ideal τ).IsPrime := sup ▸ (h _).1
  have pr := Ideal.isPrime_map_quotientMk_of_isPrime (le_sup_left : K ≤ K ⊔ ideal τ)
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq] at pr
  rw [e] at m hs pr ⊢
  refine primary (isFrame_of_regular pr fun T i hi => Ideal.Quotient.mk_surjective.forall.2 fun a ha => ?_) hs m
  exact (key _ _).2 (((h _).1.mem_or_mem ((key T (τ i * a)).1 ha)).resolve_left ((h _).2 _ (by simp [i.2, hi])))

theorem Over.glue_mod [IsCNL B] [IsNoetherianRing X] [IsLocalRing X] {n : ℕ} {π : B} {τ : Fin n → B}
    (o : Over φ (Matrix.vecCons π τ) I) [IsIntegrallyClosed (B ⧸ I)]
    (h : ∀ z : Ideal B, z.IsPrime → I ≤ z → (z.map (Ideal.Quotient.mk I)).height ≤ 1 →
      ∃ y, φ π ∣ y - x ∧ RegAt φ (ideal (φ ∘ Matrix.vecCons π τ)) z y) : ∃ b, φ π ∣ x - φ b := by
  let q := Ideal.Quotient.mk (Ideal.span {φ π})
  have q0 : q (φ π) = 0 := Ideal.Quotient.mk_singleton_self _
  have le : Ideal.span {φ π} ≤ ideal (φ ∘ Matrix.vecCons π τ) := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span ⟨0, rfl⟩)
  have : Nontrivial (X ⧸ Ideal.span {φ π}) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top o.frame.prime.ne_top le)
  have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have m : (ideal (φ ∘ Matrix.vecCons π τ)).map q = ideal (q.comp φ ∘ τ) := by
    rw [← map_ideal, Ideal.map_map, Box.ideal_cons, Ideal.map_sup, map_ideal, Ideal.map_span, Set.image_singleton, RingHom.comp_apply, q0]
    simp
  have o' : Over (q.comp φ) τ I := by
    refine ⟨Box.frame_quot o.frame (Fin.succ_injective n) q Ideal.Quotient.mk_surjective (by simp [q]), ?_, fun b hb => ?_⟩
    · rw [← m, ← Ideal.comap_comap, Ideal.comap_map_quotientMk, sup_eq_right.2 le, o.comap]
    · obtain ⟨r, hr, e⟩ := o.gen b hb
      rw [Box.ideal_cons, Ideal.mem_span_singleton_sup] at hr
      obtain ⟨a, r, hr, rfl⟩ := hr
      exact ⟨r, hr, by simp [e, q0]⟩
  obtain ⟨b, e⟩ := o'.glue (x := q x) fun z a b c => by
    obtain ⟨y, d, r⟩ := h z a b c
    rw [← show q y = q x from Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 d)]
    exact r.map (.id B) q (fun _ => rfl) (Ideal.map_le_iff_le_comap.1 m.le) le_rfl
  exact ⟨b, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e.symm)⟩

theorem mem_minimalPrimes [IsNoetherianRing B] [I.IsPrime] [z.IsPrime] {s : B} (hs : s ∉ I) (mem : s ∈ z) (le : I ≤ z)
    (h : (z.map (Ideal.Quotient.mk I)).height ≤ 1) :
    z ∈ Ideal.comap (Ideal.Quotient.mk I) '' (Ideal.span {Ideal.Quotient.mk I s}).minimalPrimes := by
  have := Ideal.isPrime_map_quotientMk_of_isPrime le
  refine ⟨z.map (Ideal.Quotient.mk I), Ideal.mem_minimalPrimes_of_height_le
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ mem)) (h.trans ?_), by simpa using le⟩
  exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 hs))

def Flat (φ : B →+* X) (𝔪 : Ideal X) (I z : Ideal B) (q : B →+* R) (d : B → R) (x : X) : Prop :=
  ∀ k : ℕ, ∃ s ∉ z, ∃ r, φ s * x - φ r ∈ 𝔪 ^ k ∧ q s * d r - q r * d s ∈ I.map q ^ k

def Const (d : B → R) (K : Ideal B) : Prop := ∃ s : Set B, K = .span s ∧ ∀ a ∈ s, d a = 0

variable {𝔪 : Ideal X} {q : B →+* R} {d : B → R} {K K' : Ideal B}

theorem Flat.regAt (h : Flat φ 𝔪 I z q d x) : RegAt φ 𝔪 z x := fun k => let ⟨s, a, r, e, _⟩ := h k; ⟨s, a, r, e⟩

theorem Const.sup (h : Const d K) {t : B} (ht : d t = 0) : Const d (K ⊔ .span {t}) := by
  obtain ⟨s, rfl, h⟩ := h
  exact ⟨s ∪ {t}, (Ideal.span_union ..).symm, fun a ha => ha.elim (h a) fun e => e ▸ ht⟩

variable (hd : d ∈ Gal.Der q ∅)
include hd

theorem der_nat (n : ℕ) : d n = 0 := by
  induction n with
  | zero => simpa using hd.1 0 0
  | succ n ih => rw [Nat.cast_succ, hd.1, ih]; simpa using hd.2.1 1 1

theorem Const.pow (h : Const d K) (k : ℕ) : Const d (K ^ k) := by
  induction k with
  | zero => exact ⟨{1}, by simp, by simpa using der_nat hd 1⟩
  | succ k ih =>
    obtain ⟨s, e, h⟩ := h
    obtain ⟨s', e', h'⟩ := ih
    refine ⟨_, by rw [pow_succ, e', e, Ideal.span_mul_span'], ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp [hd.2.1, h b hb, h' a ha]

theorem Const.der_mem (h : Const d K) {a : B} (ha : a ∈ K) : d a ∈ K.map q := by
  obtain ⟨s, rfl, h⟩ := h
  induction ha using Submodule.span_induction with
  | mem a ha => simp [h a ha]
  | zero => simp [show d 0 = 0 by simpa using der_nat hd 0]
  | add a b _ _ x y => rw [hd.1]; exact add_mem x y
  | smul a b m x =>
    rw [smul_eq_mul, hd.2.1]; exact add_mem (Ideal.mul_mem_left _ _ x) (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ m))

variable [hz : z.IsPrime]

theorem Flat.sum (G : ι → B) (f : ι → X) (hG : ∀ i, d (G i) = 0) (h : ∀ i, Flat φ 𝔪 I z q d (f i)) :
    Flat φ 𝔪 I z q d (∑ i, φ (G i) * f i) := by
  refine Finset.sum_induction _ _ (fun x y a b k => ?_) (fun k => ?_) fun i _ k => ?_
  · obtain ⟨s, hs, r, e, w⟩ := a k
    obtain ⟨s', hs', r', e', w'⟩ := b k
    refine ⟨s * s', hz.mul_notMem hs hs', s' * r + s * r', ?_, ?_⟩
    · convert add_mem (Ideal.mul_mem_left _ (φ s') e) (Ideal.mul_mem_left _ (φ s) e') using 1
      simp only [map_add, map_mul]; ring
    · convert add_mem (Ideal.mul_mem_left _ (q s' ^ 2) w) (Ideal.mul_mem_left _ (q s ^ 2) w') using 1
      simp only [map_add, map_mul, hd.1, hd.2.1]; ring
  · exact ⟨1, hz.one_notMem, 0, by simp, by simp [show d 0 = 0 by simpa using der_nat hd 0]⟩
  · obtain ⟨s, hs, r, e, w⟩ := h i k
    refine ⟨s, hs, G i * r, ?_, ?_⟩
    · convert Ideal.mul_mem_left _ (φ (G i)) e using 1; rw [map_mul]; ring
    · convert Ideal.mul_mem_left _ (q (G i)) w using 1; rw [map_mul, hd.2.1, hG]; ring

theorem Flat.dvd [IsNoetherianRing R] {a π t : B} (h : Flat φ 𝔪 I z q d (φ a + φ π * y)) (reg : RegAt φ 𝔪 z y) (hI : Const d I)
    (hπ : d π = 0) (ht : d t = 0) (qt : q t = 0) (comap : ∀ k : ℕ, (𝔪 ^ k).comap φ = I ^ k ⊔ .span {t})
    [(I.map q).IsPrime] (le : (I.map q).comap q ≤ z) : ∃ s ∉ I.map q, q π ∣ s * d a := by
  let L := Localization.AtPrime (I.map q)
  suffices H : algebraMap R L (d a) ∈ (Ideal.span {q π}).map (algebraMap R L) by
    obtain ⟨s, hs, e⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (I.map q).primeCompl L _ _).1 H
    exact ⟨s, hs, Ideal.mem_span_singleton.1 e⟩
  refine mem_of_mem_sup_pow fun k => ?_
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, ← Ideal.map_sup,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (I.map q).primeCompl L]
  obtain ⟨s, hs, r, e, w⟩ := h k
  obtain ⟨s', hs', r', e'⟩ := reg k
  obtain ⟨u, rfl⟩ : ∃ u, r = s * a + u := ⟨r - s * a, by ring⟩
  have m : s' * u ∈ I ^ k ⊔ .span {t} ⊔ .span {π} := by
    rw [← comap, sup_comm, Ideal.mem_span_singleton_sup]
    refine ⟨s * r', s' * u - s * r' * π, ?_, by ring⟩
    rw [Ideal.mem_comap]
    convert sub_mem (Ideal.mul_mem_left _ (φ s * φ π) e') (Ideal.mul_mem_left _ (φ s') e) using 1
    simp only [map_add, map_sub, map_mul]; ring
  have eq : (I ^ k ⊔ .span {t} ⊔ .span {π}).map q = Ideal.span {q π} ⊔ I.map q ^ k := by
    simp [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, qt, sup_comm]
  have m₁ := eq.le (Ideal.mem_map_of_mem q m)
  have m₂ := eq.le ((((hI.pow hd k).sup ht).sup hπ).der_mem hd m)
  refine ⟨q ((s * s') ^ 2), fun x => hz.mul_notMem hs hs' (hz.mem_of_pow_mem 2 (le x)), ?_⟩
  convert add_mem (sub_mem (Ideal.mul_mem_left _ (q s' ^ 2) (Ideal.mem_sup_right w)) (Ideal.mul_mem_left _ (q s * q s') m₂))
    (Ideal.mul_mem_left _ (q s * d s' + q s' * d s) m₁) using 1
  simp only [map_add, map_mul, map_pow, hd.1, hd.2.1]; ring

end ArtinAllFields.EisensteinContinuation₃.Glue
