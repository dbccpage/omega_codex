import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity.QuasiRegularFrame
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
namespace ArtinAllFields.EisensteinContinuation₃.RegAux
variable {B X ι : Type} [CommRing B] [CommRing X] {φ : B →+* X} {𝔪 N : Ideal X} {𝔤 I : Ideal B}
  {x y : X} {n : ℕ}

def InMod (φ : B →+* X) (N : Ideal X) (𝔤 I : Ideal B) (x : X) : Prop :=
  ∃ s ∉ 𝔤, ∃ r ∈ I, φ s * x - φ r ∈ N

variable [hg : 𝔤.IsPrime]

theorem InMod.of_mem (h : x ∈ N) : InMod φ N 𝔤 I x := ⟨1, hg.one_notMem, 0, zero_mem _, by simpa⟩

theorem InMod.map {b : B} (h : b ∈ I) : InMod φ N 𝔤 I (φ b) := ⟨1, hg.one_notMem, b, h, by simp⟩

theorem InMod.add (h : InMod φ N 𝔤 I x) (h' : InMod φ N 𝔤 I y) : InMod φ N 𝔤 I (x + y) := by
  obtain ⟨s, hs, r, hr, e⟩ := h
  obtain ⟨s', hs', r', hr', e'⟩ := h'
  refine ⟨s * s', hg.mul_notMem hs hs', s' * r + s * r',
    add_mem (I.mul_mem_left _ hr) (I.mul_mem_left _ hr'), ?_⟩
  convert add_mem (N.mul_mem_left (φ s') e) (N.mul_mem_left (φ s) e') using 1
  simp only [map_add, map_mul]; ring

theorem InMod.sum {κ : Type} {s : Finset κ} {f : κ → X} (h : ∀ k ∈ s, InMod φ N 𝔤 I (f k)) :
    InMod φ N 𝔤 I (∑ k ∈ s, f k) :=
  Finset.sum_induction _ _ (fun _ _ => .add) (.of_mem (zero_mem _)) h

theorem InMod.of_congr (h : InMod φ N 𝔤 I y) {t : B} (ht : t ∉ 𝔤) (e : φ t * x - y ∈ N) :
    InMod φ N 𝔤 I x := by
  obtain ⟨s, hs, r, hr, e'⟩ := h
  refine ⟨s * t, hg.mul_notMem hs ht, r, hr, ?_⟩
  convert add_mem (N.mul_mem_left (φ s) e) e' using 1
  simp only [map_mul]; ring

variable (φ N 𝔤) in
def regMod : Subring X where
  carrier := {x | ∃ s ∉ 𝔤, ∃ r, φ s * x - φ r ∈ N}
  zero_mem' := ⟨1, hg.one_notMem, 0, by simp⟩
  one_mem' := ⟨1, hg.one_notMem, 1, by simp⟩
  neg_mem' := fun ⟨s, hs, r, e⟩ => ⟨s, hs, -r, by convert N.neg_mem e using 1; rw [map_neg]; ring⟩
  add_mem' := fun ⟨s, hs, r, e⟩ ⟨s', hs', r', e'⟩ => ⟨s * s', hg.mul_notMem hs hs', s' * r + s * r', by
    convert add_mem (N.mul_mem_left (φ s') e) (N.mul_mem_left (φ s) e') using 1
    simp only [map_add, map_mul]; ring⟩
  mul_mem' {x y} := fun ⟨s, hs, r, e⟩ ⟨s', hs', r', e'⟩ => ⟨s * s', hg.mul_notMem hs hs', r * r', by
    convert add_mem (N.mul_mem_left (φ s' * y) e) (N.mul_mem_left (φ r) e') using 1
    simp only [map_mul]; ring⟩

theorem map_mem_regMod (b : B) : φ b ∈ regMod φ N 𝔤 := ⟨1, hg.one_notMem, b, by simp⟩

theorem regMod_of_congr (h : y ∈ regMod φ N 𝔤) {t : B} (ht : t ∉ 𝔤) (e : φ t * x - y ∈ N) :
    x ∈ regMod φ N 𝔤 := by
  obtain ⟨s, hs, r, e'⟩ := h
  obtain ⟨s, hs, r, -, e⟩ := InMod.of_congr (I := ⊤) ⟨s, hs, r, trivial, e'⟩ ht e
  exact ⟨s, hs, r, e⟩

theorem regMod_mul (h : x ∈ regMod φ (𝔪 ^ n) 𝔤) (h' : y ∈ regMod φ (𝔪 ^ n) 𝔤) (hx : x ∈ 𝔪)
    (hy : y ∈ 𝔪) : x * y ∈ regMod φ (𝔪 ^ (n + 1)) 𝔤 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, hg.one_notMem, 0, by simpa using 𝔪.mul_mem_left x hy⟩
  obtain ⟨s, hs, r, e⟩ := h
  obtain ⟨s', hs', r', e'⟩ := h'
  have hr := (𝔪.sub_mem_iff_right (𝔪.mul_mem_left _ hx)).1 (Ideal.pow_le_self hn e)
  refine ⟨s * s', hg.mul_notMem hs hs', r * r', ?_⟩
  rw [pow_succ]
  convert add_mem (Ideal.mul_mem_mul e (𝔪.mul_mem_left (φ s') hy)) (Ideal.mul_mem_mul e' hr) using 1
  simp only [map_mul]; ring

section
variable [Fintype ι] {τ : ι → B} (frame : IsFrame (φ ∘ τ))
include frame

omit hg in
theorem mem_pow_of_map (comap : (ideal (φ ∘ τ)).comap φ = ideal τ) {b : B}
    (h : φ b ∈ ideal (φ ∘ τ) ^ n) : b ∈ ideal τ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, rfl⟩ := exists_form (ih (Ideal.pow_le_pow_right n.le_succ h))
    simp only [map_sum, map_mul, map_mon] at h
    exact sum_mem fun d hd => mul_mon_mem (comap.le (Ideal.mem_comap.2 (coeff_mem frame le_rfl h hd))) hd

variable (smooth : ∀ b, φ b ∈ ideal (φ ∘ τ) → InAt φ (ideal (φ ∘ τ)) 𝔤 (ideal τ) (φ b))
include smooth

theorem exists_initial (h : x ∈ regMod φ (ideal (φ ∘ τ) ^ (n + 1)) 𝔤) (hx : x ∈ ideal (φ ∘ τ) ^ n) :
    ∃ s ∉ 𝔤, ∃ c : (ι → ℕ) → B,
      φ s * x - ∑ d ∈ deg ι n, φ (c d) * mon (φ ∘ τ) d ∈ ideal (φ ∘ τ) ^ (n + 1) := by
  have key (k) (hk : k ≤ n) : InMod φ (ideal (φ ∘ τ) ^ (n + 1)) 𝔤 (ideal τ ^ k) x := by
    induction k with
    | zero => obtain ⟨s, hs, r, e⟩ := h; exact ⟨s, hs, r, by simp, e⟩
    | succ k ih =>
      obtain ⟨s, hs, r, hr, e⟩ := ih (by omega)
      refine .of_congr ?_ hs e
      have m := (Submodule.sub_mem_iff_right _ (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hk hx))).1
        (Ideal.pow_le_pow_right (by omega) e)
      obtain ⟨c, rfl⟩ := exists_form hr
      simp only [map_sum, map_mul, map_mon] at m ⊢
      refine .sum fun d hd => ?_
      obtain ⟨t, ht, a, ha, e⟩ := smooth _ (coeff_mem frame le_rfl m hd) (n + 1)
      refine ⟨t, ht, _, mul_mon_mem ha hd, ?_⟩
      convert Ideal.mul_mem_left _ (mon (φ ∘ τ) d) e using 1
      rw [map_mul, map_mon]; ring
  obtain ⟨s, hs, r, hr, e⟩ := key n le_rfl
  obtain ⟨c, rfl⟩ := exists_form hr
  exact ⟨s, hs, c, by simpa only [map_sum, map_mul, map_mon] using e⟩

theorem strict (h : RegAt φ (ideal (φ ∘ τ)) 𝔤 x) (M : Set (ι → ℕ)) (mem : x ∈ (mons τ M).map φ) (n : ℕ) :
    InMod φ (ideal (φ ∘ τ) ^ n) 𝔤 (mons τ M) x := by
  induction n with
  | zero => exact .of_mem (by simp)
  | succ n ih =>
    obtain ⟨s, hs, r, hr, e⟩ := ih
    suffices InMod φ (ideal (φ ∘ τ) ^ (n + 1)) 𝔤 (mons τ M) (φ s * x - φ r) from
      (this.add (.map hr)).of_congr hs (by simp)
    obtain ⟨t, ht, c, e⟩ := exists_initial frame smooth
      (Subring.sub_mem _ (Subring.mul_mem _ (map_mem_regMod s) (h _)) (map_mem_regMod r)) e
    refine .of_congr (.sum fun d hd => ?_) ht e
    by_cases hM : ∃ e ∈ M, e ≤ d
    · obtain ⟨e, he, le⟩ := hM
      rw [← map_mon, ← map_mul]
      exact .map (Ideal.mul_mem_left _ _ (mon_mem he le))
    have le : (mons τ M).map φ ≤ mons (φ ∘ τ) {e | ¬ e ≤ d} :=
      Ideal.map_le_of_le_comap (mons_le_of_mon_mem fun e he => by
        rw [Ideal.mem_comap, map_mon]; exact mon_mem (e := e) (fun le => hM ⟨e, he, le⟩) le_rfl)
    refine .of_mem (mul_mon_mem (colon frame (term_mem (c := fun d => φ (c d)) Function.injective_id
      (fun _ => mem_deg.1) hd ?_)) hd)
    exact (Submodule.sub_mem_iff_right _ (le (Ideal.mul_mem_left _ _
      (sub_mem (Ideal.mul_mem_left _ _ mem) (Ideal.mem_map_of_mem _ hr))))).1
      (ideal_pow_le_mons ((mem_deg.1 hd).trans_lt n.lt_succ_self) e)

end

theorem hartogs [IsNoetherianRing B] [IsDomain B] [IsIntegrallyClosed B] {a b : B} (ha : a ≠ 0)
    (h : ∀ P ≤ 𝔤, P.IsPrime → P.height = 1 → ∃ s ∉ P, a ∣ s * b) : ∃ s ∉ 𝔤, a ∣ s * b := by
  let f := LinearMap.toSpanSingleton B (B ⧸ Ideal.span {a}) (Ideal.Quotient.mk _ b)
  have hf (s) : s ∈ LinearMap.ker f ↔ a ∣ s * b := Ideal.Quotient.eq_zero_iff_dvd a (s * b)
  by_contra no
  obtain ⟨P, hP, le⟩ := Ideal.exists_minimalPrimes_le (I := LinearMap.ker f) (J := 𝔤)
    fun s hs => by_contra fun n => no ⟨s, n, (hf s).1 hs⟩
  have : P ∈ associatedPrimes B (B ⧸ LinearMap.ker f) :=
    Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes _ _
      (by rwa [Ideal.annihilator_quotient])
  obtain ⟨s, hs, e⟩ := h P le hP.1.1 (ArtinSoluble.CA.height_of_isAssociatedPrime ha
    (associatedPrimes.subset_of_injective
      (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ f le_rfl le_rfl)) this))
  exact hs (hP.1.2 ((hf s).2 e))

theorem hartogs_quotient [IsNoetherianRing B] [I.IsPrime] [IsIntegrallyClosed (B ⧸ I)] {a b : B}
    (ha : a ∉ I) (h : ∀ P : Ideal B, P.IsPrime → I ≤ P → P ≤ 𝔤 →
      (P.map (Ideal.Quotient.mk I)).height ≤ 1 → ∃ s ∉ P, ∃ r, s * b - a * r ∈ I) :
    ∃ s ∉ 𝔤, ∃ r, s * b - a * r ∈ I := by
  by_cases le : I ≤ 𝔤
  swap
  · obtain ⟨s, hs, n⟩ := SetLike.not_le_iff_exists.1 le
    exact ⟨s, n, 0, by simpa using I.mul_mem_right b hs⟩
  have : (𝔤.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa)
  obtain ⟨s, hs, r, e⟩ := hartogs (𝔤 := 𝔤.map (Ideal.Quotient.mk I)) (b := Ideal.Quotient.mk I b)
    (Ideal.Quotient.eq_zero_iff_mem.not.2 ha) fun P hP _ ht => by
      obtain ⟨s, hs, r, e⟩ := h (P.comap (Ideal.Quotient.mk I)) inferInstance
        (fun x hx => by simp [Ideal.Quotient.eq_zero_iff_mem.2 hx])
        (fun x hx => (Ideal.mem_quotient_iff_mem le).1 (hP hx))
        (by rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective, ht])
      exact ⟨_, hs, Ideal.Quotient.mk I r, Ideal.Quotient.eq.2 e⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨s, fun m => hs (Ideal.mem_map_of_mem _ m), r, Ideal.Quotient.eq.1 e⟩

end ArtinAllFields.EisensteinContinuation₃.RegAux
