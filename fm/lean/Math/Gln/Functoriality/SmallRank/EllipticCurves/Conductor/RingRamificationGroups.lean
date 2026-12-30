import Mathlib
import Gln.ForMathlib.Compatibility.Statements
section
open Polynomial
noncomputable section
namespace TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup
variable {B : Type*} [CommRing B]

def InRamificationGroup (q : Ideal B) (i : ℕ) (σ : RingAut B) : Prop := ∀ z, σ z - z ∈ q ^ (i + 1)

theorem ram_mul {q : Ideal B} {i : ℕ} {σ τ : RingAut B} (a : InRamificationGroup q i σ) (b : InRamificationGroup q i τ) : InRamificationGroup q i (σ * τ) := fun z => by
  have := add_mem (a (τ z)) (b z)
  simpa using this

theorem ram_le {q : Ideal B} {i j : ℕ} {σ : RingAut B} (h : i ≤ j) (a : InRamificationGroup q j σ) : InRamificationGroup q i σ := fun z =>
  Ideal.pow_le_pow_right (by omega) (a z)

theorem ram_one (q : Ideal B) (i : ℕ) : InRamificationGroup q i 1 := fun z => by simp

theorem ram_inv {q : Ideal B} {i : ℕ} {σ : RingAut B} (a : InRamificationGroup q i σ) : InRamificationGroup q i σ⁻¹ := fun z => by
  have h := a (σ⁻¹ z)
  have e : σ (σ⁻¹ z) = z := by
    change (σ * σ⁻¹) z = z
    simp
  rw [e] at h
  have := neg_mem h
  simpa using this

theorem pow_stable {q : Ideal B} {σ : RingAut B} (h : ∀ y ∈ q, σ y ∈ q) (n : ℕ) {x : B} (hx : x ∈ q ^ n) : σ x ∈ q ^ n := by
  have h1 : q.map (σ : B →+* B) ≤ q := by
    rw [Ideal.map_le_iff_le_comap]
    exact h
  have h3 := Ideal.mem_map_of_mem (σ : B →+* B) hx
  rw [Ideal.map_pow] at h3
  exact Ideal.pow_right_mono h1 n h3

theorem ram_conj {q : Ideal B} {i : ℕ} {δ σ : RingAut B} (h : ∀ y ∈ q, δ y ∈ q) (a : InRamificationGroup q i σ) :
    InRamificationGroup q i (δ * σ * δ⁻¹) := fun z => by
  have e : δ (δ⁻¹ z) = z := by
    change (δ * δ⁻¹) z = z
    simp
  have h1 := pow_stable h _ (a (δ⁻¹ z))
  rw [map_sub, e] at h1
  exact h1

theorem ram_stable {q : Ideal B} {i : ℕ} {σ : RingAut B} (a : InRamificationGroup q i σ) (n : ℕ) {x : B} (hx : x ∈ q ^ n) : σ x ∈ q ^ n :=
  pow_stable (fun y hy => by
    have h2 : σ y - y ∈ q := Ideal.pow_le_self (by omega) (a y)
    simpa using add_mem h2 hy) n hx

theorem ram_fin [IsDomain B] [IsNoetherianRing B] [Finite (RingAut B)] {q : Ideal B} (hq : q ≠ ⊤) :
    ∃ b, ∀ σ, InRamificationGroup q b σ → σ = 1 := by
  classical
  have h1 : ∀ σ : RingAut B, ∃ n, σ ≠ 1 → ¬ InRamificationGroup q n σ := by
    intro σ
    by_cases h : σ = 1
    · exact ⟨0, fun h' => absurd h h'⟩
    obtain ⟨z, hz⟩ : ∃ z, σ z ≠ z := by
      by_contra hc
      push Not at hc
      exact h (RingEquiv.ext hc)
    have h2 : σ z - z ∉ (⨅ n, q ^ n) := by
      rw [Ideal.iInf_pow_eq_bot_of_isDomain q hq]
      simpa [sub_eq_zero] using hz
    rw [Ideal.mem_iInf] at h2
    push Not at h2
    obtain ⟨n, hn⟩ := h2
    exact ⟨n, fun _ a => hn (Ideal.pow_le_pow_right (by omega) (a z))⟩
  choose f hf using h1
  cases nonempty_fintype (RingAut B)
  refine ⟨Finset.univ.sup f, fun σ a => ?_⟩
  by_contra h
  exact hf σ h (ram_le (Finset.le_sup (Finset.mem_univ σ)) a)

theorem ram_filt {q : Ideal B} {i : ℕ} {σ : RingAut B} (a : InRamificationGroup q i σ) (n : ℕ) :
    ∀ x ∈ q ^ (n + 1), σ x - x ∈ q ^ (n + 1 + i) := by
  induction n with
  | zero => intro x _; rw [show 0 + 1 + i = i + 1 by omega]; exact a x
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun u hu v hv => ?_) (fun u v hu hv => ?_)
    · have e : σ (u * v) - u * v = (σ u - u) * v + σ u * (σ v - v) := by rw [map_mul]; ring
      rw [e]
      refine add_mem ?_ ?_
      · have := Ideal.mul_mem_mul (ih u hu) hv
        rwa [← pow_succ, show n + 1 + i + 1 = n + 1 + 1 + i by omega] at this
      · have := Ideal.mul_mem_mul (ram_stable a _ hu) (a v)
        rwa [← pow_add, show n + 1 + (i + 1) = n + 1 + 1 + i by omega] at this
    · have e : σ (u + v) - (u + v) = (σ u - u) + (σ v - v) := by rw [map_add]; ring
      rw [e]; exact add_mem hu hv

theorem ram_pow_aux {q : Ideal B} {i : ℕ} {σ : RingAut B} (hi : 1 ≤ i) (a : InRamificationGroup q i σ) (z : B) (k : ℕ) :
    (σ ^ k) z - z - k * (σ z - z) ∈ q ^ (i + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (σ ^ (k + 1)) z - z - ((k + 1 : ℕ) : B) * (σ z - z) =
        σ ((σ ^ k) z - z - k * (σ z - z)) + k * (σ (σ z - z) - (σ z - z)) := by
      have : (σ ^ (k + 1)) z = σ ((σ ^ k) z) := by rw [pow_succ']; rfl
      rw [this]
      simp only [map_sub, map_mul, map_natCast]
      push_cast; ring
    rw [e]
    refine add_mem (ram_stable a _ ih) (Ideal.mul_mem_left _ _ ?_)
    exact Ideal.pow_le_pow_right (by omega) (ram_filt a i _ (a z))

theorem ram_pow {q : Ideal B} {i p : ℕ} {σ : RingAut B} (hi : 1 ≤ i) (hp : (p : B) ∈ q) (a : InRamificationGroup q i σ) :
    InRamificationGroup q (i + 1) (σ ^ p) := fun z => by
  have h1 := ram_pow_aux hi a z p
  have h2 : (p : B) * (σ z - z) ∈ q ^ (i + 2) := by
    have := Ideal.mul_mem_mul hp (a z)
    rwa [← pow_succ', show i + 1 + 1 = i + 2 by omega] at this
  have := add_mem h1 h2
  simpa using this

theorem ram_pow_pow {q : Ideal B} {p : ℕ} {σ : RingAut B} (hp : (p : B) ∈ q) (a : InRamificationGroup q 1 σ) (c : ℕ) :
    InRamificationGroup q (1 + c) (σ ^ p ^ c) := by
  induction c with
  | zero => simpa using a
  | succ c ih =>
    have := ram_pow (by omega) hp ih
    rwa [← pow_mul, ← pow_succ, show 1 + c + 1 = 1 + (c + 1) by omega] at this

theorem pow_notMem [IsDedekindDomain B] {q : Ideal B} [hq : q.IsPrime] {π : B} (h1 : π ∈ q) (h2 : π ∉ q ^ 2) (n : ℕ) :
    π ^ n ∉ q ^ (n + 1) := by
  have q0 : q ≠ ⊥ := fun h => h2 (by
    have : π = 0 := by simpa [h] using h1
    simp [this])
  have hp : Prime q := Ideal.prime_of_isPrime q0 hq
  have hm : emultiplicity q (Ideal.span {π}) = 1 := by
    have a1 : (1 : ℕ∞) ≤ emultiplicity q (Ideal.span {π}) := by
      have := (pow_dvd_iff_le_emultiplicity (a := q) (b := Ideal.span {π}) (k := 1)).1
        (by simpa [Ideal.dvd_span_singleton] using h1)
      simpa using this
    have a2 : ¬ ((2 : ℕ) : ℕ∞) ≤ emultiplicity q (Ideal.span {π}) := fun h =>
      h2 (Ideal.dvd_span_singleton.1 (pow_dvd_iff_le_emultiplicity.2 h))
    refine le_antisymm ?_ a1
    rw [not_le] at a2
    exact Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using a2)
  intro h
  have h3 : q ^ (n + 1) ∣ Ideal.span {π} ^ n := by
    rw [Ideal.span_singleton_pow]; exact Ideal.dvd_span_singleton.2 h
  have h4 := pow_dvd_iff_le_emultiplicity.1 h3
  rw [emultiplicity_pow hp, hm] at h4
  norm_cast at h4
  simp at h4

attribute [local instance] Ideal.Quotient.field in
theorem res_surj {A : Type*} [CommRing A] [Algebra A B] (Γ : Type*) [Group Γ] [Finite Γ] [MulSemiringAction Γ B]
    [SMulCommClass Γ A B] [Algebra.IsInvariant A B Γ] (P : Ideal A) (Q : Ideal B) [P.IsMaximal] [Q.IsMaximal] [Q.LiesOver P]
    [Finite (B ⧸ Q)] (hi : ∀ (γ : Γ) z, γ • z - z ∈ Q) (b : B) : ∃ a : A, b - algebraMap A B a ∈ Q := by
  have : Normal (A ⧸ P) (B ⧸ Q) := Ideal.Quotient.normal Γ P Q
  have : Finite (A ⧸ P) := Finite.of_injective _ (algebraMap (A ⧸ P) (B ⧸ Q)).injective
  have : IsGalois (A ⧸ P) (B ⧸ Q) := {}
  have hx : Ideal.Quotient.mk Q b ∈ (⊥ : IntermediateField (A ⧸ P) (B ⧸ Q)) := by
    refine (IsGalois.mem_bot_iff_fixed _).2 fun f => ?_
    obtain ⟨g, rfl⟩ := Ideal.Quotient.stabilizerHom_surjective Γ P Q f
    rw [Ideal.Quotient.stabilizerHom_apply]
    exact Ideal.Quotient.eq.2 (hi g.1 b)
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq]
  exact hy.symm

theorem ram_unif [IsDedekindDomain B] {q : Ideal B} [hq : q.IsMaximal] [Finite (B ⧸ q)] [Finite (RingAut B)] {σ : RingAut B}
    (hs : InRamificationGroup q 0 σ) {π : B} (h1 : π ∈ q) (h2 : π ∉ q ^ 2) {i : ℕ} (h : σ π - π ∈ q ^ (i + 1)) : InRamificationGroup q i σ := by
  let Γ : Subgroup (RingAut B) := q.inertia (RingAut B)
  let A : Subring B := FixedPoints.subring B Γ
  have : Algebra.IsInvariant A B Γ := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B Γ
  have hP : (q.under A).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  have q0 : q ≠ ⊥ := fun e => h2 (by
    have : π = 0 := by simpa [e] using h1
    simp [this])
  have hres := res_surj Γ (q.under A) q (fun γ z => γ.2 z)
  have key : ∀ (n : ℕ) (z : B), ∃ f : A[X], z - aeval π f ∈ q ^ n := by
    intro n
    induction n with
    | zero => intro z; exact ⟨0, by simp⟩
    | succ n ih =>
      intro z
      obtain ⟨f, hf⟩ := ih z
      obtain ⟨d, e, he, hde⟩ := Ideal.exists_mul_add_mem_pow_succ q0 (π ^ n) _ (Ideal.pow_mem_pow h1 n)
        (pow_notMem h1 h2 n) hf
      obtain ⟨a, ha⟩ := hres d
      refine ⟨f + C a * X ^ n, ?_⟩
      have e1 : z - aeval π (f + C a * X ^ n) = π ^ n * (d - algebraMap A B a) + e := by
        have : z - aeval π f = π ^ n * d + e := hde.symm
        simp only [map_add, map_mul, aeval_C, aeval_X, map_pow]
        linear_combination this
      rw [e1]
      refine add_mem ?_ he
      have := Ideal.mul_mem_mul (Ideal.pow_mem_pow h1 n) ha
      rwa [← pow_succ] at this
  have fix : ∀ a : A, σ (algebraMap A B a) = algebraMap A B a := fun a => a.2 ⟨σ, fun z => by
    simpa [pow_one] using hs z⟩
  have hpoly : ∀ f : A[X], σ (aeval π f) - aeval π f ∈ q ^ (i + 1) := by
    intro f
    have e1 : σ (aeval π f) = aeval (σ π) f := by
      rw [aeval_def, aeval_def]
      refine (hom_eval₂ f (algebraMap A B) (σ : B →+* B) π).trans ?_
      congr 1
      exact RingHom.ext fix
    rw [e1, aeval_def, aeval_def, ← eval_map, ← eval_map]
    obtain ⟨c, hc⟩ := sub_dvd_eval_sub (σ π) π (f.map (algebraMap A B))
    rw [hc]
    exact Ideal.mul_mem_right _ _ h
  intro z
  obtain ⟨f, hf⟩ := key (i + 1) z
  have e : σ z - z = σ (z - aeval π f) - (z - aeval π f) + (σ (aeval π f) - aeval π f) := by
    rw [map_sub]; ring
  rw [e]
  exact add_mem (sub_mem (ram_stable hs _ hf) hf) (hpoly f)

end TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup
end
end
section
open Polynomial
noncomputable section
namespace TotallyRealModularity.EllipticConductor.RamificationQuotients.DedekindAdicOrder
open TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup
variable {B : Type*} [CommRing B]

def qOrd (q : Ideal B) (x : B) : ℕ∞ := emultiplicity q (Ideal.span {x})

theorem mem_pow_iff_le_qOrd [IsDedekindDomain B] (q : Ideal B) (x : B) (n : ℕ) : x ∈ q ^ n ↔ (n : ℕ∞) ≤ qOrd q x := by
  rw [qOrd, ← pow_dvd_iff_le_emultiplicity, Ideal.dvd_span_singleton]

theorem qOrd_le_qOrd_of_mem_pow [IsDedekindDomain B] {q : Ideal B} {x y : B} (h : ∀ n : ℕ, x ∈ q ^ n → y ∈ q ^ n) : qOrd q x ≤ qOrd q y :=
  ENat.forall_natCast_le_iff_le.1 fun n hn => (mem_pow_iff_le_qOrd q y n).1 (h n ((mem_pow_iff_le_qOrd q x n).2 hn))

theorem qOrd_eq_of_mem_pow_iff [IsDedekindDomain B] {q : Ideal B} {x y : B} (h : ∀ n : ℕ, x ∈ q ^ n ↔ y ∈ q ^ n) : qOrd q x = qOrd q y :=
  le_antisymm (qOrd_le_qOrd_of_mem_pow fun n => (h n).1) (qOrd_le_qOrd_of_mem_pow fun n => (h n).2)

theorem qOrd_unit_mul [IsDedekindDomain B] {q : Ideal B} {u : B} (hu : IsUnit u) (x : B) : qOrd q (u * x) = qOrd q x :=
  qOrd_eq_of_mem_pow_iff fun n => Ideal.unit_mul_mem_iff_mem _ hu

theorem qOrd_mul [IsDedekindDomain B] {q : Ideal B} [hq : q.IsPrime] (h0 : q ≠ ⊥) (x y : B) :
    qOrd q (x * y) = qOrd q x + qOrd q y := by
  simp only [qOrd, ← Ideal.span_singleton_mul_span_singleton]
  exact emultiplicity_mul (Ideal.prime_of_isPrime h0 hq)

theorem qOrd_one [IsDedekindDomain B] {q : Ideal B} [hq : q.IsPrime] : qOrd q 1 = 0 := by
  have h : ¬ ((1 : ℕ) : ℕ∞) ≤ qOrd q 1 := fun h =>
    hq.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using (mem_pow_iff_le_qOrd q 1 1).2 h))
  exact ENat.lt_one_iff_eq_zero.1 (not_le.1 (by simpa using h))

theorem qOrd_prod [IsDedekindDomain B] {q : Ideal B} [q.IsPrime] (h0 : q ≠ ⊥) {ι : Type*} (s : Finset ι) (f : ι → B) :
    qOrd q (∏ i ∈ s, f i) = ∑ i ∈ s, qOrd q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qOrd_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, qOrd_mul h0, ih, Finset.sum_insert ha]

theorem qOrd_ringAut_apply [IsDedekindDomain B] {q : Ideal B} {σ : RingAut B} (hs : InRamificationGroup q 0 σ) (x : B) : qOrd q (σ x) = qOrd q x := by
  have e : σ⁻¹ (σ x) = x := by
    change (σ⁻¹ * σ) x = x
    simp
  refine qOrd_eq_of_mem_pow_iff fun n => ⟨fun h => ?_, fun h => ram_stable hs n h⟩
  have := ram_stable (ram_inv hs) n h
  rwa [e] at this

theorem card_succ_le_eq_toNat (v : ℕ∞) : Nat.card {i : ℕ | ((i + 1 : ℕ) : ℕ∞) ≤ v} = v.toNat := by
  induction v using ENat.recTopCoe with
  | top => simp
  | coe m =>
    have : {i : ℕ | ((i + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞)} = ((Finset.range m : Finset ℕ) : Set ℕ) := by
      ext i
      simp only [Set.mem_ofPred_eq, Nat.cast_le, Finset.coe_range, Set.mem_Iio]
      omega
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_range, ENat.toNat_natCast]

theorem deep_iff {q : Ideal B} {x y z : B} (hx : x = y + z) (h : ∀ n : ℕ, y ∈ q ^ n → z ∈ q ^ (n + 1)) (n : ℕ) :
    x ∈ q ^ n ↔ y ∈ q ^ n := by
  refine ⟨fun hxn => ?_, fun hy => hx ▸ add_mem hy (Ideal.pow_le_pow_right (Nat.le_succ n) (h n hy))⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hy := ih (Ideal.pow_le_pow_right (Nat.le_succ n) hxn)
    have e : y = x - z := by rw [hx]; ring
    rw [e]
    exact sub_mem hxn (h n hy)

theorem qOrd_sub_uniformizer_le [IsDedekindDomain B] {q : Ideal B} [q.IsMaximal] [Finite (B ⧸ q)] [Finite (RingAut B)]
    {σ : RingAut B} (hs : InRamificationGroup q 0 σ) {π : B} (h1 : π ∈ q) (h2 : π ∉ q ^ 2) (z : B) :
    qOrd q (σ π - π) ≤ qOrd q (σ z - z) := by
  refine qOrd_le_qOrd_of_mem_pow fun n hn => ?_
  cases n with
  | zero => simp
  | succ i => exact ram_unif hs h1 h2 hn z

theorem uniformizer_of_qOrd_eq_one [IsDedekindDomain B] {q : Ideal B} {π : B} (h : qOrd q π = 1) : π ∈ q ∧ π ∉ q ^ 2 := by
  refine ⟨?_, fun h2 => ?_⟩
  · have := (mem_pow_iff_le_qOrd q π 1).2 (by rw [h]; rfl)
    simpa using this
  · have := (mem_pow_iff_le_qOrd q π 2).1 h2
    rw [h] at this
    exact absurd this (by decide)

theorem qOrd_eq_one_of_uniformizer [IsDedekindDomain B] {q : Ideal B} {π : B} (h1 : π ∈ q) (h2 : π ∉ q ^ 2) : qOrd q π = 1 := by
  have a : ((1 : ℕ) : ℕ∞) ≤ qOrd q π := (mem_pow_iff_le_qOrd q π 1).1 (by simpa using h1)
  have b : ¬ ((2 : ℕ) : ℕ∞) ≤ qOrd q π := fun h => h2 ((mem_pow_iff_le_qOrd q π 2).2 h)
  refine le_antisymm ?_ (by simpa using a)
  rw [not_le] at b
  exact Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using b)

theorem prod_conj_iff {ι : Type*} [Fintype ι] (q : Ideal B) (σ : RingAut B) (y : ι → B) (t : B)
    (i0 : ι) (ht : y i0 = t) (hq : t ∈ q)
    (hc : ∀ (j n : ℕ), σ (∏ i, y i) - ∏ i, y i ∈ q ^ n →
      σ ((∏ i, (X - C (y i))).coeff j) - (∏ i, (X - C (y i))).coeff j ∈ q ^ n) (n : ℕ) :
    ∏ i, (σ (y i) - t) ∈ q ^ n ↔ σ (∏ i, y i) - ∏ i, y i ∈ q ^ n := by
  classical
  set f : B[X] := ∏ i, (X - C (y i)) with hf
  set k := Fintype.card ι with hk
  set D : B[X] := f.map (σ : B →+* B) - f with hD
  have h1 : f.natDegree ≤ k := by
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (y i)).trans ?_
    simp [k]
  have hdeg : D.natDegree < k + 1 :=
    Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans h1) h1))
  have hcoef : ∀ j, D.coeff j = σ (f.coeff j) - f.coeff j := fun j => by
    rw [hD, coeff_sub, coeff_map]
    rfl
  have h0 : ∏ i, (t - y i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i0) (by rw [ht, sub_self])
  have hev : D.eval t = ∏ i, (t - σ (y i)) := by
    simp only [hD, hf, eval_sub, Polynomial.map_prod, eval_prod, Polynomial.map_sub, map_X, map_C, eval_X, eval_C, h0,
      sub_zero]
    rfl
  have hsum := eval_eq_sum_range' hdeg t
  rw [hev, Finset.sum_range_succ'] at hsum
  have hu : IsUnit ((-1 : B) ^ k) := (isUnit_one.neg).pow k
  have hc0 : D.coeff 0 = (-1) ^ k * (σ (∏ i, y i) - ∏ i, y i) := by
    rw [hcoef, coeff_zero_eq_eval_zero, hf, eval_prod]
    simp only [eval_sub, eval_X, eval_C, zero_sub]
    rw [Finset.prod_neg, map_mul, map_pow, map_neg, map_one]
    simp only [Finset.card_univ, ← hk]
    ring
  have hprod : ∏ i, (σ (y i) - t) = (-1) ^ k * ∏ i, (t - σ (y i)) := by
    rw [hk, ← Finset.card_univ, ← Finset.prod_neg]
    simp [neg_sub]
  rw [hprod, Ideal.unit_mul_mem_iff_mem _ hu, hsum, hc0, pow_zero, mul_one]
  rw [deep_iff (add_comm _ _) ?_ n, Ideal.unit_mul_mem_iff_mem _ hu]
  intro m hm
  rw [Ideal.unit_mul_mem_iff_mem _ hu] at hm
  refine Ideal.sum_mem _ fun j _ => ?_
  have a := Ideal.mul_mem_mul (hc (j + 1) m hm) hq
  rw [← pow_succ, ← hcoef] at a
  have e : D.coeff (j + 1) * t ^ (j + 1) = D.coeff (j + 1) * t * t ^ j := by ring
  rw [e]
  exact Ideal.mul_mem_right _ _ a

end TotallyRealModularity.EllipticConductor.RamificationQuotients.DedekindAdicOrder
end
end
