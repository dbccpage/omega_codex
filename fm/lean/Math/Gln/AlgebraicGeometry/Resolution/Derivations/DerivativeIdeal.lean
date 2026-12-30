import Mathlib

namespace Hironaka

theorem deriv_mem_of_mem_span {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (D : Derivation k S S) {G : Set S} {T : Ideal S} (hGT : Ideal.span G ≤ T)
    (hD : ∀ g ∈ G, D g ∈ T) {x : S} (hx : x ∈ Ideal.span G) : D x ∈ T := by
  induction hx using Submodule.span_induction with
  | mem g hg => exact hD g hg
  | zero => simp
  | add a b _ _ iha ihb => simpa using Submodule.add_mem T iha ihb
  | smul a b hb ihb =>
      have hb' : b ∈ T := hGT hb
      have hD' : D (a • b) = a • D b + b • D a := by
        rw [smul_eq_mul, D.leibniz]
      rw [hD', smul_eq_mul, smul_eq_mul]
      exact Submodule.add_mem T (Ideal.mul_mem_left T a ihb) (Ideal.mul_mem_right (D a) T hb')

def derivIdeal (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x}

private theorem derivIdeal_def (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) :
    derivIdeal k J = J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x} := rfl

theorem le_derivIdeal (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : J ≤ derivIdeal k J := by
  rw [derivIdeal_def]
  exact le_sup_left

theorem derivation_apply_mem_derivIdeal (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (D : Derivation k S S) {x : S} (hx : x ∈ J) :
    D x ∈ derivIdeal k J := by
  rw [derivIdeal_def]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, x, hx, rfl⟩)

theorem derivIdeal_le_iff (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J K : Ideal S) :
    derivIdeal k J ≤ K ↔ J ≤ K ∧ ∀ D : Derivation k S S, ∀ x ∈ J, D x ∈ K := by
  rw [derivIdeal_def, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun D x hx => h2 ⟨D, x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨D, y, hy, rfl⟩
    exact h2 D y hy

theorem derivIdeal_mono (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    Monotone (derivIdeal k : Ideal S → Ideal S) := by
  intro I J h
  rw [derivIdeal_le_iff]
  exact ⟨h.trans (le_derivIdeal k J), fun D x hx => derivation_apply_mem_derivIdeal k J D (h hx)⟩

theorem derivIdeal_le_derivIdeal (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I J : Ideal S} (h : I ≤ J) : derivIdeal k I ≤ derivIdeal k J :=
  derivIdeal_mono k h

theorem derivIdeal_top (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    derivIdeal k (⊤ : Ideal S) = ⊤ :=
  eq_top_iff.mpr (le_derivIdeal k ⊤)

theorem derivIdeal_bot (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    derivIdeal k (⊥ : Ideal S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [derivIdeal_le_iff]
  refine ⟨le_rfl, fun D x hx => ?_⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  simp

theorem derivIdeal_sup (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (I J : Ideal S) : derivIdeal k (I ⊔ J) = derivIdeal k I ⊔ derivIdeal k J := by
  refine le_antisymm ?_ (sup_le (derivIdeal_mono k le_sup_left) (derivIdeal_mono k le_sup_right))
  rw [derivIdeal_le_iff]
  refine ⟨sup_le_sup (le_derivIdeal k I) (le_derivIdeal k J), ?_⟩
  intro D x hx
  rw [Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  simp only [map_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (derivation_apply_mem_derivIdeal k I D hy))
    (Submodule.mem_sup_right (derivation_apply_mem_derivIdeal k J D hz))

theorem derivIdeal_iSup_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {ι : Sort*} (J : ι → Ideal S) :
    derivIdeal k (⨆ i, J i) ≤ ⨆ i, derivIdeal k (J i) := by
  have hspan : (⨆ i, J i) = Ideal.span (⋃ i, (J i : Set S)) := Submodule.iSup_eq_span J
  have hle : (⨆ i, J i) ≤ ⨆ i, derivIdeal k (J i) :=
    iSup_le fun i => (le_derivIdeal k (J i)).trans (le_iSup (fun j => derivIdeal k (J j)) i)
  rw [derivIdeal_le_iff]
  refine ⟨hle, ?_⟩
  intro D x hx
  rw [hspan] at hx
  refine deriv_mem_of_mem_span D ?_ ?_ hx
  · rw [← hspan]
    exact hle
  · intro g hg
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    have hi' : g ∈ J i := hi
    exact le_iSup (fun j => derivIdeal k (J j)) i
      (derivation_apply_mem_derivIdeal k (J i) D hi')

theorem derivIdeal_span (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (G : Set S) :
    derivIdeal k (Ideal.span G) =
      Ideal.span G ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ g ∈ G, D g = x} := by
  refine le_antisymm ?_ ?_
  · rw [derivIdeal_le_iff]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine deriv_mem_of_mem_span D le_sup_left ?_ hx
    intro g hg
    exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, g, hg, rfl⟩)
  · refine sup_le (le_derivIdeal k _) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, g, hg, rfl⟩
    exact derivation_apply_mem_derivIdeal k _ D (Ideal.subset_span hg)

private theorem apply_mem_of_mem_span_derivations {k : Type*} [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (Dset : Set (Derivation k S S)) (J K : Ideal S)
    (h : ∀ D ∈ Dset, ∀ x ∈ J, D x ∈ K) {D : Derivation k S S}
    (hDmem : D ∈ Submodule.span S Dset) : ∀ x ∈ J, D x ∈ K := by
  induction hDmem using Submodule.span_induction with
  | mem D' hD' => exact h D' hD'
  | zero =>
      intro x _
      simp
  | add D1 D2 _ _ ih1 ih2 =>
      intro x hx
      simpa using Submodule.add_mem K (ih1 x hx) (ih2 x hx)
  | smul a D1 _ ih =>
      intro x hx
      have h2 : (a • D1) x = a * D1 x := by simp
      rw [h2]
      exact Ideal.mul_mem_left K a (ih x hx)

theorem derivIdeal_eq_span_derivations (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (Dset : Set (Derivation k S S))
    (hD : Submodule.span S Dset = ⊤) (J : Ideal S) :
    derivIdeal k J = J ⊔ Ideal.span {x : S | ∃ D ∈ Dset, ∃ y ∈ J, D y = x} := by
  refine le_antisymm ?_ ?_
  · rw [derivIdeal_le_iff]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine apply_mem_of_mem_span_derivations Dset J _ ?_ ?_ x hx
    · intro D' hD' y hy
      exact Submodule.mem_sup_right (Ideal.subset_span ⟨D', hD', y, hy, rfl⟩)
    · rw [hD]
      exact Submodule.mem_top
  · refine sup_le (le_derivIdeal k J) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, _, y, hy, rfl⟩
    exact derivation_apply_mem_derivIdeal k J D hy

theorem derivIdeal_span_eq_span_derivations (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (Dset : Set (Derivation k S S))
    (hD : Submodule.span S Dset = ⊤) (G : Set S) :
    derivIdeal k (Ideal.span G) =
      Ideal.span G ⊔ Ideal.span {x : S | ∃ D ∈ Dset, ∃ g ∈ G, D g = x} := by
  have key : ∀ D : Derivation k S S, D ∈ Submodule.span S Dset →
      ∀ y ∈ Ideal.span G,
        D y ∈ (Ideal.span G ⊔ Ideal.span {x : S | ∃ D ∈ Dset, ∃ g ∈ G, D g = x} : Ideal S) := by
    intro D hDmem
    induction hDmem using Submodule.span_induction with
    | mem D' hD' =>
        intro y hy
        refine deriv_mem_of_mem_span D' le_sup_left ?_ hy
        intro g hg
        exact Submodule.mem_sup_right (Ideal.subset_span ⟨D', hD', g, hg, rfl⟩)
    | zero =>
        intro y _
        exact Submodule.zero_mem _
    | add D1 D2 _ _ ih1 ih2 =>
        intro y hy
        exact Submodule.add_mem _ (ih1 y hy) (ih2 y hy)
    | smul a D1 _ ih1 =>
        intro y hy
        exact Ideal.mul_mem_left _ a (ih1 y hy)
  refine le_antisymm ?_ ?_
  · rw [derivIdeal_le_iff]
    refine ⟨le_sup_left, fun D y hy => ?_⟩
    refine key D ?_ y hy
    rw [hD]
    exact Submodule.mem_top
  · refine sup_le (le_derivIdeal k _) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, _, g, hg, rfl⟩
    exact derivation_apply_mem_derivIdeal k _ D (Ideal.subset_span hg)

theorem derivIdeal_mul_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (I J : Ideal S) :
    derivIdeal k (I * J) ≤ I * derivIdeal k J ⊔ J * derivIdeal k I := by
  rw [derivIdeal_le_iff]
  constructor
  · rw [Ideal.mul_le]
    intro r hr s hs
    exact Submodule.mem_sup_left (Ideal.mul_mem_mul hr (le_derivIdeal k J hs))
  · intro D x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm n hn
      simp only [Derivation.leibniz, smul_eq_mul]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_sup_left
          (Ideal.mul_mem_mul hm (derivation_apply_mem_derivIdeal k J D hn))
      · exact Submodule.mem_sup_right
          (Ideal.mul_mem_mul hn (derivation_apply_mem_derivIdeal k I D hm))
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

private theorem derivation_mem_pow_mul_derivIdeal (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (D : Derivation k S S) :
    ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), D x ∈ J ^ n * derivIdeal k J := by
  intro n
  induction n with
  | zero =>
      intro x hx
      have hx' : x ∈ J := by simpa using hx
      have h := derivation_apply_mem_derivIdeal k J D hx'
      simpa using h
  | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        have hL : D (a * b) = a * D b + b * D a := by
          rw [D.leibniz, smul_eq_mul, smul_eq_mul]
        rw [hL]
        refine Submodule.add_mem _ ?_ ?_
        · exact Ideal.mul_mem_mul ha (derivation_apply_mem_derivIdeal k J D hb)
        · have h2 : b * D a ∈ J * (J ^ n * derivIdeal k J) :=
            Ideal.mul_mem_mul hb (ih a ha)
          have h3 : J * (J ^ n * derivIdeal k J) = J ^ (n + 1) * derivIdeal k J := by
            rw [← mul_assoc, pow_succ, mul_comm J (J ^ n)]
          rwa [h3] at h2
      · intro y z hy hz
        simpa using Submodule.add_mem _ hy hz

theorem derivIdeal_pow_succ_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : derivIdeal k (J ^ (n + 1)) ≤ J ^ n * derivIdeal k J := by
  rw [derivIdeal_le_iff]
  refine ⟨?_, ?_⟩
  · rw [pow_succ]
    exact Ideal.mul_le.mpr fun a ha b hb => Ideal.mul_mem_mul ha (le_derivIdeal k J hb)
  · intro D x hx
    exact derivation_mem_pow_mul_derivIdeal k J D n x hx

private theorem derivation_mem_pow_of_mem_pow_succ {k : Type*} [CommRing k] {S : Type*}
    [CommRing S] [Algebra k S] (J : Ideal S) (D : Derivation k S S) :
    ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), D x ∈ J ^ n := by
  intro n
  induction n with
  | zero =>
      intro x _
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        simp only [Derivation.leibniz, smul_eq_mul]
        refine Submodule.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
        have hb' : D a * b ∈ J ^ n * J := Ideal.mul_mem_mul (ih a ha) hb
        rw [← pow_succ] at hb'
        rw [mul_comm b (D a)]
        exact hb'
      · intro a b ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb

theorem derivIdeal_pow_succ_le_pow (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : derivIdeal k (J ^ (n + 1)) ≤ J ^ n := by
  rw [derivIdeal_le_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm y _
      exact Ideal.mul_mem_right _ _ hm
    · intro a b ha hb
      exact Submodule.add_mem _ ha hb
  · intro D x hx
    exact derivation_mem_pow_of_mem_pow_succ J D n x hx

private theorem pow_succ_le_pow {S : Type*} [CommRing S] (J : Ideal S) (m : ℕ) :
    J ^ (m + 1) ≤ J ^ m := by
  rw [pow_succ]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr

theorem derivIdeal_pow_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : derivIdeal k (J ^ n) ≤ J ^ (n - 1) := by
  obtain _ | m := n
  · have h : (J ^ (0 - 1 : ℕ) : Ideal S) = ⊤ := by simp
    exact le_top.trans h.ge
  · have key : derivIdeal k (J ^ (m + 1)) ≤ J ^ m := by
      rw [derivIdeal_le_iff]
      exact ⟨pow_succ_le_pow J m,
        fun D x hx => derivation_mem_pow_of_mem_pow_succ J D m x hx⟩
    exact key

theorem derivIdeal_le_pow_of_le_pow (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I P : Ideal S} {n : ℕ} (h : I ≤ P ^ n) : derivIdeal k I ≤ P ^ (n - 1) := by
  cases n with
  | zero =>
      have hP : P ^ (0 - 1) = (⊤ : Ideal S) := by
        rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]
      exact le_of_le_of_eq le_top hP.symm
  | succ m =>
      have h2 : derivIdeal k I ≤ P ^ m :=
        (derivIdeal_mono k h).trans (derivIdeal_pow_succ_le_pow k P m)
      have hm : m + 1 - 1 = m := by omega
      exact le_of_le_of_eq h2 (congrArg (fun i => P ^ i) hm.symm)

theorem kaehler_apply_mem_derivIdeal (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (f : KaehlerDifferential k S →ₗ[S] S) {x : S} (hx : x ∈ J) :
    f (KaehlerDifferential.D k S x) ∈ derivIdeal k J := by
  have h := derivation_apply_mem_derivIdeal k J (f.compDer (KaehlerDifferential.D k S)) hx
  exact h

theorem derivIdeal_eq_kaehler (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) :
    derivIdeal k J =
      J ⊔ Ideal.span {x : S | ∃ f : KaehlerDifferential k S →ₗ[S] S, ∃ y ∈ J,
        f (KaehlerDifferential.D k S y) = x} := by
  refine le_antisymm ?_ ?_
  · rw [derivIdeal_le_iff]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine Submodule.mem_sup_right (Ideal.subset_span ?_)
    exact ⟨D.liftKaehlerDifferential, x, hx, D.liftKaehlerDifferential_comp_D x⟩
  · refine sup_le (le_derivIdeal k J) ?_
    rw [Ideal.span_le]
    rintro x ⟨f, y, hy, rfl⟩
    exact derivation_apply_mem_derivIdeal k J (f.compDer (KaehlerDifferential.D k S)) hy

theorem derivIdeal_le_iff_kaehler (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J K : Ideal S) :
    derivIdeal k J ≤ K ↔
      J ≤ K ∧ ∀ f : KaehlerDifferential k S →ₗ[S] S, ∀ x ∈ J,
        f (KaehlerDifferential.D k S x) ∈ K := by
  rw [derivIdeal_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f x hx => ?_⟩
    have h := h2 (f.compDer (KaehlerDifferential.D k S)) x hx
    simpa using h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun D x hx => ?_⟩
    have h := h2 D.liftKaehlerDifferential x hx
    rwa [Derivation.liftKaehlerDifferential_comp_D] at h

def derivIdealIter (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    ℕ → Ideal S → Ideal S
  | 0, J => J
  | r + 1, J => derivIdeal k (derivIdealIter k r J)

theorem derivIdealIter_zero (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : derivIdealIter k 0 J = J := rfl

theorem derivIdealIter_succ (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) :
    derivIdealIter k (r + 1) J = derivIdeal k (derivIdealIter k r J) := rfl

theorem derivIdealIter_one (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : derivIdealIter k 1 J = derivIdeal k J := rfl

theorem derivIdealIter_add (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r s : ℕ) (J : Ideal S) :
    derivIdealIter k (r + s) J = derivIdealIter k r (derivIdealIter k s J) := by
  induction r with
  | zero => rw [Nat.zero_add, derivIdealIter_zero]
  | succ r ih => rw [Nat.succ_add, derivIdealIter_succ, derivIdealIter_succ, ih]

theorem le_derivIdealIter (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) : J ≤ derivIdealIter k r J := by
  induction r with
  | zero => exact (derivIdealIter_zero k J).ge
  | succ r ih =>
      rw [derivIdealIter_succ]
      exact ih.trans (le_derivIdeal k _)

theorem derivIdealIter_mono (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) : Monotone (derivIdealIter k r : Ideal S → Ideal S) := by
  induction r with
  | zero =>
      intro I J h
      rw [derivIdealIter_zero, derivIdealIter_zero]
      exact h
  | succ r ih =>
      intro I J h
      rw [derivIdealIter_succ, derivIdealIter_succ]
      exact derivIdeal_mono k (ih h)

theorem derivIdealIter_le_succ (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) : derivIdealIter k r J ≤ derivIdealIter k (r + 1) J := by
  rw [derivIdealIter_succ]
  exact le_derivIdeal k _

theorem derivIdealIter_le_of_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {r r' : ℕ} (h : r ≤ r') (J : Ideal S) :
    derivIdealIter k r J ≤ derivIdealIter k r' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r d, derivIdealIter_add]
  exact le_derivIdealIter k d _

theorem derivIdealIter_pow_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r n : ℕ) (J : Ideal S) : derivIdealIter k r (J ^ n) ≤ J ^ (n - r) := by
  induction r with
  | zero =>
      refine le_of_eq ?_
      rw [Nat.sub_zero, derivIdealIter_zero]
  | succ r ih =>
      rw [derivIdealIter_succ]
      have h1 : derivIdeal k (derivIdealIter k r (J ^ n)) ≤ derivIdeal k (J ^ (n - r)) :=
        derivIdeal_mono k ih
      have h2 : derivIdeal k (J ^ (n - r)) ≤ J ^ (n - r - 1) := derivIdeal_pow_le k J (n - r)
      have h3 : n - r - 1 = n - (r + 1) := by omega
      rw [← h3]
      exact h1.trans h2

theorem derivIdealIter_le_pow_of_le_pow (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] {I P : Ideal S} {n : ℕ} (r : ℕ) (h : I ≤ P ^ n) :
    derivIdealIter k r I ≤ P ^ (n - r) := by
  induction r with
  | zero =>
      rw [derivIdealIter_zero, Nat.sub_zero]
      exact h
  | succ r ih =>
      rw [derivIdealIter_succ]
      have h1 : derivIdeal k (derivIdealIter k r I) ≤ derivIdeal k (P ^ (n - r)) :=
        derivIdeal_mono k ih
      have h2 : derivIdeal k (P ^ (n - r)) ≤ P ^ (n - r - 1) := derivIdeal_pow_le k P (n - r)
      have h3 : n - r - 1 = n - (r + 1) := by omega
      rw [h3] at h2
      exact h1.trans h2

private theorem derivIdealIter_mul_le_biSup_le {S : Type*} [CommRing S] (g : ℕ → Ideal S)
    (n i : ℕ) (hi : i ≤ n) : g i ≤ ⨆ j ≤ n, g j :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem derivIdealIter_mul_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (I J : Ideal S) :
    derivIdealIter k r (I * J) ≤
      ⨆ i ≤ r, derivIdealIter k i I * derivIdealIter k (r - i) J := by
  induction r with
  | zero =>
      have h0 : derivIdealIter k 0 (I * J)
          = derivIdealIter k 0 I * derivIdealIter k (0 - 0) J := rfl
      rw [h0]
      exact derivIdealIter_mul_le_biSup_le
        (fun j => derivIdealIter k j I * derivIdealIter k (0 - j) J) 0 0 le_rfl
  | succ r ih =>
      have hstep : ∀ i : ℕ, i ≤ r →
          derivIdeal k (derivIdealIter k i I * derivIdealIter k (r - i) J) ≤
            ⨆ j ≤ r + 1, derivIdealIter k j I * derivIdealIter k (r + 1 - j) J := by
        intro i hi
        refine le_trans (derivIdeal_mul_le k _ _) (sup_le ?_ ?_)
        · have h1 : r + 1 - i = r - i + 1 := by omega
          have h2 : derivIdealIter k i I * derivIdeal k (derivIdealIter k (r - i) J)
              = derivIdealIter k i I * derivIdealIter k (r + 1 - i) J := by
            rw [h1, derivIdealIter_succ]
          rw [h2]
          exact derivIdealIter_mul_le_biSup_le
            (fun j => derivIdealIter k j I * derivIdealIter k (r + 1 - j) J) (r + 1) i (by omega)
        · have h3 : r + 1 - (i + 1) = r - i := by omega
          have h4 : derivIdealIter k (r - i) J * derivIdeal k (derivIdealIter k i I)
              = derivIdealIter k (i + 1) I * derivIdealIter k (r + 1 - (i + 1)) J := by
            rw [h3, derivIdealIter_succ, mul_comm]
          rw [h4]
          exact derivIdealIter_mul_le_biSup_le
            (fun j => derivIdealIter k j I * derivIdealIter k (r + 1 - j) J) (r + 1) (i + 1)
            (by omega)
      have hmain : derivIdeal k (derivIdealIter k r (I * J)) ≤
          ⨆ j ≤ r + 1, derivIdealIter k j I * derivIdealIter k (r + 1 - j) J := by
        refine le_trans (derivIdeal_mono k ih) ?_
        refine le_trans (derivIdeal_iSup_le k _) ?_
        refine iSup_le fun i => ?_
        refine le_trans (derivIdeal_iSup_le k _) ?_
        exact iSup_le fun hi => hstep i hi
      rw [derivIdealIter_succ]
      exact hmain

end Hironaka
