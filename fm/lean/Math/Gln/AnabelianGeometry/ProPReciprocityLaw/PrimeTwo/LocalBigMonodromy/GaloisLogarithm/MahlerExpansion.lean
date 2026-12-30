import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Generic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Logarithm
open Filter Topology Forms.Rigidity

variable {p g : ℕ} {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

variable (p P) in
def closedFrattini : Subgroup P := (commutator P ⊔ .closure (.range (· ^ p))).topologicalClosure

theorem closedFrattini_le {A : Type} [CommGroup A] (f : P →* A) (hf : IsClosed (f.ker : Set P)) (h : ∀ y, f y ^ p = 1) :
    closedFrattini p P ≤ f.ker :=
  Subgroup.topologicalClosure_minimal _ (sup_le (Abelianization.commutator_subset_ker f)
    ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun y => (f.map_pow y p).trans (h y)))) hf

theorem isOpen_closedFrattini [Fact p.Prime] {s : Set P} [Finite s] (dense : Dense (Subgroup.closure s : Set P)) :
    IsOpen (closedFrattini p P : Set P) := by
  obtain ⟨comm, pow⟩ := sup_le_iff.1 (show _ ≤ closedFrattini p P from Subgroup.le_topologicalClosure _)
  have closed : IsClosed (closedFrattini p P : Set P) := isClosed_closure
  generalize closedFrattini p P = N at *
  have := Subgroup.Normal.of_commutator_le P comm
  let _ : CommGroup (P ⧸ N) := { mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.2 comm).1.1 }
  have torsion : ∀ x : P ⧸ N, x ^ p = 1 :=
    QuotientGroup.forall_mk.2 fun y => (QuotientGroup.eq_one_iff (y ^ p)).2 (pow (Subgroup.subset_closure ⟨y, rfl⟩))
  have finite : (Subgroup.closure (QuotientGroup.mk' N '' s) : Set (P ⧸ N)).Finite :=
    CommGroup.finite_of_fg_isMulTorsion (Subgroup.closure (QuotientGroup.mk' N '' s)) fun x =>
      isOfFinOrder_iff_pow_eq_one.2 ⟨p, NeZero.pos p, Subtype.ext (torsion x)⟩
  rw [← MonoidHom.map_closure] at finite
  have : Finite (P ⧸ N) := Set.finite_univ_iff.1 <| finite.subset fun x _ => finite.isClosed.closure_subset <|
    QuotientGroup.mk_surjective.denseRange.dense_image QuotientGroup.continuous_mk dense x
  exact QuotientGroup.discreteTopology_iff.1 inferInstance

variable {R S : Type} [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]

theorem sub_mem_closure_pow {τ : S →+* S} (hτ : Continuous τ) {I : Submodule ℤ S}
    (h : ∀ a ∈ I, τ a ∈ I ∧ τ a - a ∈ (I * I).topologicalClosure) {n : ℕ} {a : S} (ha : a ∈ (I ^ n).topologicalClosure) :
    τ a - a ∈ (I ^ (n + 1)).topologicalClosure := by
  have mul {A B : Submodule ℤ S} {a b} (ha : a ∈ A.topologicalClosure) (hb : b ∈ B.topologicalClosure) :
      a * b ∈ (A * B).topologicalClosure := map_mem_closure₂ continuous_mul ha hb fun _ ha _ => Submodule.mul_mem_mul ha
  refine Set.MapsTo.closure_left (f := fun a => τ a - a) (fun b (hb : b ∈ I ^ n) => ?_) (by fun_prop) isClosed_closure ha
  clear ha
  show τ b - b ∈ (I ^ (n + 1)).topologicalClosure
  induction hb using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y _ _ _ hx hy => rw [map_add, add_sub_add_comm]; exact add_mem hx hy
  | mem_mul m hm i x hx ih =>
    rw [map_mul, show τ m * τ x - m * x = τ m * (τ x - x) + (τ m - m) * x by ring, pow_succ']
    refine add_mem (mul (subset_closure (h m hm).1) ih) ?_
    rw [pow_succ', ← mul_assoc]
    exact mul (h m hm).2 (subset_closure hx)

variable {α : P → P} (hα : ∀ y, y⁻¹ * α y ∈ closedFrattini p P)
include hα

theorem iterate_mem_closure_pow {τ : S →+* S} (hτ : Continuous τ) {χ : P →* S} {c : P → S} {𝔪 : Ideal S} (hp : (p : S) ∈ 𝔪)
    (h : ∀ f ∈ ({c, (χ · - 1)} : Set (P → S)), Continuous f ∧ (∀ x y, f (x * y) = f x + χ x * f y) ∧
      ∀ y, f y ∈ 𝔪 ∧ τ (f y) = f (α y)) (y : P) (n : ℕ) :
    (fun a => τ a - a)^[n] (c y) ∈ closure (𝔪 ^ (n + 1) : Ideal S) := by
  let I := Submodule.span ℤ (insert (p : S) {a | ∃ f ∈ ({c, (χ · - 1)} : Set (P → S)), ∃ y, f y = a})
  have mem {f} (hf : f ∈ ({c, (χ · - 1)} : Set (P → S))) (y) : f y ∈ I := Submodule.subset_span (.inr ⟨f, hf, y, rfl⟩)
  have prime : (p : S) ∈ I := Submodule.subset_span (.inl rfl)
  have le : I ≤ 𝔪.restrictScalars ℤ :=
    Submodule.span_le.2 (Set.insert_subset hp fun _ ⟨f, hf, y, e⟩ => e ▸ ((h f hf).2.2 y).1)
  let J := (I * I).topologicalClosure
  have zero {a b} (ha : a ∈ I) (hb : b ∈ I) : J.mkQ (a * b) = 0 :=
    (Submodule.Quotient.mk_eq_zero J).2 (subset_closure (Submodule.mul_mem_mul ha hb))
  have raise : I ≤ I.comap τ.toAddMonoidHom.toIntLinearMap ⊓ J.comap (τ.toAddMonoidHom.toIntLinearMap - 1) := by
    refine Submodule.span_le.2 (Set.insert_subset (by simpa) ?_)
    rintro _ ⟨f, hf, y, rfl⟩
    obtain ⟨cont, mul, eq⟩ := h f hf
    show τ (f y) ∈ I ∧ τ (f y) - f y ∈ J
    rw [(eq y).2]
    let φ : P →* Multiplicative (S ⧸ J) := .mk' (fun y => .ofAdd (J.mkQ (f y))) fun x y => by
      rw [mul, show f x + χ x * f y = f x + f y + (χ x - 1) * f y by ring, map_add, zero (mem (.inr rfl) x) (mem hf y),
        add_zero, map_add, ofAdd_add]
    refine ⟨mem hf _, (Submodule.Quotient.eq J).1 (φ.eq_iff.2 (closedFrattini_le φ ?_ (fun y => ?_) (hα y)))⟩
    · rw [show (φ.ker : Set P) = f ⁻¹' J from Set.ext fun _ => Submodule.Quotient.mk_eq_zero J]
      exact isClosed_closure.preimage cont
    · show p • J.mkQ (f y) = 0
      rw [← map_nsmul, nsmul_eq_mul, zero prime (mem hf y)]
  refine closure_mono (s := (I ^ (n + 1) : Submodule ℤ S))
    ((pow_le_pow_left' le _).trans (Submodule.restrictScalars_pow n.succ_ne_zero).ge) ?_
  induction n with
  | zero => exact subset_closure (by simpa using mem (.inl rfl) y)
  | succ n ih => rw [Function.iterate_succ_apply']; exact sub_mem_closure_pow hτ (fun _ ha => raise ha) ih

variable [Fact p.Prime] [IsTopologicalRing R] [CompactSpace R]

theorem exists_mul_sub_mem_closure_pow (hP : ∀ y : P, Tendsto (fun j => y ^ p ^ j) atTop (𝓝 1)) (cont : Continuous α)
    (hom : ∀ x y, α (x * y) = α x * α y) {χ : P →* R} (hχ : Continuous χ) {c : P → R} (hc : Continuous c)
    (mul : ∀ x y, c (x * y) = c x + χ x * c y) {𝔞 : Ideal R} (isOpen : IsOpen (𝔞 : Set R)) (hp : (p : R) ∈ 𝔞) (y : P) :
    ∃ N, ∀ j, p ^ N * (c (α^[p ^ j] y) - c y) ∈ (𝔞 ^ j).closure := by
  have prime : p.Prime := Fact.out
  have : Finite (R ⧸ 𝔞) := 𝔞.toAddSubgroup.quotient_finite_of_isOpen isOpen
  obtain ⟨N, hN⟩ := IsNoetherianRing.isNilpotent_nilradical (R ⧸ 𝔞)
  replace hN : 𝔞.radical ^ (N + 1) ≤ 𝔞 := (Ideal.pow_le_pow_right N.le_succ).trans <| by
    have := Ideal.le_comap_pow (Ideal.Quotient.mk 𝔞) (K := nilradical _) N
    rwa [hN, nilradical, Ideal.comap_radical, Ideal.zero_eq_bot, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at this
  have nilpotent (y) : χ y - 1 ∈ 𝔞.radical := by
    obtain ⟨k, hk : χ (y ^ p ^ k) - 1 ∈ 𝔞⟩ := ((((hχ.tendsto 1).comp (hP y)).sub_const 1).eventually_mem
      (isOpen.mem_nhds (by simp))).exists
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq prime (χ y - 1) 1 k
    refine ⟨p ^ k, ?_⟩
    convert sub_mem hk (𝔞.mul_mem_right ((χ y - 1) * r) hp) using 1
    rw [sub_add_cancel] at hr
    rw [map_pow, hr]
    ring
  have decay (n) : (fwdDiff 1)^[n] (fun m => p * c (α^[m] y)) 0 ∈ (𝔞 ^ (n / (N + 1))).closure := by
    have iterate (m x y) : α^[m] (x * y) = α^[m] x * α^[m] y := iterate_map_mul (MonoidHom.mk' α hom) m x y
    refine map_mem_closure (f := fun u : ℕ → R => u 0) (continuous_apply 0) (iterate_mem_closure_pow hα (S := ℕ → R)
      (τ := RingHom.pi fun m => Pi.evalRingHom _ (m + 1)) (χ := MonoidHom.pi fun m => χ.comp (.mk' _ (iterate m)))
      (c := fun y m => p * c (α^[m] y)) (𝔪 := 𝔞.radical.comap (Pi.evalRingHom _ 0))
      (continuous_pi fun m => continuous_apply (m + 1)) (Ideal.le_radical hp) ?_ y n) fun u hu => ?_
    · rintro _ (rfl | rfl)
      · exact ⟨continuous_pi fun m => (hc.comp (cont.iterate m)).const_mul _,
          fun x y => funext fun m => by simp [iterate, mul]; ring, fun y => ⟨Ideal.le_radical (𝔞.mul_mem_right _ hp), rfl⟩⟩
      · exact ⟨continuous_pi fun m => (hχ.comp (cont.iterate m)).sub continuous_const,
          fun x y => by simp only [map_mul]; ring, fun y => ⟨nilpotent y, rfl⟩⟩
    · refine Ideal.pow_right_mono hN _ ?_
      rw [← pow_mul]
      exact Ideal.pow_le_pow_right ((Nat.mul_div_le _ _).trans n.le_succ) (Ideal.le_comap_pow _ _ hu)
  refine ⟨N + 1, fun j => ?_⟩
  have newton := shift_eq_sum_fwdDiff_iter 1 (fun m => p * c (α^[m] y)) (p ^ j) 0
  simp only [Finset.sum_range_succ', smul_eq_mul, mul_one, zero_add, Nat.choose_zero_right, one_smul,
    Function.iterate_zero_apply] at newton
  rw [pow_succ, mul_assoc, mul_sub, newton, add_sub_cancel_right, Finset.mul_sum]
  refine sum_mem fun n hn => ?_
  obtain ⟨d, hd⟩ := Nat.ordProj_dvd ((p ^ j).choose (n + 1)) p
  have kummer := Nat.factorization_choose_prime_pow prime (Finset.mem_range.1 hn) n.succ_ne_zero
  have small : (n + 1).factorization p ≤ N + (n + 1) / (N + 1) := Nat.factorization_le_of_le_pow <| by
    rw [pow_add]
    exact (Nat.lt_mul_div_succ _ N.succ_pos).le.trans
      (Nat.mul_le_mul (Nat.lt_pow_self prime.one_lt) (Nat.lt_pow_self prime.one_lt))
  rw [hd, kummer, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc, ← pow_add]
  refine map_mem_closure (continuous_const_mul _) (Ideal.mul_mem_left _ _ (decay (n + 1))) fun a ha => ?_
  have := Ideal.mul_mem_mul (Ideal.pow_mem_pow hp (N + (j - (n + 1).factorization p))) ha
  rw [← pow_add] at this
  exact Ideal.pow_le_pow_right (by omega) this

end MainClauses.AnabelianReciprocity.ProP.Two.Logarithm
