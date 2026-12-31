import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
namespace ArtinAllFields.RelPerf

variable {p : ℕ} {ι A B : Type} [Fintype ι] [CommRing A] [CommRing B] {s : ι → A}

variable (p) in
def Comb (s : ι → A) (a : A) : Prop := ∃ (c : ι → A) (d : A), a = ∑ i, c i ^ p * s i + p * d

variable (p) in
def Gens (s : ι → A) : Prop := ∀ a, Comb p s a

theorem Comb.map {a : A} (h : Comb p s a) (f : A →+* B) : Comb p (f ∘ s) (f a) := by
  obtain ⟨c, d, rfl⟩ := h
  exact ⟨f ∘ c, f d, by simp⟩

theorem Comb.pow_mul {a : A} (h : Comb p s a) (x : A) : Comb p s (x ^ p * a) := by
  obtain ⟨c, d, rfl⟩ := h
  refine ⟨fun i => x * c i, x ^ p * d, ?_⟩
  simp only [mul_pow, mul_assoc, ← Finset.mul_sum]; ring

theorem Gens.map (h : Gens p s) (f : A →+* B) (hf : Function.Surjective f) : Gens p (f ∘ s) :=
  hf.forall.2 fun a => (h a).map f

theorem Gens.pi (h : Gens p s) (I : Type) : Gens p (Pi.constRingHom I A ∘ s) := fun a => by
  choose c d e using fun m => h (a m)
  exact ⟨fun i m => c m i, d, funext fun m => by simpa using e m⟩

variable (p) in
def fpow (I : Ideal A) : Ideal A := .span ((· ^ p) '' I)

variable (p) in
theorem exists_pow_le_frobeniusPower {I : Ideal A} (h : I.FG) : ∃ n : ℕ, I ^ n ≤ fpow p I :=
  Ideal.exists_pow_le_of_le_radical_of_fg (fun x hx => ⟨p, Ideal.subset_span ⟨x, hx, rfl⟩⟩) h

theorem frobeniusPower_induction {I : Ideal A} {P : A → Prop} (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (mem : ∀ y, ∀ x ∈ I, P (y * x ^ p)) : ∀ a ∈ fpow p I, P a := fun a h => by
  induction h using Submodule.closure_induction with
  | zero => exact zero
  | add a b _ _ ha hb => exact add a b ha hb
  | smul_mem y x hx => obtain ⟨x, hx, rfl⟩ := hx; exact mem y x hx

variable [hp : Fact p.Prime]

variable (p) in
theorem sum_add_pow (s c c' : ι → A) (x : A) :
    ∃ r, ∑ i, (c i + x * c' i) ^ p * s i = ∑ i, c i ^ p * s i + x ^ p * ∑ i, c' i ^ p * s i + p * x * r := by
  choose r e using fun i => exists_add_pow_prime_eq hp.out (c i) (x * c' i)
  refine ⟨∑ i, c i * c' i * r i * s i, ?_⟩
  simp only [e, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Comb.p_mul (d : A) : Comb p s (p * d) := ⟨0, d, by simp [hp.out.ne_zero]⟩

theorem Comb.zero : Comb p s 0 := by simpa using Comb.p_mul (p := p) (s := s) 0

theorem Comb.add {a b : A} (h : Comb p s a) (h' : Comb p s b) : Comb p s (a + b) := by
  obtain ⟨c, d, rfl⟩ := h
  obtain ⟨c', d', rfl⟩ := h'
  obtain ⟨r, e⟩ := sum_add_pow p s c c' 1
  exact ⟨fun i => c i + 1 * c' i, d + d' - r, by rw [e]; ring⟩

theorem Comb.mul {a b : A} (h : Comb p s a) (h' : ∀ i, Comb p s (b * s i)) : Comb p s (a * b) := by
  obtain ⟨c, d, rfl⟩ := h
  rw [add_mul, Finset.sum_mul, mul_assoc]
  refine .add (Finset.sum_induction _ _ (fun _ _ => .add) .zero fun i _ => ?_) (.p_mul _)
  rw [mul_assoc, mul_comm _ b]; exact (h' i).pow_mul _

def Gens.subring (h : Gens p s) (f : A →+* B) : Subring B where
  carrier := {b | Comb p (f ∘ s) b}
  zero_mem' := Comb.zero
  add_mem' := Comb.add
  one_mem' := by simpa using (h 1).map f
  mul_mem' ha hb := Comb.mul ha fun i => Comb.mul hb fun j => by simpa using (h (s i * s j)).map f
  neg_mem' ha := by simpa using Comb.mul (b := -1) ha fun i => by simpa using (h (-s i)).map f

theorem exists_comb_aux (q : A →+* B) (hq : ∀ a, q a = 0 ↔ (p : A) ∣ a) (hs : Function.Surjective q) (t : Finset A) :
    ∃ (n : ℕ) (s : Fin n → A), ∀ a ∈ Subring.closure (↑t ∪ {a : A | ∃ b c : A, a = b ^ p + p * c}), Comb p s a := by
  have p0 : (p : B) = 0 := by simpa using hq p
  let F : A →+* B :=
    { toFun a := q a ^ p
      map_one' := by simp
      map_mul' := by simp [mul_pow]
      map_zero' := by simp [hp.out.ne_zero]
      map_add' a b := by obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp.out (q a) (q b); simp [e, p0] }
  let _ := F.toAlgebra
  obtain ⟨n, s, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 <|
    fg_adjoin_of_finite (R := A) (t.finite_toSet.image q) (by
      rintro _ ⟨a, -, rfl⟩; exact .of_pow hp.out.pos (isIntegral_algebraMap (x := a)))
  obtain ⟨s, rfl⟩ := hs.comp_left s
  refine ⟨n, s, fun a ha => ?_⟩
  have : a ∈ (Algebra.adjoin A (q '' t)).toSubring.comap q := by
    refine Subring.closure_le.2 ?_ ha
    rintro a (ha | ⟨b, c, rfl⟩)
    · exact Algebra.subset_adjoin ⟨a, ha, rfl⟩
    · have : q b ^ p ∈ _ := (Algebra.adjoin A (q '' t)).algebraMap_mem b
      simpa [p0] using this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (e.ge this)
  obtain ⟨d, hd⟩ := (hq (a - ∑ i, c i ^ p * s i)).1 (by
    simp only [map_sub, map_sum, map_mul, map_pow, sub_eq_zero]; exact hc.symm)
  exact ⟨c, d, by linear_combination hd⟩

variable (p) in
theorem exists_comb (t : Finset A) :
    ∃ (n : ℕ) (s : Fin n → A), ∀ a ∈ Subring.closure (↑t ∪ {a : A | ∃ b c : A, a = b ^ p + p * c}), Comb p s a :=
  exists_comb_aux (Ideal.Quotient.mk (.span {(p : A)})) (Ideal.Quotient.eq_zero_iff_dvd _) Ideal.Quotient.mk_surjective t

variable (p A) in
theorem exists_gens [h : FFinite p A] : ∃ (n : ℕ) (s : Fin n → A), Gens p s := by
  obtain ⟨t, e⟩ := h
  obtain ⟨n, s, h⟩ := exists_comb p t
  exact ⟨n, s, fun a => h a (e.ge trivial)⟩

theorem fFinite_of_subring {t : Set A} (ht : t.Finite)
    (h : ∀ S : Subring A, t ⊆ S → (∀ a, a ^ p ∈ S) → (∀ a : A, p * a ∈ S) → ∀ a, a ∈ S) : FFinite p A :=
  ⟨ht.toFinset, eq_top_iff.2 fun a _ => h _ (fun a ha => Subring.subset_closure (.inl (by simpa)))
    (fun a => Subring.subset_closure (.inr ⟨a, 0, by simp⟩))
    (fun a => Subring.subset_closure (.inr ⟨0, a, by simp [hp.out.ne_zero]⟩)) a⟩

omit hp in
theorem Comb.mem {a : A} (h : Comb p s a) {S : Subring A} (h0 : ∀ i, s i ∈ S) (h1 : ∀ a, a ^ p ∈ S) (h2 : ∀ a : A, p * a ∈ S) : a ∈ S := by
  obtain ⟨c, d, rfl⟩ := h
  exact add_mem (sum_mem fun i _ => mul_mem (h1 _) (h0 i)) (h2 _)

theorem Gens.fFinite (h : Gens p s) : FFinite p A :=
  fFinite_of_subring (Set.finite_range s) fun _ h0 h1 h2 a => (h a).mem (fun i => h0 ⟨i, rfl⟩) h1 h2

theorem gens_of_dense (I : Ideal A) (fg : I.FG) [IsAdicComplete I A] (h : ∀ (n : ℕ) a, ∃ b, Comb p s b ∧ a - b ∈ I ^ n) :
    Gens p s := by
  obtain ⟨N, hN⟩ := exists_pow_le_frobeniusPower p fg
  let Ψ (v : Option ι → A) : A := ∑ i, v (some i) ^ p * s i + p * v none
  have step (n : ℕ) : ∀ b ∈ fpow p (I ^ n), ∀ v, ∃ w, Ψ v + b - Ψ w ∈ fpow p (I ^ (n + 1)) ∧ ∀ i, w i - v i ∈ I ^ n := by
    refine frobeniusPower_induction (fun v => ⟨v, by simp⟩) (fun a b ha hb v => ?_) fun y x hx v => ?_
    · obtain ⟨w, h1, h2⟩ := ha v
      obtain ⟨u, h3, h4⟩ := hb w
      exact ⟨u, by convert add_mem h1 h3 using 1; ring, fun i => by simpa using add_mem (h4 i) (h2 i)⟩
    · obtain ⟨_, ⟨c, d, rfl⟩, hy⟩ := h N y
      obtain ⟨r, e⟩ := sum_add_pow p s (fun i => v (some i)) c x
      have : ∀ k ∈ fpow p I, x ^ p * k ∈ fpow p (I ^ (n + 1)) := by
        refine frobeniusPower_induction (by simp) (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb) fun y z hz => ?_
        rw [mul_left_comm, ← mul_pow, pow_succ]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, Ideal.mul_mem_mul hx hz, rfl⟩)
      refine ⟨fun i => v i + i.elim (x ^ p * d - x * r) fun i => x * c i, ?_, ?_⟩
      · convert this _ (hN hy) using 1
        simp only [Ψ, Option.elim, e]; ring
      · rintro (_ | i) <;> simp only [add_sub_cancel_left, Option.elim]
        · exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hx _ hp.out.pos)) (Ideal.mul_mem_right _ _ hx)
        · exact Ideal.mul_mem_right _ _ hx
  choose! w h1 h2 using step
  intro a
  let v (n : ℕ) : Option ι → A := Nat.rec (motive := fun _ => Option ι → A) 0 (fun n v => w n (a - Ψ v) v) n
  have hv (n : ℕ) : a - Ψ (v n) ∈ fpow p (I ^ n) := by
    induction n with
    | zero => exact ((Ideal.eq_top_iff_one (fpow p (I ^ 0))).2 (Ideal.subset_span ⟨1, by simp, one_pow _⟩)).ge trivial
    | succ n ih => have := h1 n _ ih (v n); rwa [add_sub_cancel] at this
  choose L hL using fun i => ArtinSoluble.CA.exists_lim' I (v · i) fun n => h2 n _ (hv n) (v n) i
  refine ⟨fun i => L (some i), L none, sub_eq_zero.1 (ArtinSoluble.CA.eq_zero_of_mem_pow I fun n => ?_)⟩
  have : a - Ψ (v n) ∈ I ^ n :=
    Ideal.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact Ideal.pow_mem_of_mem _ hx _ hp.out.pos) (hv n)
  rw [← Ideal.Quotient.eq] at this ⊢
  simp [this, Ψ, fun i => Ideal.Quotient.eq.2 (hL i n)]

theorem fFinite_of_complete (q : A →+* B) (hq : Function.Surjective q) [FFinite p B] (I : Ideal A) (fg : I.FG) [IsAdicComplete I A]
    (hI : RingHom.ker q ≤ I) : FFinite p A := by
  classical
  obtain ⟨m, u, hu⟩ := exists_gens p B
  obtain ⟨u, rfl⟩ := hq.comp_left u
  obtain ⟨t, ht⟩ := id fg
  obtain ⟨k, s, h⟩ := exists_comb p (t ∪ Finset.univ.image u)
  generalize hS : Subring.closure (R := A) _ = S at h
  replace hS := Subring.closure_le.1 hS.le
  have one (a) : q a ∈ S.map q := (hu _).mem (fun i => ⟨u i, hS (.inl (by simp)), rfl⟩)
    (hq.forall.2 fun a => ⟨a ^ p, hS (.inr ⟨a, 0, by simp⟩), by simp⟩)
    (hq.forall.2 fun a => ⟨p * a, hS (.inr ⟨0, a, by simp [hp.out.ne_zero]⟩), by simp⟩)
  have (n : ℕ) : ∀ a, ∃ b ∈ S, a - b ∈ I ^ n := by
    induction n with
    | zero => exact fun a => ⟨0, zero_mem _, by simp⟩
    | succ n ih =>
      intro a
      choose g g1 g2 using ih
      obtain ⟨b, hb, e⟩ := one a
      obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (ht.ge (hI (show a - b ∈ _ by simp [e])))
      refine ⟨b + ∑ x ∈ t, g (c x) * x, add_mem hb (sum_mem fun x hx => mul_mem (g1 _) (hS (.inl (by simp [hx])))), ?_⟩
      rw [← sub_sub, ← hc, ← Finset.sum_sub_distrib, pow_succ]
      exact sum_mem fun x hx => by rw [smul_eq_mul, ← sub_mul]; exact Ideal.mul_mem_mul (g2 _) (ht.le (Ideal.subset_span hx))
  exact (gens_of_dense (s := s) I fg fun n a => (this n a).imp fun b hb => ⟨h b hb.1, hb.2⟩).fFinite

omit hp in
theorem gens_one (h : ∀ a : A, ∃ b, (p : A) ∣ a - b ^ p) : Gens p fun _ : Unit => (1 : A) := fun a => by
  obtain ⟨b, d, e⟩ := h a
  exact ⟨fun _ => b, d, by simp [← e]⟩

variable (p A) in
structure Perf : Prop where
  inj : ∀ a : A, (p : A) ∣ a ^ p → (p : A) ∣ a
  surj : ∀ a : A, ∃ b, (p : A) ∣ a - b ^ p

theorem Perf.of_hom [CharP B p] [PerfectRing B p] (q : A →+* B) (hs : Function.Surjective q) (hq : ∀ a, (p : A) ∣ a ↔ q a = 0) :
    Perf p A where
  inj a h := (hq a).2 <| injective_frobenius B p <| by rw [map_zero, frobenius_def, ← map_pow, ← hq]; exact h
  surj a := (((surjective_frobenius B p).comp hs) (q a)).imp fun b e => by simp [hq, ← e, frobenius_def]

theorem Perf.int : Perf p ℤ :=
  .of_hom (Int.castRingHom (ZMod p)) (ZMod.ringHom_surjective _) fun a => (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm

theorem Perf.padicInt : Perf p ℤ_[p] := .of_hom PadicInt.toZMod (ZMod.ringHom_surjective _) fun a => by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem Perf.wittVector [CharP A p] [PerfectRing A p] : Perf p (WittVector p A) :=
  .of_hom WittVector.constantCoeff (fun a => ⟨.teichmuller p a, rfl⟩) fun a =>
    Ideal.mem_span_singleton.symm.trans (WittVector.mem_span_p_iff_coeff_zero_eq_zero a)

end ArtinAllFields.RelPerf
