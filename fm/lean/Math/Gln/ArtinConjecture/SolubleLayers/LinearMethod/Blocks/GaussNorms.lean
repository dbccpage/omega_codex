import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilGroup
open PadicHodge Filter Topology
open scoped TensorProduct
noncomputable section
namespace ArtinSoluble.L.Blk
variable (p : ℕ) [Fact p.Prime]

abbrev Ivl : Type := NonemptyInterval ℝ

variable {p} in
theorem exists_eq_mul_algebraMap_of_norm_le {x y : Cfl p} (h : ‖x‖ ≤ ‖y‖) : ∃ z : Fl p, x = y * algebraMap _ _ z := by
  obtain rfl | hy := eq_or_ne y 0
  · exact ⟨0, by simpa using h⟩
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := Fl p) (x / y)
  have hb := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := Cfl p) hb
  rw [← div_le_one (norm_pos_iff.2 hy), ← norm_div, ← e, norm_div, div_le_one (norm_pos_iff.2 hb), norm_algebraMap_tilt, norm_algebraMap_tilt] at h
  obtain ⟨c, rfl⟩ := (fl1.dvd _ _).2 h
  rw [map_mul, mul_div_cancel_left₀ _ hb] at e
  exact ⟨c, by rw [e, mul_div_cancel₀ _ hy]⟩

def BoundedDigitWittVectors : Subring (WittVectorsOfTilt p) where
  carrier := {z | ∃ (y : Cfl p) (a : Ainf p), z = WittVector.teichmuller p y * ainfToWittTilt a}
  one_mem' := ⟨1, 1, by simp⟩
  zero_mem' := ⟨1, 0, by simp⟩
  neg_mem' := by rintro _ ⟨y, a, rfl⟩; exact ⟨y, -a, by simp⟩
  mul_mem' := by rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩; exact ⟨x * y, a * b, by simp only [map_mul]; ring⟩
  add_mem' := by
    rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
    have e (z : Fl p) : ainfToWittTilt (tm z) = WittVector.teichmuller p (algebraMap _ (Cfl p) z) := WittVector.map_teichmuller ..
    obtain h | h := le_total ‖x‖ ‖y‖ <;> obtain ⟨z, rfl⟩ := exists_eq_mul_algebraMap_of_norm_le h
    · exact ⟨y, tm z * a + b, by simp only [map_mul, map_add, e]; ring⟩
    · exact ⟨x, a + tm z * b, by simp only [map_mul, map_add, e]; ring⟩

variable {p}

def actInf (w : Weil p) : Ainf p →+* Ainf p := WittVector.map (tiltGaloisFrobeniusAction w.1).toRingHom

namespace BoundedDigitWittVectors
def tch : Cfl p →* BoundedDigitWittVectors p := (WittVector.teichmuller p).codRestrict (BoundedDigitWittVectors p) fun y => ⟨y, 1, by simp⟩
def inf : Ainf p →+* BoundedDigitWittVectors p := ainfToWittTilt.toRingHom.codRestrict _ fun a => ⟨1, a, by simp⟩
theorem exists_eq (z : BoundedDigitWittVectors p) : ∃ y a, z = tch y * inf a := z.2.imp fun _ h => h.imp fun _ h => Subtype.ext h

theorem map_ainfToWittTilt (w : Weil p) (a : Ainf p) :
    WittVector.map (MulSemiringAction.toRingHom _ (Cfl p) w) (ainfToWittTilt a) = ainfToWittTilt (actInf w a) :=
  WittVector.ext fun n => weil_smul_algebraMap_tilt w (a.coeff n)

def act (w : Weil p) : BoundedDigitWittVectors p →+* BoundedDigitWittVectors p := (WittVector.map (MulSemiringAction.toRingHom _ (Cfl p) w)).restrict _ _ <| by
  rintro _ ⟨y, a, rfl⟩
  exact ⟨_, _, by rw [map_mul, WittVector.map_teichmuller, map_ainfToWittTilt]⟩
@[simp] theorem act_teichmuller (w : Weil p) (y) : act w (tch y) = tch (w • y) := Subtype.ext (WittVector.map_teichmuller ..)
@[simp] theorem act_inf (w : Weil p) (a) : act w (inf a) = inf (actInf w a) := Subtype.ext (map_ainfToWittTilt w a)
theorem act_one (z : BoundedDigitWittVectors p) : act 1 z = z := Subtype.ext (WittVector.ext fun n => one_smul (Weil p) (z.1.coeff n))
theorem act_mul (v w) (z : BoundedDigitWittVectors p) : act (v * w) z = act v (act w z) :=
  Subtype.ext (WittVector.ext fun n => mul_smul v w (z.1.coeff n))
end BoundedDigitWittVectors

structure Lifts (u : Unr p) (a : Ainf p) : Prop where
  theta : (θ p a : ℂ_[p]) = (u.1 : ℂ_[p])
  frob : ∃ n > 0, φA^[n] a = a
  fixed : ∀ w, actInf w a = a

variable (R : Type) [NormedCommRing R]

variable (p) in
def Pre : Type := R ⊗[ℤ] BoundedDigitWittVectors p
instance : CommRing (Pre p R) := inferInstanceAs (CommRing (R ⊗[ℤ] BoundedDigitWittVectors p))

namespace Pre
variable {R} {S : Type} [NormedCommRing S]
variable (p) in
def inl : R →+* Pre p R := Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (B := BoundedDigitWittVectors p)
variable (R) in
def inr : BoundedDigitWittVectors p →+* Pre p R := (Algebra.TensorProduct.includeRight (R := ℤ) (A := R)).toRingHom

def lift {B : Type} [CommRing B] (f : R →+* B) (g : BoundedDigitWittVectors p →+* B) : Pre p R →+* B :=
  (Algebra.TensorProduct.productMap f.toIntAlgHom g.toIntAlgHom).toRingHom
@[simp] theorem lift_inl {B : Type} [CommRing B] (f : R →+* B) (g : BoundedDigitWittVectors p →+* B) (x) : lift f g (inl p x) = f x :=
  Algebra.TensorProduct.productMap_left_apply ..
@[simp] theorem lift_inr {B : Type} [CommRing B] (f : R →+* B) (g : BoundedDigitWittVectors p →+* B) (z) : lift f g (inr R z) = g z :=
  Algebra.TensorProduct.productMap_right_apply ..

def mon (x : R) (y : Cfl p) (a : Ainf p) : Pre p R := inl p x * inr R (BoundedDigitWittVectors.tch y * BoundedDigitWittVectors.inf a)

@[elab_as_elim] theorem ind {P : Pre p R → Prop} (mon : ∀ x y a, P (mon x y a)) (add : ∀ u v, P u → P v → P (u + v))
    (z : Pre p R) : P z := by
  refine TensorProduct.induction_on (R := ℤ) (M := R) (N := BoundedDigitWittVectors p) (motive := P) z ?_ (fun x z => ?_) add
  · exact show P (0 : Pre p R) by simpa [Pre.mon] using mon 0 1 1
  · obtain ⟨y, a, rfl⟩ := BoundedDigitWittVectors.exists_eq z
    refine Eq.subst ?_ (mon x y a)
    exact (Algebra.TensorProduct.tmul_mul_tmul (R := ℤ) x 1 1 (BoundedDigitWittVectors.tch y * BoundedDigitWittVectors.inf a)).trans (by rw [mul_one, one_mul])

def mor (f : R →+* S) (w : Weil p) : Pre p R →+* Pre p S := lift ((inl p).comp f) ((inr S).comp (BoundedDigitWittVectors.act w))
@[simp] theorem mor_inl (f : R →+* S) (w : Weil p) (x) : mor f w (inl p x) = inl p (f x) := lift_inl ..
@[simp] theorem mor_inr (f : R →+* S) (w : Weil p) (z) : mor f w (inr R z) = inr S (BoundedDigitWittVectors.act w z) := lift_inr ..
theorem mor_mon (f : R →+* S) (w : Weil p) (x y a) : mor f w (mon x y a) = mon (f x) (w • y) (actInf w a) := by simp [mon]

variable [Algebra (Unr p) R] [Algebra (Unr p) S] {J J' : Ivl} {M N : ℝ} {u v : Pre p R}

variable (p R) in
def rel : Ideal (Pre p R) := .span {z | ∃ u a, Lifts u a ∧ z = inl p (algebraMap (Unr p) R u) - inr R (BoundedDigitWittVectors.inf a)}

inductive IsSumOfBoundedTerms (J : Ivl) (M : ℝ) : Pre p R → Prop
  | rel {z} : z ∈ rel p R → IsSumOfBoundedTerms J M z
  | mon (x y a) : (∀ s ∈ J, ‖x‖ * ‖y‖ ^ (p : ℝ) ^ s ≤ M) → IsSumOfBoundedTerms J M (mon x y a)
  | add {u v : Pre p R} : IsSumOfBoundedTerms J M u → IsSumOfBoundedTerms J M v → IsSumOfBoundedTerms J M (u + v)

theorem IsSumOfBoundedTerms.mono (h : IsSumOfBoundedTerms J M u) (hJ : ∀ s ∈ J', s ∈ J) (hM : M ≤ N) : IsSumOfBoundedTerms J' N u := by
  induction h with
  | rel h => exact .rel h
  | mon x y a h => exact .mon _ _ _ fun s hs => (h s (hJ s hs)).trans hM
  | add _ _ a b => exact a.add b

theorem IsSumOfBoundedTerms.le (h : IsSumOfBoundedTerms J M u) (hM : M ≤ N) : IsSumOfBoundedTerms J N u := h.mono (fun _ h => h) hM

theorem IsSumOfBoundedTerms.neg (h : IsSumOfBoundedTerms J M u) : IsSumOfBoundedTerms J M (-u) := by
  induction h with
  | rel h => exact .rel (neg_mem h)
  | mon x y a h => simpa [Pre.mon] using IsSumOfBoundedTerms.mon x y (-a) h
  | add _ _ a b => rw [neg_add]; exact a.add b

theorem IsSumOfBoundedTerms.mul (h : IsSumOfBoundedTerms J M u) (k : IsSumOfBoundedTerms J N v) : IsSumOfBoundedTerms J (M * N) (u * v) := by
  induction h with
  | rel h => exact .rel (Ideal.mul_mem_right _ _ h)
  | add _ _ a b => rw [add_mul]; exact a.add b
  | mon x y a h =>
    induction k with
    | rel h => exact .rel (Ideal.mul_mem_left _ _ h)
    | add _ _ a b => rw [mul_add]; exact a.add b
    | mon x' y' a' k =>
      rw [show Pre.mon x y a * Pre.mon x' y' a' = Pre.mon (x * x') (y * y') (a * a') by simp only [Pre.mon, map_mul]; ring]
      refine .mon _ _ _ fun s hs => le_trans ?_ (mul_le_mul (h s hs) (k s hs) (by positivity) (le_trans (by positivity) (h s hs)))
      rw [norm_mul y, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_mul_mul_comm]
      gcongr; exact norm_mul_le _ _

theorem exists_le (J : Ivl) (u : Pre p R) : ∃ M, 0 ≤ M ∧ IsSumOfBoundedTerms J M u := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  induction u using ind with
  | add u v a b =>
    obtain ⟨M, h, a⟩ := a; obtain ⟨N, k, b⟩ := b
    exact ⟨M + N, by positivity, (a.le (by linarith)).add (b.le (by linarith))⟩
  | mon x y a =>
    have : Continuous fun s : ℝ => ‖x‖ * ‖y‖ ^ (p : ℝ) ^ s :=
      continuous_const.mul (continuous_const.rpow (Real.continuous_const_rpow hp.ne') fun _ => .inr (by positivity))
    obtain ⟨M, h⟩ := (isCompact_Icc (a := J.fst) (b := J.snd)).bddAbove_image this.continuousOn
    exact ⟨max M 0, le_max_right .., .mon _ _ _ fun s hs => le_max_of_le_left (h ⟨s, hs, rfl⟩)⟩

def size (J : Ivl) (u : Pre p R) : ℝ := sInf {M | 0 ≤ M ∧ IsSumOfBoundedTerms J M u}
theorem size_nonneg (J : Ivl) (u : Pre p R) : 0 ≤ size J u := le_csInf (exists_le J u) fun _ h => h.1
theorem IsSumOfBoundedTerms.size_le (h : IsSumOfBoundedTerms J M u) (hM : 0 ≤ M) : size J u ≤ M := csInf_le ⟨0, fun _ h => h.1⟩ ⟨hM, h⟩
theorem le_of_size_lt (h : size J u < M) : IsSumOfBoundedTerms J M u :=
  let ⟨_, a, b⟩ := exists_lt_of_csInf_lt (exists_le J u) h; a.2.le b.le
theorem size_le_iff (hM : 0 ≤ M) : size J u ≤ M ↔ ∀ N > M, IsSumOfBoundedTerms J N u :=
  ⟨fun h _ k => le_of_size_lt (h.trans_lt k), fun h => le_of_forall_gt_imp_ge_of_dense fun N k => (h N k).size_le (hM.trans k.le)⟩
theorem size_add (J : Ivl) (u v : Pre p R) : size J (u + v) ≤ max (size J u) (size J v) :=
  (size_le_iff (le_max_of_le_left (size_nonneg ..))).2 fun _ h =>
    (le_of_size_lt (max_lt_iff.1 h).1).add (le_of_size_lt (max_lt_iff.1 h).2)

def gauss (J : Ivl) : RingSeminorm (Pre p R) where
  toFun := size J
  map_zero' := le_antisymm ((IsSumOfBoundedTerms.rel (zero_mem _)).size_le le_rfl) (size_nonneg ..)
  add_le' u v := (size_add J u v).trans (max_le_add_of_nonneg (size_nonneg ..) (size_nonneg ..))
  neg' u := by
    have (u : Pre p R) : size J (-u) ≤ size J u := (size_le_iff (size_nonneg ..)).2 fun _ h => (le_of_size_lt h).neg
    exact le_antisymm (this u) (by simpa using this (-u))
  mul_le' u v := by
    have : Tendsto (fun e : ℝ => (size J u + e) * (size J v + e)) (𝓝[>] 0) (𝓝 (size J u * size J v)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    refine ge_of_tendsto this (eventually_nhdsWithin_of_forall fun e (he : 0 < e) => ?_)
    have := size_nonneg J u; have := size_nonneg J v
    exact ((le_of_size_lt (by linarith)).mul (le_of_size_lt (by linarith))).size_le (by positivity)

theorem IsSumOfBoundedTerms.mor (h : IsSumOfBoundedTerms J M u) {f : R →+* S} (hf : ∀ u, f (algebraMap (Unr p) R u) = algebraMap _ _ u) (w : Weil p)
    (k : ∀ (x : R) (ρ : ℝ), 0 ≤ ρ → (∀ s ∈ J, ‖x‖ * ρ ^ (p : ℝ) ^ s ≤ M) → ∀ s ∈ J', ‖f x‖ * ρ ^ (p : ℝ) ^ (s + deg w) ≤ N) :
    IsSumOfBoundedTerms J' N (mor f w u) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  induction h with
  | add _ _ a b => rw [map_add]; exact a.add b
  | rel h =>
    refine .rel ((Ideal.span_le (I := (Pre.rel p S).comap (Pre.mor f w))).2 ?_ h)
    rintro _ ⟨u, a, l, rfl⟩
    exact Ideal.mem_comap.2 (Ideal.subset_span ⟨u, a, l, by simp [hf, l.fixed]⟩)
  | mon x y a h =>
    rw [mor_mon]
    refine .mon _ _ _ fun s hs => ?_
    rw [norm_weil_smul, ← Real.rpow_mul (norm_nonneg _), mul_comm (_ ^ deg w), ← Real.rpow_add_intCast hp.ne']
    exact k x _ (norm_nonneg _) h s hs

end Pre
end ArtinSoluble.L.Blk
