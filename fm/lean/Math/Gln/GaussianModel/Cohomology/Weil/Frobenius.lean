import Gln.GaussianModel.Cohomology.Weil.Defs
import Gln.GaussianModel.Ramanujan.Variety.Smooth.AbsoluteFrobenius
import Mathlib.FieldTheory.Finite.Polynomial

noncomputable section

namespace RamanujanBound.Variety

variable {k : Type} [Field k] {X : Variety k} {q n : ℕ} {g : X.G} {a b : X.A}

namespace Map

variable (Φ : Map X X)

def iter : ℕ → Map X X
  | 0 => .id X
  | n + 1 => (iter n).comp Φ

instance iter_linear [Φ.Linear] (n : ℕ) : (Φ.iter n).Linear := by induction n <;> unfold iter <;> infer_instance

theorem iter_ring (n : ℕ) : (Φ.iter n).ring = Φ.ring ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ← ih]; rfl

def restrictSelf (I : Ideal X.A) [X.Homog I] (h : I ≤ I.comap Φ.ring) : Map (X.cut I) (X.cut I) :=
  (Φ.comp (X.cutMap I)).toCut I fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (h m)

instance [l : Φ.Linear] (I : Ideal X.A) [X.Homog I] (h) : (Φ.restrictSelf I h).Linear := ⟨fun c => congrArg (Ideal.Quotient.mk I) (l.commutes c)⟩

theorem fixed_restrictSelf (I : Ideal X.A) [X.Homog I] (h) : (Φ.restrictSelf I h).fixed = (X.cutMap I).pt ⁻¹' Φ.fixed := by
  ext y
  simp only [Set.mem_preimage, mem_fixed]
  have {g a b} (ha : a ∈ X.deg g) (hb : b ∈ X.deg g) :=
    (X.cutMap I).mem_pt (y := y) (sub_mem (X.mul_mem ha (Φ.map_mem hb) rfl) (X.mul_mem hb (Φ.map_mem ha) rfl))
  refine ⟨fun H g a ha b hb => (this ha hb).2 (H g _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩), ?_⟩
  rintro H g _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact (this ha hb).1 (H g a ha b hb)

theorem pow_apply_of_pow {A : Type} [Semiring A] {f : A →+* A} {a : A} (h : f a = a ^ q) (n : ℕ) : (f ^ n) a = a ^ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, map_pow, h, ← pow_mul, ← pow_succ']

namespace IsFrobenius

variable {Φ} (h : Φ.IsFrobenius q)
include h

theorem one_lt : 1 < q := h.primePow.one_lt

theorem exists_char : ∃ p n, Fact p.Prime ∧ CharP k p ∧ q = p ^ n := by
  obtain ⟨p, n, hp, -, rfl⟩ := (isPrimePow_nat_iff q).1 h.primePow
  exact ⟨p, n, ⟨hp⟩, (CharP.charP_iff_prime_eq_zero hp).2 (eq_zero_of_pow_eq_zero (n := n) (mod_cast h.cast_eq)), rfl⟩

theorem add_pow (a b : X.A) : (a + b) ^ q = a ^ q + b ^ q := by
  obtain ⟨p, n, _, _, rfl⟩ := h.exists_char
  exact map_add (RamanujanBound.frob X.A p n) a b

protected theorem iter (pos : n ≠ 0) : (Φ.iter n).IsFrobenius (q ^ n) where
  linear := have := h.linear; inferInstance
  primePow := h.primePow.pow pos
  cast_eq := by simp [h.cast_eq, pos]
  deg_eq g := by clear pos; induction n <;> simp [iter, *, h.deg_eq, pow_succ', mul_smul]
  le_span g := (h.le_span g).trans (Submodule.span_mono fun a m => ⟨m.1, by rw [iter_ring, pow_apply_of_pow m.2]⟩)

theorem span_le {s : Set X.A} (e : ∀ a ∈ s, Φ.ring a = a ^ q) : Ideal.span s ≤ (Ideal.span s).comap Φ.ring :=
  Ideal.span_le.2 fun a m => Set.mem_of_eq_of_mem (s := Ideal.span s) (e a m) (Ideal.pow_mem_of_mem _ (Ideal.subset_span m) _ h.primePow.pos)

protected theorem restrictSelf (I : Ideal X.A) [X.Homog I] (l : I ≤ I.comap Φ.ring) : (Φ.restrictSelf I l).IsFrobenius q where
  linear := have := h.linear; inferInstance
  primePow := h.primePow
  cast_eq := h.cast_eq
  deg_eq := h.deg_eq
  le_span g := Submodule.map_le_iff_le_comap.2 <| (h.le_span g).trans <| Submodule.span_le.2 fun a m =>
    Submodule.subset_span ⟨⟨a, m.1, rfl⟩, congrArg (Ideal.Quotient.mk I) m.2⟩

theorem exists_iter (alg : ∀ c : k, ∃ n ≠ 0, c ^ q ^ n = c) (ha : a ∈ X.deg g) : ∃ n ≠ 0, (Φ.iter n).ring a = a ^ q ^ n := by
  have mul {a n} (e : (Φ.iter n).ring a = a ^ q ^ n) (m) : (Φ.iter (n * m)).ring a = a ^ q ^ (n * m) := by
    simpa only [iter_ring, pow_mul] using pow_apply_of_pow e m
  have both {a b} (ha : ∃ n ≠ 0, (Φ.iter n).ring a = a ^ q ^ n) (hb : ∃ n ≠ 0, (Φ.iter n).ring b = b ^ q ^ n) :
      ∃ n ≠ 0, (Φ.iter n).ring a = a ^ q ^ n ∧ (Φ.iter n).ring b = b ^ q ^ n :=
    let ⟨n, n0, a⟩ := ha; let ⟨m, m0, b⟩ := hb; ⟨_, mul_ne_zero n0 m0, mul a m, mul_comm m n ▸ mul b n⟩
  refine Submodule.span_induction (fun a m => ⟨1, one_ne_zero, by simpa [iter] using m.2⟩) ⟨1, by simp [h.primePow.ne_zero]⟩
    (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) (h.le_span g ha)
  · obtain ⟨n, n0, a, b⟩ := both ha hb
    exact ⟨n, n0, by rw [map_add, a, b, (h.iter n0).add_pow]⟩
  · obtain ⟨n, n0, a, b⟩ := both (b := algebraMap k _ c) ha ((alg c).imp fun n e => ⟨e.1, by rw [← map_pow, e.2]; exact (h.iter e.1).linear.commutes c⟩)
    exact ⟨n, n0, by rw [Algebra.smul_def, map_mul, a, b, mul_pow]⟩

end IsFrobenius

end Map

variable {F : Type} [Field F] [Fintype F] (X₀ : Variety F) (k) [Algebra F k]

theorem isFrobenius_qPowerFrobenius : X₀.qPowerFrobenius.IsFrobenius (Fintype.card F) :=
  ⟨inferInstance, FiniteField.isPrimePow_card F, FiniteField.cast_card_eq_zero F, fun _ => rfl, fun _ _ m => Submodule.subset_span ⟨m, rfl⟩⟩

theorem frob_extendMap (a : X₀.A) : (X₀.frob k).ring ((X₀.extendMap k).ring a) = (X₀.extendMap k).ring a ^ Fintype.card F :=
  congr(($((X₀.qPowerFrobenius.comp (X₀.extendMap k)).extendMap_toExtend)).ring a).trans (map_pow (X₀.extendMap k).ring a _)

theorem isFrobenius_frob : (X₀.frob k).IsFrobenius (Fintype.card F) where
  linear := inferInstance
  primePow := FiniteField.isPrimePow_card F
  cast_eq := by rw [← map_natCast (algebraMap F k), FiniteField.cast_card_eq_zero, map_zero]
  deg_eq _ := rfl
  le_span g := (Submodule.baseChange_eq_span ..).trans_le <| Submodule.span_mono <| by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨(X₀.extendMap k).map_mem ha, frob_extendMap k X₀ a⟩

end RamanujanBound.Variety
