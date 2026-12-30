import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.GeometricMeans
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.IntegralLifts
open ArtinAllFields.SphereSpectrum Finset
variable (p j : ℕ) {A B M N ι : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] [AddCommGroup N] [Mean p A] [Mean p B]

def means : ℕ → (ℕ → A) → A
  | 0, v => v 0
  | n + 1, v => mean fun k : Fin p => means n fun i => v (p ^ n * k + i)

def binom (a b : A) : (A → M) →+ M := .mk'
  (fun τ => τ a + τ b + p • ∑ i ∈ Ioo 0 (p ^ j), ((p ^ j).choose i / p) • τ (means p j fun l => if l < i then a else b))
  fun _ _ => by simp only [Pi.add_apply, smul_add, sum_add_distrib]; abel

structure IsTeich (S Z : Set A) (τ : A → M) : Prop where
  add : ∀ a ∈ S, ∀ b ∈ S, τ (a + b) = binom p j a b τ
  null : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ Z → τ a = τ b

variable {p j}

theorem map_binom (f : M →+ N) (a b : A) (τ : A → M) : f (binom p j a b τ) = binom p j a b fun x => f (τ x) := by simp [binom]

theorem binom_rel (r : A → B → Prop) (h : ∀ v w, (∀ k : Fin p, r (v k) (w k)) → r (mean v) (mean w)) {τ : A → M} {υ : B → M}
    (e : ∀ x y, r x y → τ x = υ y) {a b a' b'} (ha : r a a') (hb : r b b') : binom p j a b τ = binom p j a' b' υ := by
  have k (n) : ∀ v w, (∀ i, r (v i) (w i)) → r (means p n v) (means p n w) := by
    induction n with
    | zero => exact fun _ _ h => h 0
    | succ n ih => exact fun v w t => h _ _ fun _ => ih _ _ fun _ => t _
  simp only [binom, AddMonoidHom.mk'_apply, e _ _ ha, e _ _ hb]
  congr 2
  exact sum_congr rfl fun i _ => congrArg _ (e _ _ (k _ _ _ fun _ => by split <;> assumption))

theorem binom_comp {f : A → B} (h : IsMean p f) (τ : B → M) (a b) : binom p j a b (fun x => τ (f x)) = binom p j (f a) (f b) τ :=
  binom_rel (f · = ·) (fun v _ e => (h v).trans (congrArg mean (funext e))) (fun _ _ => congrArg τ) rfl rfl

theorem binom_char [Module (ZMod p) M] (τ : A → M) (a b) : binom p j a b τ = τ a + τ b := by simp [binom, ZModModule.char_nsmul_eq_zero]

namespace IsTeich
variable {S Z : Set A} {τ υ : A → M}

theorem mono {S' Z'} (h : IsTeich p j S Z τ) (s : S' ⊆ S) (z : Z' ⊆ Z) : IsTeich p j S' Z' τ :=
  ⟨fun a x b y => h.1 a (s x) b (s y), fun a x b y e => h.2 a (s x) b (s y) (z e)⟩

theorem zero : IsTeich p j S Z fun _ => (0 : M) := ⟨fun a _ b _ => (binom p j a b).map_zero.symm, fun _ _ _ _ _ => rfl⟩

theorem sub (h : IsTeich p j S Z τ) (k : IsTeich p j S Z υ) : IsTeich p j S Z fun a => τ a - υ a :=
  ⟨fun a x b y => by rw [h.1 a x b y, k.1 a x b y, ← map_sub]; rfl, fun a x b y e => by rw [h.2 a x b y e, k.2 a x b y e]⟩

theorem map (h : IsTeich p j S Z τ) (f : M →+ N) : IsTeich p j S Z fun a => f (τ a) :=
  ⟨fun a x b y => by rw [h.1 a x b y, map_binom], fun a x b y e => by rw [h.2 a x b y e]⟩

theorem congr {S : AddSubgroup A} (h : IsTeich p j S Z τ) (c : MeanClosed p (S : Set A)) (e : ∀ a ∈ S, υ a = τ a) : IsTeich p j S Z υ := by
  refine ⟨fun a x b y => ?_, fun a x b y z => by rw [e a x, e b y, h.2 a x b y z]⟩
  rw [e _ (add_mem x y), h.1 a x b y]
  exact binom_rel (fun a b => a ∈ S ∧ a = b) (fun v w k => ⟨c.1 v fun i => (k i).1, congrArg mean (funext fun i => (k i).2)⟩)
    (fun a b k => k.2 ▸ (e a k.1).symm) ⟨x, rfl⟩ ⟨y, rfl⟩

theorem of_add (h : ∀ a b, τ (a + b) = binom p j a b τ) : IsTeich p j S {0} τ := ⟨fun a _ b _ => h a b, fun _ _ _ _ e => congrArg τ (sub_eq_zero.1 e)⟩

theorem of_addOn {S : AddSubgroup A} (c : MeanClosed p (S : Set A)) (h : ∀ a b, τ (a + b) = binom p j a b τ) (T : AddSubgroup M) (f : M → N)
    (mem : ∀ a ∈ S, τ a ∈ T) (add : ∀ x ∈ T, ∀ y ∈ T, f (x + y) = f x + f y) (z : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ Z → f (τ a) = f (τ b)) :
    IsTeich p j S Z fun a => f (τ a) := by
  choose! υ e using fun a m => (⟨⟨_, mem a m⟩, rfl⟩ : ∃ t : T, t.1 = τ a)
  have k := (of_add h).congr c e
  have t : IsTeich p j S ∅ υ := ⟨fun a x b y => Subtype.ext ((k.1 a x b y).trans (map_binom T.subtype a b υ).symm), fun _ _ _ _ => False.elim⟩
  exact ⟨((t.map (.mk' (f ·.1) fun x y => add _ x.2 _ y.2)).congr c fun a m => congrArg f (e a m).symm).1, z⟩

end IsTeich

section
variable [hp : Fact p.Prime] {R Λ : Type} [CommRing R] [CharP R p] [PerfectRing R p] [CommRing Λ]

theorem means_pow (n) (v : ℕ → R) : means p n v ^ p ^ n = ∏ i ∈ range (p ^ n), v i := by
  induction n generalizing v with
  | zero => simp [means]
  | succ n ih =>
    have k (q r : ℕ) : ∏ k ∈ range r, ∏ i ∈ range q, v (q * k + i) = ∏ i ∈ range (q * r), v i := by
      induction r with
      | zero => rfl
      | succ r ih => rw [prod_range_succ, ih, Nat.mul_succ, prod_range_add]
    rw [pow_succ, pow_mul', means, mean_pow, ← prod_pow, ← k, prod_range]
    exact prod_congr rfl fun _ _ => ih _

theorem teich_ring (z : (p : Λ) ^ j = 0) (τ : R →* Λ) (h : ∀ a b, (p : Λ) ∣ τ (a + b) - (τ a + τ b)) (a b) : τ (a + b) = binom p j a b τ := by
  have bij : Function.Bijective fun x : R => x ^ p ^ j := bijective_iterateFrobenius R p j
  obtain ⟨a, rfl⟩ := bij.2 a
  obtain ⟨b, rfl⟩ := bij.2 b
  have e := dvd_sub_pow_of_dvd_sub (h a b) j
  rw [pow_succ, z, zero_mul, zero_dvd_iff, sub_eq_zero, ← map_pow, add_pow_char_pow, add_pow_prime_pow_eq' hp.1] at e
  simp only [e, binom, AddMonoidHom.mk'_apply, map_pow, nsmul_eq_mul]
  congr 2
  refine sum_congr rfl fun i m => ?_
  rw [mul_comm, ← map_pow, ← map_pow, ← map_mul]
  congr 2
  refine bij.1 (Eq.trans ?_ (means_pow j _).symm)
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (mem_Ioo.1 m).2.le
  rw [e, prod_range_add, prod_ite_of_true (by simp), prod_ite_of_false (by simp)]
  simp only [prod_const, card_range, Nat.add_sub_cancel_left]
  ring

variable (p j R) in
open WittVector in
theorem exists_teich : ∃ (M : Type) (_ : AddCommGroup M) (τ : R → M), (∀ x : M, p ^ j • x = 0) ∧ (∀ a b, τ (a + b) = binom p j a b τ) ∧
    ∀ k < j, ∀ a y, p ^ k • (τ a + p • y) = 0 → a = 0 := by
  let π := Ideal.Quotient.mk (.span {(p : WittVector p R) ^ j})
  have z : π (p ^ j) = 0 := Ideal.Quotient.mk_singleton_self _
  rw [map_pow, map_natCast] at z
  refine ⟨_, inferInstance, π.toMonoidHom.comp (teichmuller p), fun x => by rw [nsmul_eq_mul, Nat.cast_pow, z, zero_mul],
    teich_ring z _ fun a b => ?_, fun k l a => Ideal.Quotient.mk_surjective.forall.2 fun y e => ?_⟩
  · have : constantCoeff (teichmuller p (a + b) - (teichmuller p a + teichmuller p b)) = 0 := by rw [map_sub, RingHom.map_add]; exact sub_self (a + b)
    simpa using map_dvd π (Ideal.mem_span_singleton.1 ((mem_span_p_iff_coeff_zero_eq_zero
      (teichmuller p (a + b) - (teichmuller p a + teichmuller p b))).2 this))
  · have : π ((teichmuller p a + p * y) * p ^ k) = 0 := by rw [← e]; simp [π]; ring
    replace := (mem_span_p_pow_iff_le_coeff_eq_zero _ j).1 (Ideal.Quotient.eq_zero_iff_mem.1 this) (0 + k) (by omega)
    rw [mul_pow_charP_coeff_succ, add_coeff_zero, mul_comm, mul_charP_coeff_zero, add_zero] at this
    exact (map_eq_zero_iff _ (bijective_iterateFrobenius R p k).1).1 this
end

variable (p j) (S Z : ι → AddSubgroup A)

open FreeAbelianGroup in
inductive WittVectorSum.Rel : FreeAbelianGroup (ι × A) → Prop
  | tors (x) : Rel (p ^ j • x)
  | off (s a) : a ∉ S s → Rel (of (s, a))
  | add (s a b) : a ∈ S s → b ∈ S s → Rel (of (s, a + b) - binom p j a b fun x => of (s, x))
  | null (s a b) : a ∈ S s → b ∈ S s → a - b ∈ Z s → Rel (of (s, a) - of (s, b))

def WittVectorSum : Type := FreeAbelianGroup (ι × A) ⧸ AddSubgroup.closure {x | WittVectorSum.Rel p j S Z x}

namespace WittVectorSum
instance instAddCommGroup : AddCommGroup (WittVectorSum p j S Z) := QuotientAddGroup.Quotient.addCommGroup _

def mk : FreeAbelianGroup (ι × A) →+ WittVectorSum p j S Z := QuotientAddGroup.mk' _

variable {p j S Z}

def of (s : ι) (a : A) : WittVectorSum p j S Z := mk p j S Z (.of (s, a))

theorem sound {x} (h : Rel p j S Z x) : mk p j S Z x = 0 := (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure h)

theorem surj : Function.Surjective (mk p j S Z) := Quot.mk_surjective

theorem tors : ∀ x : WittVectorSum p j S Z, p ^ j • x = 0 := surj.forall.2 fun x => (map_nsmul ..).symm.trans (sound (.tors x))

instance : Module (ZMod (p ^ j)) (WittVectorSum p j S Z) := AddCommGroup.zmodModule tors

theorem isTeich (s) : IsTeich p j (S s) (Z s) (of s : A → WittVectorSum p j S Z) :=
  have k {x y} (h : Rel p j S Z (x - y)) : mk p j S Z x = mk p j S Z y := by rw [← sub_eq_zero, ← map_sub, sound h]
  ⟨fun a x b y => (k (.add s a b x y)).trans (map_binom ..), fun a x b y z => k (.null s a b x y z)⟩

theorem mem (T : AddSubgroup (WittVectorSum p j S Z)) (h : ∀ s, ∀ a ∈ S s, of s a ∈ T) : ∀ x, x ∈ T := surj.forall.2 fun x => by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x => exact (em (x.2 ∈ S x.1)).elim (h _ _) fun n => Set.mem_of_eq_of_mem (s := T.carrier) (sound (.off _ _ n)) T.zero_mem
  | neg x h => simpa using h
  | add x y a b => simpa using add_mem a b

theorem ext (f g : WittVectorSum p j S Z →+ M) (h : ∀ s, ∀ a ∈ S s, f (of s a) = g (of s a)) : ∀ x, f x = g x := mem (f.eqLocus g) h

theorem exists_desc (c : ∀ s, MeanClosed p (S s : Set A)) (z : ∀ x : M, p ^ j • x = 0) (η : ι → A → M) (h : ∀ s, IsTeich p j (S s) (Z s) (η s)) :
    ∃ f : WittVectorSum p j S Z →+ M, ∀ s, ∀ a ∈ S s, f (of s a) = η s a := by
  classical
  have k (s) := (h s).congr (υ := fun a => if a ∈ S s then η s a else 0) (c s) fun _ m => if_pos m
  obtain ⟨g, e⟩ : ∃ g : FreeAbelianGroup (ι × A) →+ M, ∀ s a, g (.of (s, a)) = if a ∈ S s then η s a else 0 :=
    ⟨FreeAbelianGroup.lift fun x => if x.2 ∈ S x.1 then η x.1 x.2 else 0, by simp⟩
  refine ⟨QuotientAddGroup.lift _ g ((AddSubgroup.closure_le _).2 fun x r => show g x = 0 from ?_), fun s a m => (e s a).trans (if_pos m)⟩
  cases r with
  | tors x => rw [map_nsmul, z]
  | off s a n => rw [e, if_neg n]
  | add s a b x y => simp only [map_sub, map_binom, e, sub_eq_zero]; exact (k s).1 a x b y
  | null s a b x y w => simp only [map_sub, e, sub_eq_zero]; exact (k s).2 a x b y w

end WittVectorSum

variable (A) in
abbrev W : Type := WittVectorSum p j (fun _ : Unit => (⊤ : AddSubgroup A)) fun _ => ⊥

variable {p j}

theorem tors_of_char [Module (ZMod p) M] (n : j ≠ 0) (x : M) : p ^ j • x = 0 := by
  obtain ⟨c, e⟩ := dvd_pow_self p n
  rw [e, mul_smul, ZModModule.char_nsmul_eq_zero]

namespace W

def of (a : A) : W p j A := WittVectorSum.of () a

theorem of_add (a b : A) : (of (a + b) : W p j A) = binom p j a b of := (WittVectorSum.isTeich ()).1 a (AddSubgroup.mem_top a) b (AddSubgroup.mem_top b)

theorem ext (f g : W p j A →+ M) (h : ∀ a, f (of a) = g (of a)) : ∀ x, f x = g x := WittVectorSum.ext f g fun _ a _ => h a

theorem exists_desc (z : ∀ x : M, p ^ j • x = 0) (g : A →+ B) (m : IsMean p g) (τ : B → M) (h : ∀ a b, τ (a + b) = binom p j a b τ) :
    ∃ f : W p j A →+ M, ∀ a, f (of a) = τ (g a) :=
  (WittVectorSum.exists_desc (S := fun _ : Unit => (⊤ : AddSubgroup A)) (Z := fun _ => ⊥) (fun _ => ⟨fun _ _ => trivial⟩) z (fun _ a => τ (g a))
    fun _ => .of_add fun a b => by rw [map_add, h, binom_comp m]).imp fun _ h a => h () a trivial

variable (r : W p j A →+ A) (h : ∀ a, r (of a) = a)
include h

theorem ker (x) (z : r x = 0) : ∃ y : W p j A, p • y = x := by
  let T := (nsmulAddMonoidHom (α := W p j A) p).range
  let s : A →+ W p j A ⧸ T := .mk' (fun a => QuotientAddGroup.mk (of a)) fun a b => by
    rw [of_add]; exact QuotientAddGroup.mk_add_of_mem (of a + of b) ⟨_, rfl⟩
  have := ext (QuotientAddGroup.mk' T) (s.comp r) (fun a => congrArg s (h a).symm) x
  rw [AddMonoidHom.comp_apply, z, map_zero] at this
  exact (QuotientAddGroup.eq_zero_iff x).1 this

theorem flat [Fact p.Prime] {R : Type} [CommRing R] [CharP R p] [PerfectRing R p] (g : A →+ R) (inj : Function.Injective g) (m : IsMean p g)
    (x : W p j A) (z : p • x = 0) : ∀ k ≤ j - 1, ∃ y : W p j A, p ^ k • y = x := by
  obtain ⟨M, _, τ, t, add, fl⟩ := exists_teich p j R
  obtain ⟨f, e⟩ := exists_desc t g m τ add
  intro k l
  induction k with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨x, rfl⟩ := ih (by omega)
    obtain ⟨y, hy⟩ := ker r h (x - of (r x)) (by simp [h])
    obtain ⟨y, rfl⟩ := ker r h x <| (map_eq_zero_iff g inj).1 <| fl (k + 1) (by omega) _ (f y) <| by
      rw [← map_nsmul, hy, map_sub, e, add_sub_cancel, ← map_nsmul, pow_succ', mul_smul, z, map_zero]
    exact ⟨y, by rw [pow_succ, mul_smul]⟩

end ArtinAllFields.GammaSpaceModel.IntegralLifts.W
