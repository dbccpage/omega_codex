import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
namespace ArtinAllFields.RelPerf
open Function

variable {p : ℕ} {A B C R S T : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing S] [CommRing T] {f : A →+* B}

def Lifts (f : A →+* B) (π : R →+* S) : Prop :=
  ∀ (a : A →+* R) (b : B →+* S), b.comp f = π.comp a → ∃! g : B →+* R, g.comp f = a ∧ π.comp g = b

theorem Lifts.ext {π : R →+* S} (h : Lifts f π) {x y : B →+* R} (e : x.comp f = y.comp f) (c : π.comp x = π.comp y) : x = y :=
  (h (y.comp f) (π.comp y) rfl).unique ⟨e, c⟩ ⟨rfl, rfl⟩

theorem Lifts.trans {π : R →+* S} {ρ : S →+* T} (h : Lifts f π) (h' : Lifts f ρ) : Lifts f (ρ.comp π) := fun a b e => by
  obtain ⟨y, ⟨e', rfl⟩, -⟩ := h' (π.comp a) b e
  obtain ⟨x, ⟨rfl, rfl⟩, -⟩ := h a y e'
  exact ⟨x, ⟨rfl, rfl⟩, fun z hz => h.ext hz.1 (h'.ext (congrArg π.comp hz.1) hz.2)⟩

theorem Lifts.comp {π : R →+* S} {g : B →+* C} (hg : Lifts g π) (hf : Lifts f π) : Lifts (g.comp f) π := fun a c e => by
  obtain ⟨y, ⟨rfl, e'⟩, -⟩ := hf a (c.comp g) e
  obtain ⟨x, ⟨rfl, rfl⟩, -⟩ := hg y c e'.symm
  exact ⟨x, ⟨rfl, rfl⟩, fun z hz => hg.ext (hf.ext hz.1 (congrArg (·.comp g) hz.2)) hz.2⟩

theorem Lifts.of_comp {π : R →+* S} {g : B →+* C} (h : Lifts (g.comp f) π)
    (hf : ∀ x y : B →+* R, x.comp f = y.comp f → π.comp x = π.comp y → x = y) : Lifts g π := fun a c e => by
  obtain ⟨x, ⟨e', rfl⟩, u⟩ := h (a.comp f) c (congrArg (·.comp f) e)
  exact ⟨x, ⟨hf _ _ e' e, rfl⟩, fun z hz => u z ⟨congrArg (·.comp f) hz.1, hz.2⟩⟩

variable (p) in
structure IsSmall (π : R →+* S) : Prop where
  surj : Surjective π
  mul : ∀ x y, π x = 0 → π y = 0 → x * y = 0
  p_mul : ∀ x, π x = 0 → p * x = 0

theorem of_small (h : ∀ (R S : Type) [CommRing R] [CommRing S] (π : R →+* S), IsSmall p π → Lifts f π) : PEtale p f := by
  intro R S _ _ π hπ hI hp
  obtain ⟨n, K, h1, h2, h3⟩ : ∃ (n : ℕ) (K : Ideal R), (p : R) ∈ K ∧ RingHom.ker π ≤ K ∧ K ^ n * RingHom.ker π = ⊥ := by
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := (Commute.all _ (Ideal.span {(p : R)})).isNilpotent_add hI ⟨m, by simp [Ideal.span_singleton_pow, hm]⟩
    exact ⟨n, RingHom.ker π + Ideal.span {(p : R)}, Ideal.mem_sup_right (Ideal.mem_span_singleton_self _), fun _ => Ideal.mem_sup_left, by rw [hn, zero_mul]; rfl⟩
  clear hI hp
  change Lifts f π
  induction n generalizing R with
  | zero =>
    rw [pow_zero, one_mul] at h3
    have (x : R) (hx : π x = 0) : x = 0 := h3.le hx
    exact h R S π ⟨hπ, fun x y hx _ => by simp [this x hx], fun x hx => by simp [this x hx]⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h3
    have le : K ^ n * RingHom.ker π ≤ RingHom.ker π := Ideal.mul_le.2 fun r _ s hs => Ideal.mul_mem_left _ r hs
    generalize hJ : K ^ n * RingHom.ker π = J at le h3
    have z (x) (hx : x ∈ K) (y) (hy : Ideal.Quotient.mk J y = 0) : x * y = 0 := by
      rw [← Ideal.mem_bot, ← h3]; exact Ideal.mul_mem_mul hx (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    have k := Ideal.ker_quotient_lift π le
    have H : Lifts f (Ideal.Quotient.mk J) :=
      h _ _ _ ⟨Ideal.Quotient.mk_surjective, fun x y hx => z x (h2 (le (Ideal.Quotient.eq_zero_iff_mem.1 hx))) y, z _ h1⟩
    have H' := ih (R ⧸ J) (Ideal.Quotient.lift J π le) (Ideal.Quotient.lift_surjective_of_surjective _ _ hπ) (K.map (Ideal.Quotient.mk J))
      (by simpa only [map_natCast] using Ideal.mem_map_of_mem (Ideal.Quotient.mk J) h1) (k.le.trans (Ideal.map_mono h2))
      (by rw [k, ← Ideal.map_pow, ← Ideal.map_mul, hJ, Ideal.map_quotient_self])
    have := H.trans H'
    rwa [Ideal.Quotient.lift_comp_mk J π le] at this

theorem IsSmall.mul_eq {π : R →+* S} (h : IsSmall p π) {x y : R} (e : π x = π y) : p * x = p * y := by
  linear_combination h.p_mul (x - y) (by simp [e])

theorem IsSmall.pow_eq [hp : Fact p.Prime] {π : R →+* S} (h : IsSmall p π) {x y : R} (e : π x = π y) : x ^ p = y ^ p := by
  have z : π (x - y) = 0 := by simp [e]
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (x - y) y
  simpa [h.p_mul _ z, pow_eq_zero_of_le hp.out.two_le ((sq _).trans (h.mul _ _ z z))] using hr

variable (p) in
def Unram (f : A →+* B) : Prop := ∀ S : Subring B, (∀ a, f a ∈ S) → (∀ b, b ^ p ∈ S) → (∀ b : B, p * b ∈ S) → ∀ b, b ∈ S

theorem Unram.ext [Fact p.Prime] (hf : Unram p f) {π : R →+* S} (h : IsSmall p π) (x y : B →+* R) (e : x.comp f = y.comp f)
    (c : π.comp x = π.comp y) : x = y :=
  RingHom.ext <| hf (x.eqLocus y) (RingHom.congr_fun e) (fun b => by simpa using h.pow_eq (RingHom.congr_fun c b))
    fun b => by simpa using h.mul_eq (RingHom.congr_fun c b)

theorem Unram.of_comp [Fact p.Prime] (hf : Unram p f) {g : B →+* C} (h : PEtale p (g.comp f)) : PEtale p g := by
  intro R S _ _ π hπ hI hp
  refine Lifts.of_comp (h R S π hπ hI hp) fun x y e c => ?_
  obtain ⟨m, hm⟩ := hp
  obtain ⟨n, hn⟩ := (Commute.all _ (Ideal.span {(p : R)})).isNilpotent_add hI ⟨m, by simp [Ideal.span_singleton_pow, hm]⟩
  have k1 (b) : x b - y b ∈ RingHom.ker π + Ideal.span {(p : R)} :=
    Ideal.mem_sup_left ((RingHom.sub_mem_ker_iff π).2 (RingHom.congr_fun c b))
  have k2 : (p : R) ∈ RingHom.ker π + Ideal.span {(p : R)} := Ideal.mem_sup_right (Ideal.subset_span rfl)
  generalize RingHom.ker π + Ideal.span {(p : R)} = K at *
  suffices ∀ (n : ℕ) b, x b - y b ∈ K ^ n from RingHom.ext fun b => sub_eq_zero.1 (hn.le (this n b))
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    refine fun b => Ideal.Quotient.eq.1 <| hf (((Ideal.Quotient.mk (K * K ^ n)).comp x).eqLocus ((Ideal.Quotient.mk _).comp y))
      (fun a => congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun e a)) (fun b => Ideal.Quotient.eq.2 ?_) (fun b => Ideal.Quotient.eq.2 ?_) b
    · obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (p := p) Fact.out (x b - y b) (y b)
      rw [sub_add_cancel] at hr
      rw [map_pow, map_pow, hr, add_right_comm, add_sub_cancel_right]
      exact add_mem (Ideal.pow_mem_of_pow_mem _ (by rw [sq]; exact Ideal.mul_mem_mul (k1 b) (ih b)) (Fact.out : p.Prime).two_le)
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul k2 (ih b))))
    · simpa [mul_sub] using Ideal.mul_mem_mul k2 (ih b)

variable (p) in
def NilMod (I K : Ideal R) : Prop := (∃ n : ℕ, I ^ n ≤ K) ∧ ∃ n : ℕ, (p : R) ^ n ∈ K

theorem NilMod.pow {I : Ideal R} (h : (p : R) ∈ I.radical) (n : ℕ) : NilMod p I (I ^ n) :=
  let ⟨m, hm⟩ := h
  ⟨⟨n, le_rfl⟩, m * n, by rw [pow_mul]; exact Ideal.pow_mem_pow hm n⟩

theorem lifts_mod (h : PEtale p f) {π : R →+* S} (hπ : Surjective π) {K : Ideal R} (hK : NilMod p (RingHom.ker π) K) :
    Lifts f (Ideal.quotientMap (K.map π) π Ideal.le_comap_map) := by
  obtain ⟨⟨n, hn⟩, m, hm⟩ := hK
  refine h _ _ _ (Ideal.quotientMap_surjective hπ) ⟨n, le_bot_iff.1 ?_⟩ ⟨m, by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hm⟩
  refine le_trans ?_ ((Ideal.map_mono hn).trans (Ideal.map_quotient_self K).le)
  rw [Ideal.map_pow]
  refine Ideal.pow_right_mono (fun x hx => ?_) n
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨k, hk, e⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 ((Ideal.Quotient.eq_zero_iff_mem (a := π x)).1 hx)
  simpa [Ideal.Quotient.eq_zero_iff_mem.2 hk] using Ideal.mem_map_of_mem (Ideal.Quotient.mk K) (show x - k ∈ RingHom.ker π by simp [e])

theorem eq_mod (h : PEtale p f) {π : R →+* S} (hπ : Surjective π) {K : Ideal R} (hK : NilMod p (RingHom.ker π) K) {x y : B →+* R}
    (e : x.comp f = y.comp f) (c : ∀ b, π (x b) = π (y b)) (b) : x b - y b ∈ K :=
  Ideal.Quotient.eq.1 <| RingHom.congr_fun ((lifts_mod h hπ hK).ext (x := (Ideal.Quotient.mk K).comp x) (y := (Ideal.Quotient.mk K).comp y)
    (congrArg (Ideal.Quotient.mk K).comp e) (RingHom.ext fun b => by simp [c])) b

theorem lifts_lim (h : PEtale p f) {π : R →+* S} (hπ : Surjective π) (K : ℕ → Ideal R) (le : ∀ n, K (n + 1) ≤ K n)
    (hK : ∀ n, NilMod p (RingHom.ker π) (K n)) (sep : ∀ r, π r = 0 → (∀ n, r ∈ K n) → r = 0)
    (lim : ∀ s (u : ℕ → R), (∀ n, π (u n) = s) → (∀ n, u (n + 1) - u n ∈ K n) → ∃ L, π L = s ∧ ∀ n, L - u n ∈ K n) :
    Lifts f π := fun a b e => by
  have e' (t) : b (f t) = π (a t) := RingHom.congr_fun e t
  choose g g1 g2 using fun n => (lifts_mod h hπ (hK n) ((Ideal.Quotient.mk _).comp a) ((Ideal.Quotient.mk _).comp b)
    (RingHom.ext fun t => by simp [e'])).exists
  simp only [RingHom.ext_iff, RingHom.comp_apply] at g1 g2
  have (y : B) (n : ℕ) : ∃ r, π r = b y ∧ g n y = Ideal.Quotient.mk _ r := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (g n y)
    have := g2 n y
    rw [← hr, Ideal.quotientMap_mk, Ideal.Quotient.eq, Ideal.mem_map_iff_of_surjective π hπ] at this
    obtain ⟨k, hk, e⟩ := this
    exact ⟨r - k, by simp [e], by simp [hr, Ideal.Quotient.eq_zero_iff_mem.2 hk]⟩
  choose u u1 u2 using this
  have c (n) : (Ideal.Quotient.factor (le n)).comp (g (n + 1)) = g n :=
    (lifts_mod h hπ (hK n)).ext (RingHom.ext fun t => by simp [g1]) (RingHom.ext fun y => by simp [u2, u1])
  choose x x1 x2 using fun y => lim (b y) (u y) (u1 y) fun n => Ideal.Quotient.eq.1 (by simpa [u2] using RingHom.congr_fun (c n) y)
  replace x2 (y n) : Ideal.Quotient.mk (K n) (x y) = g n y := (Ideal.Quotient.eq.2 (x2 y n)).trans (u2 y n).symm
  have eq {r r' : R} (h : π r = π r' ∧ ∀ n, Ideal.Quotient.mk (K n) r = Ideal.Quotient.mk _ r') : r = r' :=
    sub_eq_zero.1 (sep _ (by simp [h.1]) fun n => Ideal.Quotient.eq.1 (h.2 n))
  let X : B →+* R :=
    { toFun := x, map_one' := eq (by simp [x1, x2]), map_zero' := eq (by simp [x1, x2])
      map_mul' _ _ := eq (by simp [x1, x2]), map_add' _ _ := eq (by simp [x1, x2]) }
  have X1 : X.comp f = a := RingHom.ext fun t => eq (r := x (f t)) (by simp [x1, x2, g1, e'])
  refine ⟨X, ⟨X1, RingHom.ext x1⟩, fun z hz => RingHom.ext fun y => ?_⟩
  have (y : B) : π (z y) = π (X y) := (RingHom.congr_fun hz.2 y).trans (x1 y).symm
  exact eq ⟨this y, fun n => Ideal.Quotient.eq.2 (eq_mod h hπ (hK n) (hz.1.trans X1.symm) this y)⟩

open TrivSqZeroExt

variable {M : Type} [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M]

def graph (D : Derivation ℤ B M) : B →+* TrivSqZeroExt B M where
  toFun b := inl b + inr (D b)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

@[simp] theorem fst_graph (D : Derivation ℤ B M) (b) : (graph D b).fst = b := add_zero _
@[simp] theorem snd_graph (D : Derivation ℤ B M) (b) : (graph D b).snd = D b := zero_add _

theorem exists_graph (h : PEtale p f) [IsAdicComplete (Ideal.span {(p : B)}) M] (a : A →+* TrivSqZeroExt B M)
    (ha : ∀ t, (a t).fst = f t) : ∃! D : Derivation ℤ B M, (graph D).comp f = a := by
  have mem (n : ℕ) (r : TrivSqZeroExt B M) (hr : r.fst = 0) :
      r ∈ Ideal.span {(p : TrivSqZeroExt B M) ^ n} ↔ r.snd ∈ (Ideal.span {(p : B)} ^ n • ⊤ : Submodule B M) := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton,
      ← inl_natCast, inl_pow]
    generalize (p : B) ^ n = q
    exact ⟨fun ⟨t, e⟩ => ⟨t.snd, trivial, by simp [e]⟩, fun ⟨m, _, e⟩ => ⟨inr m, by ext <;> simp [hr, e]⟩⟩
  have L : Lifts f (fstHom B B M).toRingHom := by
    refine lifts_lim h (fun b => ⟨inl b, rfl⟩) (fun n => .span {(p : TrivSqZeroExt B M) ^ n})
      (fun n => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ n.le_succ)) (fun n => ⟨⟨2, ?_⟩, n, Ideal.subset_span rfl⟩)
      (fun r hr H => TrivSqZeroExt.ext hr (IsHausdorff.haus' (I := .span {(p : B)}) _ fun n => SModEq.zero.2 ((mem n r hr).1 (H n))))
      fun s u (h1 : ∀ n, (u n).fst = s) h2 => ?_
    · rw [sq]
      refine Ideal.mul_le.2 fun x (hx : x.fst = 0) y (hy : y.fst = 0) => ?_
      rw [show x * y = 0 by ext <;> simp [hx, hy]]; exact zero_mem _
    · obtain ⟨L, hL⟩ := ArtinSoluble.CA.exists_lim (.span {(p : B)}) (fun n => (u n).snd) fun n => (mem n _ (by simp [h1])).1 (h2 n)
      exact ⟨inl s + inr L, add_zero s, fun n => (mem n _ (by simp [h1])).2 (by simpa using hL n)⟩
  obtain ⟨x, ⟨rfl, e⟩, u⟩ := L a (.id B) (RingHom.ext fun t => (ha t).symm)
  have e (b) : (x b).fst = b := RingHom.congr_fun e b
  let d : B →+ M := .mk' (fun b => (x b).snd) (by simp)
  refine ⟨.mk' d.toIntLinearMap (by simp [d, e]), RingHom.ext fun t => by ext <;> simp [d, e], fun D hD => ?_⟩
  ext b
  exact (snd_graph D b).symm.trans (congrArg (fun x : B →+* TrivSqZeroExt B M => (x b).snd) (u (graph D) ⟨hD, RingHom.ext (fst_graph D)⟩))

end ArtinAllFields.RelPerf
