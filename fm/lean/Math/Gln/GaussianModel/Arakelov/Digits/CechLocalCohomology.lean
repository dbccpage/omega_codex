import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex

namespace Arakelov.Digit
open Finset RamanujanBound Koszul
variable {R Γ σ τ V V' : Type} [CommRing R] [AddCommGroup Γ] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [LinearOrder σ] [LinearOrder τ]
  {K L : Γ → AddSubgroup V} {M : Γ → AddSubgroup V'} {r r' : R} {g a a' : Γ} {q : ℕ}

def Acts (K : Γ → AddSubgroup V) (r : R) (a : Γ) : Prop := ∀ ⦃g v⦄, v ∈ K g → r • v ∈ K (g + a)

namespace Acts
theorem one : Acts K (1 : R) 0 := by simp [Acts]
theorem mem (h : Acts K r a) {v} (m : v ∈ K g) (e : g + a = a') : r • v ∈ K a' := e ▸ h m
theorem mul (h : Acts K r a) (k : Acts K r' a') : Acts K (r * r') (a + a') := fun _ v m => mul_smul r r' v ▸ h.mem (k m) (by abel)

theorem prod {α : Type} {s : Finset α} {r : α → R} {a : α → Γ} (h : ∀ j, Acts K (r j) (a j)) : Acts K (∏ j ∈ s, r j) (∑ j ∈ s, a j) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons j s _ ih => rw [prod_cons, sum_cons]; exact (h j).mul ih

theorem pow (h : Acts K r a) (n : ℕ) : Acts K (r ^ n) (n • a) := by simpa using prod (s := range n) fun _ => h
end Acts

def chains (K : Γ → AddSubgroup V) (e : σ → Γ) (g : Γ) : AddSubgroup (Finset σ → V) where
  carrier := {c | ∀ T, c T ∈ K (g + ∑ j ∈ T, e j)}
  zero_mem' _ := zero_mem _
  add_mem' a b T := add_mem (a T) (b T)
  neg_mem' a T := neg_mem (a T)

def Exact (K : Γ → AddSubgroup V) (s : σ → R) (e : σ → Γ) (g : Γ) (q : ℕ := 0) : Prop :=
  ∀ c ∈ chains K e g, (∀ T, #T < q → c T = 0) → d s c = 0 → ∃ b ∈ chains K e g, d s b = c

abbrev kernel (M : Γ → AddSubgroup V') (f : V' →ₗ[R] V) (g : Γ) : AddSubgroup V' := M g ⊓ f.ker.toAddSubgroup

section
variable {s : σ → R} {e : σ → Γ} {c : Finset σ → V} {f : V' →ₗ[R] V}

theorem d_mem_chains (h : ∀ j, Acts K (s j) (e j)) (m : c ∈ chains K e g) : d s c ∈ chains K e g :=
  fun T => sum_mem fun j k => zsmul_mem ((h j).mem (m _) (by rw [add_assoc, sum_erase_add _ _ k])) _

theorem d_low (h : ∀ T, #T < q → c T = 0) (T) (l : #T < q + 1) : d s c T = 0 :=
  sum_eq_zero fun j m => by simp [h (T.erase j) (by have := card_erase_lt_of_mem m; omega)]

omit [LinearOrder σ] in
theorem exists_lift (low : ∀ T, #T < q → c T = 0) (h : ∀ T, q ≤ #T → ∃ v ∈ M (g + ∑ j ∈ T, e j), f v = c T) :
    ∃ b ∈ chains M e g, (∀ T, #T < q → b T = 0) ∧ f ∘ b = c := by
  choose! b m k using h
  refine ⟨fun T => if q ≤ #T then b T else 0, fun T => ?_, fun T l => ite_eq_right l.not_ge, funext fun T => ?_⟩ <;> dsimp <;> split <;> simp_all

theorem Exact.image (h : Exact M s e g) (k : Exact (kernel M f) s e g (q + 1)) (acts : ∀ j, Acts M (s j) (e j)) :
    Exact (fun g => (M g).map f.toAddMonoidHom) s e g q := fun c m low z => by
  obtain ⟨b, hb, low', rfl⟩ := exists_lift (M := M) (f := f) low fun T _ => m T
  obtain ⟨a, ha, p⟩ := k (d s b) (fun T => ⟨d_mem_chains acts hb T, congrFun ((d_comp ..).symm.trans z) T⟩) (d_low low') (d_d ..)
  obtain ⟨y, hy, r⟩ := h (b - a) (sub_mem hb fun T => (ha T).1) (by simp) (by simp [p])
  exact ⟨f ∘ y, fun T => ⟨_, hy T, rfl⟩, by rw [d_comp, r]; exact funext fun T => by simpa using (ha T).2⟩

theorem exact_of_division [Fintype σ] (acts : ∀ j, Acts K (s j) (e j)) (D : σ → V →+ V) (mem : ∀ j g v, v ∈ K (g + e j) → D j v ∈ K g)
    (inv : ∀ j v, D j (s j • v) = v) (other : ∀ j l, j ≠ l → ∀ v, D j (s l • v) = s l • D j v) (comm : ∀ j l v, D j (D l v) = D l (D j v))
    (top : ∀ v ∈ K (g + ∑ j, e j), (∀ j, D j v = 0) → v = 0) : Exact K s e g := fun c m _ z => by
  have (S : Finset σ) : ∃ b ∈ chains K e g, ∀ j ∈ S, ∀ T, D j ((c - d s b) T) = 0 ∧ (j ∉ T → (c - d s b) T = 0) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert j S new ih =>
      obtain ⟨b, hb, p⟩ := ih
      have m := sub_mem m (d_mem_chains acts hb)
      have z : d s (c - d s b) = 0 := by simpa
      refine ⟨b + contract j (D j ∘ (c - d s b)), add_mem hb fun T => ?_, ?_⟩
      · unfold contract; split
        exacts [zero_mem _, zsmul_mem (mem _ _ _ (by rw [add_assoc, add_comm _ (e j), ← sum_insert ‹_›]; exact m _)) _]
      rw [map_add, ← sub_sub]
      generalize c - d s b = c at p z
      have one (T) : d s (D j ∘ c) T = if j ∈ T then sign j T • (s j • D j (c (T.erase j)) - c (T.erase j)) else 0 := by
        rw [← sub_zero (d s _ T), ← show D j (d s c T) = 0 by simp [z], d_apply, d_apply, map_sum, ← sum_sub_distrib]
        refine (sum_congr rfl fun l _ => ?_).trans ((sum_ite_eq T j fun _ => sign j T • (s j • D j (c (T.erase j)) - c (T.erase j))).trans ?_)
        · by_cases n : j = l <;> simp [n, inv, other, smul_sub]
        · simp [← map_sum, ← d_apply, z, -map_zsmul]
      have two (T) : (c - d s (contract j (D j ∘ c))) T = if j ∈ T then c T - s j • D j (c T) else 0 := by
        rw [Pi.sub_apply, eq_sub_of_add_eq (d_contract ..), contract, one]
        by_cases n : j ∈ T <;> simp [n, sign_insert, smul_smul, Koszul.sign_mul_self]
      simp only [two, forall_mem_insert]
      refine ⟨fun T => by split <;> simp [*], fun l k T => ⟨?_, fun n => by simp [(p l k T).2 n]⟩⟩
      split <;> simp [other l j (ne_of_mem_of_not_mem k new), comm l, (p l k T).1]
  obtain ⟨b, hb, p⟩ := this univ
  refine ⟨b, hb, (sub_eq_zero.1 (funext fun T => ?_)).symm⟩
  obtain rfl | n := eq_or_ne T univ
  · exact top _ (sub_mem m (d_mem_chains acts hb) _) fun j => (p j (mem_univ _) _).1
  · obtain ⟨j, n⟩ := not_forall.1 (mt eq_univ_of_forall n); exact (p j (mem_univ _) _).2 n
end

variable (σ R Γ) in
structure Cover where
  x : σ → R
  h : Γ
  z : R := 1
  w : Γ := by exact 0

namespace Cover
variable (C : Cover R Γ σ)

structure Acts (K : Γ → AddSubgroup V) : Prop where
  x (j) : Digit.Acts K (C.x j) C.h
  z : Digit.Acts K C.z C.w

def raise (n : ℕ) : Module.End R (Finset σ → V) := .pi fun T => (C.z * ∏ j ∈ T, C.x j) ^ n • .proj T

abbrev level (K : Γ → AddSubgroup V) (g : Γ) (m : ℕ) := chains K (fun _ : σ => m • C.h) (g + m • C.w)

def Good (K : Γ → AddSubgroup V) (g : Γ) (q : ℕ := 0) : Prop :=
  ∀ m, ∀ c ∈ C.level K g m, (∀ T, #T < q → c T = 0) → d (C.x · ^ m) c = 0 → ∃ n, ∃ b ∈ C.level K g (m + n), d (C.x · ^ (m + n)) b = C.raise n c

structure Onto (f : V' →ₗ[R] V) (M : Γ → AddSubgroup V') (K : Γ → AddSubgroup V) (g : Γ) : Prop where
  mem {a v} : v ∈ M a → f v ∈ K a
  out (m t : ℕ) (j) : ∀ v ∈ K (g + m • C.w + t • C.h), ∃ n : ℕ, ∃ y ∈ M (g + m • C.w + t • C.h + n • (C.w + C.h)), f y = (C.z * C.x j) ^ n • v

variable {C} {c : Finset σ → V} {m n : ℕ} {f : V' →ₗ[R] V}

omit [LinearOrder σ] in
theorem raise_apply (T) : C.raise n c T = (C.z * ∏ j ∈ T, C.x j) ^ n • c T := rfl

theorem raise_raise : C.raise n (C.raise m c) = C.raise (m + n) c := by ext; simp [raise_apply, smul_smul, pow_add, mul_comm]

theorem raise_comp {c} : C.raise n (f ∘ c) = f ∘ C.raise n c := by ext; simp [raise_apply]

theorem d_raise : d (C.x · ^ (m + n)) (C.raise n c) = C.raise n (d (C.x · ^ m) c) := by
  ext T
  simp only [d_apply, raise_apply, smul_sum]
  exact sum_congr rfl fun j k => by rw [← mul_prod_erase _ _ k]; module

theorem Acts.raise (h : C.Acts K) (k : c ∈ C.level K g m) (n) : C.raise n c ∈ C.level K g (m + n) :=
  fun T => ((h.z.mul (.prod h.x)).pow n).mem (k T) (by simp only [sum_const]; module)

theorem good_of_exact (h : ∀ m : ℕ, Exact K (C.x · ^ m) (fun _ => m • C.h) (g + m • C.w)) : C.Good K g :=
  fun m c a l z => have ⟨b, p, e⟩ := h m c a l z; ⟨0, b, p, e.trans (by ext; simp [raise_apply])⟩

theorem Good.mono {p} (h : C.Good K g p) (l : p ≤ q) : C.Good K g q := fun m c a low => h m c a fun T k => low T (k.trans_le l)

theorem Good.empty (h : C.Good K g) (a : c ∈ C.level K g m) (z : d (C.x · ^ m) c = 0) : ∃ n, C.raise n c ∅ = 0 :=
  have ⟨n, _, _, e⟩ := h m c a (by simp) z; ⟨n, e ▸ rfl⟩

theorem Good.of_le (h : C.Good K g 1) (k : C.Good L g) (le : K ≤ L) (acts : C.Acts K) : C.Good K g := fun m c a _ z => by
  obtain ⟨n, e⟩ := k.empty (fun T => le _ (a T)) z
  obtain ⟨n', r⟩ := h _ _ (acts.raise a n) (by simpa) (by rw [d_raise, z, map_zero])
  exact ⟨n + n', by simpa only [raise_raise, add_assoc] using r⟩

variable [Fintype σ]

theorem Onto.lift (o : C.Onto f M K g) (h : C.Good M g) (k : C.Good (kernel M f) g (q + 2)) (acts : C.Acts M) (a : c ∈ C.level K g m)
    (low : ∀ T, #T < q + 1 → c T = 0) (z : d (C.x · ^ m) c = 0) : ∃ n, ∃ b ∈ C.level M g (m + n), d (C.x · ^ (m + n)) (f ∘ b) = C.raise n c := by
  have this T : ∀ᶠ n in Filter.atTop, q + 1 ≤ #T → ∃ v ∈ M (g + (m + n) • C.w + ∑ _j ∈ T, (m + n) • C.h), f v = C.raise n c T := by
    refine Filter.eventually_imp_distrib_left.2 fun l => ?_
    obtain ⟨j, mem⟩ := card_pos.1 (q.succ_pos.trans_le l)
    obtain ⟨n, y, p, e⟩ := o.out m (#T * m) j (c T) (by simpa [mul_smul] using a T)
    refine Filter.eventually_atTop.2 ⟨n, fun _ l => ?_⟩
    obtain ⟨n', rfl⟩ := exists_add_of_le l
    refine ⟨_, (((Digit.Acts.prod (s := T.erase j) acts.x).pow n).mul ((acts.z.mul (.prod (s := T) acts.x)).pow n')).mem p ?_, ?_⟩
    · simp only [sum_const, ← card_erase_add_one mem]; module
    · rw [map_smul, e, raise_apply, ← mul_prod_erase _ _ mem]; module
  obtain ⟨n, p⟩ := (Filter.eventually_all.2 this).exists
  obtain ⟨b, hb, low, e⟩ := exists_lift (fun T l => by simp [raise_apply, low T l]) p
  obtain ⟨n', y, hy, r⟩ := k (m + n) (d (C.x · ^ (m + n)) b)
    (fun T => ⟨d_mem_chains (fun j => (acts.x j).pow _) hb T, congrFun (show f ∘ d _ b = 0 by rw [← d_comp, e, d_raise, z, map_zero]) T⟩) (d_low low) (d_d ..)
  obtain ⟨n'', v, hv, s⟩ := h _ (C.raise n' b - y) (sub_mem (acts.raise hb n') fun T => (hy T).1) (by simp) (by rw [map_sub, d_raise, r, sub_self])
  refine ⟨n + n' + n'', v, ?_⟩
  simp only [← add_assoc]
  refine ⟨hv, ?_⟩
  rw [d_comp, s, ← raise_raise, ← raise_raise, ← e]
  exact funext fun T => by simp [raise_apply, show f (y T) = 0 from (hy T).2]

theorem Onto.good (o : C.Onto f M K g) (h : C.Good M g) (k : C.Good (kernel M f) g (q + 2)) (acts : C.Acts M) : C.Good K g (q + 1) :=
  fun _ _ a low z => have ⟨n, _, m, e⟩ := o.lift h k acts a low z; ⟨n, _, fun T => o.mem (m T), e⟩

theorem Onto.onto (o : C.Onto f M K g) (h : C.Good M g) (k : C.Good (kernel M f) g 2) (good : C.Good L g) (le : K ≤ L) (acts : C.Acts M) (acts' : C.Acts K)
    {v} (m : v ∈ K g) :
    ∃ n : ℕ, ∃ y ∈ M (g + n • C.w), f y = C.z ^ n • v := by
  have a : Pi.single ∅ v ∈ C.level K g 0 := fun T => by by_cases e : T = ∅ <;> simp [e, m]
  obtain ⟨n, b, hb, e⟩ := o.lift h k acts (d_mem_chains (fun j => (acts'.x j).pow 0) a) (d_low (by simp)) (d_d ..)
  obtain ⟨n', r⟩ := good.empty (c := C.raise n (Pi.single ∅ v) - f ∘ b) (fun T => le _ (sub_mem (acts'.raise a n T) (o.mem (hb T))))
    ((map_sub ..).trans (sub_eq_zero.2 (d_raise.trans e.symm)))
  exact ⟨n' + n, _, (acts.z.pow n').mem (hb ∅) (by simp; module), .symm (by simpa [raise_apply, smul_sub, sub_eq_zero, pow_add, mul_smul] using r)⟩

theorem Acts.kernel (h : C.Acts M) (f : V' →ₗ[R] V) : C.Acts (kernel M f) :=
  ⟨fun j _ _ m => ⟨h.x j m.1, f.ker.smul_mem _ m.2⟩, fun _ _ m => ⟨h.z m.1, f.ker.smul_mem _ m.2⟩⟩

theorem good_of_resolved {α : Type*} {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module R (V a)] (M K : ∀ a, Γ → AddSubgroup (V a))
    (good : ∀ a, C.Good (M a) g) (acts : ∀ a, C.Acts (M a)) (next : ∀ a, ∃ b f, C.Onto f (M b) (K a) g ∧ K b = kernel (M b) f) (a) : C.Good (K a) g 1 := by
  suffices ∀ p q, Fintype.card σ ≤ p + q → ∀ a, C.Good (K a) g (q + 1) from this _ 0 le_rfl a
  intro p
  induction p with
  | zero => exact fun q l a m c _ low _ => ⟨0, 0, zero_mem _, by simp [show c = 0 from funext fun T => low T (by have := T.card_le_univ; omega)]⟩
  | succ p ih => exact fun q l a => have ⟨b, _, o, e⟩ := next a; o.good (good b) (e ▸ ih (q + 1) (by omega) b) (acts b)

theorem Good.pi {α : Type} [Finite α] {K : α → Γ → AddSubgroup V} {L : Γ → AddSubgroup (α → V)} (h : ∀ a, C.Good (K a) g) (acts : ∀ a, C.Acts (K a))
    (e : ∀ g v, v ∈ L g ↔ ∀ a, v a ∈ K a g) : C.Good L g := fun m c hc _ z => by
  have this a : ∀ᶠ n in Filter.atTop, ∃ b ∈ C.level (K a) g (m + n), d (C.x · ^ (m + n)) b = C.raise n (c · a) := by
    obtain ⟨n, b, p, e⟩ := h a m (c · a) (fun T => (e ..).1 (hc T) a) (by simp) ((d_comp _ (.proj (R := R) (φ := fun _ => V) a) c).trans (by rw [z]; rfl))
    refine Filter.eventually_atTop.2 ⟨n, fun _ l => ?_⟩
    obtain ⟨n', rfl⟩ := exists_add_of_le l
    rw [← add_assoc]
    exact ⟨_, (acts a).raise p n', by rw [d_raise, e, raise_raise]⟩
  obtain ⟨n, p⟩ := (Filter.eventually_all.2 this).exists
  choose b p r using p
  exact ⟨n, fun T a => b a T, fun T => (e ..).2 (p · T), funext₂ fun T a => (congrFun ((d_comp (C.x · ^ (m + n)) (.proj (R := R) (φ := fun _ => V) a) fun T a => b a T).symm.trans (r a)) T :)⟩

omit [Fintype σ] [LinearOrder σ] in
theorem Acts.twist (h : C.Acts K) (a) : C.Acts (K <| · + a) := ⟨fun j _ _ m => (h.x j).mem m (by abel), fun _ _ m => h.z.mem m (by abel)⟩

omit [Fintype σ] in
theorem good_twist : C.Good (K <| · + a) g q ↔ C.Good K (g + a) q := by
  have this m : C.level (K <| · + a) g m = C.level K (g + a) m := AddSubgroup.ext fun c => forall_congr' fun T => by dsimp only; rw [iff_iff_eq]; congr 2; abel
  simp only [Good, this]

omit [Fintype σ] in
theorem good_bot : C.Good (fun _ => (⊥ : AddSubgroup V)) g := fun _ c m _ _ => ⟨0, 0, zero_mem _, by simp [show c = 0 from funext m]⟩

variable [Fintype τ] {s : τ → R} {e : τ → Γ}

theorem Acts.chains (h : C.Acts K) : C.Acts (chains K e) := ⟨fun j _ _ m T => (h.twist _).x j (m T), fun _ _ m T => (h.twist _).z (m T)⟩

theorem exact (acts : C.Acts K) (good : ∀ T, C.Good K (g + ∑ j ∈ T, e j)) (o : C.Onto (d s) (chains K e) (kernel (chains K e) (d s)) g)
    {c} (m : c ∈ chains K e g) (z : d s c = 0) : ∃ n : ℕ, ∃ b ∈ chains K e (g + n • C.w), d s b = C.z ^ n • c :=
  have h : C.Good (chains K e) g := .pi (fun T => good_twist.2 (good T)) (fun _ => acts.twist _) fun _ _ => .rfl
  have k := good_of_resolved (fun _ : Unit => chains K e) (fun _ => kernel (chains K e) (d s)) (fun _ => h) (fun _ => acts.chains) (fun _ => ⟨(), _, o, rfl⟩) ()
  o.onto h (k.mono one_le_two) h (fun _ => inf_le_left) acts.chains (acts.chains.kernel _) ⟨m, z⟩

theorem good_last (acts : C.Acts K) (good : ∀ T ≠ univ, C.Good K (g + ∑ j ∈ T, e j)) (o : C.Onto (d s) (chains K e) (kernel (chains K e) (d s)) g) :
    C.Good K (g + ∑ j, e j) 1 := by
  let N (p : ℤ) : Submodule R (Finset τ → V) := .pi {T | #T ≠ p} fun _ => ⊥
  let M (p a) := chains K e a ⊓ (N p).toAddSubgroup
  have act (p) : C.Acts (M p) := ⟨fun j _ _ m => ⟨acts.chains.x j m.1, (N p).smul_mem _ m.2⟩,
    fun _ _ m => ⟨acts.chains.z m.1, (N p).smul_mem _ m.2⟩⟩
  have fine (p : ℤ) (l : p < Fintype.card τ) : C.Good (M p) g := by
    refine .pi (K := fun T => if #T = p then (K <| · + ∑ j ∈ T, e j) else fun _ => ⊥) (fun T => ?_) (fun T => ?_) fun a v => forall_and.symm.trans (forall_congr' fun T => ?_)
    · split; exacts [good_twist.2 (good T (by rintro rfl; simp_all)), good_bot]
    · split; exacts [acts.twist _, ⟨by simp [Digit.Acts], by simp [Digit.Acts]⟩]
    · split <;> simp +contextual [*]
  have shift {T : Finset τ} {j} (m : j ∈ T) : (#(T.erase j) : ℤ) = #T - 1 := by have := card_erase_add_one m; omega
  have onto (p) : C.Onto (d s) (M (p - 1)) (kernel (M p) (d s)) g := by
    refine ⟨fun {_ v} m => ⟨⟨(o.mem m.1).1, fun T n => sum_eq_zero fun j k => ?_⟩, d_d ..⟩, fun m t j v k => ?_⟩
    · rw [show v (T.erase j) = 0 from m.2 _ (by simpa [shift k] using n)]; simp
    obtain ⟨n, y, hy, e⟩ := o.out m t j v ⟨k.1.1, k.2⟩
    refine ⟨n, fun T => if #T = p - 1 then y T else 0, ⟨fun T => by dsimp only; split; exacts [hy T, zero_mem _], fun T n => ite_eq_right n⟩, funext fun T => ?_⟩
    by_cases c : #T = p
    · exact e ▸ sum_congr rfl fun j k => by simp [shift k, c]
    · exact (sum_eq_zero fun j k => by simp [shift k, c]).trans (Eq.symm ((N p).smul_mem _ k.1.2 T c))
  have ker := good_of_resolved (fun p : Set.Iio (Fintype.card τ : ℤ) => M p) (fun p => kernel (M p) (d s)) (fun p => fine p p.2) (fun _ => act _)
    (fun p => ⟨⟨p - 1, (sub_one_lt p.1).trans (Set.mem_Iio.1 p.2)⟩, _, onto p, rfl⟩) ⟨_, sub_one_lt (Fintype.card τ : ℤ)⟩
  have o := onto (Fintype.card τ)
  let f : (Finset τ → V) →ₗ[R] V := .proj univ ∘ₗ d s
  have card {T : Finset τ} : (#T : ℤ) = Fintype.card τ ↔ T = univ := by simp [card_eq_iff_eq_univ]
  refine good_twist.1 (Onto.good (f := f) ⟨fun m => (o.mem m).1.1 univ, fun m t j v k => ?_⟩ (fine _ (sub_one_lt _)) ?_ (act _))
  · obtain ⟨n, y, hy, e⟩ := o.out m t j (Pi.single univ v) ⟨⟨fun T => by by_cases e : T = univ <;> simp [e, k], fun T n => Pi.single_eq_of_ne (mt card.2 n) _⟩,
      funext fun T => sum_eq_zero fun j _ => by simp [show T.erase j ≠ univ from fun e => by simpa using congr(j ∈ $e)]⟩
    exact ⟨n, y, hy, by simp [f, e]⟩
  · convert ker.mono one_le_two using 1
    ext a v
    exact and_congr_right fun m => ⟨fun z => funext fun T => (eq_or_ne T univ).elim (· ▸ z) fun n => (o.mem m).1.2 T (mt card.1 n), fun z => congrFun z univ⟩

end Cover
end Arakelov.Digit
