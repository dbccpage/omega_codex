import Mathlib

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
structure egD (p : ℕ) {J Z A : Type} [Group J] [Group Z] (P H : Subgroup J) (ρ : Z →* Equiv.Perm A) where
  X : Type
  t : X → J → X
  M : Z → X → X → Prop
  r : X → X → Prop
  a : X → A → Prop
  z : X → Prop
  R : Set A
  tt : ∀ x d d', t (t x d) d' = t x (d * d')
  t1 : ∀ x, t x 1 = x
  me : ∀ σ x, ∃ y, M σ x y
  mm : ∀ {σ σ' x y w}, M σ x y → M σ' y w → M (σ' * σ) x w
  mi : ∀ {σ x y}, M σ x y → M σ⁻¹ y x
  mt : ∀ {σ x y} d, M σ x y → M σ (t x d) (t y d)
  rs : ∀ {x y}, r x y → r y x
  rt : ∀ {x y w}, r x y → r y w → r x w
  rp : ∀ x d, r x (t x d) ↔ d ∈ P
  rd : ∀ {x y} d, r x y → r (t x d) (t y d)
  rm : ∀ {σ x y x' y'}, r x y → M σ x x' → M σ y y' → r x' y'
  am : ∀ {σ w x y}, w ∈ R → a x w → M σ x y → a y (ρ σ w)
  ar : ∀ {w x y}, w ∈ R → a x w → a y w → ∃ κ, r y (t x κ)
  ro : ∀ {w} w', w ∈ R → (w' ∈ R ↔ ∃ σ, ρ σ w = w')
  zm : ∀ {σ x y}, z x → M σ x y → z y
  zt : ∀ {x d}, z x → d ∈ H → z (t x d)
  za : ∀ {x}, z x → ∃ w ∈ R, a x w
  zu : ∀ {x y}, z x → z y → r x y → ∃ d, M 1 x (t y d)
  fi : R.Finite
  nt : R.Nontrivial
  cl : ∀ ε : J → ZMod p, (∀ d ∈ P, ε d = 0) → (∀ d d', ε (d * d') = ε d + ε d') → (∃ d, ε d ≠ 0) → ∀ w ∈ R, ∀ w' ∈ R, w' ≠ w → ∃ σ, (∀ y ∈ R, ρ σ y = y) ∧
    ∀ x x' κ κ', a x w → a x' w' → (∃ y, M σ x y ∧ r y (t x κ)) → (∃ y, M σ x' y ∧ r y (t x' κ')) → ε κ ≠ ε κ'
namespace egD
variable {p : ℕ} {J Z A : Type} [Group J] [Group Z] {P H : Subgroup J} {ρ : Z →* Equiv.Perm A} {D D' : egD p P H ρ} {σ s : Z} {x y : D.X} {x' : D'.X} {κ κ' : J} {w w' : A}
def K (σ : Z) (x : D.X) (κ : J) : Prop := ∃ y, D.M σ x y ∧ D.r y (D.t x κ)
theorem m1 (x : D.X) : D.M 1 x x := let ⟨_, m⟩ := D.me 1 x; by simpa using D.mm m (D.mi m)
theorem r0 (x : D.X) : D.r x x := by simpa [D.t1] using (D.rp x 1).2 P.one_mem
theorem k_one (m : κ ∈ P) : K 1 x κ := ⟨x, m1 x, (D.rp x κ).2 m⟩
theorem k_mul (a : K σ x κ) (b : K s x κ') : K (σ * s) x (κ * κ') := by
  obtain ⟨y, a1, a2⟩ := a
  obtain ⟨u, b1, b2⟩ := b
  obtain ⟨u', c⟩ := D.me σ u
  exact ⟨u', D.mm b1 c, D.rt (D.rm b2 c (D.mt κ' a1)) (D.tt .. ▸ D.rd κ' a2)⟩
theorem k_inv (a : K σ x κ) : K σ⁻¹ x κ⁻¹ := by
  obtain ⟨y, a1, a2⟩ := a
  obtain ⟨u, c⟩ := D.me σ⁻¹ x
  have := D.rd κ⁻¹ (D.rm a2 (D.mi a1) (D.mt κ c))
  rw [D.tt, mul_inv_cancel, D.t1] at this
  exact ⟨u, c, D.rs this⟩
theorem k_pow (a : K σ x κ) (n : ℕ) : K (σ ^ n) x (κ ^ n) := by
  induction n with
  | zero => simpa using k_one P.one_mem
  | succ n i => simpa only [pow_succ] using k_mul i a
theorem f_pow (a : D.M σ x (D.t x κ)) (n : ℕ) : D.M (σ ^ n) x (D.t x (κ ^ n)) := by
  induction n with
  | zero => simpa [D.t1] using m1 x
  | succ n i => simpa only [pow_succ, D.tt] using D.mm a (D.mt κ i)
theorem relation_of_conj (m : D.M s x y) (a : K (s⁻¹ * σ * s) x κ) : K σ y κ := by
  obtain ⟨u, a1, a2⟩ := a
  obtain ⟨u', c⟩ := D.me s u
  exact ⟨u', by simpa [mul_assoc] using D.mm (D.mm (D.mi m) a1) c, D.rm a2 c (D.mt κ m)⟩
theorem k_r (h : D.r y (D.t x κ')) (a : K σ x κ) : K σ y (κ'⁻¹ * κ * κ') := by
  obtain ⟨u, a1, a2⟩ := a
  obtain ⟨u', c⟩ := D.me σ y
  refine ⟨u', c, D.rt (D.rm h c (D.mt κ' a1)) (D.rt (D.rd κ' a2) ?_)⟩
  simpa [D.tt, mul_assoc] using D.rd (κ'⁻¹ * κ * κ') (D.rs h)
theorem k_ex (m : w ∈ D.R) (a : D.a x w) (e : ρ σ w = w) : ∃ κ, K σ x κ := by
  obtain ⟨y, c⟩ := D.me σ x
  obtain ⟨κ, h⟩ := D.ar m a (e ▸ D.am m a c)
  exact ⟨κ, y, c, h⟩
theorem z_eq (z : D.z x) (z' : D.z y) {u} (m : D.M σ x u) (h : D.r u y) : ∃ d ∈ P, D.M σ x (D.t y d) := by
  obtain ⟨d, e⟩ := D.zu (D.zm z m) z' h
  exact ⟨d, (D.rp y d).1 (D.rt (D.rs h) (D.rm (r0 u) (m1 u) e)), by simpa using D.mm m e⟩
theorem k_f (z : D.z x) (a : K σ x κ) (m : κ ∈ H) : ∃ d ∈ P, D.M σ x (D.t x (κ * d)) := by
  obtain ⟨y, a1, a2⟩ := a
  simpa only [D.tt] using z_eq z (D.zt z m) a1 a2
theorem conj_apply_eq_self_of_fixed (e : ρ σ (ρ s w) = ρ s w) : ρ (s⁻¹ * σ * s) w = w := by simp [e]
section
variable (fr : ∀ S : Subgroup J, P ≤ S → S ≠ ⊤ → ∃ l : J →* Multiplicative (ZMod p), S ≤ l.ker ∧ l.ker ≠ ⊤)
include fr
theorem fb (m : w ∈ D.R) (a : D.a x w) (κ : J) : ∃ σ, ρ σ w = w ∧ K σ x κ := by
  let S : Subgroup J := ⟨⟨⟨{κ | ∃ σ, ρ σ w = w ∧ K σ x κ}, fun ⟨σ, a, b⟩ ⟨s, c, d⟩ => ⟨σ * s, by simp [a, c], k_mul b d⟩⟩, 1, by simp, k_one P.one_mem⟩,
    fun ⟨σ, a, b⟩ => ⟨σ⁻¹, by rw [map_inv, Equiv.Perm.inv_eq_iff_eq, a], k_inv b⟩⟩
  have le : P ≤ S := fun d o => ⟨1, by simp, k_one o⟩
  refine (by_contra fun n => ?_ : S = ⊤).ge (Subgroup.mem_top κ)
  obtain ⟨l, l1, l2⟩ := fr S le n
  obtain ⟨w', m', e⟩ := D.nt.exists_ne w
  obtain ⟨σ, s1, s2⟩ := D.cl (fun d => (l d).toAdd) (fun d o => l1 (le o)) (by simp) (by_contra fun c => l2 (top_unique fun d _ => by_contra fun o => c ⟨d, o⟩)) w m w' m' e
  obtain ⟨s, rfl⟩ := (D.ro _ m).1 m'
  obtain ⟨y, c⟩ := D.me s x
  obtain ⟨κ, k⟩ := k_ex m a (s1 w m)
  have f := conj_apply_eq_self_of_fixed (s1 _ m')
  obtain ⟨κ', k'⟩ := k_ex m a f
  exact s2 x y κ κ' a (D.am m a c) k (relation_of_conj c k') ((l1 ⟨σ, s1 w m, k⟩).trans (l1 ⟨_, f, k'⟩).symm)
theorem tr (z : D.z x) (z' : D.z y) : ∃ σ, ∃ d ∈ P, D.M σ x (D.t y d) := by
  obtain ⟨w, m, a⟩ := D.za z
  obtain ⟨w', m', a'⟩ := D.za z'
  obtain ⟨s, rfl⟩ := (D.ro _ m).1 m'
  obtain ⟨u, c⟩ := D.me s x
  obtain ⟨κ, h⟩ := D.ar m' (D.am m a c) a'
  obtain ⟨σ, -, u', c', h'⟩ := fb fr m' (D.am m a c) κ
  exact ⟨_, z_eq z z' (D.mm c c') (D.rt h' (D.rs h))⟩
end
theorem pw (le : P ≤ H) {q : ℕ} (q0 : q ≠ 0) (hq : ∀ d, d ^ q ∈ H) (z : D.z x) (σ : Z) : ∃ n ≠ 0, ∃ κ ∈ H, D.M (σ ^ n) x (D.t x κ) := by
  obtain ⟨w, m, a⟩ := D.za z
  obtain ⟨i, j, l, e⟩ := D.fi.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => ρ (σ ^ n) w) fun n => (D.ro _ m).2 ⟨_, rfl⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt l
  obtain ⟨κ, k⟩ := k_ex (σ := σ ^ (n + 1)) m a ((ρ (σ ^ i)).injective (by rw [e, add_assoc, pow_add σ i, map_mul]; rfl))
  obtain ⟨d, o, f⟩ := k_f z (k_pow k q) (hq κ)
  exact ⟨(n + 1) * q, by positivity, _, H.mul_mem (hq κ) (le o), pow_mul σ _ q ▸ f⟩
variable [Fact p.Prime] {F : Set (J → ℤ_[p])} {E : J → ℤ_[p]}
theorem map_pow_eq_mul_of_additive_on (h : ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b) (m : κ ∈ H) (n : ℕ) : E (κ ^ n) = n * E κ := by
  induction n with
  | zero => simpa using h 1 H.one_mem 1 H.one_mem
  | succ n i => rw [pow_succ, h _ (H.pow_mem m n) _ m, i]; push_cast; ring
variable (F x x') in
def CurveAuxiliaryCondition : Prop := ∃ σ, ∃ κ ∈ H, ∃ κ' ∈ H, D.M σ x (D.t x κ) ∧ D'.M σ x' (D'.t x' κ') ∧ ∃ E ∈ F, E κ ≠ E κ'
theorem CurveAuxiliaryCondition.symm (h : CurveAuxiliaryCondition x x' F) : CurveAuxiliaryCondition x' x F := let ⟨σ, κ, a, κ', b, c, d, E, e, f⟩ := h; ⟨σ, κ', b, κ, a, d, c, E, e, f.symm⟩
variable (le : P ≤ H) (hF : ∀ E ∈ F, ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b)
include le hF
theorem all {q : ℕ} (q0 : q ≠ 0) (hq : ∀ d, d ^ q ∈ H) {I : Type} [Finite I] {D : I → egD p P H ρ} {x : ∀ i, (D i).X} (z : ∀ i, (D i).z (x i)) {i k : I} (n : i ≠ k) (h : CurveAuxiliaryCondition (x i) (x k) F) :
    ∃ (σ : Z) (κ : I → J), (∀ u, κ u ∈ H ∧ (D u).M σ (x u) ((D u).t (x u) (κ u))) ∧ ∃ E ∈ F, E (κ i) ≠ E (κ k) := by
  classical
  obtain ⟨σ, κ, a, κ', b, c, d, E, e, f⟩ := h
  have := Fintype.ofFinite I
  choose m m0 l l1 l2 using fun u => pw le q0 hq (z u) σ
  have : ∀ u, ∃ c, (c ∈ H ∧ (D u).M (σ ^ ∏ u, m u) (x u) ((D u).t (x u) c)) ∧ (u = i → c = κ ^ ∏ u, m u) ∧ (u = k → c = κ' ^ ∏ u, m u) := fun u => by
    obtain rfl | g := eq_or_ne u i
    · exact ⟨_, ⟨H.pow_mem a _, f_pow c _⟩, fun _ => rfl, (absurd · n)⟩
    obtain rfl | g' := eq_or_ne u k
    · exact ⟨_, ⟨H.pow_mem b _, f_pow d _⟩, (absurd · g), fun _ => rfl⟩
    obtain ⟨o, s⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ u)
    exact ⟨_, ⟨H.pow_mem (l1 u) o, by rw [s, pow_mul]; exact f_pow (l2 u) o⟩, (absurd · g), (absurd · g')⟩
  choose c c1 c2 c3 using this
  refine ⟨_, c, c1, E, e, ?_⟩
  rw [c2 i rfl, c3 k rfl, map_pow_eq_mul_of_additive_on (hF E e) a, map_pow_eq_mul_of_additive_on (hF E e) b]
  exact fun o => f (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun u _ => m0 u)) o)
variable (z : D.z x) (z' : D'.z x') (e : E ∈ F)
include z z' e
theorem l0 (a : K σ x κ) (b : K σ x' κ') (m : κ ∈ H) (m' : κ' ∈ H) {n : ℤ_[p]} (h : ∀ d ∈ P, n ∣ E d) (g : ¬ n ∣ E κ - E κ') : CurveAuxiliaryCondition x x' F := by
  obtain ⟨d, o, f⟩ := k_f z a m
  obtain ⟨d', o', f'⟩ := k_f z' b m'
  refine ⟨σ, _, H.mul_mem m (le o), _, H.mul_mem m' (le o'), f, f', E, e, fun c => g ?_⟩
  rw [hF E e _ m _ (le o), hF E e _ m' _ (le o')] at c
  rw [show E κ - E κ' = E d' - E d by linear_combination c]
  exact (h _ o').sub (h _ o)
omit z' in
theorem db (fr : ∀ S : Subgroup J, P ≤ S → S ≠ ⊤ → ∃ l : J →* Multiplicative (ZMod p), S ≤ l.ker ∧ l.ker ≠ ⊤) (zy : D.z y) {u : D.X} {γ o : J} (a : D.r x (D.t u κ)) (b : D.r y (D.t u κ'))
    (c : (κ⁻¹ * κ')⁻¹ * γ ∈ P) (m : o ∈ H) (m' : γ⁻¹ * o * γ ∈ H) {n : ℤ_[p]} (h : ∀ d ∈ P, n ∣ E d) (g : ¬ n ∣ E (γ⁻¹ * o * γ) - E o) : CurveAuxiliaryCondition x y F := by
  obtain ⟨w, w1, w2⟩ := D.za z
  obtain ⟨σ, -, k⟩ := fb fr w1 w2 o
  refine (l0 le hF zy z e (k_r (D.rt b (D.rt ((D.rp _ _).2 c) ?_)) k) k m' m h g).symm
  simpa [D.tt, mul_assoc] using D.rd γ (D.rs a)
variable {B : ℕ} (hq : ∀ d, d ^ p ^ B ∈ H) (ad : ∀ a b, E (a * b) = E a + E b) (h : ∀ d ∈ P, (p : ℤ_[p]) ^ (B + 2) ∣ E d)
include hq ad h
theorem l1 (a : K σ x κ) (b : K σ x' κ') (g : ¬ (p : ℤ_[p]) ^ 2 ∣ E κ - E κ') : CurveAuxiliaryCondition x x' F :=
  l0 le hF z z' e (k_pow a _) (k_pow b _) (hq κ) (hq κ') h fun c => g (by
    rwa [map_pow_eq_mul_of_additive_on (H := ⊤) (fun a _ b _ => ad a b) trivial, map_pow_eq_mul_of_additive_on (H := ⊤) (fun a _ b _ => ad a b) trivial, ← mul_sub, pow_add, Nat.cast_pow,
      mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))] at c)
theorem l2 {μ μ' : J} (a : K σ x κ) (b : K σ x' κ') (a' : K s x μ) (b' : K s x' μ') (g : ¬ (p : ℤ_[p]) ^ 2 ∣ E μ - E κ - E μ' + E κ') : CurveAuxiliaryCondition x x' F :=
  by_contra fun c => g (by
    rw [show E μ - E κ - E μ' + E κ' = E μ - E μ' - (E κ - E κ') by ring]
    exact (by_contra fun o => c (l1 le hF z z' e hq ad h a' b' o) : _ ∣ _).sub (by_contra fun o => c (l1 le hF z z' e hq ad h a b o)))
theorem dc (m : w ∈ D.R) (m' : w' ∈ D'.R) (a : D.a x w) (a' : D'.a x' w') (f : ∀ c ∈ D.R ∪ D'.R, ρ σ c = c) (g : ∀ (y : D.X) (y' : D'.X) μ κ μ' κ', D.a y (ρ s w) → D'.a y' (ρ s w') →
    K σ y μ → K σ x κ → K σ y' μ' → K σ x' κ' → ¬ (p : ℤ_[p]) ∣ E μ - E κ - E μ' + E κ') : CurveAuxiliaryCondition x x' F := by
  obtain ⟨y, c⟩ := D.me s x
  obtain ⟨y', c'⟩ := D'.me s x'
  obtain ⟨κ, k⟩ := k_ex m a (f _ (.inl m))
  obtain ⟨κ', k'⟩ := k_ex m' a' (f _ (.inr m'))
  obtain ⟨μ, u⟩ := k_ex m a (conj_apply_eq_self_of_fixed (f _ (.inl ((D.ro _ m).2 ⟨s, rfl⟩))))
  obtain ⟨μ', u'⟩ := k_ex m' a' (conj_apply_eq_self_of_fixed (f _ (.inr ((D'.ro _ m').2 ⟨s, rfl⟩))))
  exact l2 le hF z z' e hq ad h k k' u u' fun o => g y y' μ κ μ' κ' (D.am m a c) (D'.am m' a' c') (relation_of_conj c u) k (relation_of_conj c' u') k' ((dvd_pow_self _ two_ne_zero).trans o)
variable (nz : ∃ d, ¬ (p : ℤ_[p]) ∣ E d)
include nz
omit le hF z z' e hq in
theorem cl' (m : w ∈ D.R) (m' : w' ∈ D.R) (n : w' ≠ w) : ∃ σ, (∀ y ∈ D.R, ρ σ y = y) ∧ ∀ (x x' : D.X) κ κ', D.a x w → D.a x' w' → K σ x κ → K σ x' κ' → ¬ (p : ℤ_[p]) ∣ E κ - E κ' := by
  have k : ∀ a : ℤ_[p], PadicInt.toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := fun a => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  obtain ⟨σ, s1, s2⟩ := D.cl (fun d => PadicInt.toZMod (E d)) (fun d o => (k _).2 ((dvd_pow_self _ (by simp)).trans (h d o))) (by simp [ad]) (nz.imp fun _ => _root_.mt (k _).1) w m w' m' n
  exact ⟨σ, s1, fun x x' κ κ' a b c d o => s2 x x' κ κ' a b c d (sub_eq_zero.1 ((map_sub ..).symm.trans ((k _).2 o)))⟩
omit z' in
theorem da (zy : D.z y) (m : w ∈ D.R) (m' : w' ∈ D.R) (n : w' ≠ w) (a : D.a x w) (a' : D.a y w') : CurveAuxiliaryCondition x y F := by
  obtain ⟨σ, s1, s2⟩ := cl' ad h nz m m' n
  obtain ⟨κ, k⟩ := k_ex m a (s1 _ m)
  obtain ⟨κ', k'⟩ := k_ex m' a' (s1 _ m')
  exact l1 le hF z zy e hq ad h k k' fun o => s2 _ _ _ _ a a' k k' ((dvd_pow_self _ two_ne_zero).trans o)
theorem dd (m : w ∈ D.R) (m' : w' ∈ D'.R) (a : D.a x w) (a' : D'.a x' w') (f : ρ s w = w) (n : ρ s w' ≠ w') (X : ∀ σ, (∀ c ∈ D'.R, ρ σ c = c) → ∀ c ∈ D.R, ρ (σ ^ p) c = c) : CurveAuxiliaryCondition x x' F := by
  have m2 := (D'.ro _ m').2 ⟨s, rfl⟩
  obtain ⟨σ, s1, s2⟩ := cl' ad h nz m' m2 n
  obtain ⟨y, c⟩ := D'.me s x'
  obtain ⟨κ, k⟩ := k_ex m' a' (s1 _ m')
  obtain ⟨κ', k'⟩ := k_ex m' a' (conj_apply_eq_self_of_fixed (s1 _ m2))
  obtain ⟨l, u⟩ := k_ex m a (X σ s1 w m)
  obtain ⟨μ, u'⟩ := k_ex m a f
  have j := k_pow k' p
  rw [show (s⁻¹ * σ * s) ^ p = s⁻¹ * σ ^ p * s by simpa using conj_pow (a := s⁻¹) (b := σ) (i := p)] at j
  refine l2 le hF z z' e hq ad h u (k_pow k p) (k_mul (k_mul (k_inv u') u) u') j fun o => s2 _ _ _ _ a' (D'.am m' a' c) k (relation_of_conj c k') ?_
  have i := ad μ (μ⁻¹ * l * μ)
  rw [← mul_assoc, mul_inv_cancel_left, ad] at i
  rw [map_pow_eq_mul_of_additive_on (H := ⊤) (fun a _ b _ => ad a b) trivial, map_pow_eq_mul_of_additive_on (H := ⊤) (fun a _ b _ => ad a b) trivial, show E (μ⁻¹ * l * μ) - E l - p * E κ' + p * E κ = p * (E κ - E κ') by linear_combination -i, sq] at o
  exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).1 o
end egD
end ProPGrothendieck.CurveTowers.C
