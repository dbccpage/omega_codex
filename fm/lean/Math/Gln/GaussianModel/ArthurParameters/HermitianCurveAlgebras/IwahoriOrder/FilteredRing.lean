import Mathlib

namespace ArthurParameters.Spectator

open Function Module Filter

noncomputable section

variable {k O O' V V' ι : Type} [Field k] [CommRing O] [Algebra k O] [CommRing O'] [Algebra k O'] [AddCommGroup V] [Module k V] [AddCommGroup V']
  [Module k V'] {i j c m n Q : ℕ}

structure Dim (W : Submodule k V) (n : ℕ) : Prop where
  finite : Module.Finite k W
  le : finrank k W ≤ n

namespace Dim

variable {W : Submodule k V} {W' : Submodule k V'}

theorem mono (h : Dim W m) (l : m ≤ n) : Dim W n := ⟨h.1, h.2.trans l⟩

theorem of_inj (h : Dim W' n) (f : V →ₗ[k] V') (maps : ∀ x ∈ W, f x ∈ W') (inj : Set.InjOn f W) : Dim W n :=
  have := h.1
  have i : Injective (f.restrict maps) := fun x y e => Subtype.ext (inj x.2 y.2 congr($e))
  ⟨.of_injective _ i, (LinearMap.finrank_le_finrank_of_injective i).trans h.2⟩

theorem map (h : Dim W n) (f : V →ₗ[k] V') : Dim (W.map f) n := have := h.1; ⟨inferInstance, (Submodule.finrank_map_le ..).trans h.2⟩

theorem of_finite [Module.Finite k V] : Dim W (finrank k V) := ⟨inferInstance, W.finrank_le⟩

theorem of_le (h : Dim W n) {W' : Submodule k V} (l : W' ≤ W) : Dim W' n := h.of_inj .id l injective_id.injOn

theorem of_range [Module.Finite k V'] (f : V' →ₗ[k] V) (h : ∀ x ∈ W, ∃ y, f y = x) : Dim W (finrank k V') :=
  ((of_finite (W := ⊤)).map f).of_le fun x m => (h x m).imp fun _ e => ⟨trivial, e⟩

theorem prod (h : Dim W m) (h' : Dim W' n) : Dim (W.prod W') (m + n) :=
  have := h.1; have := h'.1
  (of_range (W := W.prod W') (W.subtype.prodMap W'.subtype) fun _ m => ⟨(⟨_, m.1⟩, ⟨_, m.2⟩), rfl⟩).mono (finrank_prod.trans_le (add_le_add h.2 h'.2))

theorem pi [Fintype ι] (h : Dim W n) : Dim (.pi .univ fun _ : ι => W) (Fintype.card ι * n) :=
  have := h.1
  (of_range (W := .pi .univ fun _ : ι => W) (W.subtype.compLeft ι) fun _ m => ⟨fun i => ⟨_, m i trivial⟩, rfl⟩).mono (by simpa [finrank_pi_fintype] using Nat.mul_le_mul_left _ h.2)

theorem of_coords [Fintype ι] (f : V →ₗ[k] V') (g : ι → V →ₗ[k] k) (h : ∀ x ∈ W, (∀ i, g i x = 0) → f x = 0) : Dim (W.map f) (Fintype.card ι) := by
  let G := LinearMap.pi g ∘ₗ W.subtype
  have := G.quotKerEquivRange.symm.finiteDimensional
  refine (of_range (W := W.map f) (G.ker.liftQ (f ∘ₗ W.subtype) fun x z => h x x.2 (congrFun z)) fun _ ⟨x, m, e⟩ => ⟨G.ker.mkQ ⟨x, m⟩, e⟩).mono ?_
  simpa [G.quotKerEquivRange.finrank_eq] using G.range.finrank_le

end Dim

variable (k O) in
structure Filt where
  F : ℕ → Submodule k O
  one (j : ℕ) : 1 ∈ F j
  mul {i j : ℕ} {f g : O} : f ∈ F i → g ∈ F j → f * g ∈ F (i + j)

instance : CoeFun (Filt k O) fun _ => ℕ → Submodule k O := ⟨Filt.F⟩

structure Steady (F : ℕ → Submodule k O) (x : O) (c : ℕ) : Prop where
  inj : ∀ j ≥ c, ∀ f ∈ F (j + 1), x * f ∈ F (j + 1) → f ∈ F j
  surj : ∀ j ≥ c, ∀ f ∈ F (j + 1), ∃ g ∈ F j, f - x * g ∈ F j

namespace Filt

variable (F : Filt k O) {f g x : O}

theorem mono (h : f ∈ F i) (l : i ≤ j) : f ∈ F j := by simpa [l] using F.mul h (F.one (j - i))

theorem mul' (hf : f ∈ F i) (hg : g ∈ F j) (l : i + j ≤ n := by omega) : f * g ∈ F n := F.mono (F.mul hf hg) l

theorem pow (h : f ∈ F j) : ∀ n : ℕ, f ^ n ∈ F (j * n)
  | 0 => by simpa using F.one 0
  | n + 1 => pow_succ f n ▸ F.mul (pow h n) h

def map (ψ : O →ₐ[k] O') : Filt k O' where
  F j := (F j).map ψ.toLinearMap
  one j := ⟨1, F.one j, map_one ψ⟩
  mul := by rintro i j _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩; exact ⟨_, F.mul a b, map_mul ψ f g⟩

def prod (F' : Filt k O') : Filt k (O × O') := ⟨fun j => (F j).prod (F' j), fun j => ⟨F.one j, F'.one j⟩, fun a b => ⟨F.mul a.1 b.1, F'.mul a.2 b.2⟩⟩

variable (ι) in
def pi : Filt k (ι → O) := ⟨fun j => .pi .univ fun _ => F j, fun j _ _ => F.one j, fun a b i h => F.mul (a i h) (b i h)⟩

def veronese (Q : ℕ) : Filt k O := ⟨fun j => F (j * Q), fun _ => F.one _, fun a b => F.mul' a b (add_mul ..).ge⟩

def modulo (a : O) : Filt k O where
  F j :=
  { carrier := {f | ∃ h, f - a * h ∈ F j}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := fun ⟨h, a⟩ ⟨h', b⟩ => ⟨h + h', by convert add_mem a b using 1; ring⟩
    smul_mem' := fun c _ ⟨h, a⟩ => ⟨c • h, by simpa [smul_sub] using Submodule.smul_mem _ c a⟩ }
  one j := ⟨0, by simpa using F.one j⟩
  mul := fun {_ _ f g} ⟨h, x⟩ ⟨h', y⟩ => ⟨h * g + f * h' - a * h * h', by convert F.mul x y using 1; ring⟩

theorem mem_modulo {a : O} (h : f ∈ F j) : f ∈ F.modulo a j := ⟨0, by simpa⟩

theorem pow_mul (hx : x ∈ F 1) (h : x ^ m * f ∈ F (j + m)) (l : m ≤ n) : x ^ n * f ∈ F (j + n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [pow_add, mul_assoc]
  exact F.mul' (F.pow hx n) h

def saturate (hx : x ∈ F 1) : Filt k O where
  F j :=
  { carrier := {f | ∃ n, x ^ n * f ∈ F (j + n)}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by rw [mul_add]; exact add_mem (F.pow_mul hx a (by omega)) (F.pow_mul hx b (by omega))⟩
    smul_mem' := fun c _ ⟨n, a⟩ => ⟨n, by simpa using Submodule.smul_mem _ c a⟩ }
  one j := ⟨0, by simpa using F.one j⟩
  mul := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by rw [pow_add, mul_mul_mul_comm]; exact F.mul' a b⟩

theorem mem_saturate {hx : x ∈ F 1} (h : f ∈ F j) : f ∈ F.saturate hx j := ⟨0, by simpa⟩

def int : ℤ → Submodule k O
  | (j : ℕ) => F j
  | .negSucc _ => ⊥

@[simp] theorem int_nat (j : ℕ) : F.int j = F j := rfl

theorem int_neg : ∀ {j : ℤ}, j < 0 → F.int j = ⊥ | .negSucc _, _ => rfl

theorem mem_int {j : ℤ} (h : f ∈ F.int j) : f = 0 ∨ ∃ n : ℕ, j = n := by cases j; exacts [.inr ⟨_, rfl⟩, .inl h]

variable {F} in
theorem int_maps {F' : Filt k O'} (φ : O →ₗ[k] O') (h : ∀ j, ∀ f ∈ F j, φ f ∈ F' j) (j f) (m : f ∈ F.int j) : φ f ∈ F'.int j := by
  obtain rfl | ⟨j, rfl⟩ := F.mem_int m
  exacts [by simp, h j f m]

instance : SetLike.GradedMonoid F.int where
  one_mem := F.one 0
  mul_mem i j f g a b := by
    obtain rfl | ⟨i, rfl⟩ := F.mem_int a
    · simp
    obtain rfl | ⟨j, rfl⟩ := F.mem_int b
    exacts [by simp, F.mul a b]

theorem exists_steady (hx : x ∈ F 1) (W : Submodule k O) [Module.Finite k W] (H : ∀ n, ∀ f ∈ F (c + n + 1), ∃ v ∈ W, f - x ^ n * v ∈ F (c + n)) :
    ∃ c, Steady F x c := by
  have key (d) : ∀ᶠ n in atTop, ∀ v ∈ W, x ^ (n + 1) * v ∈ F (d + n + 1) → x ^ n * v ∈ F (d + n) := by
    obtain ⟨m, h⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian k W)
      ⟨fun n => (F (d + n)).comap (LinearMap.mulLeft k (x ^ n) ∘ₗ W.subtype), fun _ _ l _ h => F.pow_mul hx h l⟩
    exact eventually_atTop.2 ⟨m, fun n l v hv => ((h (n + 1) (by omega)).symm.trans (h n l)).le (x := ⟨v, hv⟩)⟩
  obtain ⟨m, h⟩ := eventually_atTop.1 ((key c).and (key (c + 1)))
  refine ⟨c + m + 1, fun j l f hf e => ?_, fun j l f hf => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, j = c + n := Nat.exists_eq_add_of_le (by omega)
    obtain ⟨v, hv, a⟩ := H n f hf
    simpa using add_mem a ((h n (by omega)).1 v hv (by convert sub_mem e (F.mul' hx a) using 1; ring))
  · obtain ⟨n, rfl⟩ : ∃ n, j = c + n + 1 := Nat.exists_eq_add_of_lt (by omega)
    obtain ⟨v, hv, a⟩ := H (n + 1) f hf
    refine ⟨_, F.mono ((h n (by omega)).2 v hv ?_) (by omega), by rwa [← mul_assoc, ← pow_succ']⟩
    rw [← sub_sub_cancel f (_ * v)]
    exact sub_mem (F.mono hf (by omega)) (F.mono a (by omega))

end Filt

namespace Steady

variable {F : Filt k O} {f x a : O}

theorem of_const {F : ℕ → Submodule k O} (h : ∀ j, F (j + 1) ≤ F j) : Steady F x c :=
  ⟨fun j _ _ m _ => h j m, fun j _ _ m => ⟨0, zero_mem _, by simpa using h j m⟩⟩

theorem prod {F' : Filt k O'} {x : O × O'} (h : Steady F x.1 c) (h' : Steady F' x.2 c) : Steady (F.prod F') x c :=
  ⟨fun j l _ a b => ⟨h.1 j l _ a.1 b.1, h'.1 j l _ a.2 b.2⟩, fun j l _ m =>
    let ⟨g, a, b⟩ := h.2 j l _ m.1; let ⟨g', a', b'⟩ := h'.2 j l _ m.2; ⟨(g, g'), ⟨a, a'⟩, b, b'⟩⟩

theorem pi {x : ι → O} (h : ∀ i, Steady F (x i) c) : Steady (F.pi ι) x c :=
  ⟨fun j l _ a b i t => (h i).1 j l _ (a i t) (b i t), fun j l _ m => by
    choose g a b using fun i => (h i).2 j l _ (m i trivial)
    exact ⟨g, fun i _ => a i, fun i _ => b i⟩⟩

theorem cancel (h : Steady F x c) (hx : x ∈ F 1) (l : c ≤ j) (hf : f ∈ F i) (e : x ^ n * f ∈ F (j + n)) : f ∈ F j := by
  induction n generalizing f i j with
  | zero => simpa using e
  | succ n ih =>
    have := ih (j := j + 1) (by omega) (F.mul hx hf) (by rw [← mul_assoc, ← pow_succ]; exact F.mono e (by omega))
    replace hf := F.mono hf (i.le_add_left j)
    induction i with
    | zero => exact hf
    | succ i ih => exact ih (h.1 _ (by omega) f hf (F.mono this (by omega)))

theorem veronese (h : Steady F x c) (hx : x ∈ F 1) (l : c ≤ m * Q) : Steady (F.veronese Q) (x ^ Q) (m + 1) := by
  refine ⟨fun j _ f a b => h.cancel hx (by nlinarith) a (F.mono b (by linarith)), fun j hj f a => ?_⟩
  have A (n) (l : c ≤ n) (Q) : ∀ f ∈ F (n + Q + 1), ∃ g ∈ F (n + 1), f - x ^ Q * g ∈ F (n + Q) := by
    induction Q with
    | zero => exact fun f a => ⟨f, a, by simp⟩
    | succ Q ih =>
      intro f a
      obtain ⟨g, a, b⟩ := h.2 _ (by omega) f a
      obtain ⟨g, a, e⟩ := ih g a
      exact ⟨g, a, by convert add_mem b (F.mul' hx e) using 1; ring⟩
  have B (n) (l : c ≤ n) (d) : ∀ f ∈ F (n + Q + d), ∃ g ∈ F (n + d), f - x ^ Q * g ∈ F (n + Q) := by
    induction d with
    | zero => exact fun f a => ⟨0, zero_mem _, by simpa⟩
    | succ d ih =>
      intro f a
      obtain ⟨g, a, b⟩ := A (n + d) (by omega) Q f (F.mono a (by omega))
      obtain ⟨g', a', e⟩ := ih _ (F.mono b (by omega))
      exact ⟨g + g', add_mem a (F.mono a' (by omega)), by rwa [mul_add, ← sub_sub]⟩
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := Nat.exists_eq_add_of_le' (by omega)
  simp only [Filt.veronese, add_one_mul] at a ⊢
  exact B _ (by nlinarith) Q f a

theorem modulo_pow (h : Steady (F.modulo a) x c) (hx : x ∈ F 1) (ha : a ∈ F 1) (reg : ∀ j f, a * f ∈ F (j + 1) → f ∈ F j) :
    ∀ Q, Steady (F.modulo (a ^ Q)) x (c + Q)
  | 0 => of_const fun _ f _ => ⟨f, by simp⟩
  | Q + 1 => by
    have ih := h.modulo_pow hx ha reg Q
    let G := F.modulo (a ^ (Q + 1))
    have up {j f} : a * f ∈ G (j + 1) ↔ f ∈ F.modulo (a ^ Q) j := exists_congr fun h => by
      rw [pow_succ', mul_assoc, ← mul_sub]
      exact ⟨reg _ _, (F.mul' ha ·)⟩
    have down {j f} : f ∈ G j → f ∈ F.modulo a j := fun ⟨h, e⟩ => ⟨a ^ Q * h, by rwa [← mul_assoc, ← pow_succ']⟩
    constructor <;> intro j l f hf <;> obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := Nat.exists_eq_add_of_le' (by omega)
    · intro e
      obtain ⟨g, b⟩ := h.1 _ (by omega) f (down hf) (down e)
      have := ih.1 j (by omega) g (up.1 (by simpa using sub_mem hf (F.mem_modulo (F.mono b (by omega)))))
        (up.1 (by convert sub_mem e (F.mem_modulo (F.mul' hx b)) using 1; ring))
      simpa using add_mem (F.mem_modulo b) (up.2 this)
    · obtain ⟨g, ⟨u, hg⟩, v, b⟩ := h.2 _ (by omega) f (down hf)
      obtain ⟨g', hg', e⟩ := ih.2 j (by omega) (v + x * u) (up.1 (by
        convert sub_mem hf (F.mem_modulo (add_mem (F.mono b (by omega)) (F.mul' hx hg))) using 1; ring))
      exact ⟨_, add_mem (F.mem_modulo hg) (up.2 hg'), by convert add_mem (F.mem_modulo b) (up.2 e) using 1; ring⟩

theorem quotient {F' : ℕ → Submodule k O'} (h : Steady (F.modulo a) x c) (ψ : O →+* O') (ker : ∀ f, ψ f = 0 ↔ a ∣ f)
    (H : ∀ j y, y ∈ F' j ↔ ∃ f ∈ F j, ψ f = y) : Steady F' (ψ x) c := by
  have key {j f} : ψ f ∈ F' j ↔ f ∈ F.modulo a j := (H ..).trans
    ⟨fun ⟨g, m, e⟩ => let ⟨h, e⟩ := (ker (f - g)).1 (by simp [e]); ⟨h, by simpa [← e]⟩, fun ⟨h, m⟩ => ⟨_, m, by simp [(ker a).2]⟩⟩
  constructor <;> intro j l y hy <;> obtain ⟨f, -, rfl⟩ := (H ..).1 hy
  · exact fun e => key.2 (h.1 j l f (key.1 hy) (key.1 (by simpa)))
  · obtain ⟨g, a, b⟩ := h.2 j l f (key.1 hy)
    exact ⟨_, key.2 a, by simpa using key.2 b⟩

theorem saturate_eq (h : Steady F x c) (hx : x ∈ F 1) (all : ∀ f, ∃ j, f ∈ F j) (l : c ≤ j) : F.saturate hx j = F j :=
  Submodule.ext fun f => ⟨fun ⟨_, e⟩ => h.cancel hx l (all f).choose_spec e, F.mem_saturate⟩

end Steady

structure Net {S N C : Type} [CommRing S] [Algebra k S] [CommRing N] [Algebra k N] [CommRing C] [Algebra k C] (F : Filt k S) (π : S →ₐ[k] N)
    (φ : C →ₐ[k] N) (G ι A : Type) [CommRing A] [Algebra k A] (b : ℕ) where
  (U E T J : CommAlgCat.{0} k)
  FU : Filt k U
  FE : Filt k E
  σ : ι → Equiv.Perm G
  res : G → S →ₐ[k] U
  (α β : ι → U →ₐ[k] E)
  res_mem (g) {j : ℕ} {f} : f ∈ F j → res g f ∈ FU j
  edge_mem (i : ι) {j : ℕ} {f} : f ∈ FU j → α i f ∈ FE j ∧ β i f ∈ FE j
  edge (i : ι) (g f) : α i (res (σ i g) f) = β i (res g f)
  inj : ∀ f ∈ F b, (∀ g, res g f = 0) → f = 0
  surj : ∀ j ≤ b, ∀ x : G → U, (∀ g, x g ∈ FU j) → (∀ i g, α i (x (σ i g)) = β i (x g)) → ∃ f ∈ F j, ∀ g, res g f = x g
  cut : U →ₐ[k] T
  jet : G → N →ₐ[k] T
  jet_eq (g f) : jet g (π f) = cut (res g f)
  toJ : T →ₐ[k] J
  detects : ∀ f ∈ F b, (∀ g, toJ (jet g (π f)) = 0) → π f = 0
  toA : G → C →ₐ[k] A
  ofA : A →ₐ[k] J
  ofA_toA (g f) : ofA (toA g f) = toJ (jet g (φ f))

end

end ArthurParameters.Spectator
