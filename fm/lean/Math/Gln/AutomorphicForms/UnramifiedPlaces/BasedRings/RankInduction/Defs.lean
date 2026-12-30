import Mathlib
set_option autoImplicit false
open Filter Multiset
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.A
def lf {α M : Type} [AddCommMonoid M] (f : α → M) : Multiset α →+ M := sumAddMonoidHom.comp (mapAddMonoidHom f)
@[simp] theorem multisetLift_singleton {α M : Type} [AddCommMonoid M] (f : α → M) (a : α) : lf f {a} = f a := by simp [lf]
abbrev Z (n : ℕ) := Fin n → ℤ
def cv {n : ℕ} : Multiset (Z n) →+ Multiset (Z n) →+ Multiset (Z n) := lf fun μ => lf fun ν => {μ + ν}
@[simp] theorem cv_singleton_singleton {n : ℕ} (μ ν : Z n) : cv {μ} {ν} = {μ + ν} := by simp [cv]
def pw (n : ℕ) (c : ℤ) : Multiset (Z n) := ∑ i, {Pi.single i c}
def deep : (n : ℕ) → Filter (Z n)
  | 0 => ⊤
  | n + 1 => ((deep n).curry atTop).map fun p : Z n × ℤ => Fin.cons p.2 p.1
structure Rg (n : ℕ) where
  E : Type
  m : Multiset E →+ Multiset E →+ Multiset E
  o : E
  Φ : Multiset E →+ Multiset (Z n)
  mo : ∀ a, m a {o} = a
  lc : ∀ a b c, m a (m b c) = m b (m a c)
  Φm : ∀ a b, Φ (m a b) = cv (Φ a) (Φ b)
  Φo : Φ {o} = {0}
  ne : ∀ s, Φ {s} ≠ 0
  bd : ∀ s, ∃ C, ∀ u v, count v (m {s} {u}) ≤ C
def Rg.MultisetPairCondition {n : ℕ} (R : Rg n) (x y : Multiset R.E) (s : R.E) : Prop := ∀ e, count s (R.m y {e}) = count e (R.m x {s})
structure Lat (n : ℕ) extends Rg n where
  x : Multiset E
  y : Multiset E
  Φx : Φ x = pw n 1
  Φy : Φ y = pw n (-1)
  T : ∀ e s, count s (m y {e}) ≤ count e (m x {s})
  S : ∀ s, toRg.MultisetPairCondition x y s ∨ ∃ f, 1 ≤ count s (m y {f}) ∧ count s (m y {f}) < count f (m x {s})
def Top {n : ℕ} (f : Multiset (Z n)) (l : Z n) : Prop := count l f = 1 ∧ ∀ μ ∈ f, toLex μ ≤ toLex l
def Lat.IsLatticeIndexing {n : ℕ} (L : Lat n) (io : Z n → L.E) : Prop :=
  ∀ᶠ l in deep n, L.toRg.MultisetPairCondition L.x L.y (io l) ∧ Top (L.Φ {io l}) l ∧ L.m L.x {io l} = ∑ i, {io (l + Pi.single i 1)}
section
variable {α β M : Type} [AddCommMonoid M]
theorem ind {p : α → Prop} {C : Multiset α → Prop} (h0 : C 0) (ha : ∀ a b, C a → C b → C (a + b)) (hs : ∀ u, p u → C {u}) (v : Multiset α) :
    (∀ u ∈ v, p u) → C v := by
  refine Multiset.induction_on v (fun _ => h0) fun a s ih h => ?_
  rw [← singleton_add]
  exact ha _ _ (hs a (h a (mem_cons_self a s))) (ih fun u hu => h u (mem_cons_of_mem hu))
theorem ext1 {F G : Multiset α →+ M} (v : Multiset α) (h : ∀ u ∈ v, F {u} = G {u}) : F v = G v :=
  ind (C := fun v => F v = G v) (by simp) (fun a b ha hb => by simp only [_root_.map_add, ha, hb]) (fun _ h => h) v h
theorem multiset_biadditive_ext {F G : Multiset α → Multiset β → M} (a : Multiset α) (b : Multiset β) (h1 : ∀ b, F 0 b = G 0 b) (h2 : ∀ a, F a 0 = G a 0)
    (h3 : ∀ a a' b, F a b = G a b → F a' b = G a' b → F (a + a') b = G (a + a') b) (h4 : ∀ a b b', F a b = G a b → F a b' = G a b' → F a (b + b') = G a (b + b'))
    (h : ∀ s ∈ a, ∀ t ∈ b, F {s} {t} = G {s} {t}) : F a b = G a b :=
  ind (C := fun a => F a b = G a b) (h1 b) (fun _ _ => h3 _ _ _)
    (fun s (hs : ∀ t ∈ b, F {s} {t} = G {s} {t}) => ind (C := fun b => F {s} b = G {s} b) (h2 _) (h4 _) (fun _ h => h) b hs) a h
theorem mono (F : Multiset α →+ Multiset β) {a b : Multiset α} (h : a ≤ b) : F a ≤ F b := by
  obtain ⟨c, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [_root_.map_add]; exact le_add_right _ _
theorem mem_addMonoidHom_multiset_iff (F : Multiset α →+ Multiset β) (u : β) (v : Multiset α) : u ∈ F v ↔ ∃ s ∈ v, u ∈ F {s} := by
  refine ⟨?_, fun ⟨s, hs, h⟩ => mem_of_le (mono F (singleton_le.2 hs)) h⟩
  refine Multiset.induction_on v (by simp) fun a s ih h => ?_
  rw [← singleton_add, _root_.map_add, mem_add] at h
  rcases h with h | h
  · exact ⟨a, mem_cons_self _ _, h⟩
  · obtain ⟨t, ht, h⟩ := ih h
    exact ⟨t, mem_cons_of_mem ht, h⟩
theorem card_le_h (F : Multiset α →+ Multiset β) (h : ∀ s, F {s} ≠ 0) (v : Multiset α) : card v ≤ card (F v) :=
  ind (p := fun _ => True) (C := fun v => card v ≤ card (F v)) (by simp) (fun a b ha hb => by simp only [_root_.map_add, card_add]; omega)
    (fun u _ => by simpa using Nat.succ_le_of_lt (card_pos.2 (h u))) v fun _ _ => trivial
theorem ev_mem {l : Filter β} {p : α → β → Prop} (v : Multiset α) (h : ∀ u ∈ v, ∀ᶠ k in l, p u k) : ∀ᶠ k in l, ∀ u ∈ v, p u k := by
  simpa using (eventually_all_finset v.toFinset).2 (by simpa using h)
theorem exists_multiset_count_eq (f : α → ℕ) (h : (Function.support f).Finite) : ∃ a : Multiset α, ∀ e, count e a = f e :=
  ⟨Finsupp.toMultiset (Finsupp.ofSupportFinite f h), fun e => by rw [Finsupp.count_toMultiset]; rfl⟩
def pr (H : α → ℤ) (k : ℤ) : Multiset α →+ Multiset α where
  toFun := filter (H · = k)
  map_zero' := filter_zero _
  map_add' := filter_add _
variable {H : α → ℤ} {k : ℤ} {u : α} {v : Multiset α}
theorem levelPart_singleton : pr H k {u} = if H u = k then {u} else 0 := filter_singleton _
theorem mem_levelPart : u ∈ pr H k v ↔ u ∈ v ∧ H u = k := mem_filter
theorem count_levelPart (h : H u = k) : count u (pr H k v) = count u v := count_filter_of_pos (p := (H · = k)) h
theorem levelPart_le : pr H k v ≤ v := filter_le _ _
theorem levelPart_eq_self (h : ∀ u ∈ v, H u = k) : pr H k v = v := filter_eq_self.2 h
theorem levelPart_eq_zero (h : ∀ u ∈ v, H u ≠ k) : pr H k v = 0 := filter_eq_nil.2 h
end
theorem ev_c (a : ℤ → ℕ) (h : ∀ᶠ k in atTop, a (k + 1) ≤ a k) : ∃ c, ∀ᶠ k in atTop, a k = c ∧ a (k + 1) = c := by
  obtain ⟨k0, h⟩ := eventually_atTop.1 h
  have hx : ∃ c, ∃ k ≥ k0, a k = c := ⟨_, k0, le_rfl, rfl⟩
  obtain ⟨k1, h1, e⟩ := Nat.find_spec hx
  have : ∀ k ≥ k1, a k = Nat.find hx := fun k hk => le_antisymm
    (Int.leInduction (motive := fun k _ => a k ≤ Nat.find hx) e.le (fun j hj ih => (h j (by omega)).trans ih) k hk) (Nat.find_min' hx ⟨k, by omega, rfl⟩)
  exact ⟨_, eventually_atTop.2 ⟨k1, fun k hk => ⟨this k hk, this _ (by omega)⟩⟩⟩
theorem sh {p : ℤ → Prop} (c : ℤ) (h : ∀ᶠ k in atTop, p k) : ∀ᶠ k in atTop, p (k + c) := (tendsto_atTop_add_const_right _ c tendsto_id).eventually h
theorem ev_b (a : ℤ → ℕ) (C : ℕ) (h : ∀ᶠ k in atTop, a k ≤ a (k + 1)) (hC : ∀ᶠ k in atTop, a k ≤ C) : ∀ᶠ k in atTop, a (k + 1) = a k := by
  obtain ⟨c, hc⟩ := ev_c (fun k => C - a k) (h.mono fun k h => by omega)
  filter_upwards [hc, hC, sh 1 hC] with k h1 h2 h3
  omega
section
variable {n : ℕ}
theorem card_convolution (f g : Multiset (Z n)) : card (cv f g) = card f * card g :=
  multiset_biadditive_ext (F := fun f g => card (cv f g)) (G := fun f g => card f * card g) f g (by simp) (by simp) (fun a b c h1 h2 => by simp [h1, h2, add_mul])
    (fun a b c h1 h2 => by simp [h1, h2, mul_add]) (by simp)
theorem mem_convolution {f g : Multiset (Z n)} {τ : Z n} : τ ∈ cv f g ↔ ∃ μ ∈ f, ∃ ν ∈ g, τ = μ + ν := by
  have : τ ∈ cv f g ↔ ∃ μ ∈ f, τ ∈ cv {μ} g := mem_addMonoidHom_multiset_iff (cv.flip g) τ f
  simp only [this, mem_addMonoidHom_multiset_iff (cv _) τ g, cv_singleton_singleton, mem_singleton]
theorem cv0 (f : Multiset (Z n)) : cv f {0} = f := ext1 (F := cv.flip {0}) (G := .id _) f (by simp)
theorem zero_convolution₂ (f : Multiset (Z n)) : cv {0} f = f := ext1 (G := .id _) f (by simp)
def co (k : ℤ) : Multiset (Z (n + 1)) →+ Multiset (Z n) := lf fun μ => if μ 0 = k then {Fin.tail μ} else 0
theorem co_s (k : ℤ) (μ : Z (n + 1)) : co k {μ} = if μ 0 = k then {Fin.tail μ} else 0 := multisetLift_singleton _ _
variable {f g : Multiset (Z (n + 1))} {h k : ℤ}
theorem co_z (hf : ∀ μ ∈ f, μ 0 ≠ k) : co k f = 0 := ext1 (G := 0) f fun μ hμ => by simp [co_s, hf μ hμ]
theorem firstSlice_convolution (hf : ∀ μ ∈ f, μ 0 ≤ h) (hg : ∀ μ ∈ g, μ 0 ≤ k) : co (h + k) (cv f g) = cv (co h f) (co k g) :=
  multiset_biadditive_ext (F := fun f g => co (h + k) (cv f g)) (G := fun f g => cv (co h f) (co k g)) f g (by simp) (by simp) (fun a b c h1 h2 => by simp [h1, h2])
    (fun a b c h1 h2 => by simp [h1, h2]) fun μ hμ ν hν => by
      have := hf μ hμ; have := hg ν hν
      simp only [cv_singleton_singleton, co_s, Pi.add_apply]
      split_ifs <;> first | omega | (simp; done) | (rw [cv_singleton_singleton]; rfl)
theorem co_cv' (hf : ∀ μ ∈ f, μ 0 ≤ h + 1) (hg : ∀ μ ∈ g, μ 0 ≤ k + 1) : co (h + k + 1) (cv f g) = cv (co (h + 1) f) (co k g) + cv (co h f) (co (k + 1) g) :=
  multiset_biadditive_ext (F := fun f g => co (h + k + 1) (cv f g)) (G := fun f g => cv (co (h + 1) f) (co k g) + cv (co h f) (co (k + 1) g)) f g (by simp) (by simp)
    (fun a b c h1 h2 => by simp only [_root_.map_add, AddMonoidHom.add_apply, h1, h2]; abel)
    (fun a b c h1 h2 => by simp only [_root_.map_add, h1, h2]; abel) fun μ hμ ν hν => by
      have := hf μ hμ; have := hg ν hν
      simp only [cv_singleton_singleton, co_s, Pi.add_apply]
      split_ifs <;> first | omega | (simp; done) | (simp; rfl)
theorem firstSlice_pw (c : ℤ) (hc : c ≠ 0) : co 0 (pw (n + 1) c) = pw n c ∧ co c (pw (n + 1) c) = {0} ∧ ∀ μ ∈ pw (n + 1) c, μ 0 = 0 ∨ μ 0 = c := by
  have e (i : Fin n) : Fin.tail (Pi.single i.succ c : Z (n + 1)) = Pi.single i c := by ext j; simp [Fin.tail, Pi.single_apply]
  have e0 : Fin.tail (Pi.single 0 c : Z (n + 1)) = 0 := by ext j; simp [Fin.tail]
  refine ⟨by simp [pw, Fin.sum_univ_succ, co_s, hc, e, -singleton_add], by simp [pw, Fin.sum_univ_succ, co_s, hc.symm, e0, -singleton_add], fun μ h => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, μ = Pi.single i c := by simpa [pw] using h
  rw [Pi.single_apply]; split_ifs <;> simp
theorem count_pw_le_one (c : ℤ) (hc : c ≠ 0) (τ : Z n) : count τ (pw n c) ≤ 1 := by
  have : pw n c = Finset.univ.val.map fun i => (Pi.single i c : Z n) := by
    rw [← sum_map_singleton (Multiset.map (fun i => (Pi.single i c : Z n)) _), Multiset.map_map]; rfl
  rw [this]
  refine nodup_iff_count_le_one.1 (Finset.univ.nodup.map fun i j h => ?_) τ
  by_contra hij
  simpa [Pi.single_apply, hij, hc] using congrFun h i
end
end UnramifiedPlaces.BasedRingRigidity.A
