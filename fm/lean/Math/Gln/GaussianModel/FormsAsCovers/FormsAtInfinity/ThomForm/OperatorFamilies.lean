import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Series

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Set

variable {n : ℕ} {κ κ' : Type} {r R ε c : κ → ℝ} {A B : κ → FormOperator n}

structure Maps (r c : κ → ℝ) (A : κ → FormOperator n) : Prop where
  out {ι : Type} (j : ι → κ) {w} {F : ι → Forms n} : Bdd (dom n) w (fun i => F i) →
    (fun i => A (j i) (F i)) ∈ strong n (fun i => r (j i)) fun i => w i * c (j i)

def maps (n : ℕ) (r c : κ → ℝ) : Submodule ℂ (κ → FormOperator n) where
  carrier := {A | Maps r c A}
  zero_mem' := ⟨fun _ _ _ _ => (strong n _ _).zero_mem⟩
  add_mem' a b := ⟨fun j _ _ f => (strong n _ _).add_mem (Maps.out a j f) (Maps.out b j f)⟩
  smul_mem' c _ a := ⟨fun j _ _ f => (strong n _ _).smul_mem c (Maps.out a j f)⟩

def Keeps (r : κ → ℝ) (A : κ → FormOperator n) : Prop := ∀ ⦃ι : Type⦄ (j : ι → κ) w, (fun i => A (j i)) ∈ keeps n (fun i => r (j i)) w

structure MapsWeakToStrong (r : κ → ℝ) (A : κ → FormOperator n) : Prop where
  out {ι : Type} (j : ι → κ) {w U} : U ∈ weak n (fun i => r (j i)) w → (fun i => A (j i) (U i)) ∈ strong n (fun i => r (j i)) w

def smooths (n : ℕ) (r : κ → ℝ) : Submodule ℂ (κ → FormOperator n) where
  carrier := {A | MapsWeakToStrong r A}
  zero_mem' := ⟨fun _ _ _ _ => (strong n _ _).zero_mem⟩
  add_mem' a b := ⟨fun j _ _ f => (strong n _ _).add_mem (MapsWeakToStrong.out a j f) (MapsWeakToStrong.out b j f)⟩
  smul_mem' c _ a := ⟨fun j _ _ f => (strong n _ _).smul_mem c (MapsWeakToStrong.out a j f)⟩

theorem fun_sub_mem {M : Submodule ℂ (κ → FormOperator n)} (a : A ∈ M) (b : B ∈ M) : (fun k => A k - B k) ∈ M := M.sub_mem a b

theorem maps_apply (a : A ∈ maps n r c) (F : Forms n) : (fun k => A k F) ∈ strong n r c := by
  simpa using Maps.out a id (F := fun _ => F) (.const isOpen_dom F.smooth)

theorem maps_index (a : A ∈ maps n r c) (j : κ' → κ) (t : κ' → ℝ) (C : ℝ) {r' c' : κ' → ℝ} {A' : κ' → FormOperator n}
    (e : ∀ k F, dil (r' k) (A' k F) = (t k : ℂ) • dil (r (j k)) (A (j k) F)) (l : ∀ k, |t k * c (j k)| ≤ |C| * |c' k|) :
    A' ∈ maps n r' c' := Maps.mk fun i w _ f => strong_index (Maps.out a (j ∘ i) f) id (t ∘ i) C (fun _ => e _ _) fun k => by
  have := mul_le_mul_of_nonneg_left (l (i k)) (abs_nonneg (w k))
  simp only [abs_mul, Function.comp, id] at *; linarith

theorem maps_reindex (a : A ∈ maps n r c) (j : κ' → κ) : (fun k => A (j k)) ∈ maps n (fun k => r (j k)) fun k => c (j k) :=
  Maps.mk fun i _ _ => Maps.out a (j ∘ i)

theorem maps_mono (a : A ∈ maps n r c) (C : ℝ) {c' : κ → ℝ} (l : ∀ k, |c k| ≤ C * c' k) : A ∈ maps n r c' :=
  maps_index a id 1 C (by simp) fun k => by simpa using (l k).trans (le_abs_self _)

theorem Keeps.maps (b : Keeps r B) (a : A ∈ maps n r c) : (fun k => B k * A k) ∈ maps n r c :=
  Maps.mk fun j _ _ f => (b j _).1 _ (Maps.out a j f)

theorem Keeps.after (b : Keeps r B) (a : A ∈ smooths n r) : (fun k => B k * A k) ∈ smooths n r :=
  MapsWeakToStrong.mk fun j _ _ f => (b j _).1 _ (MapsWeakToStrong.out a j f)

theorem Keeps.before (b : Keeps r B) (a : A ∈ smooths n r) : (fun k => A k * B k) ∈ smooths n r :=
  MapsWeakToStrong.mk fun j _ _ f => MapsWeakToStrong.out a j ((b j _).2 _ f)

theorem Keeps.gain {t : κ → ℝ} (b : Keeps r fun k => (t k : ℂ)⁻¹ • B k) (z : ∀ k, t k ≠ 0) (a : A ∈ Thom.maps n r c) :
    (fun k => B k * A k) ∈ Thom.maps n r fun k => t k * c k :=
  maps_index (b.maps a) id t 1 (fun k F => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul, id, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (z k))]) (by simp)

theorem maps_flatten (a : A ∈ maps n r c) (p : ∀ k, 0 < r k) : (fun k => flatten * A k) ∈ maps n r c := Maps.mk fun j _ _ f =>
  have ⟨b, C, s⟩ := Maps.out a j f
  flatten_strong b (C := C) (fun i x hx y l => value_zero (s i x hx (by simpa [y]))) fun _ => p _

variable (m : ∀ k, r k ∈ Ioc 0 1)
include m

theorem keeps_d₁ : Keeps r fun _ => (d₁ : FormOperator n) := fun _ j _ => d₁_keeps fun i => m (j i)
theorem keeps_d₂ : Keeps r fun _ => (d₂ : FormOperator n) := fun _ j _ => d₂_keeps fun i => m (j i)
theorem keeps_level {B} (b : B ∈ ops n) (h : B ∈ level n) : Keeps r fun _ => B := fun _ j _ => level_keeps (fun i => m (j i)) (ops_le b) h

theorem maps_theta (e) (a : A ∈ maps n r c) : (fun k => theta e * A k) ∈ maps n r fun k => r k * c k :=
  Keeps.gain (fun _ j w => by simpa using homog_keeps (w := w) (fun i => m (j i)) (ops_le (theta_mem (n := n) e)) (theta_homog e))
    (fun k => (m k).1.ne') a

theorem keeps_K (l : ∀ k, R k ∈ Ioc 0 (r k)) : Keeps r fun k => (K (R k) : FormOperator n) := fun _ j _ =>
  of_gains (fun i => m (j i)) (fun i => l (j i)) (K_gains (fun i => m (j i)) fun i => l (j i))

theorem maps_K (l : ∀ k, R k ∈ Ioc 0 (r k)) (a : A ∈ maps n r c) : (fun k => K (R k) * A k) ∈ maps n r fun k => (R k / r k) ^ 2 * c k :=
  Keeps.gain (fun _ j w => by simpa [← inv_pow] using K_gains (n := n) (w := w) (fun i => m (j i)) fun i => l (j i))
    (fun k => (pow_pos (div_pos (l k).1 (m k).1) 2).ne') a

theorem maps_S (l : ∀ k, 2 * R k ∈ Ioc 0 (r k)) (a : A ∈ maps n r c) : (fun k => S (R k) * A k) ∈ maps n r fun k => (R k / r k) ^ 2 * c k := by
  have l' (k) : R k ∈ Ioc 0 (r k) := by constructor <;> linarith [(l k).1, (l k).2]
  have p {R : κ → ℝ} (l : ∀ k, R k ∈ Ioc 0 (r k)) : Keeps r fun k => (P (R k) : FormOperator n) :=
    fun _ j _ => P_keeps (fun i => m (j i)) fun i => l (j i)
  have b := maps_index (Keeps.maps (p l') (maps_K m l a)) id 1 4 (r' := r) (c' := fun k => (R k / r k) ^ 2 * c k)
    (A' := fun k => P (R k) * (K (2 * R k) * A k)) (by simp) fun k => by
      rw [← abs_mul]; exact (congrArg abs (by simp; ring)).le
  have this (k) : S (R k) * A k = P (R k) * (K (2 * R k) * A k) - K (R k) * (P (2 * R k) * A k) := by rw [S, sub_mul, mul_assoc, mul_assoc]
  rw [funext this]
  exact fun_sub_mem b (maps_K m l' (Keeps.maps (p l) a))

theorem mapsWeakToStrong_P {t : ℝ} (l : t ∈ Ioc 0 1) (e : ∀ k, R k = t * r k) : (fun k => P (R k)) ∈ smooths n r := MapsWeakToStrong.mk fun j _ _ =>
  P_mapsWeakToStrong (fun i => m (j i)) (fun _ => e _ ▸ ⟨mul_pos l.1 (m _).1, mul_le_of_le_one_left (m _).1.le l.2⟩) l.1.ne' fun _ => e _

theorem mapsWeakToStrong_S (e : ∀ k, 2 * R k = r k) : (fun k => S (R k)) ∈ smooths n r := by
  have a := Keeps.before (keeps_K m (R := fun k => 2 * R k) fun k => by simp [e, (m k).1])
    (mapsWeakToStrong_P (n := n) (R := R) m (t := 2⁻¹) (by norm_num) fun k => by linarith [e k])
  have b := Keeps.after (keeps_K m (R := R) fun k => by constructor <;> linarith [e k, (m k).1])
    (mapsWeakToStrong_P (n := n) (R := fun k => 2 * R k) m (t := 1) (by norm_num) fun k => by linarith [e k])
  unfold S
  exact fun_sub_mem a b

theorem maps_smooth' [NeZero n] (b : B ∈ smooths n r) (a : A ∈ maps n ε c) (l : ∀ k, ε k ∈ Ioc 0 (r k)) (d : ℕ)
    (h : d = 0 ∨ ∀ k F x s, discardDyTerms (A k F) x s ≠ 0 → s.card + d ≤ 2 * (n - 1)) :
    (fun k => B k * (flatten * A k)) ∈ maps n r fun k => (ε k / r k) ^ d * c k := Maps.mk fun j _ _ f => by
  obtain ⟨u, C, s⟩ := Maps.out a j f
  simpa only [mul_left_comm ((_ / _ : ℝ) ^ d), Module.End.mul_apply] using
    MapsWeakToStrong.out b j (flatten_weak u (C := C) (fun i x hx y l => value_zero (s i x hx (by simpa [y]))) (fun i => m (j i)) (fun i => l (j i)) d
      (h.imp id fun h _ => h _ _))

theorem maps_smooth [NeZero n] (b : B ∈ smooths n r) (a : A ∈ maps n ε c) (l : ∀ k, ε k ∈ Ioc 0 (r k)) :
    (fun k => B k * (flatten * A k)) ∈ maps n r c := by
  simpa only [pow_zero, one_mul] using (maps_smooth' m b a l 0 (.inl rfl) : _ ∈ maps n _ _)

omit m

def total (A : ℕ → FormOperator n) : FormOperator n := Classical.epsilon fun B => ∀ F, Sums (A · F) (B F)

theorem maps_total {A : κ × ℕ → FormOperator n} {d : ℕ → ℝ} (s : Summable d) (p : ∀ k, r k ≠ 0)
    (a : A ∈ maps n (fun a => r a.1) fun a => c a.1 * d a.2) :
    (∀ k F, Sums (fun l => A (k, l) F) (total (fun l => A (k, l)) F)) ∧ (fun k => total fun l => A (k, l)) ∈ maps n r c := by
  have e (k F) := (strong_series s p (maps_apply a F)).1 k
  have t (k) : ∀ F, Sums (fun l => A (k, l) F) (total (fun l => A (k, l)) F) :=
    Classical.epsilon_spec (p := fun B : FormOperator n => ∀ F, Sums (fun l => A (k, l) F) (B F))
      ⟨{ toFun F := series fun l => A (k, l) F
         map_add' F G := (e k _).unique (by simpa only [map_add] using (e k F).add (e k G))
         map_smul' z F := (e k _).unique (by simpa using (e k F).op (algebraMap_mem _ z)) }, e k⟩
  refine ⟨t, Maps.mk fun {ι} j w F f => ?_⟩
  have := Maps.out a (fun i : ι × ℕ => (j i.1, i.2)) (F := fun i => F i.1) (f.reindex Prod.fst)
  simp only [← mul_assoc] at this
  obtain ⟨u, v⟩ := strong_series (w := fun i => w i * c (j i)) s (fun i => p (j i)) this
  have e (i) : series (fun k => A (j i, k) (F i)) = _ := (u i).unique (t (j i) (F i))
  simpa only [e] using v

end FormsAsCovers.Infinity.Thom
