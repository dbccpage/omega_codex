import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.SectionGrowth

noncomputable section
open Filter Topology Set Metric

namespace ArtinSoluble.Z.K.DolbeaultComparison

open Asymptotics Bornology

variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : T → SmoothFunctionRing V} {n : ℕ} {k k' : ℤ}

abbrev Ord (k : ℤ) (f : T → SmoothFunctionRing V) : Prop := (fun x : T × V => f x.1 x.2) =O[comap Prod.snd (cobounded V)] fun x => ‖x.2‖ ^ k

theorem ord_iff : Ord k f ↔ ∃ C, ∀ᶠ z in cobounded V, ∀ t, ‖f t z‖ ≤ C * ‖z‖ ^ k := by simp [isBigO_iff]

theorem far {p : V → Prop} (h : ∀ᶠ z in cobounded V, p z) (r : ℝ) : ∀ᶠ z in cobounded V, ∀ y ∈ closedBall z r, p y := by
  obtain ⟨R, -, h⟩ := hasBasis_cobounded_norm.eventually_iff.1 h
  exact (eventually_cobounded_le_norm (R + r)).mono fun z hz y hy =>
    h (show R ≤ _ by linarith [norm_le_of_mem_closedBall (mem_closedBall_comm.1 hy)])

theorem Ord.near (h : Ord k f) (r : ℝ) : ∃ C, ∀ᶠ z in cobounded V, ∀ t, ∀ y ∈ closedBall z r, ‖f t y‖ ≤ C * ‖z‖ ^ k := by
  obtain ⟨C, h⟩ := ord_iff.1 h
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (2⁻¹ : ℝ)) (b := 2)).bddAbove_image (f := fun x => C * x ^ k)
    (continuousOn_const.mul (continuousOn_id.zpow₀ k fun x h => .inl (show 0 < x by linarith [h.1]).ne'))
  use B
  filter_upwards [far h r, eventually_cobounded_le_norm 1, eventually_cobounded_le_norm (2 * r)] with z h a b t y hy
  have p : 0 < ‖z‖ := by linarith
  have := hB ⟨‖y‖ / ‖z‖, ⟨(le_div_iff₀ p).2 (by linarith [norm_le_of_mem_closedBall (mem_closedBall_comm.1 hy)]),
    (div_le_iff₀ p).2 (by linarith [norm_le_of_mem_closedBall hy])⟩, rfl⟩
  grw [h y hy t, ← div_le_iff₀ (zpow_pos p k), mul_div_assoc, ← div_zpow]; exact this

def sy : ℕ → ℤ → Submodule ℂ (T → SmoothFunctionRing V)
  | 0, _ => ⊤
  | n + 1, k => (⟨⟨⟨{f | Ord k f}, fun {f g} (a : Ord k f) (b : Ord k g) => a.add b⟩, isBigO_zero (E' := ℂ) _ _⟩,
      fun c f (a : Ord k f) => a.const_mul_left c⟩ : Submodule ℂ _) ⊓ ⨅ v : V, (sy n (k - 1)).comap ((pd v).compLeft T)

theorem mem_symbolClass_succ_iff : f ∈ sy (n + 1) k ↔ Ord k f ∧ ∀ v, (fun t => pd v (f t)) ∈ sy n (k - 1) := by
  rw [sy, Submodule.mem_inf, Submodule.mem_iInf]; rfl

theorem symbolClass_mono (h : f ∈ sy (n + 1) k) (l : k ≤ k') : f ∈ sy n k' := by
  induction n generalizing f k k' with
  | zero => trivial
  | succ n ih =>
    rw [mem_symbolClass_succ_iff] at h ⊢
    exact ⟨h.1.trans (.of_bound' (((eventually_cobounded_le_norm 1).comap _).mono fun x h => by simpa using zpow_le_zpow_right₀ h l)),
      fun v => ih (h.2 v) (by omega)⟩

theorem mul_mem_symbolClass {j} (a : f ∈ sy n k) (b : g ∈ sy n k') (e : k + k' = j) : f * g ∈ sy n j := by
  induction n generalizing f g k k' j with
  | zero => trivial
  | succ n ih =>
    refine mem_symbolClass_succ_iff.2 ⟨((mem_symbolClass_succ_iff.1 a).1.mul (mem_symbolClass_succ_iff.1 b).1).trans_eventuallyEq (((eventually_cobounded_le_norm 1).comap _).mono
      fun x h => e ▸ (zpow_add₀ (by linarith) _ _).symm), fun v => ?_⟩
    simp only [Pi.mul_apply, partialDeriv_mul₄]
    exact add_mem (ih (symbolClass_mono a le_rfl) ((mem_symbolClass_succ_iff.1 b).2 v) (by omega)) (ih (symbolClass_mono b le_rfl) ((mem_symbolClass_succ_iff.1 a).2 v) (by omega))

def sym (k : ℤ) : Submodule ℂ (T → SmoothFunctionRing V) := ⨅ n, sy n k

theorem mem_sym : f ∈ sym k ↔ ∀ n, f ∈ sy n k := Submodule.mem_iInf _

theorem sym_iff : f ∈ sym k ↔ Ord k f ∧ ∀ v, (fun t => pd v (f t)) ∈ sym (k - 1) := by
  simp only [mem_sym]
  exact ⟨fun h => ⟨(mem_symbolClass_succ_iff.1 (h 1)).1, fun v n => (mem_symbolClass_succ_iff.1 (h _)).2 v⟩, fun h n => symbolClass_mono (mem_symbolClass_succ_iff.2 ⟨h.1, (h.2 · n)⟩) le_rfl⟩

theorem sym_mono (h : f ∈ sym k) (l : k ≤ k') : f ∈ sym k' := mem_sym.2 fun _ => symbolClass_mono (mem_sym.1 h _) l
theorem partialDeriv_mem_symbols (h : f ∈ sym k) (v) : (fun t => pd v (f t)) ∈ sym k := sym_mono ((sym_iff.1 h).2 v) (by omega)
theorem sym_wd (h : f ∈ sym k) (c v) : (fun t => wd c v (f t)) ∈ sym k :=
  (sym k).smul_mem (2⁻¹ : ℂ) (add_mem (partialDeriv_mem_symbols h v) ((sym k).smul_mem c (partialDeriv_mem_symbols h (Complex.I • v))))

theorem sym_van (h : ∀ᶠ z in cobounded V, ∀ t, f t z = 0) : f ∈ sym k := mem_sym.2 fun n => by
  induction n generalizing f k with
  | zero => trivial
  | succ n ih =>
    refine mem_symbolClass_succ_iff.2 ⟨ord_iff.2 ⟨0, by simpa using h⟩, fun v => ih ((far h 1).mono fun z h t => ?_)⟩
    rw [partialDeriv_congr_of_eventuallyEq (g := 0) (eventually_of_mem (closedBall_mem_nhds z one_pos) (h · · t))]; simp

instance : SetLike.GradedMonoid (sym (V := V) (T := T)) where
  one_mem := sym_iff.2 ⟨ord_iff.2 ⟨1, by simp⟩, fun _ => sym_van (.of_forall fun z _ => partialDeriv_eq_of_hasFDerivAt₂ (f := 1) (hasFDerivAt_const (1 : ℂ) z))⟩
  mul_mem _ _ _ _ a b := mem_sym.2 fun n => mul_mem_symbolClass (mem_sym.1 a n) (mem_sym.1 b n) rfl

theorem sym_linear {f : SmoothFunctionRing V} (h : ∀ z, ‖f z‖ ≤ ‖z‖) (d : ∀ v, ∃ c : ℂ, pd v f = c • 1) : (fun _ : T => f) ∈ sym 1 :=
  sym_iff.2 ⟨ord_iff.2 ⟨1, by simp [h]⟩, fun v => let ⟨c, e⟩ := d v; e ▸ (sym 0).smul_mem c (SetLike.one_mem_graded _)⟩

variable (V T) in
def symb : Subalgebra ℂ (T → SmoothFunctionRing V) where
  carrier := {f | ∃ k, f ∈ sym k}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, SetLike.mul_mem_graded a b⟩
  add_mem' := fun ⟨k, a⟩ ⟨l, b⟩ => ⟨max k l, add_mem (sym_mono a le_sup_left) (sym_mono b le_sup_right)⟩
  algebraMap_mem' c := ⟨0, SetLike.algebraMap_mem_graded _ c⟩

theorem sym_chain {N : SmoothFunctionRing V} (hN : (fun _ : T => N) ∈ sym 2) {c : ℝ} (p : 0 < c) (low : ∀ᶠ z in cobounded V, c * ‖z‖ ^ 2 ≤ ‖N z‖)
    (e : ℕ → T → SmoothFunctionRing V) (h : ∀ m, ∃ (C : ℝ) (u : ℂ), ∀ᶠ z in cobounded V, ∀ t, ‖e m t z * N z ^ m‖ ≤ C ∧
      ∀ v, pd v (e m t) z = u * (pd v N z * e (m + 1) t z)) (m) : e m ∈ sym (-(2 * m : ℕ)) := mem_sym.2 fun n => by
  induction n generalizing m with
  | zero => trivial
  | succ n ih =>
    obtain ⟨C, u, h⟩ := h m
    refine mem_symbolClass_succ_iff.2 ⟨ord_iff.2 ⟨C / c ^ m, ?_⟩, fun v => (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ u
      (mul_mem_symbolClass (mem_sym.1 ((sym_iff.1 hN).2 v) n) (ih (m + 1)) (by omega)))).1
        (mem_sym.1 (sym_van (h.mono fun z h t => sub_eq_zero.2 ((h t).2 v))) n)⟩
    filter_upwards [h, low, eventually_cobounded_le_norm 1] with z h l o t
    grw [zpow_neg, zpow_natCast, pow_mul, ← div_eq_mul_inv, div_div, ← mul_pow, le_div_iff₀ (by positivity), l]
    simpa using (h t).1

theorem sym_diff (h : f ∈ sym k) (a : V) : (fun t => tr a (f t) - f t) ∈ sym (k - 1) := mem_sym.2 fun n => by
  induction n generalizing f k with
  | zero => trivial
  | succ n ih =>
    refine mem_symbolClass_succ_iff.2 ⟨ord_iff.2 (((sym_iff.1 ((sym_iff.1 h).2 a)).1.near ‖a‖).imp fun C h => h.mono fun z h t => ?_),
      fun v => by simpa [translate_partialDeriv] using ih ((sym_iff.1 h).2 v)⟩
    simpa using norm_image_sub_le_of_norm_deriv_le_segment_01' (C := C * ‖z‖ ^ (k - 1)) (fun r _ => (((f t).diff _).hasFDerivAt.comp_hasDerivAt r
      (((hasDerivAt_id r).smul_const a).const_sub z)).hasDerivWithinAt) fun r hr => by
        simpa [partialDeriv_apply₂] using h t (z - r • a) (by simpa [norm_smul, abs_of_nonneg hr.1] using mul_le_of_le_one_left (norm_nonneg a) hr.2.le)

def mu {M : Type} [AddCommGroup M] [Module ℂ M] (t : V → Module.End ℂ M) (ν : V →₀ ℂ) (n : ℕ) := (1 - cv t ν ^ n) ^ n

theorem mu_ops (ν n) : mu tr ν n ∈ ops V := pow_mem (sub_mem (one_mem _) (pow_mem (cv_mem_ops ν) n)) n

theorem sym_mu (h : f ∈ symb V T) {ν : V →₀ ℂ} (one : (ν.sum fun _ c => c) = 1) (k) : ∀ᶠ n in atTop, (fun t => mu tr ν n (f t)) ∈ sym k := by
  obtain ⟨j, h⟩ := h
  rw [Finsupp.sum] at one
  have a : ∀ {f : T → SmoothFunctionRing V} {k}, f ∈ sym k → (fun t => cv tr ν (f t)) - f ∈ sym (k - 1) := fun h => by
    convert sum_mem fun a (_ : a ∈ ν.support) => Submodule.smul_mem _ (ν a) (sym_diff h a)
    ext1; simp [cv, smul_sub, ← Finset.sum_smul, one]
  have b : ∀ (n : ℕ) {f : T → SmoothFunctionRing V} {k}, f ∈ sym k → (fun t => (1 - cv tr ν ^ n) (f t)) ∈ sym (k - 1) := fun n => by
    induction n with
    | zero => simp [← Pi.zero_def]
    | succ n ih =>
      intro f k h
      convert sub_mem (ih ((Submodule.sub_mem_iff_left _ h).1 (sym_mono (a h) (by omega)))) (a h) using 1
      ext1; simp [pow_succ]
  have c : ∀ n m : ℕ, (fun t => ((1 - cv tr ν ^ n) ^ m) (f t)) ∈ sym (j - m) := fun n m => by
    induction m with
    | zero => simpa
    | succ m ih => rw [pow_succ']; exact sym_mono (b n ih) (by omega)
  exact (eventually_ge_atTop (j - k).toNat).mono fun n h => sym_mono (c n n) (by omega)

end ArtinSoluble.Z.K.DolbeaultComparison
