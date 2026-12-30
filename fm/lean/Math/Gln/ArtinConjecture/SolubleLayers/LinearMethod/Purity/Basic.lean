import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Lemmas
namespace ArtinSoluble.L.Purity₂
open PreBlocks
variable {k Γ ι : Type} [Field k] [Group Γ] {B : Blocks k Γ} {L N : Subgroup Γ} {χ χ' : Γ → kˣ} {f g : B.Pt → k}
  {x y d : B.Pt} {s s' s'' : B.S} {T : Set B.S}

def PolyOn {M : Type} [AddCommGroup M] [Module k M] (U : Submodule k M) (x : M) (u : M → k) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∃ P : Polynomial k, ∀ t, u (x + a + t • b) = P.eval t

variable (B L) in
def pts : Submodule k B.Pt where
  carrier := {x | Inv L x}
  zero_mem' _ _ _ := rfl
  add_mem' a b l h r := by simp [a l h r, b l h r]
  smul_mem' c _ a l h r := by simp [a l h r]

section
variable {M : Type} [AddCommGroup M] [Module k M] {U : Submodule k M} {x : M} {u v : M → k}
theorem PolyOn.const (c : k) : PolyOn U x fun _ => c := fun _ _ _ _ => ⟨.C c, by simp⟩
theorem PolyOn.add (h : PolyOn U x u) (h' : PolyOn U x v) : PolyOn U x fun z => u z + v z := fun a i b j =>
  have ⟨P, e⟩ := h a i b j; have ⟨Q, e'⟩ := h' a i b j; ⟨P + Q, by simp [e, e']⟩
theorem PolyOn.mul (h : PolyOn U x u) (h' : PolyOn U x v) : PolyOn U x fun z => u z * v z := fun a i b j =>
  have ⟨P, e⟩ := h a i b j; have ⟨Q, e'⟩ := h' a i b j; ⟨P * Q, by simp [e, e']⟩
variable (U x) in
def polys : Subalgebra k (M → k) where
  carrier := {u | PolyOn U x u}
  add_mem' := PolyOn.add
  mul_mem' := PolyOn.mul
  algebraMap_mem' := PolyOn.const (x := x)
theorem PolyOn.sub (h : PolyOn U x u) (h' : PolyOn U x v) : PolyOn U x fun z => u z - v z := (polys U x).sub_mem (x := u) (y := v) h h'
theorem PolyOn.exists_ne₂ [Infinite k] (h : PolyOn U x u) (h' : PolyOn U x v) (n : ∃ a ∈ U, u (x + a) ≠ 0) (n' : ∃ a ∈ U, v (x + a) ≠ 0) :
    ∃ a ∈ U, u (x + a) ≠ 0 ∧ v (x + a) ≠ 0 := by
  obtain ⟨a, i, n⟩ := n
  obtain ⟨b, j, n'⟩ := n'
  obtain ⟨P, e⟩ := h a i _ (sub_mem j i)
  obtain ⟨Q, e'⟩ := h' a i _ (sub_mem j i)
  have : P * Q ≠ 0 := mul_ne_zero (fun z => n (by simpa [z] using e 0)) fun z => n' (by simpa [z] using e' 1)
  obtain ⟨t, ht⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero _) this)
  exact ⟨_, add_mem i (U.smul_mem t (sub_mem j i)), by rwa [← add_assoc, e, e', ← mul_ne_zero_iff, ← Polynomial.eval_mul]⟩
theorem PolyOn.cancel [Infinite k] (h : PolyOn U x u) (h' : PolyOn U x v) (n : ∃ a ∈ U, u (x + a) ≠ 0) (z : ∀ a ∈ U, u (x + a) * v (x + a) = 0) :
    ∀ a ∈ U, v (x + a) = 0 := fun a i => by_contra fun n' => have ⟨b, j, k⟩ := h.exists_ne₂ h' n ⟨a, i, n'⟩; mul_ne_zero k.1 k.2 (z b j)
end

theorem PolyOn.exists_ne [Infinite k] [Finite ι] {M : Type} [AddCommGroup M] [Module k M] {U : Submodule k M} {x : M} {u : ι → M → k}
    (h : ∀ i, PolyOn U x (u i)) (ne : ∀ i, ∃ a ∈ U, u i (x + a) ≠ 0) : ∃ a ∈ U, ∀ i, u i (x + a) ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, ∃ a ∈ U, (∏ i ∈ S, u i) (x + a) ≠ 0 by simpa [Finset.prod_eq_zero_iff] using this .univ
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert i S n ih => simpa only [Finset.prod_insert n, Pi.mul_apply, mul_ne_zero_iff] using (h i).exists_ne₂ ((polys U x).prod_mem fun i _ => h i) (ne i) ih

theorem dirs_le_pts : B.dirs L χ T ≤ pts B L := Submodule.span_le.2 (by rintro _ ⟨s, -, φ, e, a, b, rfl⟩; exact a.inv_smul b)

theorem on_orb_of_mem_dirs (h : d ∈ B.dirs L χ {s}) : B.VanishesOutsideSlots (orb L s) d := 
  dirs_induction_row_smul_col (P := B.VanishesOutsideSlots (orb L s)) h (fun _ _ => rfl) (fun _ _ _ _ => VanishesOutsideSlots.add) fun _ m φ _ _ b => m ▸ b.on.smul_left φ

theorem exists_mem_directions_sub_mem_null [L.FiniteIndex] (hχ : IsChar L χ) (hy : Inv L y) (on : B.VanishesOutsideSlots (orb L s) y) :
    ∃ d ∈ B.dirs L χ {s}, ∀ r, y r - d r ∈ B.null L χ r := dirs_orb_eq_dirs_singleton (B := B.toPreBlocks) ▸ exists_mem_dirs_sub_mem_null hχ hy on

theorem mem_null_of_mem_dirs_of_not_sameAt (hχ : IsChar L χ) (hχ' : IsChar L χ') (ne : ∀ s ∈ T, ¬ SameAt L s χ χ') (h : d ∈ B.dirs L χ' T) (r) :
    d r ∈ B.null L χ r := by
  refine dirs_induction_row_smul_col (P := fun d => d r ∈ B.null L χ r) h (zero_mem _) (fun _ _ _ _ => add_mem) fun s m φ e _ b => Submodule.smul_mem _ (φ r) ?_
  by_contra n
  have o : B.slot r ∈ orb L s := by_contra fun o => n (by rw [b.on r o]; exact zero_mem _)
  refine ne s m (SameAt.of_mem (fun l hl fix => Units.ext (by_contra fun d => n ?_)) hχ hχ' (orb_symm o))
  rw [← Submodule.smul_mem_iff _ (sub_ne_zero.2 (Ne.symm d)), sub_smul, ← b.eig l hl]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨e, b.mem, l, hl, fix, rfl⟩)

theorem exists_same (hχ : IsChar L χ) (hχ' : IsChar L χ') (h : SameAt L s χ χ') : ∃ c : B.S → k, (∀ t, c t ≠ 0) ∧
    (∀ φ, B.IsRow L χ s φ ↔ B.IsRow L χ' s ((c ∘ B.slot)⁻¹ * φ)) ∧ ∀ e, B.IsCol L χ s e ↔ B.IsCol L χ' s ((c ∘ B.slot) • e) := by
  obtain ⟨c, -, hc⟩ := exists_eig (hχ'.mul hχ.inv) s fun l a b => by simp [h l a b]
  have out : ∀ l ∈ L, ∀ r, B.slot r ∉ orb L s → B.slot (l • r) ∉ orb L s := fun l m r => by simp [B.slot_smul, smul_mem_orb m]
  refine ⟨fun t => c t, by simp, fun φ => ?_, fun e => ?_⟩
  · have o : B.VanishesOutsideSlots (orb L s) φ ↔ B.VanishesOutsideSlots (orb L s) (((fun t => (c t : k)) ∘ B.slot)⁻¹ * φ) := by simp [VanishesOutsideSlots]
    have e : B.VanishesOutsideSlots (orb L s) φ → (Eig L χ⁻¹ φ ↔ Eig L χ'⁻¹ (((fun t => (c t : k)) ∘ B.slot)⁻¹ * φ)) := fun o => forall₃_congr fun l m r => by
      by_cases i : B.slot r ∈ orb L s
      · have := (χ l).ne_zero; have := (χ' l).ne_zero; have := (c (B.slot r)).ne_zero
        simp [B.slot_smul, hc l m _ i]; field_simp
      · simp [o r i, o _ (out l m r i)]
    exact ⟨fun h => ⟨(e h.2).1 h.1, o.1 h.2⟩, fun h => ⟨(e (o.2 h.2)).2 h.1, o.2 h.2⟩⟩
  · have o : B.VanishesOutsideSlots (orb L s) e ↔ B.VanishesOutsideSlots (orb L s) (((fun t => (c t : k)) ∘ B.slot) • e) := by simp [VanishesOutsideSlots]
    have g : B.VanishesOutsideSlots (orb L s) e → (Eig L χ e ↔ Eig L χ' (((fun t => (c t : k)) ∘ B.slot) • e)) := fun o => forall₃_congr fun l m r => by
      by_cases i : B.slot r ∈ orb L s
      · rw [← smul_right_inj (c (B.slot (l • r))).ne_zero]
        exact Eq.congr_right (by simp [B.slot_smul, hc l m _ i, smul_smul, mul_right_comm _ _ (χ l : k)])
      · simp [o r i, o _ (out l m r i)]
    exact ⟨fun h => ⟨B.cols_mul _ _ h.1, (g h.3).1 h.2, o.1 h.3⟩,
      fun h => ⟨by convert B.cols_mul (fun t => (c t : k)⁻¹) _ h.1 using 1; ext; simp, (g (o.2 h.3)).2 h.2, o.2 h.3⟩⟩

namespace PreBlocks.IsForm

theorem exists_dir (h : B.IsForm L χ f) (hy : Inv L y) (on : B.VanishesOutsideSlots T y) : ∃ d ∈ B.dirs L χ T, ∀ x, Inv L x → f (x + y) = f (x + d) :=
  have := h.finite
  (exists_mem_dirs_sub_mem_null h.isChar hy on).imp fun _ m => ⟨m.1, fun _ hx => h.null _ _ (hx.add hy) (hx.add (dirs_le_pts m.1)) (by simpa using m.2)⟩

theorem mem_subalgebra {τ : Type} (h : B.IsForm L χ f) (A : Subalgebra k (τ → k)) (hx : Inv L x) {y : ι → B.Pt} (hy : ∀ i, Inv L (y i))
    {a : ι → τ → k} (ha : ∀ i, a i ∈ A) (S : Finset ι) : (fun t => f (x + ∑ i ∈ S, a i t • y i)) ∈ A := by
  classical
  have := h.finite
  let Ok := fun z : τ → B.Pt => (∀ t, Inv L (z t)) ∧ ∀ x, Inv L x → (fun t => f (x + z t)) ∈ A
  suffices Ok fun t => ∑ i ∈ S, a i t • y i from this.2 x hx
  induction S using Finset.induction with
  | empty => exact ⟨fun _ => .zero, fun x _ => A.algebraMap_mem (f (x + 0))⟩
  | insert i S n ih =>
    obtain ⟨d, m, nl⟩ := exists_mem_dirs_sub_mem_null (T := .univ) h.isChar (hy i) fun _ n => (n trivial).elim
    have := dirs_induction_row_smul_col (P := fun d => ∀ z, Ok z → Ok fun t => z t + a i t • d) m (by simp) (fun _ _ _ _ u v z k => by simpa [add_assoc] using v _ (u z k))
      (fun s _ φ e u v z k => ⟨fun t => (k.1 t).add ((u.inv_smul v).smul _), fun x hx => by
        convert add_mem (k.2 x hx) (mul_mem (ha i) (sub_mem (k.2 _ (hx.add (u.inv_smul v))) (k.2 x hx))) using 1
        funext t; rw [← add_assoc, h.affine _ s φ e (hx.add (k.1 t)) u v, add_right_comm]; rfl⟩) _ ih
    simp only [Finset.sum_insert n, add_comm (a i _ • y i)]
    have inv := fun t => (ih.1 t).add ((hy i).smul (a i t))
    refine ⟨inv, fun x hx => ?_⟩
    convert this.2 x hx using 1
    exact funext fun t => h.null _ _ (hx.add (inv t)) (hx.add (this.1 t)) fun r => by simpa [smul_sub] using Submodule.smul_mem _ (a i t) (nl r)

theorem exists_curve [Fintype ι] (h : B.IsForm L χ f) (hx : Inv L x) {y : ι → B.Pt} (hy : ∀ i, Inv L (y i)) (a : ι → Polynomial k) :
    ∃ P : Polynomial k, ∀ t, f (x + ∑ i, (a i).eval t • y i) = P.eval t :=
  (h.mem_subalgebra (Pi.algHom k _ fun t : k => Polynomial.aeval (R := k) t).range hx hy (fun i => ⟨a i, rfl⟩) .univ).imp fun _ e t => (congrFun e t).symm

theorem exists_poly [Fintype ι] (h : B.IsForm L χ f) (hx : Inv L x) {y : ι → B.Pt} (hy : ∀ i, Inv L (y i)) :
    ∃ P : MvPolynomial ι k, ∀ t, f (x + ∑ i, t i • y i) = P.eval t := by
  obtain ⟨P, e⟩ := h.mem_subalgebra (Pi.algHom k _ fun t : ι → k => MvPolynomial.aeval (R := k) t).range hx hy (a := fun i t => t i) (fun i => ⟨.X i, by ext; simp⟩) .univ
  exact ⟨P, fun t => (congrFun e t).symm⟩

theorem polyOn (h : B.IsForm L χ f) (hx : Inv L x) {U} (hU : U ≤ pts B L) : PolyOn U x f := fun a ha b hb => by
  simpa using h.exists_curve (hx.add (hU ha)) (y := fun _ : Unit => b) (fun _ => hU hb) fun _ => .X

theorem polyOn_add (h : B.IsForm L χ f) (hx : Inv L x) {U} (hU : U ≤ pts B L) (hy : Inv L y) : PolyOn U x fun z => f (z + y) := by
  simpa only [PolyOn, add_right_comm _ y] using h.polyOn (hx.add hy) hU

theorem polyOn_mix (h : B.IsForm L χ f) (hx : Inv L x) {U} (hU : U ≤ pts B L) {y'} (hy : Inv L y) (hy' : Inv L y') : PolyOn U x (mix f · y y') := by
  simpa only [mix, add_assoc] using ((h.polyOn hx hU).mul (h.polyOn_add hx hU (hy.add hy'))).sub ((h.polyOn_add hx hU hy).mul (h.polyOn_add hx hU hy'))

theorem mix_add [Infinite k] (h : B.IsForm L χ f) (hx : Inv L x) {U} (hU : U ≤ pts B L) (hy : Inv L y) {u v} (hu : u ∈ U) (hv : v ∈ U)
    (a : ∀ d ∈ U, mix f (x + d) u y = 0) (b : ∀ d ∈ U, mix f (x + d) v y = 0) : ∀ d ∈ U, mix f (x + d) (u + v) y = 0 := by
  by_cases! z : ∀ d ∈ U, f (x + d) = 0
  · intro d m; rw [mix, add_assoc x d (u + v), z d m, z _ (add_mem m (add_mem hu hv))]; simp
  obtain ⟨w, m, n⟩ := z
  refine (h.polyOn_add hx hU (hU hu)).cancel (h.polyOn_mix hx hU (hU (add_mem hu hv)) hy) ⟨w - u, sub_mem m hu, by simpa [add_assoc] using n⟩ fun d m => ?_
  have a := a d m
  have b := b _ (add_mem m hu)
  simp only [mix, ← add_assoc] at a b ⊢
  linear_combination f (x + d) * b + f (x + d + u + v) * a

theorem mix_of_rankOne [Infinite k] (h : B.IsForm L χ f) (hx : Inv L x) {U} (hU : U ≤ pts B L) {T' y'} (l : B.dirs L χ T ≤ U) (l' : B.dirs L χ T' ≤ U)
    (z : ∀ s ∈ T, ∀ s' ∈ T', ∀ d ∈ U, ∀ φ e φ' e', B.IsRow L χ s φ → B.IsCol L χ s e → B.IsRow L χ s' φ' → B.IsCol L χ s' e' → mix f (x + d) (φ • e) (φ' • e') = 0)
    (hy : Inv L y) (hy' : Inv L y') (on : B.VanishesOutsideSlots T y) (on' : B.VanishesOutsideSlots T' y') : mix f x y y' = 0 := by
  obtain ⟨u, hu, e⟩ := h.exists_dir hy on
  obtain ⟨v, hv, e'⟩ := h.exists_dir hy' on'
  have := dirs_induction_row_smul_col (P := fun u => ∀ d ∈ U, mix f (x + d) u v = 0) hu (by simp [mix]) (fun _ a _ b => h.mix_add hx hU (dirs_le_pts hv) (l a) (l b))
    (fun s m φ e a b d k => (mix_comm _ _ _ _).trans <| dirs_induction_row_smul_col (P := fun v => ∀ d ∈ U, mix f (x + d) v (φ • e) = 0) hv (by simp [mix])
      (fun _ i _ j => h.mix_add hx hU (a.inv_smul b) (l' i) (l' j)) (fun s' m' _ _ a' b' d k => (mix_comm _ _ _ _).trans (z s m s' m' d k _ _ _ _ a b a' b')) d k) 0 (zero_mem _)
  rw [mix, e' _ (hx.add hy), add_right_comm, e _ (hx.add (dirs_le_pts hv)), e x hx, e' x hx, add_right_comm, ← this, add_zero, mix]

theorem exists_rankOne (h : B.IsForm L χ f) {y'} (hx : Inv L x) (hy : Inv L y) (hy' : Inv L y') (on : B.VanishesOutsideSlots (orb L s) y)
    (on' : B.VanishesOutsideSlots (orb L s') y') (c : mix f x y y' ≠ 0) [Infinite k] : ∃ d ∈ B.dirs L χ {s, s'}, ∃ φ e φ' e',
    B.IsRow L χ s φ ∧ B.IsCol L χ s e ∧ B.IsRow L χ s' φ' ∧ B.IsCol L χ s' e' ∧ mix f (x + d) (φ • e) (φ' • e') ≠ 0 := by
  contrapose! c
  exact h.mix_of_rankOne hx (U := B.dirs L χ {s, s'}) dirs_le_pts (dirs_orb_eq_dirs_singleton.le.trans (dirs_mono_of_subset (by simp))) (dirs_orb_eq_dirs_singleton.le.trans (dirs_mono_of_subset (by simp)))
    (fun _ m _ m' d k _ _ _ _ a b a' b' => c d k _ _ _ _ (a.of_mem m) (b.of_mem m) (a'.of_mem m') (b'.of_mem m')) hy hy' on on'

theorem exists_mix [Infinite k] (h : B.IsForm L χ f) {x' z : B.Pt} {φ e φ' e'} (hx : Inv L x) (hy : Inv L y) (hφ : B.IsRow L χ s' φ) (he : B.IsCol L χ s' e) (n : mix f x y (φ • e) ≠ 0)
    (hx' : Inv L x') (hz : Inv L z) (hφ' : B.IsRow L χ s' φ') (he' : B.IsCol L χ s' e') (n' : mix f x' z (φ' • e') ≠ 0) : ∃ x, Inv L x ∧ mix f x y z ≠ 0 := by
  obtain ⟨x, φ, e, hx, hφ, he, n⟩ : ∃ x φ e, Inv L x ∧ B.IsRow L χ s' φ ∧ B.IsCol L χ s' e ∧ mix f x y (φ • e) ≠ 0 ∧ mix f x z (φ • e) ≠ 0 := by
    let U := (pts B L).prod ((B.rowSpace L χ s').prod (B.colSpace L χ s'))
    have p : ∀ {y}, Inv L y → ∀ c : k, PolyOn U 0 fun v => f (v.1 + y + c • v.2.1 • v.2.2) := fun {y} hy c a ha b hb => by
      refine (h.exists_curve ((Inv.add ha.1 hy).add ((IsRow.inv_smul ha.2.1 ha.2.2).smul c)) (y := ![b.1, a.2.1 • b.2.2, b.2.1 • a.2.2, b.2.1 • b.2.2])
        (fun i => by fin_cases i; exacts [hb.1, IsRow.inv_smul ha.2.1 hb.2.2, IsRow.inv_smul hb.2.1 ha.2.2, IsRow.inv_smul hb.2.1 hb.2.2])
        ![.X, .C c * .X, .C c * .X, .C c * .X ^ 2]).imp fun P e t => (congrArg f ?_).trans (e t)
      ext r; simp [Fin.sum_univ_four]; module
    have q : ∀ {y}, Inv L y → PolyOn U 0 fun v => mix f v.1 y (v.2.1 • v.2.2) := fun hy => by
      simpa [mix] using ((p .zero 0).mul (p hy 1)).sub ((p hy 0).mul (p .zero 1))
    obtain ⟨v, m, n⟩ := (q hy).exists_ne₂ (q hz) ⟨(x, φ, e), ⟨hx, hφ, he⟩, by rwa [zero_add]⟩ ⟨(x', φ', e'), ⟨hx', hφ', he'⟩, by rwa [zero_add]⟩
    rw [zero_add] at n
    exact ⟨_, _, _, m.1, m.2.1, m.2.2, n⟩
  by_contra no
  have Q : ∀ t : k, mix f (x + t • φ • e) y z = 0 := fun t => by_contra fun n => no ⟨_, hx.add ((hφ.inv_smul he).smul t), n⟩
  have af := fun x hx => h.affine x s' φ e hx hφ he
  generalize φ • e = u at *
  have cm : ∀ (x y : B.Pt) (t : k), x + t • u + y = x + y + t • u := fun _ _ _ => add_right_comm _ _ _
  simp only [mix, cm, af _ hx, af _ (hx.add hy), af _ (hx.add hz), af _ ((hx.add hy).add hz)] at Q
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  refine mul_ne_zero (mul_ne_zero n.1 n.2) (b := t * (t - 1)) (by simpa [sub_eq_zero] using ht) ?_
  simp only [mix]
  linear_combination -(f x * f (x + u)) * (Q t - t * Q 1 + (t - 1) * Q 0) + t * (t - 1) * (f (x + u) - f x) * (f x * Q 1 - f (x + u) * Q 0)

theorem trans [Infinite k] (h : B.IsForm L χ f) (a : B.Coupled L f s s') (b : B.Coupled L f s' s'') : B.Coupled L f s s'' := by
  have one : ∀ {s}, B.Coupled L f s s' → ∃ x y φ e, Inv L x ∧ Inv L y ∧ B.VanishesOutsideSlots (orb L s) y ∧ B.IsRow L χ s' φ ∧ B.IsCol L χ s' e ∧ mix f x y (φ • e) ≠ 0 := by
    rintro s ⟨x, y, y', hx, hy, hy', o, o', n⟩
    obtain ⟨d, m, φ, e, φ', e', a, b, c⟩ := h.exists_rankOne hx hy hy' o o' n
    exact ⟨_, _, _, _, hx.add (dirs_le_pts m), a.inv_smul b, b.on.smul_left φ, c⟩
  obtain ⟨x, y, φ, e, hx, hy, o, hφ, he, n⟩ := one a
  obtain ⟨x', z, φ', e', hx', hz, o', hφ', he', n'⟩ := one b.symm
  exact (h.exists_mix hx hy hφ he n hx' hz hφ' he' n').imp fun _ k => ⟨y, z, k.1, hy, hz, o, o', k.2⟩

theorem mix_eq_zero [Infinite k] (h : B.IsForm L χ f) {T' y'} (c : ∀ s ∈ T, ∀ s' ∈ T', ¬ B.Coupled L f s s') (hx : Inv L x)
    (hy : Inv L y) (hy' : Inv L y') (on : B.VanishesOutsideSlots T y) (on' : B.VanishesOutsideSlots T' y') : mix f x y y' = 0 := 
  h.mix_of_rankOne hx le_rfl dirs_le_pts dirs_le_pts (fun s m s' m' _ k φ _ φ' _ a b a' b' => by_contra fun n =>
    c s m s' m' ⟨_, _, _, hx.add k, a.inv_smul b, a'.inv_smul b', b.on.smul_left φ, b'.on.smul_left φ', n⟩) hy hy' on on'

end PreBlocks.IsForm
end ArtinSoluble.L.Purity₂
