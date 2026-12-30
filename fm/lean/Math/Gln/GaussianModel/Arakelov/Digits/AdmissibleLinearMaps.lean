import Gln.GaussianModel.Arakelov.Digits.Basic

noncomputable section
namespace Arakelov.Digit
open Finset Matrix
open GaussianVarieties.Jets (Idx)
variable {k A B C I J α : Type} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] {u : I → ℕ} {U V W : I → Type}

def Tidy (u : I → ℕ) (f : ∀ i, (V i → A) → W i → B) : Prop :=
  ∀ ⦃J : Type⦄ (e : J → I) ⦃v : ∀ j, V (e j) → A⦄, Digits₁ (u <| e ·) v → Digits₁ (u <| e ·) fun j => f (e j) (v j)

theorem _root_.Arakelov.Digits₁.add {v w : ∀ i, V i → A} (a : Digits₁ u v) (b : Digits₁ u w) : Digits₁ u fun i => v i + w i := .of fun _ _ => (a.seq ..).add (b.seq ..)
theorem _root_.Arakelov.Digits₁.sub {v w : ∀ i, V i → A} (a : Digits₁ u v) (b : Digits₁ u w) : Digits₁ u fun i => v i - w i := .of fun _ _ => (a.seq ..).sub (b.seq ..)
theorem _root_.Arakelov.Digits₁.smul {v : ∀ i, V i → A} {c : I → A} (a : Digits₁ u v) (b : Digits u c) : Digits₁ u fun i => c i • v i := .of fun e _ => (b.comp e).mul (a.seq ..)
theorem _root_.Arakelov.Digits₁.zero : Digits₁ u fun i => (0 : V i → A) := .of fun _ _ => .const 0
theorem _root_.Arakelov.Digits₁.comp {v : ∀ i, V i → A} (a : Digits₁ u v) (e : J → I) : Digits₁ (u <| e ·) (v <| e ·) := DigitsOn.comp a e

theorem _root_.Arakelov.Digits₂.row {a : ∀ i, Matrix (V i) (W i) A} (h : Digits₂ u a) (e : J → I) (v : ∀ j, V (e j)) : Digits₁ (u <| e ·) fun j => a (e j) (v j) :=
  .of fun _ _ => h.seq ..

theorem _root_.Arakelov.Digits₂.of_rows {a : ∀ i, Matrix (V i) (W i) A} (h : Digits₁ (I := Σ i, V i) (u ·.1) fun p => a p.1 p.2) : Digits₂ u a :=
  .of fun e v w => h.seq (fun j => ⟨e j, v j⟩) w

namespace Tidy
variable {f f' : ∀ i, (V i → A) → W i → B} {g : ∀ i, (W i → B) → U i → C}
theorem id : Tidy u fun i (v : V i → A) => v := fun _ _ _ h => h
theorem zero : Tidy u fun i (_ : V i → A) => (0 : W i → B) := fun _ _ _ _ => .zero
theorem comp (k : Tidy u g) (h : Tidy u f) : Tidy u fun i v => g i (f i v) := fun _ e _ a => k e (h e a)
theorem add (h : Tidy u f) (k : Tidy u f') : Tidy u fun i v => f i v + f' i v := fun _ e _ a => (h e a).add (k e a)
theorem sub (h : Tidy u f) (k : Tidy u f') : Tidy u fun i v => f i v - f' i v := fun _ e _ a => (h e a).sub (k e a)
theorem smul (h : Tidy u f) {c : I → B} (k : Digits u c) : Tidy u fun i v => c i • f i v := fun _ e _ a => (h e a).smul (k.comp e)
theorem index (p : ∀ i, W i → V i) : Tidy u fun i (v : V i → A) w => v (p i w) := fun _ _ _ h => .of fun _ _ => h.seq ..
theorem family (h : Tidy u f) (e : J → I) : Tidy (u <| e ·) (f <| e ·) := fun _ _ => h _
theorem vecMul [∀ i, Fintype (V i)] [s : CardHasFewDigits u V] {a : ∀ i, Matrix (V i) (W i) A} (h : Digits₂ u a) : Tidy u fun i v => v ᵥ* a i :=
  fun _ e _ k => have := s.comp e; k.vecMul (h.comp e)

theorem rows (h : Tidy u f) {a : ∀ i, Matrix (U i) (V i) A} (k : Digits₂ u a) : Digits₂ u fun i => .of fun p => f i (a i p) := .of_rows (h _ (k.row ..))

theorem matrix [∀ i, Fintype (V i)] {f : ∀ i, (V i → k) →ₗ[k] W i → k} (h : Tidy u (f ·)) : ∃ a : ∀ i, Matrix (V i) (W i) k, Digits₂ u a ∧ ∀ i v, v ᵥ* a i = f i v := by
  classical
  exact ⟨_, h.rows .one, fun i v => by rw [vecMul_eq_sum, LinearMap.pi_apply_eq_sum_univ]; rfl⟩
end Tidy

def Framed (u : I → ℕ) (K : ∀ i, Submodule k (V i → A)) : Prop := ∃ (W : I → Idx) (v : ∀ i, Matrix (W i) (V i) A) (φ : ∀ i, (V i → A) →ₗ[k] W i → k),
  CardHasFewDigits u (W ·) ∧ Digits₂ u v ∧ Tidy u (φ ·) ∧ (∀ i w, v i w ∈ K i) ∧ ∀ i, ∀ x ∈ K i, ∑ w, φ i x w • v i w = x

def Covers (u : I → ℕ) (f : ∀ i, (V i → A) → W i → B) (K : ∀ i, Set (V i → A)) (L : ∀ i, Set (W i → B)) : Prop :=
  ∀ ⦃J : Type⦄ (e : J → I) ⦃y : ∀ j, W (e j) → B⦄, Digits₁ (u <| e ·) y → (∀ j, y j ∈ L (e j)) → ∃ x, Digits₁ (u <| e ·) x ∧ ∀ j, x j ∈ K (e j) ∧ f (e j) (x j) = y j

theorem tidy_sum [∀ i, Fintype (W i)] [CardHasFewDigits u W] {v : ∀ i, Matrix (W i) (V i) A} (h : Digits₂ u v) : Tidy u fun i => Fintype.linearCombination k (v i) := by
  convert (Tidy.vecMul h).comp (f := fun _ (c : _ → k) w => algebraMap k A (c w)) fun _ _ _ h => .of fun _ _ => (h.seq ..).map _
  simp [vecMul_eq_sum]; rfl

namespace Framed
variable {K K' : ∀ i, Submodule k (V i → A)} {L N : ∀ i, Submodule k (W i → B)}

theorem comp : Framed u K → ∀ e : J → I, Framed (u <| e ·) (K <| e ·)
  | ⟨W, _, φ, s, a, b, m, p⟩, e => ⟨(W <| e ·), _, (φ <| e ·), s.comp e, a.comp e, b.family e, fun _ => m _, fun _ => p _⟩

theorem congr (h : Framed u K) (e : ∀ i, K i = K' i) : Framed u K' := funext e ▸ h

theorem bot : Framed u fun i => (⊥ : Submodule k (V i → A)) := ⟨fun _ => .of Empty, 0, 0, inferInstance, .zero, .zero, by simp, by simp⟩

theorem top [∀ i, Fintype (V i)] [s : CardHasFewDigits u V] : Framed u fun i => (⊤ : Submodule k (V i → k)) := by
  classical
  exact ⟨(.of <| V ·), fun _ => 1, fun _ => .id, s, .one, .id, by simp, fun _ x _ => (vecMul_eq_sum ..).symm.trans (vecMul_one x)⟩

theorem lift (h : Framed u K) {f : ∀ i, (W i → B) →ₗ[k] U i → C} {g : ∀ i, (V i → A) →ₗ[k] U i → C} {S} (c : Covers u (f ·) (L ·) S) (t : Tidy u (g ·))
    (m : ∀ i, ∀ x ∈ K i, g i x ∈ S i) : ∃ s : ∀ i, (V i → A) →ₗ[k] W i → B, Tidy u (s ·) ∧ (∀ i x, s i x ∈ L i) ∧ ∀ i, ∀ x ∈ K i, f i (s i x) = g i x := by
  obtain ⟨P, v, φ, _, hv, hφ, mem, sum⟩ := h
  obtain ⟨y, hy, p⟩ := c (J := Σ i, P i) Sigma.fst (t _ (hv.row _ Sigma.snd)) fun _ => m _ _ (mem ..)
  refine ⟨fun i => Fintype.linearCombination k (y ⟨i, ·⟩) ∘ₗ φ i, (tidy_sum (v := fun i p => y ⟨i, p⟩) (.of_rows hy)).comp hφ,
    fun i _ => (L i).sum_mem fun w _ => Submodule.smul_mem _ _ (p ⟨i, w⟩).1, fun i x z => .trans ?_ (congrArg _ (sum i x z))⟩
  simp [Fintype.linearCombination_apply, fun w => (p ⟨i, w⟩).2]

theorem proj (h : Framed u K) : ∃ P : ∀ i, Module.End k (V i → A), Tidy u (P ·) ∧ (∀ i x, P i x ∈ K i) ∧ ∀ i, ∀ x ∈ K i, P i x = x :=
  h.lift (f := fun _ => .id) (g := fun _ => .id) (S := (K ·)) (fun _ _ y h m => ⟨y, h, fun j => ⟨m j, rfl⟩⟩) .id fun _ _ => _root_.id

theorem retract (h : Framed u L) (f : ∀ i, (W i → B) →ₗ[k] V i → A) (g : ∀ i, (V i → A) →ₗ[k] W i → B) (hf : Tidy u (f ·)) (hg : Tidy u (g ·))
    (m : ∀ i, ∀ y ∈ L i, f i y ∈ K i) (e : ∀ i, ∀ x ∈ K i, g i x ∈ L i ∧ f i (g i x) = x) : Framed u K :=
  have ⟨P, _, φ, s, hv, hφ, mem, sum⟩ := h
  ⟨P, _, fun i => φ i ∘ₗ g i, s, hf.rows hv, hφ.comp hg, fun i w => m i _ (mem i w), fun i x z => by simpa [e i x z] using! congr(f i $(sum i _ (e i x z).1))⟩

theorem inf (h : Framed u K) (k' : Framed u N) {f : ∀ i, (V i → A) →ₗ[k] W i → B} {s : ∀ i, (W i → B) →ₗ[k] V i → A} (hf : Tidy u (f ·)) (hs : Tidy u (s ·))
    (e : ∀ i, ∀ x ∈ K i, ∀ y, y - f i x ∈ N i → s i y ∈ K i ∧ f i (s i y) - y ∈ N i) : Framed u fun i => K i ⊓ (N i).comap (f i) := by
  obtain ⟨P, t, mem, fix⟩ := k'.proj
  refine h.retract (fun i => .id - s i ∘ₗ (.id - P i) ∘ₗ f i) (fun _ => .id) (Tidy.id.sub (hs.comp ((Tidy.id.sub t).comp hf))) .id (fun i x m => ?_)
    fun i x m => ⟨m.1, by simp [fix i _ m.2]⟩
  have p := e i x m (f i x - P i (f i x)) (by simp [mem])
  refine ⟨sub_mem m p.1, Submodule.mem_comap.2 ?_⟩
  convert sub_mem (mem i (f i x)) p.2 using 1
  simp; abel

theorem pi [Fintype α] {K : α → ∀ i, Submodule k (V i → A)} (h : ∀ a, Framed u (K a)) {L : ∀ i, Submodule k (α × V i → A)}
    (e : ∀ i x, x ∈ L i ↔ ∀ a, (x ⟨a, ·⟩) ∈ K a i) : Framed u L := by
  classical
  choose W v φ s hv hφ mem sum using h
  refine ⟨fun i => .of (Σ a, W a i), fun i => .of fun w p => if p.1 = w.1 then v _ i w.2 p.2 else 0, fun i => .pi fun w => .proj w.2 ∘ₗ φ w.1 i ∘ₗ .funLeft k A (w.1, ·),
    ⟨by simpa [sum_fn] using sum_induction (s := univ) _ (HasFewDigits u) (fun _ _ => .add) (.const 0) fun a _ => (s a).1⟩,
    ((DigitsOn.iUnion hv).union (Digits.const 0)).mono ?_, fun J e x h => (DigitsOn.iUnion fun a => hφ a e (Tidy.index (u := u) (fun _ => (a, ·)) e h)).mono ?_,
    fun i w => (e ..).2 fun a => ?_, fun i x m => funext fun p => ?_⟩
  · rintro i _ ⟨w, p, rfl⟩; simp only [of_apply]; split; exacts [.inl (Set.mem_iUnion.2 ⟨_, _, _, rfl⟩), .inr rfl]
  · exact fun j _ ⟨w, e⟩ => Set.mem_iUnion.2 ⟨w.1, w.2, e⟩
  · by_cases c : a = w.1 <;> simp only [of_apply, c, ite_true, ite_false]; exacts [mem .., zero_mem _]
  · simpa [Fintype.sum_sigma] using! congrFun (sum p.1 i _ ((e ..).1 m _)) p.2

end Framed

theorem exists_contraction {K : ℕ → ∀ i, Submodule k (V i → A)} {L : ∀ i, Submodule k (V i → A)} {d : ∀ i, Module.End k (V i → A)} (framed : ∀ q, Framed u (K q))
    (le : ∀ i, K 0 i ≤ L i) (anti : ∀ q i, K (q + 1) i ≤ K q i) (tidy : Tidy u (d ·)) (dd : ∀ i x, d i (d i x) = 0) (mem : ∀ i, ∀ x ∈ L i, d i x ∈ L i) (up : ∀ q i, ∀ x ∈ K q i, d i x ∈ K (q + 1) i)
    {N} (top : ∀ i, K N i = ⊥) (exact : Covers u (d ·) (L ·) fun i => {x | x ∈ L i ∧ d i x = 0}) :
    ∃ H : ∀ i, Module.End k (V i → A), Tidy u (H ·) ∧ (∀ i x, H i x ∈ L i) ∧ ∀ i, ∀ x ∈ K 0 i, d i (H i x) + H i (d i x) = x := by
  induction N generalizing K with
  | zero => exact ⟨0, .zero, by simp, by simp [top]⟩
  | succ N ih =>
    obtain ⟨H, t, m, e⟩ := ih (K := (K <| · + 1)) (fun _ => framed _) (fun i => (anti 0 i).trans (le i)) (fun _ => anti _) (fun _ => up _) top
    obtain ⟨P, p, into, fix⟩ := (framed 1).proj
    obtain ⟨s, ts, ms, es⟩ := (framed 0).lift (g := fun i => 1 - d i * H i - H i * d i) exact ((Tidy.id.sub (tidy.comp t)).sub (t.comp tidy))
      fun i x z => ⟨sub_mem (sub_mem (le _ z) (mem _ _ (m ..))) (m ..), by simpa [dd, sub_eq_zero] using (e i _ (up 0 i x z)).symm⟩
    refine ⟨fun i => H i + s i * (1 - P i), t.add (ts.comp (Tidy.id.sub p)), fun i x => add_mem (m ..) (ms ..), fun i x z => ?_⟩
    have := e i _ (into i x)
    simp [fix i _ (up 0 i x z), es i x z, es i _ (anti 0 i (into i x))]
    linear_combination this

end Arakelov.Digit
