import Gln.GaussianModel.Arakelov.Digits.VanishingSections

noncomputable section
namespace Arakelov.Digit.Setup
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
variable {k I J : Type} [CommRing k] {d : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] (S : Setup d X)

structure Obj where
  {V : Type}
  [fintype : Fintype V]
  K : S.𝒜.Sub V
  a : X.G

attribute [instance] Obj.fintype

structure Count where
  l : Ultrafilter ℕ+
  dvd (q : ℕ+) : ∀ᶠ n : ℕ+ in l, (q : ℕ) ∣ n
  val : ℕ → (ℕ+ → S.Obj) → ℝ
  congr {r O O'} : (∀ᶠ n in l, O n = O' n) → val r O = val r O'

def Path (l : Ultrafilter ℕ+) (n : I → ℕ+) (p : ℕ+ → I) : Prop := ∀ᶠ m in l, n (p m) = m

class Small (l : Ultrafilter ℕ+) (r : ℕ) (V : ℕ+ → Type) [∀ n, Fintype (V n)] : Prop where
  out : ∃ C, ∀ᶠ n : ℕ+ in l, card (V n) ≤ C * n ^ r

namespace Small
variable {l : Ultrafilter ℕ+} {r s : ℕ} {V W : ℕ+ → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (W n)] {α : Type} [Fintype α]

theorem prod : Small l r V → Small l s W → Small l (r + s) fun n => V n × W n
  | ⟨a, p⟩, ⟨b, q⟩ => ⟨a * b, (p.and q).mono fun _ h => by rw [Fintype.card_prod, pow_add, mul_mul_mul_comm]; exact Nat.mul_le_mul h.1 h.2⟩

instance const : Small l 0 fun _ => α := ⟨card α, by simp⟩
instance instProd [h : Small l r V] : Small l r (α × V ·) := zero_add r ▸ const.prod h

instance [a : Small l r V] [b : Small l r W] : Small l r fun n => V n ⊕ W n :=
  have ⟨a, p⟩ := a.1; have ⟨b, q⟩ := b.1; ⟨a + b, (p.and q).mono fun _ h => by simpa [add_mul] using add_le_add h.1 h.2⟩

theorem of_tendsto {t : ℝ} (h : Tendsto (fun n : ℕ+ => (card (V n) / n ^ r : ℝ)) l (𝓝 t)) : Small l r V :=
  have ⟨C, lt⟩ := exists_nat_gt t; ⟨C, (h.eventually_le_const lt).mono fun n h => mod_cast (div_le_iff₀ (by have := n.pos; positivity)).1 h⟩
end Small

variable {S} {n : I → ℕ+} {U V W : I → Type} {b : X.G}

theorem Path.small {l p} (h : Path l n p) {a : I → X.G} (s : ShortDeg (n ·) a) : Small l d fun m => S.F.V (a (p m)) :=
  have ⟨C, le⟩ := S.F.card_le s
  ⟨C * 2 ^ d, h.mono fun m e => (le _).trans (by rw [mul_assoc, ← mul_pow, e]; gcongr; linarith [m.pos])⟩

variable (n b) in
structure Twist (a : I → X.G) : Prop where
  short : ShortDeg (n ·) a
  le (i) : e.degree ((n i : ℕ) • b) ≤ e.degree (a i)

variable [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]

abbrev Count.at (ν : S.Count) (r : ℕ) (p : ℕ+ → I) (K : ∀ i, S.𝒜.Sub (V i)) (a : I → X.G) : ℝ := ν.val r fun m => ⟨K (p m), a (p m)⟩

def copies {V : Type} (K : S.𝒜.Sub V) (L : Type) : S.𝒜.Sub (V × L) := fun α => ⨅ l, (K α).comap (.funLeft _ _ (·, l))

theorem mem_copies {V L : Type} {K : S.𝒜.Sub V} {α v} : v ∈ copies K L α ↔ ∀ l, (v ⟨·, l⟩) ∈ K α := Submodule.mem_iInf _

variable (S b) in
inductive Rule : Set S.Count → Prop
  | add {I : Type} {n : I → ℕ+} {V W : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) V] [CardHasFewDigits (n ·) W] {K : ∀ i, S.𝒜.Sub (V i)}
      {N L : ∀ i, S.𝒜.Sub (W i)} {a c f} : Onto n f K N L → Maps X n (fun i => c i - a i) f → IsBundle n K → IsBundle n N → IsBundle n L → Twist n b a → Twist n b c →
    Rule {ν | ∀ r p, Path ν.l n p → Small ν.l r (V <| p ·) → Small ν.l r (W <| p ·) →
      ν.at r p K a - ν.at r p (fun i => K i ⊓ S.𝒜.comap (f i) (N i)) a = ν.at r p L c - ν.at r p N c}
  | bot {I : Type} {n : I → ℕ+} (V : I → Type) [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {a} : Twist n b a →
    Rule {ν | ∀ r p, Path ν.l n p → Small ν.l r (V <| p ·) → ν.at (V := V) r p (fun _ => ⊥) a = 0}
  | times {I : Type} {n : I → ℕ+} {V : I → Type} (W : I → Type) [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) V] [CardHasFewDigits (n ·) W] {K : ∀ i, S.𝒜.Sub (V i)} {a} :
    IsBundle n K → Twist n b a → Rule {ν | ∀ r s p t, Path ν.l n p → Small ν.l r (V <| p ·) → Tendsto (fun m : ℕ+ => (card (W (p m)) / m ^ s : ℝ)) ν.l (𝓝 t) →
      ν.at (r + s) p (fun i => copies (K i) (W i)) a = t * ν.at r p K a}
  | bounded {I : Type} {n : I → ℕ+} {V : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {K : ∀ i, S.𝒜.Sub (V i)} {a} : IsBundle n K → Twist n b a →
    Rule {ν | ∃ C, ∀ r p (t : ℝ), Path ν.l n p → (∀ᶠ m : ℕ+ in ν.l, card (V (p m)) ≤ t * m ^ r) → |ν.at r p K a| ≤ C * t}

variable (S b) in
def counts : Filter S.Count := .generate {P | Rule S b P}

theorem Rule.holds {P : S.Count → Prop} (h : Rule S b {ν | P ν}) : ∀ᶠ ν in S.counts b, P ν := mem_generate_of_mem h

variable [CardHasFewDigits (n ·) U] [CardHasFewDigits (n ·) V] [CardHasFewDigits (n ·) W] {K K' : ∀ i, S.𝒜.Sub (V i)} {L : ∀ i, S.𝒜.Sub (W i)} {a c : I → X.G} {f : ∀ i, Matrix (V i) (W i) X.A}

omit base in
theorem Twist.add (h : Twist n b a) {t : I → ℕ} (s : Short (n ·) t) {g} (pos : 0 ≤ e.degree g) : Twist n b fun i => a i + t i • g :=
  ⟨h.1.add (.smul s g), fun i => (h.2 i).trans (by rw [map_add, map_nsmul]; exact le_add_of_nonneg_right (nsmul_nonneg pos _))⟩

omit base in
theorem Twist.refl : Twist n b fun i => (n i : ℕ) • b := ⟨.smul .refl b, fun _ => le_rfl⟩

theorem bundle_copies (h : IsBundle n K) : IsBundle n fun i => copies (K i) (W i) :=
  ⟨fun i α β g v deg m => by simp only [mem_copies] at m ⊢; exact eventually_all.2 fun l => h.1 i α β g _ (fun _ => deg _) (m l), fun α => have ⟨P, tidy, mem, fix⟩ := (h.2 α).proj
    (Framed.top (V := fun i => V i × W i)).retract (fun i => .funLeft _ _ Prod.swap ∘ₗ each (W i) (P i) ∘ₗ .funLeft _ _ Prod.swap) (fun _ => .id)
      ((Tidy.index fun _ => Prod.swap).comp ((tidy.each W).comp (.index fun _ => Prod.swap))) .id
      (fun i v _ => mem_copies.2 fun l => mem i (v ⟨·, l⟩)) fun i _ m => ⟨trivial, funext fun q => congrFun (fix i _ (mem_copies.1 m q.2)) q.1⟩⟩

theorem count_short (o : Onto n f K (fun _ => ⊥) L) (m : Maps X n (fun i => c i - a i) f) (hK : IsBundle n K) (hL : IsBundle n L) (ha : Twist n b a) (hc : Twist n b c)
    (ker : ∀ i α v, v ∈ K' i α ↔ v ∈ K i α ∧ S.𝒜.lin α (f i) v = 0) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → ∀ [Small ν.l r (V <| p ·)] [Small ν.l r (W <| p ·)], ν.at r p K a = ν.at r p K' a + ν.at r p L c := by
  obtain rfl : K' = fun i => K i ⊓ S.𝒜.ker (f i) := funext₂ fun i α => Submodule.ext (ker i α)
  filter_upwards [(Rule.add o m hK .bot hL ha hc).holds, (Rule.bot W hc).holds] with ν x y r p path s t
  linarith [x r p path s t, y r p path t]

theorem count_iso (o : Onto n f K (fun _ => ⊥) L) (m : Maps X n (fun i => c i - a i) f) (hK : IsBundle n K) (hL : IsBundle n L) (ha : Twist n b a) (hc : Twist n b c)
    (inj : ∀ i α, ∀ v ∈ K i α, S.𝒜.lin α (f i) v = 0 → v = 0) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → ∀ [Small ν.l r (V <| p ·)] [Small ν.l r (W <| p ·)], ν.at r p K a = ν.at r p L c := by
  filter_upwards [count_short (K' := fun _ => ⊥) o m hK hL ha hc fun i α v => ⟨by simp +contextual, fun h => inj i α v h.1 h.2⟩, (Rule.bot V ha).holds] with ν x y r p path s t
  linarith [x r p path, y r p path s]

theorem lin_index {V W : Type} [Fintype V] [DecidableEq V] (φ : W → V) (α v) : S.𝒜.lin α ((1 : Matrix V V X.A).submatrix id φ) v = v ∘ φ := by
  ext; simp [vecMul, dotProduct, Matrix.one_apply]

theorem count_equiv (φ : ∀ i, W i ≃ V i) (hK : IsBundle n K) (hL : IsBundle n L) (ha : Twist n b a) (iff : ∀ i α v, v ∘ φ i ∈ L i α ↔ v ∈ K i α) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → ∀ [Small ν.l r (V <| p ·)], ν.at r p K a = ν.at r p L a := by
  classical
  refine (count_iso ⟨by simp, fun i α v m => ?_, fun α => ⟨fun i => .funLeft _ _ (φ i).symm, .index _, fun i y m => ?_⟩⟩
    (Maps.one.submatrix (fun _ => id) (φ ·)).cast hK hL ha ha fun i α v _ z => ?_).mono fun ν h r p path s => @h r p path s ⟨by simpa only [Fintype.card_congr (φ _)] using s.1⟩
  · rwa [Submodule.mem_comap, lin_index, iff]
  · rw [lin_index, ← iff]; simpa [Function.comp_def]
  · exact (φ i).surjective.injective_comp_right ((lin_index ..).symm.trans z)

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

def total {V : Type} (K : Λ → S.𝒜.Sub V) (s : Finset Λ) : S.𝒜.Sub (Λ × V) := fun α => ⨅ l, (if l ∈ s then K l α else ⊥).comap (.funLeft _ _ (l, ·))

omit [Fintype Λ] in
theorem mem_total {V : Type} {K : Λ → S.𝒜.Sub V} {s α v} : v ∈ total K s α ↔ ∀ l, (v ⟨l, ·⟩) ∈ K l α ∧ (l ∉ s → ∀ p, v (l, p) = 0) :=
  Submodule.mem_iInf _ |>.trans <| forall_congr' fun l => by
    split
    next m => exact (and_iff_left (absurd m ·)).symm
    next m => exact ⟨fun (z : (v ⟨l, ·⟩) = 0) => ⟨z ▸ zero_mem _, fun _ => congrFun z⟩, fun h => funext (h.2 m)⟩

variable {K : Λ → ∀ i, S.𝒜.Sub (V i)}

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] in
theorem bundle_total (h : ∀ l, IsBundle n (K l)) (s) : IsBundle n fun i => total (K · i) s := by
  refine ⟨fun i α β g v deg m => ?_, fun α => .pi (K := fun l i => if l ∈ s then K l i α else ⊥) (fun l => ?_) fun _ _ => Submodule.mem_iInf _⟩
  · simp only [total, Submodule.mem_iInf] at m ⊢
    refine eventually_all.2 fun l => ?_
    specialize m l
    split at m <;> simp only [*, ite_true, ite_false]
    exacts [(h l).1 i α β g _ (fun _ => deg _) m, IsSheaf.bot α β g _ (fun _ => deg _) m]
  · by_cases m : l ∈ s <;> simp only [m, ite_true, ite_false]; exacts [(h l).2 α, .bot]

theorem count_total (h : ∀ l, IsBundle n (K l)) (ha : Twist n b a) (s) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → ∀ [Small ν.l r (V <| p ·)], ν.at r p (fun i => total (K · i) s) a = ∑ l ∈ s, ν.at r p (K l) a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun i => total (K · i) ∅) = fun _ => ⊥ from funext fun i => eq_bot_iff.2 fun α v m => funext fun p => (mem_total.1 m p.1).2 (by simp) p.2]
    exact (Rule.bot _ ha).holds.mono fun ν h r p path _ => h r p path inferInstance
  | insert l s new ih =>
    have (i : I) := Classical.decEq (V i)
    refine (ih.and (count_short (K' := fun i => total (K · i) s) ⟨by simp, fun i α v m => ?_, fun α => ⟨fun i => .pi fun q => (if q.1 = l then 1 else 0 : S.R α) • .proj q.2,
      fun _ _ _ h => .of fun _ _ => ((Digits.const 1).ite (.const 0)).mul (h.seq ..), fun i y m => ⟨mem_total.2 fun j => ?_, ?_⟩⟩⟩
      (Maps.one.submatrix (fun _ => id) fun _ => (l, ·)).cast (bundle_total h (insert l s)) (h l) ha ha fun i α v => ?_)).mono fun ν h r p path _ => ?_
    · rw [Submodule.mem_comap, lin_index]; exact (mem_total.1 m l).1
    · by_cases z : j = l <;> simp [z, m, ← Pi.zero_def]
    · rw [lin_index]; simp [Function.comp_def]
    · simp only [lin_index, mem_total, funext_iff, Function.comp, Pi.zero_apply, mem_insert]; grind
    · rw [sum_insert new, h.2 r p path, h.1 r p path, add_comm]

section
variable {σ : Type} [Fintype σ] [LinearOrder σ]

def cube {V W : Type} (m : σ → Matrix V W X.A) : Matrix (Finset σ × V) (Finset σ × W) X.A := .of fun p q => Koszul.coef (m · p.2 q.2) q.1 p.1

theorem lin_cube {V W : Type} [Fintype V] (m : σ → Matrix V W X.A) (α v T) :
    (S.𝒜.lin α (cube m) v ⟨T, ·⟩) = ∑ j ∈ T, Koszul.sign j T • S.𝒜.lin α (m j) (v ⟨T.erase j, ·⟩) := by
  ext w
  simp only [vecMulLinear_apply, vecMul, dotProduct, map_apply, cube, of_apply, Koszul.coef, map_sum, mul_sum, Finset.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by simp [Fintype.sum_prod_type_right, apply_ite (S.π α), vecMul, dotProduct, mul_sum, mul_left_comm]

theorem count_cube {V : ℕ → I → Type} [∀ q i, Fintype (V q i)] [∀ q, CardHasFewDigits (n ·) (V q)] {K : ∀ q, Finset σ → ∀ i, S.𝒜.Sub (V q i)} {a : ℕ → I → X.G}
    {m : ∀ q, σ → ∀ i, Matrix (V q i) (V (q + 1) i) X.A} (hK : ∀ q T, IsBundle n (K q T)) (ha : ∀ q, Twist n b (a q)) (maps : ∀ q j, Maps X n (fun i => a (q + 1) i - a q i) (m q j))
    (mem : ∀ q i T, ∀ j ∈ T, K q (T.erase j) i ≤ S.𝒜.comap (m q j i) (K (q + 1) T i))
    (dd : ∀ q i α v, S.𝒜.lin α (cube (m (q + 1) · i)) (S.𝒜.lin α (cube (m q · i)) v) = 0)
    (inj : ∀ i α, ∀ v ∈ total (K 0 · i) {T | #T = 0} α, S.𝒜.lin α (cube (m 0 · i)) v = 0 → v = 0)
    (exact : ∀ q α, Covers (n ·) (fun i => S.𝒜.lin α (cube (m q · i))) (fun i => total (K q · i) {T | #T = q} α)
      fun i => (total (K (q + 1) · i) {T | #T = q + 1} ⊓ S.𝒜.ker (cube (m (q + 1) · i))) α) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → (∀ q, Small ν.l r (V q <| p ·)) → ∑ T, (-1) ^ #T * ν.at r p (K #T T) (a #T) = 0 := by
  let C (q i) := total (K q · i) {T | #T = q}
  let Z (q i) := C q i ⊓ S.𝒜.ker (cube (m q · i))
  have hC (q) : IsBundle n (C q) := bundle_total (hK q) _
  have hD (q) : Maps X n (fun i => a (q + 1) i - a q i) fun i => cube (m q · i) :=
    ⟨.blocks (a := fun (T : _ × _) i => .of fun v w => Koszul.coef (m q · i v w) T.1 T.2)
      (fun T => .of fun _ _ _ => .finset_sum fun j _ => ((Digits.const (R := ℤ) _).smul ((maps q j).1.seq ..)).ite (.const 0)) fun _ p q => ⟨(q.1, p.1), p.2, q.2, rfl⟩,
      fun i _ _ => sum_mem fun j _ => ite_mem.2 ⟨fun _ => zsmul_mem ((maps q j).2 ..) _, fun _ => zero_mem _⟩⟩
  have next (q) (h : IsBundle n (Z (q + 1))) : Onto n (fun i => cube (m q · i)) (C q) (fun _ => ⊥) (Z (q + 1)) := by
    refine ⟨by simp, fun i α v h => ⟨mem_total.2 fun T => ?_, dd ..⟩, 
      fun α => ((h.2 α).lift (g := fun _ => .id) (exact q α) .id fun _ _ => id).imp fun _ p => ⟨p.1, fun i y m => ⟨p.2.1 i y, sub_eq_zero.2 (p.2.2 i y m)⟩⟩⟩
    rw [mem_total] at h
    refine ⟨lin_cube (m q · i) α v T ▸ sum_mem fun j z => zsmul_mem (mem q i T j z α (h _).1 |> Submodule.mem_comap.1) _, fun ne => congrFun ((lin_cube (m q · i) α v T).trans (sum_eq_zero fun j z => ?_))⟩
    rw [show (v ⟨T.erase j, ·⟩) = 0 from funext ((h _).2 (by simpa [← card_erase_add_one z] using ne))]; simp
  have key (q) (l : q ≤ card σ + 1) : IsBundle n (Z q) ∧ ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → (∀ q, Small ν.l r (V q <| p ·)) →
      ∑ T with q ≤ #T, (-1) ^ #T * ν.at r p (K #T T) (a #T) = (-1) ^ q * ν.at r p (Z q) (a q) := by
    induction l using Nat.decreasingInduction with
    | self =>
      rw [show Z (card σ + 1) = fun _ => ⊥ from funext fun i => eq_bot_iff.2 fun α v m => funext fun p => (mem_total.1 m.1 p.1).2 (by have := p.1.card_le_univ; simp; omega) p.2]
      exact ⟨.bot, (Rule.bot (Finset σ × V (card σ + 1) ·) (ha (card σ + 1))).holds.mono fun ν h r p path _ => by rw [h r p path inferInstance]; simp [(card_le_univ _).not_gt]⟩
    | of_succ q _ ih =>
      refine ⟨(next q ih.1).bundle (hD q) (hC q) .bot, ?_⟩
      filter_upwards [ih.2, count_total (hK q) (ha q) {T | #T = q}, count_short (K' := Z q) (next q ih.1) (hD q) (hC q) ih.1 (ha _) (ha _) fun _ _ _ => .rfl] with ν x y z r p path s
      rw [show ({T | q ≤ #T} : Finset (Finset σ)) = univ.filter (#· = q) ∪ univ.filter (q + 1 ≤ #·) by ext; simp; omega, sum_union (by simp +contextual [disjoint_left]),
        x r p path s, sum_congr rfl fun T m => by rw [(mem_filter.1 m).2], ← mul_sum, ← y r p path, z r p path]
      ring
  filter_upwards [(key 0 (by simp)).2, (Rule.bot (Finset σ × V 0 ·) (ha 0)).holds] with ν x y r p path s
  rw [show Z 0 = fun _ => ⊥ from funext fun i => eq_bot_iff.2 fun α v m => inj i α v m.1 m.2] at x
  simpa [y r p path inferInstance] using x r p path s

end
end Arakelov.Digit.Setup
