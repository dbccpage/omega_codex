import Gln.GaussianModel.Arakelov.Digits.Cubes

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)

section
variable {R Λ M : Type} [CommRing R] [Fintype Λ] [DecidableEq Λ] [Fintype M] [DecidableEq M]

def kron : (Λ → Matrix M M R) →* Matrix (Λ → M) (Λ → M) R where
  toFun f := .of fun p q => ∏ l, f l (p l) (q l)
  map_one' := by ext; simp [Matrix.one_apply, prod_boole, funext_iff]
  map_mul' f g := by ext; simp [Matrix.mul_apply, prod_univ_sum, prod_mul_distrib]

theorem kron_map {R' F : Type} [CommRing R'] [FunLike F R R'] [RingHomClass F R R'] (φ : F) (f : Λ → Matrix M M R) : (kron f).map φ = kron fun l => (f l).map φ := by ext; simp [kron]

def legs (s : Finset Λ) : Matrix M M R →* Matrix (Λ → M) (Λ → M) R := kron.comp (.pi fun l => if l ∈ s then .id _ else 1)

theorem legs_apply (s : Finset Λ) (f : Matrix M M R) : legs s f = kron fun l => if l ∈ s then f else 1 := congrArg kron (funext fun l => by by_cases l ∈ s <;> simp [*])

theorem legs_map {R' F : Type} [CommRing R'] [FunLike F R R'] [RingHomClass F R R'] (φ : F) (s : Finset Λ) (f : Matrix M M R) : (legs s f).map φ = legs s (f.map φ) := by
  simp [legs_apply, kron_map, apply_ite (Matrix.map · φ)]

theorem legs_comm {s t : Finset Λ} (h : Disjoint s t) (f g : Matrix M M R) : Commute (legs s f) (legs t g) := by
  simp only [legs_apply]; exact Commute.map (funext fun l => by by_cases m : l ∈ s <;> simp [m, disjoint_left.1 h]) _

theorem legs_insert {s : Finset Λ} {j} (h : j ∉ s) (f : Matrix M M R) : legs (insert j s) f = legs s f * legs {j} f := by
  simp only [legs_apply, ← map_mul]; exact congrArg _ (funext fun l => by by_cases m : l = j <;> simp [m, h])

theorem legs_entry (s : Finset Λ) (f : Matrix M M R) (p q) : legs s f p q = if ∀ l ∉ s, p l = q l then ∏ l ∈ s, f (p l) (q l) else 0 := by
  simp [legs_apply, kron, show ∀ (c) [Decidable c] (f g : Matrix M M R) a b, (if c then f else g) a b = if c then f a b else g a b by intros; split <;> rfl, prod_ite (p := (· ∈ s)), Matrix.one_apply, prod_boole]

attribute [irreducible] legs
end

theorem digits_legs {R I J : Type} [CommRing R] {M : I → Type} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] {u : I → ℕ} {n : J → ℕ} {f : ∀ i, Matrix (M i) (M i) R}
    (h : Digits₂ u f) (φ : J → I) {Λ : J → Type} [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)] (s : ∀ j, Finset (Λ j)) (short : Short n fun j => card (Λ j) * (u (φ j) + 1)) :
    Digits₂ n fun j => legs (s j) (f (φ j)) := .of fun ψ p q => by
  obtain ⟨T, C, h⟩ := h
  simp only [legs_entry]
  refine .ite (.cost_digits_of_hasFewDigits T.finite_toSet ?_ fun j => .prod fun l _ => h _ _ ⟨_, _, rfl⟩) (.const 0)
  simpa only [prod_const, ← pow_mul'] using ((short.comp ψ).mono fun j => Nat.mul_le_mul_right _ (s (ψ j)).card_le_univ).pow C

namespace Setup
variable {k I J : Type} [CommRing k] {d : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {n u : I → ℕ+} {b : X.G}

section
variable {M : I → Type} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] {w : I → X.G} {N : S.𝒜.ι → S.𝒜.ι → ∀ i, Matrix (M i) (M i) X.A}

variable (S n w N) in
structure Cocycle : Prop where
  maps (α β) : Maps X n w (N α β)
  out (α) : ∃ H : ∀ i, Matrix (M i) (M i) (S.R α), Digits₂ (n ·) H ∧ ∀ i, H i * (N α α i).map (S.π α) = 1 ∧
    ∀ β δ, (N β δ i).map (S.π α) = (N β α i).map (S.π α) * H i * (N α δ i).map (S.π α)

variable (S N) in
def glued (i) := S.𝒜.range (.of fun (p q : S.𝒜.ι × M i) => N p.1 q.1 i p.2 q.2)

theorem Cocycle.mem (h : S.Cocycle n w N) {i α v} : v ∈ S.glued N i α ↔ ∃ y, ∀ β, (v ⟨β, ·⟩) = y ᵥ* (N α β i).map (S.π α) := by
  obtain ⟨H, -, eq⟩ := h.out α
  have sum (v β) : (S.𝒜.lin α (.of fun (p q : S.𝒜.ι × M i) => N p.1 q.1 i p.2 q.2) v ⟨β, ·⟩) = ∑ δ, (v ⟨δ, ·⟩) ᵥ* (N δ β i).map (S.π α) := by
    ext; simp [vecMul, dotProduct, Fintype.sum_prod_type]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨∑ δ, (v ⟨δ, ·⟩) ᵥ* ((N δ α i).map (S.π α) * H i), fun β => by simp only [sum, sum_vecMul, vecMul_vecMul, ← (eq i).2]⟩
  · exact fun ⟨y, e⟩ => ⟨fun p => (Pi.single α y : _ → _ → _) p.1 p.2, funext fun p => congrFun ((sum _ p.1).trans
      ((Fintype.sum_eq_single α (by simp +contextual [← Pi.zero_def])).trans (.trans (by simp) (e p.1).symm))) p.2⟩

variable [CardHasFewDigits (n ·) M]

theorem Cocycle.bundle (h : S.Cocycle n w N) : IsBundle n (S.glued N) := ⟨fun i => .range fun p q => (h.maps p.1 q.1).2 i p.2 q.2, fun α => by
  obtain ⟨H, hH, eq⟩ := h.out α
  refine (Framed.top (V := M)).retract (fun i => S.𝒜.lin α (.of fun (p : M i) (q : S.𝒜.ι × M i) => N α q.1 i p q.2)) (fun i => (H i).vecMulLinear ∘ₗ .funLeft _ _ (α, ·))
    (.vecMul (.map (.blocks (h.maps α · |>.1) fun i p (q : S.𝒜.ι × M i) => ⟨q.1, p, q.2, rfl⟩) _)) ((Tidy.vecMul hH).comp (.index _)) (fun i y _ => h.mem.2 ⟨y, fun _ => rfl⟩)
    fun i v m => ⟨trivial, ?_⟩
  obtain ⟨y, e⟩ := h.mem.1 m
  rw [show ((H i).vecMulLinear ∘ₗ .funLeft _ _ (α, ·)) v = y from (congrArg (· ᵥ* H i) (e α)).trans (by simp [mul_eq_one_comm.1 (eq i).1])]
  exact funext fun p => (congrFun (e p.1) p.2).symm⟩

omit [CardHasFewDigits (n ·) M] in
theorem Cocycle.power (h : S.Cocycle u w N) {Λ : I → Type} [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)] (s : ∀ j, Finset (Λ j))
    (short : Short (n ·) fun j => card (Λ j) * (u j + 1)) : S.Cocycle n (fun j => #(s j) • w j) fun α β j => legs (s j) (N α β j) :=
  ⟨fun α β => ⟨digits_legs (h.maps α β).1 (fun j => j) s short, fun j p q => by
    rw [legs_entry]; split; exacts [by simpa using SetLike.prod_mem_graded X.deg _ _ fun l (_ : l ∈ s j) => (h.maps α β).2 _ (p l) (q l), zero_mem _]⟩,
    fun α => have ⟨H, hH, eq⟩ := h.out α; ⟨_, digits_legs hH (fun j => j) s short, fun j => by simp only [legs_map, ← map_mul, (eq _).1, ← (eq _).2]; simp⟩⟩
end

section
variable {M : I → Type} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] [slim : CardHasFewDigits (u ·) M] {w a : I → X.G} {N : S.𝒜.ι → S.𝒜.ι → ∀ i, Matrix (M i) (M i) X.A}
  {Λ : I → Type} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)] (h : S.Cocycle u w N) (short : Short (n ·) fun i => card (Λ i) * (u i + 1))
include short

omit [∀ i, DecidableEq (M i)] in
theorem slim_family_pi : CardHasFewDigits (n ·) fun i => Λ i → M i := have ⟨C, l⟩ := slim.1; ⟨(short.pow C).mono fun i => by rw [Fintype.card_fun, pow_mul']; gcongr; exact l i⟩

variable (S N) in
abbrev power (s : ∀ i, Finset (Λ i)) := S.glued fun α β i => legs (s i) (N α β i)

include h

set_option maxHeartbeats 600000 in
theorem Cocycle.cube (s : ∀ i, Finset (Λ i)) (ψ : ∀ i, S.𝒜.ι ↪ Λ i) (out : ∀ i j, ψ i j ∉ s i) (ha : ∀ q : ℕ, Twist n b fun i => a i + q • w i) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → ∀ [Small ν.l r fun m => S.𝒜.ι × (Λ (p m) → M (p m))],
      ∑ T, (-1) ^ #T * ν.at r p (S.power N fun i => s i ∪ T.map (ψ i)) (fun i => a i + #T • w i) = 0 := by
  have := slim_family_pi (M := M) short
  have pow (T : Finset _) := h.power (fun i => s i ∪ T.map (ψ i)) short
  let m (j i) : Matrix (S.𝒜.ι × _) (S.𝒜.ι × _) X.A := .of fun p q => if p.1 = q.1 then legs {ψ i j} (N j q.1 i) p.2 q.2 else 0
  have one (j β) := (h.power ({ψ · j}) short).maps j β
  have key {i α j} {T : Finset S.𝒜.ι} {v : S.𝒜.ι × (Λ i → M i) → S.R α} {y} (new : j ∉ T) (e : ∀ β, (v ⟨β, ·⟩) = y ᵥ* (legs (s i ∪ T.map (ψ i)) (N α β i)).map (S.π α)) {U}
      (eq : ∀ β, (N j β i).map (S.π α) = U * (N α β i).map (S.π α)) (β) :
      (S.𝒜.lin α (m j i) v ⟨β, ·⟩) = y ᵥ* legs {ψ i j} U ᵥ* (legs (s i ∪ (insert j T).map (ψ i)) (N α β i)).map (S.π α) := by
    have new : ψ i j ∉ s i ∪ T.map (ψ i) := by simp [out, new]
    trans (v ⟨β, ·⟩) ᵥ* (legs {ψ i j} (N j β i)).map (S.π α)
    · ext; simp [m, vecMul, dotProduct, Fintype.sum_prod_type, apply_ite (S.π α)]
    simp only [e, legs_map, vecMul_vecMul, map_insert, union_insert]
    rw [legs_insert new, eq, map_mul, (legs_comm (disjoint_singleton_right.2 new) ..).left_comm]
  refine count_edges (m := m) (pow · |>.bundle) ha (fun j => ⟨.of fun φ p q => .ite (Digits.cases (fun β => (one j β).1.seq φ (p · |>.2) (q · |>.2)) (q · |>.1)) (.const 0),
    fun i p q => ite_mem.2 ⟨fun _ => by simpa using (one j q.1).2 i p.2 q.2, fun _ => zero_mem _⟩⟩) (fun i j l => ?_)
    (fun i T j new α v mem => have ⟨_, e⟩ := (pow T).mem.1 mem; (pow _).mem.2 ⟨_, key new e (((h.out α).choose_spec.2 i).2 j)⟩) fun α => ?_
  · obtain rfl | ne := eq_or_ne j l
    · rfl
    ext p q
    simpa [m, mul_apply, Fintype.sum_prod_type] using congr(if p.1 = q.1 then $((legs_comm (s := {ψ i j}) (t := {ψ i l}) (by simpa) (N j q.1 i) (N l q.1 i)).eq) p.2 q.2 else 0)
  choose H hH eq using fun T => (pow (insert α T)).out α
  let back (T : Finset _) (i) := S.𝒜.lin α (.of fun p (q : S.𝒜.ι × _) => legs (s i ∪ T.map (ψ i)) (N α q.1 i) p q.2) ∘ₗ (H T i).vecMulLinear ∘ₗ .funLeft _ _ (α, ·)
  have inv {T i v y} (e : (v ⟨α, ·⟩) = y ᵥ* (legs (s i ∪ (insert α T).map (ψ i)) (N α α i)).map (S.π α)) (β) :
      (back T i v ⟨β, ·⟩) = y ᵥ* (legs (s i ∪ T.map (ψ i)) (N α β i)).map (S.π α) :=
    congrArg (· ᵥ* (legs (s i ∪ T.map (ψ i)) (N α β i)).map (S.π α)) ((congrArg (· ᵥ* H T i) e).trans
      ((vecMul_vecMul ..).trans ((congrArg _ (mul_eq_one_comm.1 (eq T i).1)).trans (vecMul_one y))))
  replace key {i T v y} (new e β) := @key i α α T v y new e 1 (by simp) β
  simp only [map_one, vecMul_one] at key
  refine ⟨α, back, fun T => ⟨(Tidy.vecMul (.map (.blocks ((pow T).maps α · |>.1) fun i p (q : S.𝒜.ι × (Λ i → M i)) => ⟨q.1, p, q.2, rfl⟩) _)).comp ((Tidy.vecMul (hH T)).comp (.index _)),
    fun new i => ⟨fun v mem => ?_, fun v mem => ?_⟩⟩⟩ <;> obtain ⟨y, e⟩ := (pow _).mem.1 mem
  · exact funext fun p => congrFun ((inv (key new e α) p.1).trans (e _).symm) p.2
  · exact ⟨(pow T).mem.2 ⟨y, inv (e α)⟩, funext fun p => congrFun ((key new (inv (e α)) p.1).trans (e _).symm) p.2⟩

theorem Cocycle.same (s t : ∀ i, Finset (Λ i)) (eq : ∀ i, #(s i) = #(t i)) (ha : Twist n b a) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → ∀ [Small ν.l r fun m => S.𝒜.ι × (Λ (p m) → M (p m))], ν.at r p (S.power N s) a = ν.at r p (S.power N t) a := by
  have := slim_family_pi (M := M) short
  choose σ image using fun i => Equiv.Perm.exists_map_finset_eq _ _ (eq i)
  let φ (i) := (σ i).arrowCongr (.refl (M i))
  refine count_equiv (fun i => .prodCongr (.refl _) (φ i).symm) (h.power s short).bundle (h.power t short).bundle ha fun i α v => ?_
  have (f : Matrix _ _ (S.R α)) (y q) : ((y ∘ (φ i).symm) ᵥ* legs (t i) f) (φ i q) = (y ᵥ* legs (s i) f) q :=
    .symm (Fintype.sum_equiv (φ i) _ _ fun p => by simp only [legs_apply]; exact congrArg₂ _ (by simp) (Fintype.prod_equiv (σ i) _ _ (by simp [φ, ← image])))
  refine (h.power t short).mem.trans (.trans (((φ i).arrowCongr (.refl _)).exists_congr fun y => forall_congr' fun β => ?_).symm (h.power s short).mem.symm)
  simp only [funext_iff, legs_map]
  exact (φ i).forall_congr fun q => by simp [← this]; rfl

theorem Cocycle.empty (ha : Twist n b a) : ∀ᶠ ν in S.counts b, ∀ r p t, Path ν.l n p → Tendsto (fun m : ℕ+ => (card (Λ (p m) → M (p m)) / m ^ r : ℝ)) ν.l (𝓝 t) →
    ν.at r p (S.power (Λ := Λ) N fun _ => ∅) a = t * ν.at (V := fun _ => Unit) 0 p (fun _ => ⊤) a := by
  have := slim_family_pi (M := M) short
  have pow := h.power (Λ := Λ) (fun _ => ∅) short
  have mem {i α v} : v ∈ S.power (Λ := Λ) N (fun _ => ∅) i α ↔ ∃ y, ∀ β, (v ⟨β, ·⟩) = y := pow.mem.trans (by simp [legs_apply, ← Pi.one_def])
  filter_upwards [(Rule.times (V := fun _ => Unit) (fun i => Λ i → M i) .top ha).holds, count_iso (V := fun i => Unit × (Λ i → M i)) (K := fun _ => ⊤)
    ⟨by simp, fun i α v _ => mem.2 ⟨(v ⟨(), ·⟩), fun _ => by rw [lin_index]; rfl⟩, fun α => ⟨fun _ => .funLeft _ _ fun p => (α, p.2), .index _, fun i v m => ⟨trivial, by
      obtain ⟨y, e⟩ := mem.1 m
      rw [lin_index]; exact sub_eq_zero.2 (funext fun p => congrFun ((e α).trans (e p.1).symm) p.2)⟩⟩⟩
    (Maps.one.submatrix (fun _ => id) fun i (p : S.𝒜.ι × (Λ i → M i)) => ((), p.2)).cast .top pow.bundle ha ha fun i α v _ z => funext fun p => congrFun ((lin_index ..).symm.trans z) (α, p.2)]
    with ν x y r p t path lim
  have := Small.of_tendsto lim
  have top (L) : copies (⊤ : S.𝒜.Sub Unit) L = ⊤ := eq_top_iff.2 fun _ _ _ => mem_copies.2 fun _ => trivial
  exact (y r p path).symm.trans (by simpa only [top, zero_add] using x 0 r p t path inferInstance lim)

theorem Cocycle.single (l : ∀ i, Λ i) (ha : Twist n b a) : ∀ᶠ ν in S.counts b, ∀ r s p t, Path ν.l n p → Small ν.l r (M <| p ·) →
    Tendsto (fun m : ℕ+ => (card ({j // j ≠ l (p m)} → M (p m)) / m ^ s : ℝ)) ν.l (𝓝 t) → ν.at (r + s) p (S.power N ({l ·})) a = t * ν.at r p (S.glued N) a := by
  have := slim_family_pi (M := M) short
  have := slim_family_pi (n := n) (u := u) (M := M) (Λ := fun i => {j // j ≠ l i}) (short.mono fun i => by gcongr; exact Fintype.card_subtype_le _)
  have le : Short (n ·) (u ·) := short.mono fun i => by have := Fintype.card_pos_iff.2 ⟨l i⟩; nlinarith
  have : CardHasFewDigits (n ·) M := have ⟨C, l⟩ := slim.1; ⟨((le.add (.const 1)).pow C).mono l⟩
  have wide : S.Cocycle n w N := ⟨fun α β => ⟨(h.1 α β).1.unit le, (h.1 α β).2⟩, fun α => (h.2 α).imp fun _ p => ⟨p.1.unit le, p.2⟩⟩
  have pow := h.power ({l ·}) short
  let φ (i) := Equiv.funSplitAt (l i) (M i)
  refine ((Rule.times (fun i => {j // j ≠ l i} → M i) wide.bundle ha).holds.and (count_equiv (fun i => (Equiv.prodAssoc ..).trans (.prodCongr (.refl _) (φ i).symm))
    pow.bundle (bundle_copies wide.bundle) ha fun i α v => ?_)).mono fun ν h r s p t path small lim => ?_
  · have (f : Matrix _ _ (S.R α)) (y q z) : (y ᵥ* legs {l i} f) ((φ i).symm (q, z)) = ((fun p => y ((φ i).symm (p, z))) ᵥ* f) q := by
      refine ((φ i).symm.sum_comp _).symm.trans ((Fintype.sum_prod_type _).trans (sum_congr rfl fun p _ => (Fintype.sum_eq_single z fun z' ne => ?_).trans ?_))
      · obtain ⟨j, ne⟩ := Function.ne_iff.1 ne
        exact mul_eq_zero_of_right _ ((legs_entry ..).trans (ite_eq_right fun h => ne (by simpa [φ, j.2] using h j)))
      · simp +contextual [legs_entry, φ]
    refine .trans ?_ pow.mem.symm
    simp only [mem_copies, h.mem, Classical.skolem, funext_iff, legs_map, (φ i).symm.surjective.forall, Prod.forall, id, this]
    exact ⟨fun ⟨y, e⟩ => ⟨fun q => y (φ i q).2 (φ i q).1, fun β q z => by simpa using e z β q⟩, fun ⟨y, e⟩ => ⟨_, fun z β q => e β q z⟩⟩
  have : Small ν.l (r + s) fun m => Λ (p m) → M (p m) := ⟨by simpa only [Fintype.card_congr (φ _)] using (small.prod (.of_tendsto lim)).1⟩
  exact (h.2 _ p path).trans (h.1 r s p t path inferInstance lim)
end

variable {n u : ℕ × J → ℕ+} {a w : ℕ × J → X.G} {M : ℕ × J → Type} [∀ i, Fintype (M i)]

variable (S J) in
abbrev Steps := {i : (ℕ × J) × ℕ // i.2 ≤ card S.𝒜.ι * (i.1.1 + 1) + 1}

theorem Twist.steps (ha : Twist n b a) (hw : ShortDeg (n ·) fun i => (i.1 + 1) • w i) (pos : ∀ i, 0 ≤ e.degree (w i)) (q : ℕ) (φ : I → S.Steps J) :
    Twist (fun i => n (φ i).1.1) b fun i => a (φ i).1.1 + (φ i).1.2 • w (φ i).1.1 + q • w (φ i).1.1 := by
  simp only [add_assoc, ← add_smul]
  refine ⟨(ha.1.comp _).add fun f => (((hw f).mul (card S.𝒜.ι + 1 + q)).comp _).mono fun i => ?_, fun i => (ha.2 _).trans ?_⟩
  · simp only [map_nsmul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast, ← mul_assoc]; gcongr; nlinarith [(φ i).2, Nat.zero_le (q * (φ i).1.1.1)]
  · rw [map_add, map_nsmul]; exact le_add_of_nonneg_right (nsmul_nonneg (pos _) _)

variable (ha : Twist n b a) (hw : ShortDeg (n ·) fun i => (i.1 + 1) • w i) (pos : ∀ i, 0 ≤ e.degree (w i))
include ha hw pos

theorem narrow_twist : ∀ᶠ ν in S.counts b, ∀ p : ℕ → ℕ+ → J, (∀ q, Path ν.l n (q, p q ·)) →
    Tendsto (fun q => ν.at (V := fun _ => Unit) 0 (q, p q ·) (fun _ => ⊤) (a + w) - ν.at (V := fun _ => Unit) 0 (q, p q ·) (fun _ => ⊤) a) atTop (𝓝 0) := by
  have tw := ha.steps (S := S) hw pos 0 id
  have top := IsBundle.top (𝒜 := S.𝒜.1) (n := fun i : S.Steps J => n i.1.1) (V := fun _ => Unit)
  obtain ⟨ε, lim, slow⟩ := exists_slow (card S.𝒜.ι)
  filter_upwards [count_twist (w := (w ·.1.1)) top tw (by simpa using (ha.steps hw pos 1 id).1.sub tw.1) fun _ => pos _, (Rule.bounded top tw).holds] with ν h ⟨C, le⟩ p path
  refine squeeze_zero_norm (fun q => ?_) (by simpa using lim.const_mul C)
  simpa [Count.at] using slow q (fun t => ν.at (V := fun _ => Unit) 0 (q, p q ·) (fun _ => ⊤) fun i => a i + t • w i) C
    (isPoly fun t l => by simpa [Count.at, add_smul, add_assoc] using h 0 (fun m => ⟨((q, p q m), t), by dsimp; omega⟩) (path q))
    fun t l => by simpa [Count.at] using le 0 (fun m => ⟨((q, p q m), t), l⟩) 1 (path q)

theorem Cocycle.narrow [∀ i, DecidableEq (M i)] [slim : CardHasFewDigits (u ·) M] {N : _ → _ → ∀ i, Matrix (M i) (M i) X.A} (h : S.Cocycle u w N) (short : Short (n ·) fun i => (i.1 + 1) * u i) :
    ∀ᶠ ν in S.counts b, ∀ r (p : ℕ → ℕ+ → J) (ρ : ℕ → ℝ), (∀ q, Path ν.l n (q, p q ·)) → (∀ q, 0 < ρ q) → (∀ q, Tendsto (fun m : ℕ+ => (card (M (q, p q m)) / m ^ r : ℝ)) ν.l (𝓝 (ρ q))) →
      Tendsto (fun q => ν.at r (q, p q ·) (S.glued N) (a + w) / ρ q - ν.at (V := fun _ => Unit) 0 (q, p q ·) (fun _ => ⊤) a) atTop (𝓝 0) := by
  let D := card S.𝒜.ι
  let Λ (q : ℕ) := Fin (D * (q + 1) + D + 1)
  have := slim.comp fun i : S.Steps J => i.1.1
  replace h : S.Cocycle (fun i : S.Steps J => u i.1.1) (w ·.1.1) (N · · ·.1.1) :=
    ⟨fun α β => ⟨(h.1 α β).1.comp _, fun _ => (h.1 α β).2 _⟩, fun α => have ⟨_, a, b⟩ := h.2 α; ⟨_, a.comp _, fun _ => b _⟩⟩
  replace short : Short (fun i : S.Steps J => n i.1.1) fun i => card (Λ i.1.1.1) * (u i.1.1 + 1) := ((short.mul (2 * (2 * D + 1))).comp _).mono fun i =>
    (Nat.mul_le_mul (show _ ≤ (2 * D + 1) * (i.1.1.1 + 1) by rw [Fintype.card_fin]; nlinarith [Nat.zero_le (D * i.1.1.1)]) (Nat.add_le_add_left (u _).pos _)).trans_eq (by ring)
  choose! s size using fun q t (l : t ≤ D * (q + 1) + D + 1) => (exists_subset_card_eq (s := (univ : Finset (Λ q))) (n := t) (by simpa [Λ])).imp fun _ => And.right
  choose ψ out using fun q t (l : t ≤ D * (q + 1) + 1) => Function.Embedding.exists_of_card_le_finset (α := S.𝒜.ι) (s := (s q t)ᶜ)
    (by rw [card_compl, size q t (by omega), Fintype.card_fin]; omega)
  have tw (q) := ha.steps (S := S) hw pos q id
  have := slim_family_pi (M := fun i : S.Steps J => M i.1.1) short
  have size' (i : S.Steps J) := size i.1.1.1 i.1.2 (i.2.trans (by simp [D]))
  obtain ⟨ε, lim, slow⟩ := exists_slow D
  choose l one using fun q => card_eq_one.1 (size q 1 (by simp))
  filter_upwards [h.cube short _ (fun i => ψ _ _ i.2) (fun i j => mem_compl.1 (out _ _ i.2 ⟨j, rfl⟩)) tw, h.empty short (tw 0), h.single short (l ·.1.1.1) (tw 0),
    (Rule.bounded (h.power (fun i => s i.1.1.1 i.1.2) short).bundle (tw 0)).holds,
    eventually_all.2 fun T : Finset S.𝒜.ι => h.same short (fun i => s _ i.1.2 ∪ T.map (ψ _ _ i.2)) (fun i => s _ (i.1.2 + #T)) (fun i => by
      rw [card_union_of_disjoint (disjoint_right.2 fun _ m => mem_compl.1 (out _ _ i.2 (coe_map_subset_range _ T m))), size', card_map,
        size _ _ ((add_le_add i.2 T.card_le_univ).trans_eq (add_right_comm ..))]) (tw #T)] with ν cube empty single ⟨C, le⟩ same r p ρ path pos' hρ
  have power (q j) : Tendsto (fun m : ℕ+ => (card (M (q, p q m)) ^ j / m ^ (r * j) : ℝ)) ν.l (𝓝 (ρ q ^ j)) := by simpa only [div_pow, pow_mul] using (hρ q).pow j
  refine squeeze_zero_norm (fun q => ?_) (by simpa using lim.const_mul (C * (D * 2)))
  let L := D * (q + 1) + D
  have all : Tendsto (fun m : ℕ+ => (card (Λ q → M (q, p q m)) / m ^ (r + r * L) : ℝ)) ν.l (𝓝 (ρ q ^ (L + 1))) := by simpa [Λ, L, mul_add_one r, add_comm r] using power q (L + 1)
  have := Small.of_tendsto all
  have := pos' q
  let P (t) (l : t ≤ D * (q + 1) + 1) (m : ℕ+) : S.Steps J := ⟨((q, p q m), t), l⟩
  let f (t : ℕ) := ν.at (r + r * L) (q, p q ·) (S.power N fun i => s i.1 t) fun i => a i + t • w i
  have key := slow q f (C * (D * (2 * ρ q ^ (L + 1))))
    (isPoly fun t l => .trans (sum_congr rfl fun T _ => congrArg _ (.trans (by simp only [f, add_smul, ← add_assoc]; rfl) (same T _ (P t (by omega)) (path q)).symm))
      (cube (r + r * L) (P t (by omega)) (path q)))
    fun t l => by
      simpa only [zero_smul, add_zero] using! le (r + r * L) (P t l) (D * (2 * ρ q ^ (L + 1))) (path q) <|
        (all.eventually_le_const (lt_two_mul_self (by positivity))).mono fun m h => by
          rw [Fintype.card_prod, Nat.cast_mul, mul_assoc]; gcongr; exact (div_le_iff₀ (by have := m.pos; positivity)).1 h
  rw [show f 0 = ρ q ^ (L + 1) * ν.at (V := fun _ => Unit) 0 (q, p q ·) (fun _ => ⊤) a by
      simpa only [f, Count.at, P, id, zero_smul, add_zero, card_eq_zero.1 (size _ 0 (Nat.zero_le _))] using! empty _ (P 0 (by simp)) _ (path q) all,
    show f 1 = ρ q ^ L * ν.at r (q, p q ·) (S.glued N) (a + w) by
      simpa only [f, Count.at, P, id, zero_smul, add_zero, one_smul, one] using! single r (r * L) (P 1 (by simp)) _ (path q) (.of_tendsto (hρ q))
        (by simpa [Λ, P, L] using power q L)] at key
  refine le_of_mul_le_mul_left (.trans (le_of_eq ?_) (key.trans_eq (by ring))) (pow_pos this (L + 1))
  rw [← abs_of_pos (pow_pos this (L + 1)), Real.norm_eq_abs, ← abs_mul, abs_of_pos (pow_pos this _)]; congr 1; field_simp; ring

end Setup
end Arakelov.Digit
