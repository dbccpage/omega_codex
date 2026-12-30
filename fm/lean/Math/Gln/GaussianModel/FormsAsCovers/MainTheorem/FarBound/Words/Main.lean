import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Levels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.LatticeTerms

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Orders GaussianFoundations.Laurent Filter Topology Set
open GaussianFoundations (Site)

variable {α : Type*} {G G' A B K J I : Type} [OpField K] {S : Set G} {c : NNReal} (pos : 0 < (c : ℝ)) (N : NNReal)

theorem range_append (k n) : List.range k ++ .range' k n = .range (k + n) := by simp [List.range_add, List.range'_eq_map_range]

theorem Rule.type_add (R : Rule A B) {L : Layout G A B} {V V' k} {r : ℝ} {X : Ops G V} {Y : Ops G V'} (v : L.Valid X) (w : L.Valid Y) (p : 0 < r)
    (e : R.type L (.range k) X = r • Y.type) (n) : R.type L (.range (k + n)) X = r • R.type L (.range' k n) Y := by
  obtain ⟨_, Z, z, h⟩ := R.exists_word v (.range k)
  rw [← range_append, ← R.type_append v z h, R.type_congr z w p (h.trans e)]

variable (c) in
def Rule.Tower.Holds {R : Rule A B} {L : Layout G A B} {V η O m} {X : Ops G V} (t : R.Tower η L c N m O X) (k n : ℕ) (S T : Set G) (y : FreeRing G) : Prop :=
  Splits S T (.range' k n) L (t.Y 0) ∧ S ∪ T ⊆ O ∧ T ⊆ L.plain k ∧
    ∃ b : Base S T η L (t.Y k) (t.Y 0) t.top k, R.SettlesInEveryEmbedding L (.range' k n) y η (c ^ n) b.P b.X b.ι

theorem exists_close {U : Formula G} (m : Made S U) : ∃ C : ℝ, ∀ ⦃V V' η⦄ ⦃r : ℝ⦄ ⦃X : Ops G V⦄ ⦃Y : Ops G V'⦄, 0 ≤ r → Near S η (r • X.type) Y.type →
    |Y.space.dim (U Y.tuple) - r * X.space.dim (U X.tuple)| ≤ C * η := by
  obtain ⟨C, h⟩ := Ops.exists_term_le m
  refine ⟨2 * C + 2, fun V V' η r X Y p near => ?_⟩
  obtain ⟨_, Z, z⟩ := X.exists_scale p
  rw [← z.type] at near
  obtain ⟨_, F, F', f, hom, ker⟩ := exists_embed (fun _ : Unit => Z.space) (fun _ : Unit => Y.space) (i := ()) (k := ()) (Z.mask S).op (Y.mask S).op
    (η := Z.space.len - Y.space.len + η) fun p => (Z.type_mask p).trans_le <| le_of_le_of_eq (by linarith [near.onto p, Z.type_one, Y.type_one])
      (congrArg (· + (Z.space.len - Y.space.len + η)) (Y.type_mask p).symm)
  replace hom : (F.ops () Z.op).IsHom (F'.ops () Y.op) S f := fun g i => by simpa [i] using hom g trivial
  have x := F.like () Z.op
  have y := F'.like () Y.op
  have len : Z.space.len ≤ Y.space.len + η := by simpa using near.len
  have pos : 0 ≤ η := by linarith [(F.obj ()).dim_nonneg f.ker]
  have := h (η := 2 * η) hom (by linarith) (by linarith [codim_eq f, x.len, y.len])
  rw [abs_le]
  constructor <;> linarith [dim_congr x.type m, dim_congr y.type m, dim_congr z.type m, le_dim_map f (U (F.ops () Z.op).tuple), mul_nonneg C.coe_nonneg pos,
    (F'.obj ()).dim_mono (Submodule.map_le_iff_le_comap.2 (hom.term_le m))]

include pos in
theorem exists_abs_dim_sub_le {U : Formula G} (m : Made S U) (k n : ℕ) : ∃ E : ℝ, ∀ ⦃V V' V'' L η O T y⦄ ⦃R : Rule A B⦄ ⦃X : Ops G V⦄ ⦃Y : Ops G V'⦄ ⦃Z : Ops G V''⦄
    (t : R.Tower η L c N (k + n) O X), t.Holds c N k n S T y → Y.type = R.type L (.range k) X → Z.type = R.type L (.range (k + n)) X →
      |Z.space.dim (U Z.tuple) - c ^ n * Y.space.dim (U Y.tuple)| ≤ E * η := by
  obtain ⟨C, near⟩ := exists_near (A := A) (B := B) m
  obtain ⟨s, near, hi, lo⟩ := (near.and ((eventually_terms m).and (eventually_terms .bot))).exists
  obtain ⟨E, h⟩ := Rule.exists_settled (A := A) (B := B) pos N k n s
  refine ⟨c ^ k * ((C + 2) * E), fun V _ _ L η O T y R X Y' Z' t ⟨splits, sub, plain, b, settles⟩ first last => ?_⟩
  obtain ⟨_, Y, s, e, adds⟩ := h t b splits sub plain settles
  obtain ⟨adds, len⟩ := adds 0 (.inl rfl)
  obtain ⟨_, Z, F, eq, carries⟩ := s.exists_carries R
  obtain ⟨le, near⟩ := near carries adds
  have x := len ⊥ (lo Y) .bot
  have z := len _ (hi Y) (s.stable m)
  rw [carries.quot _ (zero_mem _), Ops.Stable.len_quot] at x z
  rw [R.type_add (t.level.valid (t.peels.valid 0)) s.valid (pow_pos pos _) e, ← eq] at last
  rw [dim_congr last m, dim_congr (first.trans e) m, mul_left_comm, ← mul_sub, abs_mul, abs_of_pos (pow_pos pos k), mul_assoc]
  gcongr
  simp only [carries.bot, map_zero, LinearMap.range_zero, sup_bot_eq, Mod.dim_bot, abs_le] at x z ⊢
  constructor <;> linarith [x.1, x.2, z.1, z.2, Z.space.dim_mono le]

theorem Ops.tuple_comap {V} (X : Ops G V) (j : G' → G) : X.tuple.comap j = (X.comap j).tuple :=
  congrArg (fun a => (⟨V, X.M, X.space.finite, a⟩ : Tuple G')) (FreeRing.hom_ext (by simp))

theorem Ops.act_comap {V} (X : Ops G V) (j : G' → G) (a) : (X.comap j).act a = X.act (FreeRing.map j a) :=
  hom_congr (g := X.act.comp (FreeRing.map j)) (mem_polys a) (by simp)

theorem exists_renamed (j : G → G') {U} (h : Made S U) : ∃ U', Made (j '' S) U' ∧ ∀ ⦃V⦄ (X : Ops G' V), U' X.tuple = U (X.comap j).tuple := by
  induction h with
  | bot => exact ⟨_, .bot, fun _ _ => rfl⟩
  | top => exact ⟨_, .top, fun _ _ => rfl⟩
  | sup _ _ p q => obtain ⟨⟨_, a, p⟩, _, b, q⟩ := And.intro p q; exact ⟨_, a.sup b, fun _ X => congrArg₂ (· ⊔ ·) (p X) (q X)⟩
  | inf _ _ p q => obtain ⟨⟨_, a, p⟩, _, b, q⟩ := And.intro p q; exact ⟨_, a.inf b, fun _ X => congrArg₂ (· ⊓ ·) (p X) (q X)⟩
  | map _ m p => obtain ⟨_, a, p⟩ := p; exact ⟨_, a.map (map_mem m (mapsTo_image j S)), fun _ X => by rw [Formula.map, p X]; exact congrArg (Submodule.map · _) (X.act_comap j _).symm⟩
  | comap _ m p => obtain ⟨_, a, p⟩ := p; exact ⟨_, a.comap (map_mem m (mapsTo_image j S)), fun _ X => by rw [Formula.comap, p X]; exact congrArg (Submodule.comap · _) (X.act_comap j _).symm⟩

theorem exists_countable {Q : Set Site} {F : Set ℕ} {U : Formula (Gen K J ℕ I)} (h : Made (on Q True F) U) : ∃ P ⊆ Q, P.Countable ∧ ∀ T ⊇ P, Made (on T True F) U := by
  have poly {a : FreeRing (Gen K J ℕ I)} (m : a ∈ polys (on Q True F)) : ∃ P ⊆ Q, P.Countable ∧ ∀ T ⊇ P, a ∈ polys (on T True F) := by
    obtain ⟨P, l, c, E, k, m⟩ := exists_small m
    exact ⟨P, l, c, fun T s => polys_mono (by rintro (_ | _ | _) h; exacts [Lies.mono h s, h, k h]) m⟩
  have both {p q r : Set Site → Prop} (a : ∃ P ⊆ Q, P.Countable ∧ ∀ T ⊇ P, p T) (b : ∃ P ⊆ Q, P.Countable ∧ ∀ T ⊇ P, q T) (h : ∀ {T}, p T → q T → r T) :
      ∃ P ⊆ Q, P.Countable ∧ ∀ T ⊇ P, r T := by
    obtain ⟨⟨_, l, c, a⟩, _, k, d, b⟩ := And.intro a b
    exact ⟨_, union_subset l k, c.union d, fun T s => h (a T (subset_union_left.trans s)) (b T (subset_union_right.trans s))⟩
  induction h with
  | bot => exact ⟨∅, by simp, by simp, fun _ _ => .bot⟩
  | top => exact ⟨∅, by simp, by simp, fun _ _ => .top⟩
  | sup _ _ p q => exact both p q .sup
  | inf _ _ p q => exact both p q .inf
  | map _ m p => exact both p (poly m) .map
  | comap _ m p => exact both p (poly m) .comap

variable (L : Layout G A B) (j : Gen K J ℕ I → G) {V : α → Values} (R : α → Rule A B) (X : ∀ i, Ops G (V i))

variable (c) in
def IsSandwichedLimit (len : ℕ) (𝓕 : Filter α) : Prop := ∀ k n, k + n = len → ∀ Q : Set Site, Q.Countable →
  ∃ S ⊇ j '' on Q True (Iio k), ∃ T ⊇ j '' on Qᶜ False (Ici k), ∀ y ∈ polys (on Qᶜ False (Ici k)), ∀ η > 0, ∀ᶠ i in 𝓕,
    ∃ (O : _) (t : (R i).Tower η L c N len O (X i)), t.Holds c N k n S T (FreeRing.map j y)

include pos in
theorem exists_ordered (𝒰 : ℕ → Ultrafilter α) (len : α → ℕ) (eq : ∀ n, ∀ᶠ i in 𝒰 n, len i = n) (tag : ∀ m, ∀ g ∈ gens univ True {x | x.1 ≠ m}, L.tag m (j g) = 1)
    (v : ∀ i, L.Valid (X i)) (word : ∀ i, IsWord ((X i).comap j).act) (large : ∀ n, ∃ μ > 0, ∀ᶠ i in 𝒰 n, μ ≤ (R i).type L (.range n) (X i) (.image 1))
    (h : ∀ n, IsSandwichedLimit c N L j R X n (𝒰 n)) : ∃ (U : α → Values) (Y : ∀ i, Ops G (U i)), (∀ i, Rule.Obeys (.range (len i)) L (X i) (Y i) ∧
      (Y i).type = (R i).type L (.range (len i)) (X i)) ∧ IsOrdered ((((hyperfilter ℕ).bind 𝒰).map (Y · |>.tuple)).map (.comap j)) := by
  choose U Y obeys type using fun i => (R i).exists_obeys (v i) (.range (len i))
  refine ⟨U, Y, fun i => ⟨obeys i, type i⟩, ?_⟩
  rw [Ultrafilter.map_map, show Tuple.comap j ∘ (Y · |>.tuple) = _ from funext fun i => (Y i).tuple_comap j]
  have one (i) : (R i).type L (.range (len i)) (X i) (.image 1) = (Y i).space.len := by rw [← type, Ops.type_one]
  let 𝒲 := ((hyperfilter ℕ).bind 𝒰).map fun i => ((Y i).comap j).tuple
  have late {p : Tuple (Gen K J ℕ I) → Prop} (m) (h : ∀ n, ∀ᶠ i in 𝒰 (m + n), p ((Y i).comap j).tuple) : ∀ᶠ Z in 𝒲, p Z :=
    Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun n l => by obtain ⟨n, rfl⟩ := exists_add_of_le l; exact h n)
  refine ⟨late 0 fun n => ?_, fun {m S W y} made mem => le_of_forall_pos_le_add fun ε p => ?_⟩
  · obtain ⟨μ, p, big⟩ := large (0 + n)
    filter_upwards [big, eq _] with i big e
    have comm {g h} (t : ∀ m, g ∈ gens univ True {x | x.1 ≠ m} ∨ h ∈ gens univ True {x | x.1 ≠ m}) (k : Commute (((X i).comap j).act (.of g)) (((X i).comap j).act (.of h))) :
        Commute (((Y i).comap j).act (.of g)) (((Y i).comap j).act (.of h)) := by
      simp only [Ops.act_of] at k ⊢
      exact (obeys i).comm (fun m _ => by obtain t | t := t m <;> simp [tag m _ t]) k
    obtain ⟨φ, app⟩ := (word i).hom
    have const (a : K) : FreeRing.of (j (.inl a)) ∈ polys (L.plain (len i)) := of_mem fun m _ => tag m _ trivial
    have zero := (obeys i).zero
    simp only [Ops.act_of] at app
    exact ⟨⟨⟨.mk' ⟨⟨fun a => (Y i).op (j (.inl a)), by simpa [sub_eq_zero, app] using zero (sub_mem (const 1) (one_mem _))⟩,
      fun a b => by simpa [sub_eq_zero, app] using zero (sub_mem (const (a * b)) (mul_mem (const a) (const b)))⟩
      fun a b => by simpa [sub_eq_zero, app] using zero (sub_mem (const (a + b)) (add_mem (const a) (const b))), fun _ => Ops.act_of _⟩,
      fun a x => comm (fun _ => .inl trivial) ((word i).const a x), fun a x => comm (fun _ => .inl trivial) ((word i).wild a x),
      fun ne => comm ne.ne_or_ne ((word i).copies ne)⟩, (one i).subst (motive := (0 < ·)) (e ▸ p.trans_le big)⟩
  obtain ⟨Q, sub, count, made⟩ := exists_countable (F := Iio m) made
  replace mem : y ∈ polys (on Qᶜ False (Ici m)) := polys_mono (by rintro (_ | _ | _) h; exacts [Lies.mono h (compl_subset_compl.2 sub), h, h]) mem
  obtain ⟨W', made, same⟩ := exists_renamed j (made Q le_rfl)
  refine le_of_tendsto_of_tendsto (tendsto_share 𝒲 _) ((tendsto_share 𝒲 _).add_const ε) (late m fun n => ?_)
  obtain ⟨S, early, T, later, h⟩ := h _ m n rfl Q count
  obtain ⟨C, s, exact⟩ := exists_exact (A := A) (B := B) (made_mono made early)
  obtain ⟨⟨E, settled⟩, μ, z, big⟩ := And.intro (Rule.exists_settled (A := A) (B := B) pos N m n s) (large (m + n))
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (mul_pos p z) (c ^ m * C * E)
  filter_upwards [h y mem η q, big, eq _] with i ⟨O, t, splits, sub, plain, b, settles⟩ big e
  obtain ⟨_, Z, s, scale, adds⟩ := settled t b splits sub plain settles
  have := exact (Y := Y i) s (pow_pos pos m).le (by rw [type, e, (R i).type_add (v i) s.valid (pow_pos pos m) scale])
    (polys_mono later (map_mem mem (mapsTo_image j _))) (adds 0 (.inl rfl)).1 (adds _ (.inr rfl)).1
  rw [same, ← Ops.act_comap] at this
  rw [← e, one] at big
  refine (div_le_iff₀ (z.trans_le big)).2 (this.trans ?_)
  rw [add_mul]
  exact add_le_add (div_mul_cancel₀ _ (z.trans_le big).ne').ge (by linarith [mul_le_mul_of_nonneg_left big p.le])

end FormsAsCovers.Summit.Far.Words
