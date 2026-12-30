import Gln.GaussianModel.Arakelov.Digits.VanishingSections

attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit.Setup
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
variable {k I : Type} [CommRing k] {d : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {a b : X.G} {t : ℕ} {n : I → ℕ+}

section
variable {V : Type} {K : S.𝒜.Sub V}

variable (t a b K) in
def both : Submodule k (V → (X.prod X).A) :=
  (.pi .univ fun _ => (X.prod X).deg (a, b) ⊓ (diagonal X ^ t).restrictScalars k) ⊓ ⨅ φ, (sec K a).comap ((second φ).compLeft V)

theorem mem_both {f} : f ∈ both a b t K ↔ (∀ p, f p ∈ (X.prod X).deg (a, b) ∧ f p ∈ diagonal X ^ t) ∧ ∀ φ, second φ ∘ f ∈ sec K a := by simp [both]; exact fun _ => .rfl

attribute [irreducible] both

theorem left_smul {f r g} (h : f ∈ both a b t K) (m : r ∈ X.deg g) : left r • f ∈ both (a + g) b t K :=
  mem_both.2 ⟨fun p => ((mem_both.1 h).1 p).imp (mul_deg (left_deg m) ·) (Ideal.mul_mem_left _ _),
    fun φ => by convert smul_mem_sec (l := a + g) ((mem_both.1 h).2 φ) m; ext; simp [mul_comm (left r), mul_comm r]⟩

theorem right_smul {f r g} (h : f ∈ both a b t K) (m : r ∈ X.deg g) : right r • f ∈ both a (b + g) t K :=
  mem_both.2 ⟨fun p => ((mem_both.1 h).1 p).imp (mul_deg (right_deg m) ·) (Ideal.mul_mem_left _ _), fun φ => by
    convert (mem_both.1 h).2 (φ ∘ₗ .mulLeft k r) using 1
    ext p; simpa [second, -fst_ring, -snd_ring] using! GaussianVarieties.Jets.evalFst_smul φ r 1 (turn (f p))⟩

theorem mem_sec_omega [Fintype V] (P : Module.End k (V → X.A)) (mem : ∀ v, P v ∈ sec K a) (fix : ∀ v ∈ sec K a, P v = v) (p : S.Big t a) (q : S.Big t b) {v} :
    v ∈ sec (S.omega t a K) b ↔ ∃ f ∈ both a b t K, ∀ z, S.F.coords a (f z.1) z.2 = v z := by
  have iff := mem_sec_const (S := S) (a := b) (N := S.lin a K) (S.F.coord a ∘ₗ P ∘ₗ S.F.form a) (fun _ => ⟨_, mem _, rfl⟩)
    (by rintro _ ⟨v, m, rfl⟩; simp [S.F.form_coord _ (mem_sec.1 m).1, fix v m]) (v := v)
  rw [mem_sec] at iff ⊢
  constructor
  · intro ⟨deg, h⟩
    choose s m eq using (iff.1 ⟨deg, (h · |>.1)⟩).2
    have key (φ z) : second φ (S.F.gather (v ⟨z, ·⟩)) = s φ z := (S.F.second_gather ..).trans (congrFun (eq φ ▸ S.F.form_coord a (mem_sec.1 (m φ)).1) z)
    have deg' (z) := S.F.gather_deg (deg ⟨z, ·⟩)
    exact ⟨fun z => S.F.gather (v ⟨z, ·⟩), mem_both.2 ⟨fun z => ⟨deg' z, (p.mem_iff q (deg' z)).2 fun α => S.expand_gather α _ ▸ (S.mem_row α).1 (mem_near_bot.1 (h α).2 z)⟩,
      fun φ => by simpa only [Function.comp_def, key] using! m φ⟩, fun z => S.F.eq_of_cov (S.F.coords_deg (deg' _) _) (deg z) fun φ =>
        (eval_turn ..).symm.trans ((congrArg _ (key φ z.1)).trans (congrFun (eq φ) z))⟩
  · intro ⟨f, m, eq⟩
    obtain rfl := funext eq
    rw [mem_both] at m
    refine (iff.2 ⟨fun z => S.F.coords_deg (m.1 _).1 _, fun φ => ⟨_, m.2 φ, funext fun _ => eval_turn ..⟩⟩).imp_right fun h α => ⟨h α, mem_near_bot.2 fun z => (S.mem_row α).2 ?_⟩
    convert! S.jet_high α (m.1 z).2
    exact (S.expand_gather α (S.F.coords a (f z))).trans (congrArg _ (S.F.gather_coords (m.1 z).1))
end

section
variable {V : I → Type} {K : ∀ i, S.𝒜.Sub (V i)}

variable (t n K) in
def pairs (g : X.G × X.G) : AddSubgroup (∀ i, V i → (X.prod X).A) :=
  ⟨⟨⟨{f | Digits₁ (n ·) f ∧ ∀ i, f i ∈ both ((n i : ℕ) • g.1) ((n i : ℕ) • g.2) (t * n i) (K i)}, fun a b => ⟨a.1.add b.1, fun i => add_mem (a.2 i) (b.2 i)⟩⟩,
    .zero, fun _ => zero_mem _⟩, fun a => ⟨.of fun _ _ => (a.1.seq ..).neg, fun i => neg_mem (a.2 i)⟩⟩

variable (S n) in
abbrev leftCover := plain (fun j i => left (S.x.val j ^ (n i : ℕ))) (S.x.deg, (0 : X.G))

theorem acts_left : (S.leftCover n).Acts (pairs t n K) :=
  ⟨fun j _ _ h => ⟨h.1.smul ((Digits.power _ .refl).map _), fun i => by simpa using left_smul (h.2 i) (X.pow_mem (S.x.mem j) (n i))⟩, .one⟩

theorem acts_right (j) : Acts (pairs t n K) (fun i => right (S.x.val j ^ (n i : ℕ))) (0, S.x.deg) :=
  fun _ _ h => ⟨h.1.smul ((Digits.power _ .refl).map _), fun i => by simpa using right_smul (h.2 i) (X.pow_mem (S.x.mem j) (n i))⟩

theorem koszulExactOn_left (ha : S.Big t a) (hb : S.Big t b) (p : ℕ) :
    KoszulExactOn (V := V) (fun i j => left (S.x.val j ^ (n i : ℕ)) ^ p) fun q f => f ∈ pairs (S := S) t n (fun _ => ⊤) ((a, b) + q • p • (S.x.deg, 0)) := by
  have iff (q : ℕ) (f : ∀ i, V i → _) : f ∈ pairs (S := S) t n (fun _ => ⊤) ((a, b) + q • p • (S.x.deg, 0)) ↔ InPower (I := Σ i, V i) (n ·.1) (diagonal X)
      (fun i => ((n i.1 : ℕ) • a + (q * (n i.1 * p)) • S.x.deg, (n i.1 : ℕ) • b)) (t * n ·.1) fun i => f _ i.2 := by
    have top {a b t} {V : Type} (f : V → _) : f ∈ both a b t (⊤ : S.𝒜.Sub V) ↔ _ := mem_both.trans (and_iff_left_of_imp fun h φ => mem_sec.2 ⟨fun p => second_deg (h p).1 φ, by simp⟩)
    exact and_congr digits₁_iff (by simp [top, Sigma.forall, smul_smul, mul_left_comm q])
  intro c hc z
  simp only [iff, map_pow, ← pow_mul] at hc z ⊢
  obtain ⟨y, hy, eq⟩ := S.large.koszul (c := fun i : Σ i, V i => c _ i.2) (.smul .refl a) (.smul .refl b) (.times t) ((Short.times p).mono fun _ => (mul_comm ..).le)
    (fun i => ⟨ha.smul _, hb.smul _⟩) hc fun _ => z ..
  exact ⟨fun i v => y ⟨i, v⟩, hy, fun i v => eq ⟨i, v⟩⟩

variable [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V]

theorem onto_right (h : IsBundle n K) (ha : S.Big t a) (hb : S.Big t b) (p : ℕ) :
    letI D := Koszul.d (M := ∀ i, V i → (X.prod X).A) fun j => (fun i => right (S.x.val j ^ (n i : ℕ))) ^ p
    letI M := chains (pairs t n K) fun _ : S.σ => p • (0, S.x.deg)
    (S.leftCover n).Onto D M (kernel M D) (a, b) := by
  refine ⟨fun m => ⟨d_mem_chains (fun j => (acts_right j).pow p) m, Koszul.d_d ..⟩, fun _ s j c ⟨hc, z⟩ => ?_⟩
  replace hc (T : Finset S.σ) : c T ∈ pairs t n K (a + s • S.x.deg, b + #T • p • S.x.deg) := by simpa using hc T
  obtain ⟨r, P, maps, into, fix⟩ := exists_projections h j
  have flip (i) (c T) := d_map (s := fun j => right (S.x.val j ^ (n i : ℕ)) ^ p) (s' := fun j => left (S.x.val j ^ (n i : ℕ)) ^ p) (turn (X := X)).toRingHom.toAddMonoidHom (by simp) c T
  obtain ⟨y, hy, eq⟩ := koszulExactOn_left (n := n) hb (ha.add S s) p (fun i v T => turn (c T i v)) (fun T => ⟨.of fun _ _ => ((hc T).1.seq ..).map _, fun i => by
    have m := (mem_both.1 ((hc T).2 i)).1
    simpa [mem_both, mem_sec, -smul_add] using ⟨fun v => (m v).imp_left turn_deg, fun φ v => second_deg (turn_deg (m v).1) φ⟩⟩)
    fun i v => funext fun T => (flip i _ T).symm.trans ((congrArg turn ((d_entry _ c T i v).symm.trans congr($z T i v))).trans (map_zero _))
  have mem (T i v) : turn (y i v T) ∈ (X.prod X).deg ((n i : ℕ) • (a + s • S.x.deg), (n i : ℕ) • (b + #T • p • S.x.deg)) ∧ turn (y i v T) ∈ diagonal X ^ (t * n i) := by
    simpa using ((mem_both.1 ((hy T).2 i)).1 v).imp_left turn_deg
  have mul (i φ) (f : V i → _) : second φ ∘ (f ᵥ* (P i).map left) = (second φ ∘ f) ᵥ* P i := by ext; simp [vecMul, dotProduct]
  have deg {i} {a b : X.G} {f : V i → _} (m : ∀ v, f v ∈ (X.prod X).deg (a, b)) (w) : (f ᵥ* (P i).map left) w ∈ (X.prod X).deg (a + (n i : ℕ) • r • S.x.deg, b) :=
    sum_mem fun v _ => mul_deg (m v) (left_deg (maps.2 i v w))
  refine ⟨r, fun T i => (fun v => turn (y i v T)) ᵥ* (P i).map left, fun T => ⟨.vecMul (.of fun _ _ => ((hy T).1.seq ..).map _) (maps.1.map _), fun i => ?_⟩, ?_⟩
  · simpa using (mem_both (K := K i)).2 ⟨fun w => ⟨deg (mem T i · |>.1) w, sum_mem fun v _ => Ideal.mul_mem_right _ _ (mem T i v).2⟩,
      fun φ => mem_sec.2 ⟨fun w => second_deg (deg (mem T i · |>.1) w) φ, fun α => mul .. ▸ into ..⟩⟩
  ext T i w
  have : c T i = Koszul.d (fun j => right (S.x.val j ^ (n i : ℕ)) ^ p) (fun T v => turn (y i v T)) T := funext fun v => by
    simpa [Koszul.d_apply, mul_left_comm] using congr(turn ($(eq i v) T)).symm
  trans (c T i ᵥ* (P i).map left) w
  · rw [this, d_entry]; exact congrFun (Koszul.d_comp _ (.proj w ∘ₗ ((P i).map left).vecMulLinear) fun T v => turn (y i v T)) T
  have m := mem_both.1 ((hc T).2 i)
  refine (S.F.eq_of_second (deg (m.1 · |>.1) w) (mul_deg (m.1 w).1 (left_deg (X.pow_mem (S.x.mem j) (r * n i)))) fun φ => ?_).trans (by simp [pow_mul', mul_comm (c T i w)])
  exact (congrFun ((mul ..).trans (fix i _ _ (m.2 φ))) w).trans ((mul_comm ..).trans (second_left ..).symm)

variable (n K) in
def columns : Coef X n V where
  obj W g := (Coef.free X n V).obj W g ⊓ ⨅ (i) (w), (sec (K i) ((n i : ℕ) • g)).toAddSubgroup.comap (.mk' (fun f v => f i (v, w)) fun _ _ => rfl)
  pure h := h.1.2
  mul {_ _ _ _ g e f m} h maps := ⟨Coef.mul _ h.1 maps, by
    have := h.2; simp only [SetLike.mem_coe, AddSubgroup.mem_toAddSubmonoid, AddSubgroup.mem_iInf] at this ⊢
    refine fun i w => (congrArg (· ∈ sec (K i) _) ?_).mp (sum_mem fun v (_ : v ∈ univ) => smul_mem_sec (l := (n i : ℕ) • (g + e)) (this i v) (maps.2 i v w))
    ext; simp [vecMul, dotProduct, mul_comm]⟩

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] in
theorem mem_columns {W g f} : f ∈ (columns n K).obj W g ↔ Digits₁ (n ·) f ∧ ∀ i w, (f i ⟨·, w⟩) ∈ sec (K i) ((n i : ℕ) • g) := by
  simp only [columns, AddSubgroup.mem_inf, AddSubgroup.mem_iInf]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun i p => (mem_sec.1 (h.2 i p.2)).1 p.1⟩, h.2⟩⟩
end

variable {V : ℕ+ → Type} {E : ∀ n, S.𝒜.Sub (V n)}

theorem Positive.regular (h : S.Positive E a) : (columns n (E <| n ·)).Regular S.x a := fun W m => good_of_koszulExactOn fun p c hc z => by
  simp only [mem_columns] at hc ⊢
  obtain ⟨b, hb, eq⟩ := h.exact m p (fun i : Σ i, W i => n i.1) (fun i v => c _ (v, i.2)) (fun T => ⟨.of fun _ _ => (hc T).1.seq .., fun _ => (hc T).2 ..⟩) fun _ _ => z ..
  exact ⟨fun i v => b ⟨i, v.2⟩ v.1, fun T => ⟨.of fun φ v => (hb T).1.seq (fun j => ⟨φ j, (v j).2⟩) _, fun i w => (hb T).2 ⟨i, w⟩⟩, fun i v => eq ⟨i, v.2⟩ v.1⟩

theorem good_pairs {V W : I → Type} {K : ∀ i, S.𝒜.Sub (V i)} {τ : ∀ i, Matrix (Unit × S.F.V ((n i : ℕ) • b)) (W i) X.A}
    (iff : ∀ (s : ℕ) i (v : _ → X.A), (∀ p, v p ∈ X.deg ((n i : ℕ) • (a + s • S.x.deg))) → (v ᵥ* τ i = 0 ↔ S.F.gather (v ⟨(), ·⟩) ∈ diagonal X ^ (t * n i)))
    (good : (cover n S.x).Good (kernel ((columns n K).obj _) (times τ)) a) : (S.leftCover n).Good (pairs t n K) (a, b) := by
  have deg (s : ℕ) : (a, b) + s • (S.x.deg, 0) = (a + s • S.x.deg, b) := by simp
  refine good.retract (.mk' (fun f i p => second (S.F.cov _ p.2.2) (f i p.1)) fun _ _ => funext₂ fun _ _ => map_add ..)
    (.mk' (fun y i v => turn (S.F.gather (y i ⟨v, (), ·⟩))) fun _ _ => by ext; simp [Frame.gather_eq, mul_add, sum_add_distrib])
    (fun j f => funext₂ fun i p => (congrArg (second _) (mul_comm _ (f i p.1))).trans ((second_left ..).trans (mul_comm ..)))
    (fun j y => funext₂ fun i v => show turn (S.F.gather fun q => S.x.val j ^ (n i : ℕ) * y i (v, (), q)) = left _ * turn (S.F.gather _) by
      simp [Frame.gather_eq, mul_sum, mul_left_comm]) (fun s f hf => ?_) fun s y hy => ?_
  · rw [deg] at hf
    have mem (i) := mem_both.1 (hf.2 i)
    have eq (i v) := S.F.gather_coords (turn_deg ((mem i).1 v).1)
    refine ⟨⟨mem_columns.2 ⟨.of fun φ p => (S.F.coords_digits (u := (n <| φ ·)) (p · |>.2.2) (.smul .refl b) ((hf.1.seq φ (p · |>.1)).map (turn (X := X))) :), fun i w => (mem i).2 (S.F.cov _ w.2)⟩, funext₂ fun i p => ?_⟩,
      funext₂ fun i v => (congrArg turn (eq i v)).trans turn_turn⟩
    exact congrFun ((iff s i (fun w => second (S.F.cov _ w.2) (f i p.1)) fun _ => second_deg ((mem i).1 p.1).1 _).2
      ((congrArg (· ∈ diagonal X ^ _) (eq i p.1)).mpr (turn_mem.2 ((mem i).1 p.1).2))) p.2
  have mem := mem_columns.1 hy.1
  have pure (i v w) := Coef.pure _ hy.1 i (v, w)
  rw [deg, AddMonoidHom.mk'_apply]
  refine ⟨.of fun _ _ => (S.F.gather_digits (.smul .refl b) (.of fun _ _ => mem.1.seq ..)).map turn, fun i => mem_both.2
    ⟨fun v => ⟨turn_deg (S.F.gather_deg (pure i v ⟨(), ·⟩)), turn_mem.2 ((iff s i _ (pure i v)).1 (funext fun w => congrFun₂ hy.2 i (v, w)))⟩, fun φ => ?_⟩⟩
  convert sum_mem fun q (_ : q ∈ univ) => Submodule.smul_mem _ (φ (S.F.vec _ q)) (mem.2 i ((), q)) using 1
  ext; simp [second, Frame.gather_eq, Algebra.smul_def]

theorem eventually_good (hb : S.Big t b) : ∀ᶠ m : ℕ in atTop, ∀ {I : Type} (n : I → ℕ+) {V : ℕ+ → Type} {E : ∀ n, S.𝒜.Sub (V n)} {a}, S.Positive E a → S.Big t (a + m • S.x.deg) →
    (S.leftCover n).Good (pairs t n (E <| n ·)) (a + m • S.x.deg, b) := by
  obtain ⟨r, τ, maps, split, ker⟩ := ((bundle_near (S := S) (n := fun n => n) (V := fun _ => Unit) (.times t) (.smul .refl b) hb.smul .bot).eventually_ker (.const 0)).exists
  obtain ⟨c, inv⟩ := (split.inverses (e := r • S.x.deg) maps.cast S.irr).exists
  refine (eventually_ge_atTop (Fintype.card S.σ * c)).mono fun m l I n V E a h ha => good_pairs (fun s i v m => ?_)
    ((h.regular (n := n)).good (f := (τ <| n ·)) ⟨⟨inv.1.1.comp n, fun _ => inv.1.2 _⟩, fun j => have ⟨_, m, e⟩ := inv.2 j; ⟨_, ⟨m.1.comp n, fun _ => m.2 _⟩, fun _ => e _⟩⟩ l)
  rw [← ker_iff (𝒜 := S.𝒜.1) (maps.2 _) m, ker, Big.mem_iff (hb.smul _) ((ha.add S s).smul _) (S.F.gather_deg fun _ => m _)]
  simp only [mem_near_bot, mem_row, ← expand_gather, Unique.forall_iff]; rfl

variable (S t) in
theorem eventually_big (g) : ∀ᶠ c : ℕ in atTop, S.Big t (g + c • S.x.deg) := eventually_le S.pos g _

variable (S t) in
theorem eventually_positive : ∀ᶠ c : ℕ in atTop, ∀ {V : ℕ+ → Type} [∀ n, Fintype (V n)] [CardHasFewDigits (fun n : ℕ+ => n) V] {E : ∀ n, S.𝒜.Sub (V n)} {a}, S.Positive E a →
    0 ≤ e.degree a → S.Positive (fun n : ℕ+ => S.omega (t * n) ((n : ℕ) • (a + c • S.x.deg)) (E n)) (c • S.x.deg) := by
  obtain ⟨b, hb⟩ := (S.eventually_big t 0).exists
  rw [zero_add] at hb
  filter_upwards [eventually_ge_atTop b, S.eventually_big t (-(Fintype.card S.σ • S.x.deg)),
    (range (Fintype.card S.σ)).eventually_all.2 fun j _ => eventually_good (hb.add S j)] with c l big first V _ slim E a h pos
  have ha : S.Big t (a + c • S.x.deg) := (hb.add S (c - b)).mono le_rfl le_rfl (by rwa [← add_smul, Nat.add_sub_cancel' l, add_sub_cancel_right])
  classical
  refine ⟨bundle_omega (h.onto big) (bundle_const (.smul .refl _) (h.framed c)) (bundle_near (.times t) (.smul .refl _) ha.smul .bot), fun m p I n => ?_⟩
  have := slim.comp n
  have good (j : ℕ) : (S.leftCover n).Good (pairs t n (E <| n ·)) (a + c • S.x.deg, b • S.x.deg + j • S.x.deg) := by
    induction j using Nat.strong_induction_on with | _ j ih
    obtain l | l := lt_or_ge j (Fintype.card S.σ)
    · exact first j (mem_range.2 l) n h ha
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
    refine .of_le ?_ (good_of_koszulExactOn (koszulExactOn_left ha (hb.add S _))) (fun _ f m => ⟨m.1, fun i => mem_both.2 ((mem_both.1 (m.2 i)).imp_right (by simp +contextual [mem_sec]))⟩) acts_left
    simpa [add_smul, add_assoc] using Cover.good_last acts_left (fun T ne => by simpa [add_smul, add_assoc] using ih (j + #T) (by simpa [card_lt_iff_ne_univ]))
      (onto_right (h.bundle.comp n) ha (hb.add S j) 1)
  obtain ⟨j, eq⟩ : ∃ j : ℕ, c • S.x.deg + m • S.x.deg = b • S.x.deg + j • S.x.deg := ⟨c - b + m, by rw [← add_smul, ← add_smul]; congr 1; omega⟩
  obtain ⟨P, -, mem, fix⟩ := (h.framed c).proj
  have iff (i) (q : ℕ) {v} := mem_sec_omega (v := v) _ (mem (n i)) (fix _) (ha.smul _) ((mul_smul q p S.x.deg ▸ (hb.add S j).add S (q * p)).smul (n i))
  intro v hv z
  simp only [eq, iff] at hv ⊢
  choose digits f hf coords using hv
  have back (T i w) : S.F.gather (v i ⟨w, ·⟩ T) = f T i w := by simp only [← coords]; exact S.F.gather_coords ((mem_both.1 (hf T i)).1 w).1
  obtain ⟨_, y, hy, e⟩ := Cover.exact acts_left (fun T => by simpa [add_smul, add_assoc, mul_smul] using good (j + #T * p)) (onto_right (h.bundle.comp n) ha (hb.add S j) p) (c := f)
    (fun T => ⟨.of fun _ _ => (S.F.gather_digits (.smul .refl _) (.of fun _ _ => (digits T).seq ..)).congr fun _ => back .., fun i => by simpa using hf T i⟩) (by
      ext T i w
      simp only [d_entry, ← back]
      refine .trans ?_ (sum_eq_zero (s := univ) fun q _ => by simpa using congr(left (S.F.vec _ q) * right ($(z i (w, q)) T)) :
        ∑ q, left (S.F.vec _ q) * right (Koszul.d (fun j => (S.x.val j ^ (n i : ℕ)) ^ p) (v i (w, q)) T) = 0)
      simpa [Koszul.d_apply, Frame.gather_eq, mul_sum, mul_left_comm (left _)] using sum_comm)
  refine ⟨fun i q T => S.F.coords _ (y T i q.1) q.2, fun T => ⟨.of fun _ _ => S.F.coords_digits _ (.smul .refl _) ((hy T).1.seq ..),
    fun i => ⟨y T i, by simpa using (hy T).2 i, fun _ => rfl⟩⟩, fun i q => funext fun T => ?_⟩
  rw [one_pow, one_smul] at e
  rw [← coords, ← e, d_entry]
  exact (d_map (GaussianVarieties.Jets.evalFst (S.F.cov _ q.2)).toAddMonoidHom (s := fun j => right (S.x.val j ^ (n i : ℕ)) ^ p) (s' := fun j => (S.x.val j ^ (n i : ℕ)) ^ p)
    (fun _ _ => by rw [← map_pow, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (_ ^ p)]; exact eval_right _) (y · i q.1) T).symm

end Arakelov.Digit.Setup
