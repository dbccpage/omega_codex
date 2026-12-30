import Gln.GaussianModel.AllRanks.LefschetzLift.Tensor.DeFinettiLimit
import Gln.GaussianModel.AllRanks.LefschetzLift.Tensor.TensorOperators
import Gln.GaussianModel.AllRanks.LefschetzLift.Tensor.FiniteLengthModules
import Gln.GaussianModel.QuaternionForms.Length.Rank.Field

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Set Function Symbols

variable {K J : Type} [OpField K] (B : Set K) (O : Set Site) (z : J → ℝ) (Rel : K → J → J → J → J → Prop)

structure Step (W : Values) (ψ : K →+* W.End) where
  next : Values
  sub : W.Sub → next.Sub
  op : Subring.centralizer (ψ '' B) →+* next.End
  Z : J → next.Sub
  sub_top : sub ⊤ = ⊤
  sub_bot : sub ⊥ = ⊥
  rel_sub {X} : Stable (ψ '' B) X → next.rel (sub X) = W.rel X
  exact (f) {X Y} : Stable (ψ '' B) X → Stable (ψ '' B) Y → Induces (op f) (sub X) (sub Y) (sub (X ⊓ Y.comap f.1)) (sub (X.map f.1 ⊔ Y))
  free (t) {X} : Stable (range ψ) X → next.rel (Z t ⊓ sub X) = z t * W.rel X
  stable (t f) : (∀ x, Commute (ψ x) f.1) → ∀ v ∈ Z t, op f v ∈ Z t
  rule (ψ' : K →+* W.End) {y a b c d} (f) : (∀ x, Lies O x → ψ' x = ψ x) → (∀ x y, Across O x y → Commute (ψ' x) (ψ y)) → Rel y a b c d →
    f.1 = ψ' y → Induces (op f) (Z a) (Z b) (Z c) (Z d)

variable {B} in
abbrev Test.sub {I} {W : Values} (φ : acting B I →+* W.End) (Z : Site → J → W.Sub) (A : Test (Symbols B) J) : W.Sub :=
  A.val (fun x => LinearMap.range (φ ⟨_, x.mem I⟩)) (fun x => LinearMap.ker (φ ⟨_, x.mem I⟩)) Z

structure State (I : Set Site) where
  W : Values
  φ : acting B I →+* W.End
  Z : Site → J → W.Sub
  stable {s} (t x) : s ∈ I → Lies (range (slot s))ᶜ x.1 → ∀ v ∈ Z s t, φ x v ∈ Z s t
  rel_sub {S : Set Site} {A : Test (Symbols B) J} : A.Once I S → W.rel (A.sub φ Z) = A.prob (‖val ·‖) z
  rule {s y a b c d e} (x) : s ∈ I → Mixed O s e → x.1 = move e y → Rel y a b c d → Induces (φ x) (Z s a) (Z s b) (Z s c) (Z s d)

variable {B O z Rel} {I S : Set Site} {s : Site} {A : Test (Symbols B) J}

theorem off_slot {x : Symbols B} (o : Lies S x) (n : s ∉ S) : Lies (range (slot s))ᶜ (val x) :=
  (Symbols.lies_iff.1 o).mono (by rintro _ ⟨p, m, rfl⟩ ⟨t, e⟩; exact n (congr($(site.injective e).1 ∈ S).mpr m))

theorem State.start [Algebra ℚ K] : Nonempty (State B O z Rel ∅) := by
  obtain ⟨W, φ, h⟩ := exists_values K
  refine ⟨W, φ.comp (Subring.subtype _), ⊥, nofun, fun {S A} o => ?_, nofun⟩
  suffices ∃ e : K, e * e = e ∧ Lies (block S) (QuaternionForms.img e) ∧ LinearMap.range (φ e) = A.sub (φ.comp (acting B ∅).subtype) ⊥ ∧ ‖e‖ = A.prob (‖val ·‖) z by
    obtain ⟨e, -, -, r, n⟩ := this; rw [← r, h, n]
  have mem {e : K} (i : e * e = e) (v) : v ∈ LinearMap.range (φ e) ↔ φ e v = v := LinearMap.IsIdempotentElem.mem_range_iff (IsIdempotentElem.map i φ)
  have le {a b : K} (d : a ∣ b) : LinearMap.range (φ b) ≤ LinearMap.range (φ a) := by
    obtain ⟨c, rfl⟩ := d; rw [map_mul]; exact LinearMap.range_comp_le_range ..
  have two {a b : K} (i : a * a = a) (j : b * b = b) (d : QuaternionForms.img a ⫫ QuaternionForms.img b) :
      ∃ e f : K, e * e = e ∧ f * f = f ∧ e ⫫ f ∧ QuaternionForms.img e = QuaternionForms.img a ∧ QuaternionForms.img f = QuaternionForms.img b ∧ ‖e‖ = ‖a‖ ∧ ‖f‖ = ‖b‖ ∧
        LinearMap.range (φ e) = LinearMap.range (φ a) ∧ LinearMap.range (φ f) = LinearMap.range (φ b) ∧
        LinearMap.range (φ (e * f)) = LinearMap.range (φ e) ⊓ LinearMap.range (φ f) := by
    obtain ⟨g, p, d⟩ := exists_img_apart d
    obtain ⟨k, q, d⟩ := exists_img_apart d.symm
    have i' : g • a * g • a = g • a := by rw [← smul_mul', i]
    have j' : k • b * k • b = k • b := by rw [← smul_mul', j]
    refine ⟨_, _, i', j', d.symm, p, q, by simp, by simp, (le (img_eq_img.1 p).1).antisymm (le (img_eq_img.1 p).2),
      (le (img_eq_img.1 q).1).antisymm (le (img_eq_img.1 q).2), le_antisymm (le_inf (le ⟨_, rfl⟩) (le ⟨_, d.symm.commute⟩)) fun v m => ⟨v, ?_⟩⟩
    simp [(mem i' v).1 m.1, (mem j' v).1 m.2]
  induction o with
  | @ran S x o =>
    obtain ⟨y, e⟩ := OpField.regular (val x)
    exact ⟨val x * y, by rw [← mul_assoc, e], img_eq_img.2 ⟨⟨_, e.symm⟩, ⟨y, rfl⟩⟩ ▸ (Symbols.lies_iff.1 o).of (by simp +contextual),
      (le ⟨y, rfl⟩).antisymm (le ⟨_, e.symm⟩), rank_mul_quasi e⟩
  | @ker S x o =>
    obtain ⟨y, e⟩ := OpField.regular (val x)
    have i : y * val x * (y * val x) = y * val x := by rw [mul_assoc, ← mul_assoc (val x), e]
    have k : val x * (1 - y * val x) = 0 := by simp [mul_sub, ← mul_assoc, e]
    have m (a) : a ∈ QuaternionForms.img (1 - y * val x) ↔ val x * a = 0 :=
      QuaternionForms.mem_img.trans ⟨fun ⟨c, h⟩ => by rw [h, ← mul_assoc, k, zero_mul], fun h => ⟨a, by simp [sub_mul, mul_assoc, h]⟩⟩
    refine ⟨1 - y * val x, IsIdempotentElem.one_sub i, (Symbols.lies_iff.1 o).of fun g f => ?_,
      le_antisymm (LinearMap.range_le_ker_iff.2 ((φ.map_mul ..).symm.trans (by simp [k]))) fun v (m : φ (val x) v = 0) => ⟨v, by simp [m]⟩, ?_⟩
    · ext a; rw [RIdeal.mem_copy, m, m, ← smul_eq_zero_iff_eq g]; simp [f]
    · rw [rank_one_sub i, rank_quasi_mul e]; rfl
  | slot a => exact a.elim
  | inf _ _ d u v a b =>
    obtain ⟨⟨a, i, o, r, n⟩, b, j, o', r', n'⟩ := And.intro a b
    obtain ⟨e, f, i, j, k, p, q, x, y, w, w', m⟩ := two i j (o.apart o' (disjoint_block d))
    refine ⟨e * f, IsIdempotentElem.mul_of_commute k.commute i j, ?_, by rw [m, w, w', r, r']; rfl, by simp [k.rank_mul, x, y, n, n']⟩
    rw [← img_inf_img_of_apart k, p, q]
    exact (lies_pair (o.mono (image_mono (preimage_mono u))) (o'.mono (image_mono (preimage_mono v)))).of (by simp +contextual [-RIdeal.copy_img])
  | sup _ _ d u v a b =>
    obtain ⟨⟨a, i, o, r, n⟩, b, j, o', r', n'⟩ := And.intro a b
    obtain ⟨e, f, i, j, k, p, q, x, y, w, w', m⟩ := two i j (o.apart o' (disjoint_block d))
    have d₁ : e + f - e * f ∣ e := ⟨e, by rw [sub_mul, add_mul, mul_assoc, ← k.commute.eq, ← mul_assoc, i]; simp⟩
    have d₂ : e + f - e * f ∣ f := ⟨f, by simp [sub_mul, add_mul, mul_assoc, j]⟩
    have : LinearMap.range (φ (e + f - e * f)) = LinearMap.range (φ e) ⊔ LinearMap.range (φ f) := le_antisymm (by
      rintro _ ⟨v, rfl⟩
      exact Submodule.mem_sup.2 ⟨_, ⟨v - φ f v, rfl⟩, _, ⟨v, rfl⟩, by simp; abel⟩) (sup_le (le d₁) (le d₂))
    refine ⟨e + f - e * f, IsIdempotentElem.add_sub_mul_of_commute k.commute i j, ?_, by rw [this, w, w', r, r']; rfl, ?_⟩
    · rw [show QuaternionForms.img (e + f - e * f) = QuaternionForms.img e ⊔ QuaternionForms.img f from
        le_antisymm (img_le.2 (mem_img_sup_img.2 ⟨1 - f, 1, by noncomm_ring⟩)) (sup_le (img_le_img.2 d₁) (img_le_img.2 d₂)), p, q]
      exact (lies_pair (o.mono (image_mono (preimage_mono u))) (o'.mono (image_mono (preimage_mono v)))).of (by simp +contextual [-RIdeal.copy_img])
    · have t := W.rel_sup_add_inf (LinearMap.range (φ e)) (LinearMap.range (φ f))
      simp only [← this, ← m, h, k.rank_mul, x, y, n, n'] at t
      exact eq_sub_of_add_eq t

theorem Test.Once.erase {𝔄 : Type} [NRing 𝔄] {A : Test 𝔄 J} (h : A.Once (insert s I) S) (n : s ∉ S) : A.Once I S := by
  induction h with
  | ran a => exact .ran a
  | ker a => exact .ker a
  | slot a b => exact .slot (by grind) b
  | inf _ _ d p q a b => exact .inf (a (n <| p ·)) (b (n <| q ·)) d p q
  | sup _ _ d p q a b => exact .sup (a (n <| p ·)) (b (n <| q ·)) d p q

theorem State.next (X : State B O z Rel I) (n : s ∉ I) (step : ∀ W ψ, Step B O z Rel W ψ) : Nonempty (State B O z Rel (insert s I)) := by
  classical
  have m₁ (x : K) : moveHom (slot s) x ∈ acting B I := mem_acting_of_lies B (lies_range ..) (by simp [slot_apply]; grind)
  have m₂ {e} (h : Mixed O s e) (x : K) : moveHom e x ∈ acting B I := mem_acting_of_lies B (lies_range ..) fun _ m _ ⟨_, e⟩ => h.ne_slot (by grind) e
  let ψ := X.φ.comp ((moveHom (slot s)).codRestrict _ m₁)
  have Y := step X.W ψ
  have le : acting B (insert s I) ≤ acting B I := fun x h => mem_acting.2 fun u m => mem_acting.1 h u (.inr m)
  have cm {x y : acting B I} (h : Commute x.1 y.1) : Commute (X.φ x) (X.φ y) := (show Commute x y from Subtype.ext h).map _
  have cen (x : acting B (insert s I)) : X.φ.comp (Subring.inclusion le) x ∈ Subring.centralizer (ψ '' B) := by
    rintro _ ⟨b, m, rfl⟩; exact cm (mem_acting.1 x.2 s (.inl rfl) b m)
  let c := (X.φ.comp (Subring.inclusion le)).codRestrict _ cen
  let Z (u t) := if u = s then Y.Z t else Y.sub (X.Z u t)
  have old {u} (m : u ∈ I) (t) : Z u t = Y.sub (X.Z u t) := ite_eq_right (ne_of_mem_of_not_mem m n)
  have new (t) : Z s t = Y.Z t := ite_eq_left rfl
  have weak {P} (h : Stable (range ψ) P) : Stable (ψ '' B) P := h.mono (image_subset_range ..)
  have off {x : acting B I} (o : Lies (range (slot s))ᶜ x.1) (y) : Commute (ψ y) (X.φ x) :=
    cm ((lies_range ..).apart o disjoint_compl_right).commute
  have st {u} (m : u ∈ I) (t) : Stable (range ψ) (X.Z u t) := forall_mem_range.2 fun y =>
    X.stable t _ m ((lies_range ..).mono (by simp [range_subset_iff, slot_apply]; grind))
  have lat {P Q} (p : Stable (ψ '' B) P) (q : Stable (ψ '' B) Q) : Y.sub P ⊓ Y.sub Q = Y.sub (P ⊓ Q) ∧ Y.sub P ⊔ Y.sub Q = Y.sub (P ⊔ Q) := by
    simpa [Induces, Module.End.one_eq_id] using Y.exact 1 p q
  have same {S} {A : Test (Symbols B) J} (o : A.Once I S) : Stable (ψ '' B) (A.sub X.φ X.Z) ∧ A.sub (Y.op.comp c) Z = Y.sub (A.sub X.φ X.Z) := by
    induction o with
    | @ran _ x =>
      have := (Y.exact (c ⟨_, x.mem _⟩) .top .bot).2
      have k := Stable.top.map (cen ⟨_, x.mem _⟩)
      simp only [Y.sub_top, Y.sub_bot, sup_bot_eq, Submodule.map_top] at this k; exact ⟨k, this⟩
    | @ker _ x =>
      have := (Y.exact (c ⟨_, x.mem _⟩) .top .bot).1
      simp only [Y.sub_top, Y.sub_bot, top_inf_eq] at this; exact ⟨Stable.bot.comap (cen ⟨_, x.mem _⟩), this⟩
    | slot a => exact ⟨weak (st a _), old a _⟩
    | inf _ _ _ _ _ a b => exact ⟨a.1.inf b.1, congr($(a.2) ⊓ $(b.2)).trans (lat a.1 b.1).1⟩
    | sup _ _ _ _ _ a b => exact ⟨a.1.sup b.1, congr($(a.2) ⊔ $(b.2)).trans (lat a.1 b.1).2⟩
  have all {S} {A : Test (Symbols B) J} (o : A.Once I S) (n : s ∉ S) : Stable (range ψ) (A.sub X.φ X.Z) := by
    induction o with
    | @ran _ x o => simpa using Stable.top.map (forall_mem_range.2 fun y => (off (x := ⟨_, x.mem I⟩) (off_slot o n) y).eq)
    | @ker _ x o => exact Stable.bot.comap (forall_mem_range.2 (off (x := ⟨_, x.mem I⟩) (off_slot o n)))
    | slot a => exact st a _
    | inf _ _ _ p q a b => exact (a (n <| p ·)).inf (b (n <| q ·))
    | sup _ _ _ p q a b => exact (a (n <| p ·)).sup (b (n <| q ·))
  obtain ⟨v, hv⟩ : ∃ v : Test (Symbols B) J → Y.next.Sub, ∀ A, A.sub (Y.op.comp c) Z = v A := ⟨_, fun _ => rfl⟩
  have vi (A C) : v (.inf A C) = v A ⊓ v C := by simp only [← hv]; rfl
  have vs (A C) : v (.sup A C) = v A ⊔ v C := by simp only [← hv]; rfl
  have v₁ : v (.ran 1) = ⊤ := (hv _).symm.trans ((congrArg LinearMap.range (Y.op.comp c).map_one).trans LinearMap.range_id)
  have r {S} {A : Test (Symbols B) J} (o : A.Once I S) : Y.next.rel (v A) = A.prob (‖val ·‖) z := by rw [← hv, (same o).2, Y.rel_sub (same o).1, X.rel_sub o]
  refine ⟨Y.next, Y.op.comp c, Z, ?_, fun {S A} o => ?_, ?_⟩
  · rintro u t x (rfl | m) o
    · rw [new]; exact Y.stable t (c x) (off (x := Subring.inclusion le x) o)
    · have := (Y.exact (c x) (weak (st m t)) (weak (st m t))).1
      rw [inf_eq_left.2 (show X.Z u t ≤ (X.Z u t).comap (c x).1 from X.stable t (Subring.inclusion le x) m o)] at this
      rw [old m]; exact inf_eq_left.1 this
  swap
  · rintro u y a b e d f x (rfl | m) w k h
    · simp only [new]
      refine Y.rule (X.φ.comp ((moveHom f).codRestrict _ (m₂ w))) (c x) (fun x o => congrArg X.φ (Subtype.ext ?_))
        (fun x y h => cm (h.commute w u)) h (congrArg X.φ (Subtype.ext k))
      exact (one_smul 𝔖 _).symm.trans (smul_move o w.1)
    · have ⟨p, q⟩ := X.rule (Subring.inclusion le x) m w k h
      simp only [old m, ← p, ← q]; exact Y.exact (c x) (weak (st m _)) (weak (st m _))
  let Free (S : Set Site) (A : Test (Symbols B) J) := ∀ ⦃T C⦄, Test.Once I T C → Disjoint S T →
    Y.next.rel (v A ⊓ v C) = A.prob (‖val ·‖) z * C.prob (‖val ·‖) z
  have one {S A} (h : Free S A) : Y.next.rel (v A) = A.prob (‖val ·‖) z := by simpa [v₁] using h (.ran (S := ∅) lies_one) (by simp)
  have base {S A} (o : Test.Once I S A) : Free S A := fun T C k d => vi .. ▸ r (o.inf k d le_sup_left le_sup_right)
  have pair {S T U A A'} (h : Free S A) (o : Test.Once I T A') (d : Disjoint S T) (p : S ⊆ U) (q : T ⊆ U) : Free U (.inf A A') ∧ Free U (.sup A A') := by
    refine ⟨fun T' C k e => ?_, fun T' C k e => ?_⟩
    · simpa [vi, inf_assoc, mul_assoc] using h (o.inf k (e.mono_left q) le_sup_left le_sup_right) (d.sup_right (e.mono_left p))
    have o' := o.sup k (e.mono_left q) le_sup_left le_sup_right
    have a := Y.next.rel_sup_add_inf (v A) (v A')
    have b := Y.next.rel_sup_add_inf (v A) (v (.sup A' C))
    have f := Y.next.rel_sup_add_inf (v A ⊔ v A') (v C)
    rw [h o d, one h, r o] at a
    rw [h o' (d.sup_right (e.mono_left p)), one h, r o', vs, ← sup_assoc] at b
    rw [r k] at f
    simp only [vs, Test.prob] at b ⊢; linear_combination f + a - b
  rw [hv]; apply one (S := S)
  induction o with
  | ran o => exact base (.ran o)
  | ker o => exact base (.ker o)
  | @slot S u t a b =>
    obtain rfl | a := a; swap; exact base (.slot a b)
    intro T C k d
    rw [← hv, ← hv, (same k).2, ← X.rel_sub k]; exact congr(Y.next.rel ($(new t) ⊓ _)).trans (Y.free t (all k (disjoint_left.1 d b)))
  | @inf S T U A A' o o' d p q a b =>
    by_cases m : s ∈ S
    · exact (pair a (o'.erase (disjoint_left.1 d m)) d p q).1
    · simpa only [Free, vi, Test.prob, inf_comm (v A') (v A), mul_comm (A'.prob _ z)] using (pair b (o.erase m) d.symm q p).1
  | @sup S T U A A' o o' d p q a b =>
    by_cases m : s ∈ S
    · exact (pair a (o'.erase (disjoint_left.1 d m)) d p q).2
    · simpa only [Free, vs, Test.prob, sup_comm (v A') (v A), mul_comm (A'.prob _ z), add_comm (A'.prob _ z)] using (pair b (o.erase m) d.symm q p).2

theorem State.all [Algebra ℚ K] (step : ∀ W ψ, Step B O z Rel W ψ) (I : Finset Site) : Nonempty (State B O z Rel I) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using start
  | insert s I n h => simpa using h.some.next n step

end Grand.Lift
