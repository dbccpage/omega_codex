import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.ConstantCoefficients
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Function Module
namespace ArtinAllFields.Cx.FlagStrata
open Ch Sys Lc
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K))
  (δ : Fin N → (Af K)ˣ →* Rˣ) (Z₀ Z Y : Set (CoordSubspace K N) → Set (GA K N))

scoped instance (priority := high) : MulAction (GeneralLinearOver K N) (Set (CoordSubspace K N)) where
  smul γ l := CoordSubspace.move γ '' l
  one_smul l := show _ '' l = l by simp
  mul_smul γ δ l := show _ '' l = _ '' (_ '' l) by simp [Set.image_image, Submodule.map_comp]

structure Fam : Prop where
  cl : ∀ l, IsClosedStableSet p S (Z l)
  anti : Antitone Z
  eqv : ∀ (γ : GeneralLinearOver K N) l, ∀ a ∈ Z (γ • l), (X.emb γ)⁻¹ * a ∈ Z l

def pair : OrdinaryCoefficientSystem N K R R :=
  ⟨(· • ·), fun γ f a => f ((X.emb γ)⁻¹ * a), fun s => X.ps R S δ ⊓ vanish R R (Z₀ {F | Shares s F}), fun s => vanish R R (Z {F | Shares s F})⟩

def al (J : Set ℕ) (A : Set (Pos K)) (l : Set (CoordSubspace K N)) : Set (GA K N) := {a | ∀ F ∈ l, finrank K F ∈ J → X.Allows A F a}

structure Sees (J : Set ℕ) : Prop where
  only : ∀ l, Z₀ {F ∈ l | finrank K F ∈ J} ⊆ Z₀ l
  all : ∀ l, ∀ a ∉ Z₀ l, ∀ j ∈ J, ∃ F ∈ l, finrank K F = j

def ideal (I : Pos K) : Ideal R := .span {r | ∃ u : Kˣ, IsSUnit S (princ u) ∧ r = ∏ i, (δ i (part {v ∈ S | i.1 ∈ I v} (princ u)) : R) - 1}

variable {X S δ Z₀ Z Y} {A₀ A : Set (Pos K)} {J : Set ℕ} {r c : R} {I : Pos K} {k : ℕ}

theorem Fam.inf (a : Fam X S Z) (b : Fam X S Y) : Fam X S (Z ⊓ Y) :=
  ⟨fun l => ⟨(a.cl l).1.inter (b.cl l).1, fun x m h => And.imp ((a.cl l).2 x · h) ((b.cl l).2 x · h) m⟩, a.anti.inf b.anti, fun γ l x => And.imp (a.eqv γ l x) (b.eqv γ l x)⟩

theorem Fam.sup (a : Fam X S Z) (b : Fam X S Y) : Fam X S (Z ⊔ Y) :=
  ⟨fun l => ⟨(a.cl l).1.union (b.cl l).1, fun x m h => Or.imp ((a.cl l).2 x · h) ((b.cl l).2 x · h) m⟩, a.anti.sup b.anti, fun γ l x => Or.imp (a.eqv γ l x) (b.eqv γ l x)⟩

theorem valid_pair (a : Fam X S Z₀) (b : Fam X S Z) : (pair X S δ Z₀ Z).Valid := by
  have v : (X.ord S δ ∅ R).Valid := X.valid_sys
  have le {t s : List (SubspaceFlagVertex K N)} (h : t ⊆ s) : {F | Shares s F} ≤ {F | Shares t F} := fun _ m _ k => m _ (h k)
  have mv (γ : GeneralLinearOver K N) (s : List (SubspaceFlagVertex K N)) : γ • {F | Shares s F} ≤ {F | Shares (s.map (γ • ·)) F} :=
    Set.image_subset_iff.2 fun F h => List.forall_mem_map.2 fun v m => ⟨F, h v m, rfl⟩
  exact ⟨v.act_one, v.act_mul, v.free, v.lin, v.ρ_one, v.ρ_mul, fun _ _ _ h _ m => ⟨m.1, fun x k => m.2 x (a.anti (le h) k)⟩,
    fun _ _ _ h _ m x k => m x (b.anti (le h) k), fun γ s f m => ⟨v.sub_act γ s f m.1, fun x k => m.2 _ (a.eqv γ _ x (a.anti (mv γ s) k))⟩,
    fun γ s _ m x k => m _ (b.eqv γ _ x (b.anti (mv γ s) k))⟩

theorem strata_sees_condition : Sees (al (N := N) X {k} A) {k} :=
  ⟨fun _ _ h F m e => h F ⟨m, e⟩ e, fun _ _ n _ e => by_contra fun h => n fun F m f => (h ⟨F, m, Eq.trans f (Eq.symm e)⟩).elim⟩

variable (h : IsChar p S δ)
include h

theorem strata_family_of_isSupp (J) (hA : X.IsSupp S A) : Fam X S (al (N := N) X J A) := by
  refine ⟨fun l => ⟨?_, fun a m b F x y => (m F x y).imp_right (.imp_right ((cl_pos X h.lev.finite hA F).2 a · b))⟩, fun _ _ le _ m F k => m F (le k),
    fun γ l a m F x y => (m _ ⟨F, x, rfl⟩ (by rwa [finrank_move])).imp (fun e => ?_) (.imp (fun e => ?_) fun e => ?_)⟩
  · simp only [al, Set.setOf_forall]
    exact isClosed_biInter fun F _ => isClosed_iInter fun _ => X.isClosed_allows h.lev.finite hA F
  · rw [← Submodule.finrank_eq_zero, ← finrank_move γ, e, finrank_bot]
  · exact Submodule.eq_top_of_finrank_eq (by rw [← finrank_move γ, e, finrank_top])
  · rwa [← X.pos_move γ, mul_inv_cancel_left]

theorem three (a : Fam X S Z₀) (b : Fam X S Z) (y : Fam X S Y) (hc : c ∈ ann (pair X S δ (Z₀ ⊔ Y) Z)) :
    (r ∈ ann (pair X S δ Z₀ (Z ⊓ Y)) → r * c ∈ ann (pair X S δ Z₀ Z)) ∧ (r ∈ ann (pair X S δ Z₀ Z) → r * c ∈ ann (pair X S δ Z₀ (Z ⊓ Y))) := by
  have map {Z₀ Z Y₀ Y} (a : Y₀ ≤ Z₀) (b : Y ≤ Z) : (pair X S δ Z₀ Z).IsMap (pair X S δ Y₀ Y) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => .of_comb fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ m => by rw [List.map_id]; exact ⟨m.1, fun x k => m.2 x (a _ k)⟩,
      fun _ _ _ _ m => by rw [List.map_id]; exact fun x k => m x (b _ k)⟩
  have i := map (le_sup_left : _ ≤ Z₀ ⊔ Y) (le_refl Z)
  have q := map (le_refl Z₀) (inf_le_left : Z ⊓ Y ≤ _)
  have u := valid_pair (δ := δ) (a.sup y) b
  have v := valid_pair (δ := δ) a b
  have w := valid_pair (δ := δ) a (b.inf y)
  have := w.projective fun _ _ => proj_stalk X h _ _
  refine mul_mem_ann_of_isSES ⟨(i.isHom u v).comm, (q.isHom v w).comm, inj i u v fun _ _ _ => id, surj q fun _ _ f m => ⟨f, m, rfl⟩,
    fun x => ⟨fun z => LinearMap.mem_range.1 (Submodule.span_le.2 ?_ ((q.ker v w).le z)), ?_⟩, v.isDifferentialGraded₂.dd⟩ hc
  · rintro _ ⟨s, f, m, z, rfl⟩
    obtain ⟨g, k, z, e⟩ := ((BorelIwasawa.mem_ps X).1 m.1).split BorelIwasawa.tower ((a.sup y).cl {F | Shares s F}).1 (b.cl {F | Shares s F}).1 ((a.sup y).cl _).2 (b.cl _).2
      fun x o k => Or.elim o (m.2 x) fun o => z x ⟨k, o⟩
    exact of_range i m fun _ => ⟨g, ⟨(BorelIwasawa.mem_ps X).2 k, z⟩, fun x k => sub_eq_zero.2 (e x k)⟩
  · rintro ⟨x, rfl⟩
    refine Sys.Ch.ind' (by simp) (fun s n f m => ?_) (by simp +contextual) x
    rw [i.map_of m, q.map_of (i.sub s n f m), List.map_id, List.map_id]
    exact of_null fun x k => m.2 x (.inr k.2)

theorem base (a : Fam X S Z₀) (b : Fam X S Z) (se : Sees Z₀ J) (only : ∀ l, Z {F ∈ l | finrank K F ∈ J} ⊆ Z l)
    (str : ∀ l, ∀ x ∈ Z l \ Z₀ l, ∃ F ∈ l, finrank K F = k ∧ ∀ v ∈ S, X.pos F x v = I v) : ideal S δ I ≤ ann (pair X S δ Z₀ Z) := by
  have := BorelIwasawa.isClosed_stb_coe (p := p) (N := N) (S := S)
  obtain ⟨lab, e⟩ : ∃ lab : SubspaceFlagVertex K N →[GeneralLinearOver K N] Set (CoordSubspace K N), ∀ v F, F ∈ lab v ↔ F ∈ v.fl ∧ finrank K F ∈ J :=
    ⟨⟨fun v => {F ∈ v.fl | finrank K F ∈ J}, fun γ v => Set.ext fun F => ⟨by rintro ⟨⟨F, m, rfl⟩, k⟩; exact ⟨F, ⟨m, finrank_move γ F ▸ k⟩, rfl⟩,
      by rintro ⟨F, ⟨m, k⟩, rfl⟩; exact ⟨⟨F, m, rfl⟩, by rwa [finrank_move]⟩⟩⟩, fun _ _ => .rfl⟩
  have uniq {v : SubspaceFlagVertex K N} {F E} (a : F ∈ v.fl) (b : E ∈ v.fl) (e : finrank K F = finrank K E) : F = E :=
    (v.chain.total a b).elim (Submodule.eq_of_le_of_finrank_eq · e) fun l => (Submodule.eq_of_le_of_finrank_eq l e.symm).symm
  have v := valid_pair (δ := δ) a b
  refine Ideal.span_le.2 ?_
  rintro _ ⟨u, hu, rfl⟩
  refine shapiro v lab rfl (fun i s n => ?_) fun l => ?_
  · obtain ⟨x, n⟩ : ∃ x, x ∉ Z₀ {F | Shares (i :: s) F} := not_forall.1 fun h => n (eq_bot_iff.2 fun f m => funext fun x => m.2 x (h x))
    have {j j'} (m : j ∈ i :: s) (m' : j' ∈ i :: s) : lab j ⊆ lab j' := fun F k => by
      rw [e] at k ⊢
      obtain ⟨E, sh, d⟩ := se.all _ x n _ k.2
      exact ⟨uniq (sh j m) k.1 d ▸ sh j' m', k.2⟩
    exact fun j m => (this m List.mem_cons_self).antisymm (this List.mem_cons_self m)
  have down {Z} (b : Fam X S Z) (only : ∀ l, Z {F ∈ l | finrank K F ∈ J} ⊆ Z l) : ∃ Y : Set (GA K N ⧸ BorelIwasawa.standardFlagStabilizer p N S), IsClosed Y ∧
      Stable Y (X.emb.comp (MulAction.stabilizer (GeneralLinearOver K N) l).subtype) ∧ Z l = QuotientGroup.mk ⁻¹' Y ∧
      ∀ t : List {i // lab i = l}, t ≠ [] → Z {F | Shares (t.map Subtype.val) F} = QuotientGroup.mk ⁻¹' Y := by
    obtain ⟨Y, c, y⟩ := (b.cl l).down
    have st (γ : MulAction.stabilizer (GeneralLinearOver K N) l) (x : GA K N) (m : ↑x ∈ Y) : ↑((X.emb γ.1)⁻¹ * x) ∈ Y := y.ge (b.eqv γ l x (b.anti (Eq.le γ.2) (y.le m)))
    refine ⟨Y, c, fun γ x => ⟨fun m => by simpa using st γ⁻¹ _ m, st γ x⟩, y.symm, fun t n => .trans ?_ y.symm⟩
    obtain ⟨i, m⟩ := t.exists_mem_of_ne_nil n
    exact le_antisymm (b.anti fun F k => List.forall_mem_map.2 fun j _ => ((e _ _).1 (j.2.ge k)).1)
      (le_trans (b.anti fun F k => i.2.le ((e _ _).2 ⟨k.1 _ (List.mem_map_of_mem m), k.2⟩)) (only _))
  obtain ⟨Y₀, c₀, s₀, e₀, t₀⟩ := down a se.only
  obtain ⟨Y, c, s, e₁, t₁⟩ := down b only
  have sub (t) (n : t ≠ []) : (at' (pair X S δ Z₀ Z) lab l).sub t = X.ps R S δ ⊓ vanish R R (QuotientGroup.mk ⁻¹' Y₀) := by rw [← t₀ t n]; rfl
  have null (t) (n : t ≠ []) : (at' (pair X S δ Z₀ Z) lab l).null t = vanish R R (QuotientGroup.mk ⁻¹' Y) := by rw [← t₁ t n]; rfl
  by_cases ne : (∃ i, lab i = l) ∧ ∃ x : GA K N, ↑x ∈ Y \ Y₀; swap
  · refine mem_of_null fun t n => ?_
    rw [sub t n, null t n]
    exact fun f m x k => m.2 x (by_contra fun z => ne ⟨⟨_, (t.head n).2⟩, x, k, z⟩)
  obtain ⟨⟨i, hi⟩, x, hx⟩ := ne
  have fl {F} (m : F ∈ l) := ((e _ _).1 (hi.ge m)).1
  replace str := str l
  rw [e₀, e₁] at str
  obtain ⟨F, m, d, -⟩ := str x hx
  have w := valid_at v lab l rfl
  have ker (f : GA K N → R) : cut Y f = 0 ↔ f ∈ vanish R R (QuotientGroup.mk ⁻¹' Y) := by simp [funext_iff]
  refine ann_le (f := cut Y) ?_ w (Frame.valid ⟨BorelIwasawa.tower, BorelIwasawa.chi_smooth X h, fun _ => BorelIwasawa.mem_ps X, c₀, c⟩ w.free s₀ s)
    (fun t n f z => (null t n).ge ((ker f).1 z)) (fun t n f k => by rwa [sub t n])
    (const (F := F) (Γ := MulAction.stabilizer (GeneralLinearOver K N) l) X (fun γ (g : CoordSubspace.move γ '' l = l) => uniq (fl (g.le ⟨F, m, rfl⟩)) (fl m) (finrank_move ..))
      (fun γ g => (Set.image_congr fun E k => g E (i.chain.total (fl k) (fl m))).trans (Set.image_id l)) h w.free c₀ c s₀ s (fun y k => ?_) hx hu)
  · exact ⟨fun _ _ => rfl, fun _ _ => .of_comb (by simp), fun γ _ _ f _ => funext fun x => by simp only [cs, id, cut_apply, s γ x]; rfl,
      fun t n f k => ⟨f, (sub t n).le k, rfl⟩, fun t n f _ z => (ker f).2 ((null t n).le z)⟩
  · obtain ⟨E, k, d', e⟩ := str y k
    rwa [uniq (fl m) (fl k) (d.trans d'.symm)]

theorem stratum (hA : X.IsSupp S A) (hr : r ∈ ideal S δ I) (n : ℕ) (a : Fam X S Z₀) (se : Sees Z₀ J) (m : k ∈ J)
    (str : ∀ l, ∀ x ∈ al X {k} A l \ Z₀ l, ∃ F ∈ l, finrank K F = k ∧ ∀ v ∈ S, X.pos F x v = I v) :
    r ^ 2 ^ n ∈ ann (pair X S δ Z₀ (al X (insert k (.Iio n)) A)) := by
  induction n generalizing Z₀ J with
  | zero => simpa using base h a (strata_family_of_isSupp h {k} hA) se (fun _ _ h F k e => h F ⟨k, Set.mem_of_eq_of_mem e m⟩ e) str hr
  | succ n ih =>
    have y := strata_family_of_isSupp h {n} hA
    rw [pow_succ, pow_mul, sq, show al (N := N) X (insert k (.Iio (n + 1))) A = al X (insert k (.Iio n)) A ⊓ al X {n} A by
      ext; simp only [al, Pi.inf_apply, Set.inf_eq_inter, Set.mem_inter_iff, Set.mem_setOf, Set.mem_insert_iff, Set.mem_Iio, Nat.lt_add_one_iff_lt_or_eq,
        Set.mem_singleton_iff, or_imp, forall_and, and_assoc]]
    refine (three h a (strata_family_of_isSupp h _ hA) y (ih (J := insert n J) (a.sup y) ⟨fun l x => ?_, fun l x o j k => ?_⟩ (.inr m)
      fun l x k => str l x ⟨k.1, mt .inl k.2⟩)).2 (ih a se m str)
    · exact Or.imp (fun k => se.only l (a.anti (by exact fun _ => And.imp_right .inr) k)) fun k F m e => k F ⟨m, .inl e⟩ e
    · exact Or.elim k ((strata_sees_condition (X := X) (A := A)).all l x (mt .inr o) j) (se.all l x (mt .inl o) j)

variable (X N) in
def occurs : Set (Pos K) := {I | ∃ (F : CoordSubspace K N) (a : _), F ≠ ⊥ ∧ F ≠ ⊤ ∧ X.pos F a = I}

variable (S N) in
def code (I : Pos K) (z : S × Fin N) : Bool := z.2.1 ∈ I z.1

theorem main (h₀ : X.IsSupp S A₀) (C : Finset (S × Fin N → Bool)) (hA : X.IsSupp S A)
    (hr : ∀ I ∈ (A \ A₀) ∩ occurs N X, code N S I ∈ C ∧ r ∈ ideal S δ I) : (r ^ 2 ^ (N + 1)) ^ C.card ∈ ann (pair X S δ (al X .univ A₀) (al X .univ A)) := by
  have := h.lev.finite.to_subtype
  have ok (A) (F : CoordSubspace K N) (a) : X.Allows A F a ↔ F ≠ ⊥ → F ≠ ⊤ → X.pos F a ∈ A := by simp only [Side.Allows, or_iff_not_imp_left]
  induction C using Finset.eraseInduction generalizing A with | _ C ih
  by_cases ne : ∃ I, I ∈ (A \ A₀) ∩ occurs N X; swap
  · exact mem_of_null fun s _ f m x k => m.2 x fun F a b => (ok ..).2 fun c d => by_contra fun n => ne ⟨_, ⟨(ok ..).1 (k F a b) c d, n⟩, F, x, c, d, rfl⟩
  obtain ⟨I, m, min⟩ := exists_minimalFor_of_wellFoundedLT _ (fun I => code N S '' {I' ∈ occurs N X | X.Spec S I' I}) ne
  have rf : X.Spec S I I := spec_of_eq X fun _ _ => rfl
  have dec : ∀ {I I'}, I ∈ occurs N X → I' ∈ occurs N X → code N S I = code N S I' → X.Spec S I I' := by
    rintro _ _ ⟨F, a, -, -, rfl⟩ ⟨E, b, -, -, rfl⟩ e
    refine spec_of_eq X fun v m => Finset.ext fun i => ?_
    by_cases l : i < N
    exacts [by simpa [code] using congrFun e (⟨v, m⟩, ⟨i, l⟩), by simp [EndAndLeviPositions.mem_pos, l]]
  obtain ⟨k, hk⟩ : ∃ k, ∀ (F : CoordSubspace K N) a, X.Spec S (X.pos F a) I → finrank K F = k :=
    let ⟨v, m⟩ := EpsilonCharacter.wild_nonempty p K
    ⟨_, fun F a s => (X.card_pos F a).symm.trans (s v (h.lev.wild m)).1⟩
  have y := strata_family_of_isSupp h {k} (isSupp_not X I)
  rw [← Finset.card_erase_add_one (hr I m).1, pow_succ]
  refine (three h (strata_family_of_isSupp h _ h₀) (strata_family_of_isSupp h _ hA) y ?_).1 ?_
  · rw [sup_eq_right.2 (by exact fun l x a F b _ => (a F b trivial).imp_right (.imp_right fun k s => m.1.2 (h₀ _ k _ s))),
      show al (N := N) X .univ A = al X (insert k (.Iio (N + 1))) A from funext fun l => Set.ext fun x =>
        ⟨fun h F m _ => h F m trivial, fun h F m _ => h F m (.inr (Nat.lt_succ_of_le (by simpa using F.finrank_le)))⟩]
    refine stratum h hA (hr I m).2 _ y strata_sees_condition rfl fun l x o => by_contra fun n => o.2 fun F a b => (ok ..).2 fun c d s => n ⟨F, a, b, eq_of_spec X s ?_⟩
    obtain ⟨_, t, e⟩ := min ⟨⟨(ok ..).1 (o.1 F a b) c d, fun k => m.1.2 (h₀ _ k _ s)⟩, F, x, c, d, rfl⟩
      (Set.image_mono fun _ => And.imp_right (EndAndLeviPositions.spec_trans · s)) ⟨I, ⟨m.2, rf⟩, rfl⟩
    exact EndAndLeviPositions.spec_trans (dec m.2 t.1 e.symm) t.2
  · rw [show al (N := N) X .univ A ⊓ al X {k} {I' | ¬ X.Spec S I' I} = al X .univ (A ∩ {I' | ¬ X.Spec S I' I}) by
      ext l x; simp only [Pi.inf_apply, al, ok]
      exact ⟨fun h F a b c d => ⟨h.1 F a b c d, fun s => h.2 F a (hk F x s) c d s⟩, fun h => ⟨fun F a b c d => (h F a b c d).1, fun F a _ c d => (h F a trivial c d).2⟩⟩]
    exact ih _ (hr I m).1 (fun _ a _ s => ⟨hA _ a.1 _ s, isSupp_not X I _ a.2 _ s⟩) fun I' a =>
      (hr I' ⟨⟨a.1.1.1, a.1.2⟩, a.2⟩).imp_left (Finset.mem_erase_of_ne_of_mem fun e => a.1.1.2 (dec a.2 m.2 e))

variable {W : Type} [AddCommGroup W] [Module R W]

theorem to_rel (m : r ∈ ann (pair X S δ (al X .univ A₀) (al X .univ A))) : r ∈ ann (X.rel (X.ps W S δ) A₀ A) := by
  obtain ⟨H, k⟩ : r ∈ ann (X.rel (X.ps R S δ) A₀ A) := by simp only [pair, al, Set.mem_univ, forall_const] at m; exact m
  obtain ⟨E, e⟩ := X.exists_tensor_rel (W := W) (A₀ := A₀) (A := A) h
  have c (w) : ∀ x, d (E (w ⊗ₜ x)) = E (w ⊗ₜ d x) := Sys.Ch.ind (fun s f m => by
    rw [e w s f m, X.valid_rel.d_of m, X.valid_rel.d_of ⟨BorelIwasawa.smul_mem_ps X m.1 w, fun a k => smul_eq_zero_of_left (m.2 a k) w⟩]
    refine .trans (ArtinSoluble.Z.K.cob_congr fun t l _ => ?_) (ArtinSoluble.Z.K.map_cob (E.toLinearMap ∘ₗ TensorProduct.mk R W _ w) _ s).symm
    by_cases n : t = []; simp [n]; exact (e w t f (X.valid_rel.sub_anti n l m)).symm) fun _ _ a b => by simp only [map_add, TensorProduct.tmul_add, a, b]
  refine ⟨E.conj (LinearMap.lTensor W H), E.surjective.forall.2 fun x => x.inductionOn (fun w x => ?_) fun _ _ a b => by
    simp only [map_add, smul_add, a, b]; abel⟩
  simpa [c, TensorProduct.tmul_add] using congrArg (fun x => E (w ⊗ₜ x)) (k x)

theorem centre : ideal S δ (fun _ => .range N) ≤ ann (X.ord S δ A W) := Ideal.span_le.2 <| by
  rintro _ ⟨u, hu, rfl⟩
  have v : (X.ord S δ A W).Valid := X.valid_sys
  obtain ⟨m, e⟩ := diag_mem X (fun _ => .univ) δ h.lev hu
  have w := wt_cell X (fun _ => .univ) δ h.lev (fun _ => ⟨.univ, rfl, by simp⟩) hu
  rw [show cellDet X S (fun _ : Fin N => .univ) (princ u) = 1 by simp [cellDet, cellCoordinatePlaces], inv_one, map_one, mul_one, ← e, Set.inter_univ] at w
  simp only [Finset.mem_range, Fin.is_lt, and_true, Set.setOf_mem_eq, ← Units.coe_prod]
  generalize ∏ i, δ i _ = c at w
  obtain ⟨z, hz⟩ : ∃ z : GeneralLinearOver K N, z.1 = u.1 • 1 := ⟨Units.map (algebraMap K _).toMonoidHom u, Algebra.algebraMap_eq_smul_one _⟩
  have rz : rat z = Cx.diag fun _ => part (.univ : Set (Pl K)) (princ u) := Units.ext <| Matrix.ext fun i j => by
    show algebraMap K _ (z.1 i j) = _
    by_cases e : i = j <;> simp [hz, val_diag, e, princ]
  have cen (a : GA K N) : Commute (rat z) a := Units.ext (by rw [rz]; exact Matrix.scalar_commute _ (fun _ => .all _ _) a.1)
  have act {f} (k : f ∈ X.ps W S δ) : (X.ord S δ A W).ρ z f = c.1 • f := funext fun a => by
    have := ((BorelIwasawa.mem_ps X).1 k).eqv a ⟨_, m⟩⁻¹
    rw [map_inv, inv_eq_of_mul_eq_one_right w] at this
    refine .trans (congrArg f ?_) this
    simpa only [X.nat_nat, Side.emb, MonoidHom.comp_apply, rz, Subgroup.coe_inv] using ((cen (X.nat a)).map X.nat).inv_left.eq
  have mv (F) : CoordSubspace.move z F = F := Submodule.eq_of_le_of_finrank_eq
    (Submodule.map_le_iff_le_comap.2 fun x m => by simpa [hz] using F.smul_mem u.1 m) (finrank_move ..)
  have sh {s : List (SubspaceFlagVertex K N)} {F} (h : Shares s F) : Shares (s.map (z • ·)) F := List.forall_mem_map.2 fun v m => ⟨F, h v m, mv F⟩
  have i : (X.ord S δ A W).IsMap (X.ord S δ A W) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => .of_comb fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => id, fun _ _ _ _ m => by rwa [List.map_id]⟩
  have j : (X.ord S δ A W).IsMap (X.ord S δ A W) id (z • ·) id :=
    ⟨fun γ x => show z • γ • x = γ • z • x by rw [smul_smul, smul_smul, show z * γ = γ * z from Units.ext (by simp [hz])], i.lin, i.eqv, i.sub,
      fun _ _ _ _ m a k => m a fun F s => k F (sh s)⟩
  obtain ⟨H, -, k⟩ := i.prism j v v fun s _ f m => ⟨m, fun m a k => m a fun F s => k F (List.forall_mem_append.2 ⟨by rwa [List.map_id], sh s⟩)⟩
  refine ⟨c.1 • H, Sys.Ch.ind (fun s f m => ?_) fun x y a b => by simp only [smul_add, map_add, a, b]; abel⟩
  rw [LinearMap.smul_apply, LinearMap.smul_apply, d_smul, ← smul_add, ← k, i.map_of m, j.map_of m, List.map_id, id, smul_sub,
    ← ((isCo_of _).lin (s.map (z • ·))).smul _ _ m, ← act m, sub_smul, one_smul]
  exact congrArg _ (v.of_act z m).symm

end ArtinAllFields.Cx.FlagStrata
