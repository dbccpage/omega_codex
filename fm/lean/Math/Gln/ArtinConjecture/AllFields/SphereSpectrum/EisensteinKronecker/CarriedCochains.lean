import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Equivariant
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open ArtinSoluble.Z.K

structure CarrierData (k G W M N : Type) [CommRing k] [Group G] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] where
  act : G →* Equiv.Perm W
  ρ : Representation k G M
  σ : Representation k G N
  car : Set W → Submodule k N
  map_mem : ∀ γ {S T}, Set.MapsTo (act γ) S T → ∀ y ∈ car S, σ γ y ∈ car T

variable {k G G' W W' M N : Type}

def lab (s : List (G × W)) : Set W := {w | ∃ x ∈ s, x.2 = w}

theorem labels_subset_iff {s : List (G × W)} {S} : lab s ⊆ S ↔ ∀ x ∈ s, x.2 ∈ S := Set.image_subset_iff (s := {x | x ∈ s})
theorem snd_mem_labels {s : List (G × W)} {x} (h : x ∈ s) : x.2 ∈ lab s := ⟨x, h, rfl⟩
theorem labels_mono {s t : List (G × W)} (h : t ⊆ s) : lab t ⊆ lab s := labels_subset_iff.2 fun _ m => snd_mem_labels (h m)
@[simp] theorem labels_nil : lab ([] : List (G × W)) = ∅ := by simp [lab]
@[simp] theorem labels_cons (x) (s : List (G × W)) : lab (x :: s) = insert x.2 (lab s) := by
  ext; simp only [lab, List.exists_mem_cons_iff, Set.mem_insert_iff, Set.mem_setOf_eq, eq_comm]
theorem labels_map_prodMap (q : G → G') (π : W → W') (s : List (G × W)) : lab (s.map (Prod.map q π)) = π '' lab s := by
  induction s <;> simp [*, Set.image_insert_eq]

variable [CommRing k] [Group G] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

theorem prism_nat {V V' U U' : Type} {f f' : V' → V} {e e' : U' → U} {a : U' → V'} {g : U → V} (h : ∀ x, f (a x) = g (e x))
    (h' : ∀ x, f' (a x) = g (e' x)) (c : List V → N) (s) : prism f f' c (List.map a s) = prism e e' (fun t => c (t.map g)) s := by
  induction s generalizing c <;> simp [prism, *, comp_def]

theorem prism_ap {V V' T : Type} (f g : V' → V) (c : List V → T → N) (s m) : prism f g c s m = prism f g (c · m) s :=
  map_prism (Pi.evalAddMonoidHom _ m) f g c s

theorem prism_zero {V V' : Type} {f g : V' → V} {c : List V → N} {s : List V'}
    (h : ∀ t : List V, (∀ i ∈ t, ∃ x ∈ s, i = f x ∨ i = g x) → t.length = s.length + 1 → c t = 0) : prism f g c s = 0 :=
  prism_mem (S := (⊥ : AddSubgroup N)) h

theorem prism_congr {V V' : Type} {f g : V' → V} {c c' : List V → N} {s : List V'}
    (h : ∀ t : List V, (∀ i ∈ t, ∃ x ∈ s, i = f x ∨ i = g x) → t.length = s.length + 1 → c t = c' t) : prism f g c s = prism f g c' s := by
  rw [← sub_eq_zero, ← prism_sub]
  exact prism_zero fun t a b => sub_eq_zero.2 (h t a b)

theorem exists_choice (p : ℕ) [Fact p.Prime] [Module (ZMod p) M] [Module (ZMod p) N] (Q : M → N → Prop) (z : Q 0 0)
    (sub : ∀ a b a' b', Q a b → Q a' b' → Q (a - a') (b - b')) : ∃ f : M →+ N, (∀ a b, Q a b → Q a (f a)) ∧ ∀ a, Q a 0 → f a = 0 := by
  let S : Submodule (ZMod p) (M × N) := AddSubgroup.toZModSubmodule p (.ofSub {x | Q x.1 x.2} ⟨0, z⟩ fun x a y b => by
    rw [← sub_eq_add_neg]; exact sub _ _ _ _ a b)
  let Z := S.comap (.inl _ M N)
  let φ := Z.mkQ ∘ₗ .fst _ M N ∘ₗ S.subtype
  obtain ⟨g, hg⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  obtain ⟨g, rfl⟩ := g.exists_extend
  refine ⟨(LinearMap.snd _ M N ∘ₗ S.subtype ∘ₗ g ∘ₗ Z.mkQ).toAddMonoidHom, fun a b h => ?_, fun a h => ?_⟩
  · have : Z.mkQ (g (Z.mkQ a)).1.1 = Z.mkQ a := congrArg Subtype.val (LinearMap.congr_fun hg ⟨Z.mkQ a, ⟨(a, b), h⟩, rfl⟩)
    have := sub _ _ (_ - a) 0 (g (Z.mkQ a)).2 ((Submodule.Quotient.eq Z).1 this)
    simpa using this
  · simp [(Submodule.Quotient.mk_eq_zero Z (x := a)).2 h]

def ann (D : Set W → AddSubgroup M) : AddSubgroup (List (G × W) → M → N) where
  carrier := {c | ∀ s, ∀ m ∈ D (lab s), c s m = 0}
  zero_mem' := by simp
  add_mem' a b s m h := by simp [a s m h, b s m h]
  neg_mem' a s m h := by simp [a s m h]

theorem cob_sub' {V : Type} (a b : List V → N) : cob (a - b) = cob a - cob b := map_sub cobHom a b
theorem cob_add' {V : Type} (a b : List V → N) : cob (a + b) = cob a + cob b := map_add cobHom a b
@[simp] theorem cob_zero' {V : Type} : cob (0 : List V → N) = 0 := map_zero cobHom
@[simp] theorem cob_cob' {V : Type} (a : List V → N) : cob (cob a) = 0 := funext fun _ => cob_cob

namespace CarrierData
variable (X : CarrierData k G W M N) (A : Subgroup G) (D D' : Set W → AddSubgroup M)

theorem mono {S T} (h : S ⊆ T) : X.car S ≤ X.car T := fun y m => by simpa using X.map_mem 1 (T := T) (by rw [map_one]; exact h) y m

def mv (γ : G) : G × W → G × W := Prod.map (γ * ·) (X.act γ)

@[simp] theorem mv_fst (γ x) : (X.mv γ x).1 = γ * x.1 := rfl
@[simp] theorem mv_snd (γ x) : (X.mv γ x).2 = X.act γ x.2 := rfl
@[simp] theorem mv_one : X.mv 1 = id := by ext <;> simp
@[simp] theorem mv_mv (γ δ x) : X.mv γ (X.mv δ x) = X.mv (γ * δ) x := by ext <;> simp [mul_assoc]
@[simp] theorem mv_comp (γ δ) : X.mv γ ∘ X.mv δ = X.mv (γ * δ) := funext (X.mv_mv γ δ)
theorem labels_map_mv_eq_image (γ s) : lab (List.map (X.mv γ) s) = X.act γ '' lab s := labels_map_prodMap _ _ _

structure IsCo (c : List (G × W) → M → N) : Prop where
  nil : ∀ m, c [] m = 0
  add : ∀ s, ∀ m ∈ D (lab s), ∀ n ∈ D (lab s), c s (m + n) = c s m + c s n
  mem : ∀ s, ∀ m ∈ D (lab s), c s m ∈ X.car (lab s)
  eqv : ∀ γ ∈ A, ∀ s, ∀ m ∈ D (lab s), c (s.map (X.mv γ)) (X.ρ γ m) = X.σ γ (c s m)

structure Tot (c : List (G × W) → M → N) : Prop where
  nil : ∀ m, c [] m = 0
  add : ∀ s m n, c s (m + n) = c s m + c s n
  mem : ∀ s m, c s m ∈ X.car (lab s)
  eqv : ∀ γ ∈ A, ∀ s m, c (List.map (X.mv γ) s) (X.ρ γ m) = X.σ γ (c s m)

structure Stab : Prop where
  anti : Antitone D
  map : ∀ γ ∈ A, ∀ S, ∀ m ∈ D S, X.ρ γ m ∈ D (X.act γ '' S)

def IsRelativelyExact : Prop := ∀ z, X.Tot A z → z ∈ ann D → cob z ∈ ann D' → ∃ b, X.Tot A b ∧ b ∈ ann D ∧ z - cob b ∈ ann D'

variable {X A D D'} {c z b : List (G × W) → M → N} {D₁ : Set W → AddSubgroup M}

def Tot.hom (h : X.Tot A c) (s : List (G × W)) : M →+ N := .mk' (c s) (h.add s)
theorem Tot.map_zero (h : X.Tot A c) (s) : c s 0 = 0 := (h.hom s).map_zero
theorem Tot.map_sub (h : X.Tot A c) (s m n) : c s (m - n) = c s m - c s n := (h.hom s).map_sub m n
theorem Tot.inv (h : X.Tot ⊤ c) (γ s m) : c (List.map (X.mv γ) s) (X.ρ γ m) = X.σ γ (c s m) := h.eqv γ trivial s m
theorem Tot.zero : X.Tot A 0 := by constructor <;> simp
theorem Tot.sub (h : X.Tot A c) (k : X.Tot A b) : X.Tot A (c - b) :=
  ⟨by simp [h.nil, k.nil], by simp [h.add, k.add, add_sub_add_comm], fun s m => sub_mem (h.mem s m) (k.mem s m), by simp +contextual [h.eqv, k.eqv]⟩
theorem Tot.plus (h : X.Tot A c) (k : X.Tot A b) : X.Tot A (c + b) := by simpa using h.sub (zero.sub k)
theorem Tot.d (h : X.Tot A c) : X.Tot A (cob c) where
  nil := by simp
  add := by simp [cob_apply, h.add, cob_add]
  mem s m := by rw [cob_apply]; exact cob_mem fun t l _ => X.mono (labels_mono l) (h.mem t m)
  eqv γ a s m := by simp only [cob_apply]; rw [cob_map, map_cob]; simp only [h.eqv γ a]

omit [Group G] in
theorem cob_ann (a : Antitone D) (h : c ∈ ann D) : cob c ∈ ann D := fun s m k => by
  rw [cob_apply]; exact cob_mem (S := (⊥ : AddSubgroup N)) fun t l _ => h t m (a (labels_mono l) k)

omit [Group G] in
theorem ann_le (l : D ≤ D') (h : c ∈ ann D') : c ∈ ann D := fun s m k => h s m (l _ k)

omit [Group G] in
@[simp] theorem ann_top : c ∈ ann ⊤ ↔ c = 0 := ⟨fun h => funext₂ fun s m => h s m trivial, fun h => h ▸ zero_mem _⟩

theorem Tot.ann_bot (h : X.Tot A c) : c ∈ ann ⊥ := fun s m (e : m = 0) => e ▸ h.map_zero s

theorem Stab.top : X.Stab A ⊤ := ⟨antitone_const, by simp⟩
theorem Stab.bot : X.Stab A ⊥ := ⟨antitone_const, by simp⟩

theorem IsRelativelyExact.of_le (l : D' ≤ D) : X.IsRelativelyExact A D D' := fun z _ h _ => ⟨0, .zero, zero_mem _, by simpa using ann_le l h⟩

theorem IsRelativelyExact.step (h : X.IsRelativelyExact A D D') (hz : X.Tot A z) (cl : cob z ∈ ann D') (hb : X.Tot A b) (e : z - cob b ∈ ann D) :
    ∃ c, X.Tot A c ∧ c - b ∈ ann D ∧ z - cob c ∈ ann D' := by
  obtain ⟨c, t, a, e⟩ := h _ (hz.sub hb.d) e (by simpa [cob_sub'] using cl)
  exact ⟨b + c, hb.plus t, by simpa, by rwa [cob_add', ← sub_sub]⟩

theorem IsRelativelyExact.trans (h : X.IsRelativelyExact A D D₁) (h' : X.IsRelativelyExact A D₁ D') (l : D ≤ D₁) (l' : D₁ ≤ D') : X.IsRelativelyExact A D D' := fun z hz a cl => by
  obtain ⟨b, hb, a, e⟩ := h z hz a (ann_le l' cl)
  obtain ⟨c, hc, a', e⟩ := h'.step hz cl hb e
  exact ⟨c, hc, by simpa using add_mem (ann_le l a') a, e⟩

variable (p : ℕ) [Fact p.Prime]
include p

theorem IsCo.extend [Module (ZMod p) M] (h : X.IsCo A D c) (st : X.Stab A D) : ∃ b, X.Tot A b ∧ b - c ∈ ann D := by
  have (S : Set W) : ∃ r : M →+ M, (∀ m, r m ∈ D S) ∧ ∀ m ∈ D S, r m = m := by
    obtain ⟨g, e⟩ := (LinearMap.id (R := ZMod p) (M := AddSubgroup.toZModSubmodule p (D S))).exists_extend
    exact ⟨(Submodule.subtype _ ∘ₗ g).toAddMonoidHom, fun m => (g m).2, fun m h => congrArg Subtype.val (LinearMap.congr_fun e ⟨m, h⟩)⟩
  choose r rm re using this
  obtain ⟨f, hf⟩ := exists_frame (Γ := A) (I := G) fun γ i h => Subtype.ext (mul_eq_right.1 h)
  let fr (s : List (G × W)) : A := f ((s.map Prod.fst).headD 1)
  let R (s : List (G × W)) (m : M) := X.ρ (fr s) (r (lab (s.map (X.mv (fr s).1⁻¹))) (X.ρ (fr s).1⁻¹ m))
  have Rm (s m) : R s m ∈ D (lab s) := by
    have := st.map _ (fr s).2 _ _ (rm (lab (s.map (X.mv (fr s).1⁻¹))) (X.ρ (fr s).1⁻¹ m))
    rw [← labels_map_mv_eq_image] at this; simpa using this
  refine ⟨fun s m => c s (R s m), ⟨fun _ => h.nil _, fun s m n => ?_, fun s m => h.mem _ _ (Rm s m), fun γ a s m => ?_⟩, fun s m a => ?_⟩
  · rw [← h.add _ _ (Rm s m) _ (Rm s n)]; simp [R]
  · obtain rfl | ne := eq_or_ne s []
    · simp [h.nil]
    have : fr (s.map (X.mv γ)) = ⟨γ, a⟩ * fr s := by
      obtain ⟨x, s, rfl⟩ := List.exists_cons_of_ne_nil ne
      exact hf ⟨γ, a⟩ _
    rw [← h.eqv γ a s _ (Rm s m)]; simp [R, this]
  · have := re _ _ (st.map _ (inv_mem (fr s).2) _ _ a)
    rw [← labels_map_mv_eq_image] at this; simp [R, this]

theorem IsCo.solve [Module (ZMod p) M] (h : X.IsCo A D' c) (st : X.Stab A D') (l : D ≤ D') (a : c ∈ ann D) (e : z - cob c ∈ ann D') :
    ∃ b, X.Tot A b ∧ b ∈ ann D ∧ z - cob b ∈ ann D' := by
  obtain ⟨b, t, k⟩ := h.extend p st
  exact ⟨b, t, by simpa using add_mem (ann_le l k) a, by simpa [cob_sub'] using sub_mem e (cob_ann st.anti k)⟩

theorem IsRelativelyExact.zorn [Module (ZMod p) M] (st : X.Stab A D) (l : D ≤ D') (h : ∀ D₁, X.Stab A D₁ → D ≤ D₁ → D₁ ≤ D' → (∃ S : Finset W, ¬ D' S ≤ D₁ S) →
    ∃ D₂, X.Stab A D₂ ∧ D₁ < D₂ ∧ D₂ ≤ D' ∧ X.IsRelativelyExact A D₁ D₂) : X.IsRelativelyExact A D D' := fun z hz a cl => by
  let T := {x : (Set W → AddSubgroup M) × (List (G × W) → M → N) //
    X.Stab A x.1 ∧ X.Tot A x.2 ∧ z - cob x.2 ∈ ann x.1 ∧ D ≤ x.1 ∧ x.1 ≤ D' ∧ x.2 ∈ ann D}
  have : Nonempty T := ⟨(D, 0), st, .zero, by simpa, le_rfl, l, zero_mem _⟩
  let r (x y : T) := x.1.1 ≤ y.1.1 ∧ ∀ s, ∀ m ∈ x.1.1 (lab s), y.1.2 s m = x.1.2 s m
  have : Std.Refl r := ⟨fun _ => ⟨le_rfl, fun _ _ _ => rfl⟩⟩
  obtain ⟨⟨⟨D₁, b⟩, s₁, hb, e, l₁, l₂, a⟩, mx⟩ := exists_maximal_of_nonempty_chains_bounded (r := r) (fun C ch ne => by
    have := ne.to_subtype
    have dir (x y : C) : ∃ w : C, r x w ∧ r y w := ch.directedOn.directed_val x y
    let U (S) := ⨆ x : C, x.1.1.1 S
    have hU {S m} : m ∈ U S ↔ ∃ x : C, m ∈ x.1.1.1 S :=
      AddSubgroup.mem_iSup_of_directed fun x y => (dir x y).imp fun _ h => ⟨h.1.1 S, h.2.1 S⟩
    have le (x : C) : x.1.1.1 ≤ U := fun S m h => hU.2 ⟨x, h⟩
    have : ∀ s m, ∃ y, ∀ x : C, m ∈ x.1.1.1 (lab s) ∨ s = [] → y = x.1.1.2 s m := fun s m => by
      obtain rfl | ne := eq_or_ne s []
      · exact ⟨0, fun x _ => (x.1.2.2.1.nil m).symm⟩
      by_cases h : ∃ x : C, m ∈ x.1.1.1 (lab s)
      · obtain ⟨x, h⟩ := h
        refine ⟨x.1.1.2 s m, fun y k => ?_⟩
        obtain ⟨w, a, b⟩ := dir x y
        rw [← a.2 s m h, b.2 s m (k.resolve_right ne)]
      · exact ⟨0, fun x k => (h ⟨x, k.resolve_right ne⟩).elim⟩
    choose c hc' using this
    have hc (x : C) {s m} (h) := hc' s m x (.inl h)
    have x₀ : C := Classical.arbitrary _
    have sU : X.Stab A U := ⟨fun S T l => iSup_mono fun x => x.1.2.1.anti l, fun γ a S m h => hU.2 ((hU.1 h).imp fun x => x.1.2.1.map γ a S m)⟩
    have co : X.IsCo A U c := by
      refine ⟨fun m => (hc' _ _ x₀ (.inr rfl)).trans (x₀.1.2.2.1.nil m), fun s m h n k => ?_, fun s m h => ?_, fun γ a s m h => ?_⟩ <;>
        obtain ⟨x, h⟩ := hU.1 h
      · obtain ⟨y, k⟩ := hU.1 k
        obtain ⟨w, a, b⟩ := dir x y
        rw [hc w (a.1 _ h), hc w (b.1 _ k), hc w (add_mem (a.1 _ h) (b.1 _ k)), w.1.2.2.1.add]
      · exact hc x h ▸ x.1.2.2.1.mem s m
      · rw [hc x h, hc x (by rw [labels_map_mv_eq_image]; exact x.1.2.1.map γ a _ m h), x.1.2.2.1.eqv γ a]
    obtain ⟨b, hb, e⟩ := co.extend p sU
    have eq (x : C) (s m h) : b s m = x.1.1.2 s m := (sub_eq_zero.1 (e s m (le x _ h))).trans (hc x h)
    refine ⟨⟨(U, b), sU, hb, fun s m h => ?_, x₀.1.2.2.2.2.1.trans (le _), fun S => iSup_le fun x => x.1.2.2.2.2.2.1 S,
      fun s m h => (eq x₀ s m (x₀.1.2.2.2.2.1 _ h)).trans (x₀.1.2.2.2.2.2.2 s m h)⟩, fun x m => ⟨le ⟨x, m⟩, eq ⟨x, m⟩⟩⟩
    obtain ⟨x, h⟩ := hU.1 h
    have := sub_mem x.1.2.2.2.1 (cob_ann (c := b - x.1.1.2) x.1.2.1.anti fun s m h => sub_eq_zero.2 (eq x s m h))
    simpa [cob_sub'] using this s m h) fun a b => ⟨a.1.trans b.1, fun s m h => (b.2 s m (a.1 _ h)).trans (a.2 s m h)⟩
  refine ⟨b, hb, a, fun s m k => e s m ?_⟩
  by_contra n
  obtain ⟨S, eS⟩ : ∃ S : Finset W, ↑S = lab s := (s.finite_toSet.image _).exists_finset_coe
  obtain ⟨D₂, s₂, lt, l₃, ex⟩ := h D₁ s₁ l₁ l₂ ⟨S, eS ▸ fun h => n (h k)⟩
  obtain ⟨c, hc, a', e⟩ := ex.step hz (ann_le l₃ cl) hb e
  exact lt.not_ge (mx ⟨(D₂, c), s₂, hc, e, l₁.trans lt.le, l₃, by simpa using add_mem (ann_le l₁ a') a⟩
    ⟨lt.le, fun s m h => sub_eq_zero.1 (a' s m h)⟩).1

omit p [Fact p.Prime]

variable (X) in
def conj (γ : G) : (List (G × W) → M → N) →+ List (G × W) → M → N :=
  .mk' (fun c s m => X.σ γ (c (s.map (X.mv γ⁻¹)) (X.ρ γ⁻¹ m))) fun _ _ => by ext; simp

theorem conj_apply (γ s m) : X.conj γ c s m = X.σ γ (c (s.map (X.mv γ⁻¹)) (X.ρ γ⁻¹ m)) := rfl
@[simp] theorem conj_one : X.conj 1 c = c := by ext; simp [conj_apply]
@[simp] theorem conj_conj (γ δ) : X.conj γ (X.conj δ c) = X.conj (γ * δ) c := by ext; simp [conj_apply]
theorem conj_mv (γ s m) : X.conj γ c (List.map (X.mv γ) s) (X.ρ γ m) = X.σ γ (c s m) := by simp [conj_apply]
theorem cob_conj (γ) : cob (X.conj γ c) = X.conj γ (cob c) := by
  ext; simp only [conj_apply, cob_apply]; rw [cob_map, map_cob]
theorem Tot.conj_eq (h : X.Tot A c) {γ} (a : γ ∈ A) : X.conj γ c = c := by ext; simp [conj_apply, h.eqv _ (inv_mem a)]
theorem Stab.conj (st : X.Stab ⊤ D) (γ) (h : c ∈ ann D) : X.conj γ c ∈ ann D := fun s m k => by
  rw [conj_apply, h _ _ (by rw [labels_map_mv_eq_image]; exact st.map _ trivial _ _ k), map_zero]
theorem Tot.conj [n : A.Normal] (h : X.Tot A c) (γ) : X.Tot A (X.conj γ c) where
  nil := by simp [conj_apply, h.nil]
  add := by simp [conj_apply, h.add]
  mem s m := X.map_mem γ (by rw [Set.mapsTo_iff_image_subset, ← labels_map_mv_eq_image]; simp) _ (h.mem _ _)
  eqv a k s m := by
    rw [← conj_mv]
    conv_lhs => rw [← h.conj_eq (n.conj_mem' a k γ)]
    simp [mul_assoc]

def weave {V : Type} (τ : V → (List V → N) →+ List V → N) : List V → (List V → N) →+ N
  | [] => 0
  | x :: s => (Pi.evalAddMonoidHom (fun _ => N) (x :: s) - weave τ s).comp (τ x)

theorem weave_cons {V : Type} (τ : V → (List V → N) →+ List V → N) (x s z) : weave τ (x :: s) z = τ x z (x :: s) - weave τ s (τ x z) := rfl

theorem IsRelativelyExact.top (p : ℕ) [Fact p.Prime] [Module (ZMod p) N] [A.Normal] (h : X.IsRelativelyExact A D D') (st : X.Stab ⊤ D) (st' : X.Stab ⊤ D') : X.IsRelativelyExact ⊤ D D' := by
  let K (z : List (G × W) → M → N) := X.Tot A z ∧ z ∈ ann D
  have K0 : K 0 := ⟨.zero, zero_mem _⟩
  have Ks {a b} (h : K a) (k : K b) : K (a - b) := ⟨h.1.sub k.1, sub_mem h.2 k.2⟩
  have Kc {a} (γ) (h : K a) : K (X.conj γ a) := ⟨h.1.conj γ, st.conj γ h.2⟩
  obtain ⟨f, hf, f0⟩ := exists_choice p (fun z b : List (G × W) → M → N => K b ∧ z - cob b ∈ ann D') ⟨K0, by simp⟩ fun a b a' b' h k =>
    ⟨Ks h.1 k.1, by rw [cob_sub', sub_sub_sub_comm]; exact sub_mem h.2 k.2⟩
  replace f0 (z) (h : z ∈ ann D') := f0 z ⟨K0, by simpa⟩
  obtain ⟨g, g0, hg⟩ : ∃ g : (List (G × W) → M → N) →+ _, (∀ z ∈ ann D', g z = 0) ∧ ∀ z, K z → K (g z) ∧ z - g (cob z) - cob (g z) ∈ ann D' := by
    refine ⟨f.comp (.id _ - f.comp cobHom), fun z h => by simp [f0 z h, f0 _ (cob_ann st'.anti h)], fun z k => ?_⟩
    have a := hf (cob z) z ⟨k, by simp⟩
    obtain ⟨b, t, u, e⟩ := h _ (Ks k a.1).1 (Ks k a.1).2 (by rw [cob_sub']; exact a.2)
    simpa using hf _ b ⟨⟨t, u⟩, e⟩
  let τ (x : G × W) := (X.conj x.1).comp (g.comp (X.conj x.1⁻¹))
  have τK (x) {z} (k : K z) : K (τ x z) := Kc _ (hg _ (Kc _ k)).1
  have τe (x) {z} (k : K z) : z - τ x (cob z) - cob (τ x z) ∈ ann D' := by simpa [τ, cob_conj] using st'.conj x.1 (hg _ (Kc x.1⁻¹ k)).2
  have τc (γ x z) : τ (X.mv γ x) (X.conj γ z) = X.conj γ (τ x z) := by simp [τ]
  have w0 (s z) (h : z ∈ ann D') : weave τ s z = 0 := by cases s <;> simp [weave, τ, g0 _ (st'.conj _ h)]
  clear_value τ
  have sub (x : G × W) (s) := labels_mono (List.subset_cons_self x s)
  have w1 (s) : ∀ z, K z → ∀ m, (∀ n, weave τ s z (m + n) = weave τ s z m + weave τ s z n) ∧ weave τ s z m ∈ X.car (lab s) ∧
      (m ∈ D (lab s) → weave τ s z m = 0) ∧ (∀ γ, weave τ (s.map (X.mv γ)) (X.conj γ z) (X.ρ γ m) = X.σ γ (weave τ s z m)) ∧
      (m ∈ D' (lab s) → cob (weave τ · z m) s + weave τ s (cob z) m = z s m) := by
    induction s with
    | nil => intro z k; simp [weave, k.1.nil]
    | cons x s ih =>
      intro z k m
      have t := τK x k
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih _ t m
      refine ⟨fun n => by simp [weave_cons, i1, t.1.add, add_sub_add_comm], sub_mem (t.1.mem _ _) (X.mono (sub x s) i2),
        fun a => by simp [weave_cons, t.2 _ m a, i3 (st.anti (sub x s) a)], fun γ => ?_, fun a => ?_⟩
      · simp only [List.map_cons, weave_cons, τc, Pi.sub_apply, i4, map_sub, ← conj_mv]
      · have e1 := τe x k _ m a
        have e2 := congrFun (w0 s _ (τe x k)) m
        simp only [Pi.sub_apply, cob_apply, map_sub, Pi.zero_apply] at e1 e2
        simp only [cob_cons, weave_cons, Pi.sub_apply, cob_sub] at e1 ⊢
        linear_combination (norm := abel) i5 (st'.anti (sub x s) a) + e2 - e1
  intro z t a cl
  have w (s) := w1 s z ⟨⟨t.1, t.2, t.3, fun γ _ => t.inv γ⟩, a⟩
  refine ⟨fun s => weave τ s z, ⟨fun _ => rfl, fun s m => (w s m).1, fun s m => (w s m).2.1, fun γ a s m => ?_⟩, fun s m => (w s m).2.2.1, fun s m a => ?_⟩
  · simpa only [t.conj_eq a] using (w s m).2.2.2.1 γ
  · simp [← (w s m).2.2.2.2 a, w0 _ _ cl, cob_apply]

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂.CarrierData
