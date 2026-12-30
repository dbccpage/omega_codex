import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.CarriedCochains
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open ArtinSoluble.Z.K
variable {k G G' W W' M M' N N' : Type} [CommRing k] [Group G] [Group G'] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']

def opt {α : Type} (A B : Set W → α) (S : Set (Option W)) : α := if none ∈ S then B (some ⁻¹' S) else A (some ⁻¹' S)

@[simp] theorem opt_image {α : Type} (A B : Set W → α) (S) : opt A B (some '' S) = A S := by
  simp [opt, (Option.some_injective W).preimage_image]

@[simp] theorem opt_insert {α : Type} (A B : Set W → α) (S) : opt A B (insert none S) = B (some ⁻¹' S) := by
  simp [opt, Set.preimage]

omit [Group G] in
theorem exists_list {π : W' → W} {s : List (G × W)} (h : lab s ⊆ .range π) : ∃ t, List.map (Prod.map id π) t = s := by
  rw [← Set.mem_range, Set.range_list_map]
  exact fun x m => (h (snd_mem_labels m)).elim fun w e => ⟨(x.1, w), Prod.ext rfl e⟩

theorem link {A B : Set W → Submodule k N} (mo : Monotone B) {z : List (G × Option W) → N} (mem : ∀ s, z s ∈ opt A B (lab s)) (cl : cob z = 0)
    {b : List (G × W) → N} (hb : ∀ s, b s ∈ B (lab s)) (e : ∀ s, z ((1, none) :: List.map (Prod.map id some) s) - cob b s ∈ A (lab s)) :
    ∃ w, (∀ s, w s ∈ opt A B (lab s)) ∧ cob w = z := by
  have inj : Injective (List.map (Prod.map (@id G) (@some W))) := (injective_id.prodMap (Option.some_injective W)).list_map
  refine ⟨(fun s => z ((1, none) :: s)) - cob (extend (List.map (Prod.map id some)) b 0), fun s => ?_, ?_⟩
  · by_cases h : none ∈ lab s
    · rw [opt, if_pos h]
      refine sub_mem (by simpa using mem ((1, none) :: s)) (cob_mem fun t l _ => mo (Set.preimage_mono (labels_mono l)) ?_)
      by_cases h : ∃ r, List.map (Prod.map id some) r = t
      · obtain ⟨r, rfl⟩ := h
        rw [inj.extend_apply, labels_map_prodMap, (Option.some_injective W).preimage_image]; exact hb r
      · rw [extend_apply' _ _ _ h]; exact zero_mem _
    · obtain ⟨t, rfl⟩ := exists_list (π := some) (s := s) fun x m => Option.ne_none_iff_exists.1 fun e => h (e ▸ m)
      simpa only [Pi.sub_apply, cob_map, inj.extend_apply, labels_map_prodMap, opt_image] using e t
  · rw [cob_sub', cob_cob', sub_zero]
    exact funext fun s => (sub_eq_zero.1 (cob_cons.symm.trans (congrFun cl (_ :: s)))).symm

variable (G) in
def Cech (A B : Set W → Submodule k N) : Prop := ∀ z : List (G × W) → N, (∀ s, z s ∈ B (lab s)) → (∀ s, cob z s ∈ A (lab s)) →
  ∃ b, (∀ s, b s ∈ B (lab s)) ∧ ∀ s, z s - cob b s ∈ A (lab s)

theorem cob_link {z : List (G × Option W) → N} (cl : cob z = 0) (x) (s : List (G × W)) :
    cob (fun s => z (x :: s.map (Prod.map id some))) s = z (s.map (Prod.map id some)) :=
  ((sub_eq_zero.1 (cob_cons.symm.trans (congrFun cl (x :: _)))).trans (cob_map _ _ _)).symm

theorem Cech.of_exactAt {A B : Set W → Submodule k N} (h : ∀ r, ExactAt (fun s : List (G × W) => (B (lab s) : Set N)) (fun s => A (lab s)) r) :
    Cech G A B := fun z m cl => by
  choose b hb e using fun r => h r z (fun s _ => m s) fun s _ => cl s
  refine ⟨fun s => b (s.length + 1) s, fun s => hb _ s rfl, fun s => ?_⟩
  rw [cob_congr (c' := b s.length) fun t _ l => by rw [l]]; exact e _ s rfl

theorem Cech.cone {A B : Set W → Submodule k N} (h : Cech G A B) (mo : Monotone B) : Cech G ⊥ (opt A B) := fun z m cl => by
  replace cl : cob z = 0 := funext cl
  obtain ⟨b, hb, e⟩ := h (fun s => z ((1, none) :: s.map (Prod.map id some)))
    (fun s => by simpa [labels_map_prodMap, (Option.some_injective W).preimage_image] using m ((1, none) :: s.map (Prod.map id some)))
    fun s => by simpa [cob_link cl, labels_map_prodMap] using m (s.map (Prod.map id some))
  obtain ⟨w, mw, rfl⟩ := link mo m cl hb e
  exact ⟨w, mw, by simp⟩

def pull (q : G' → G) (π : W' → W) (a : M' → M) (b : N →+ N') : (List (G × W) → M → N) →+ List (G' × W') → M' → N' :=
  .mk' (fun c s m => b (c (s.map (Prod.map q π)) (a m))) fun _ _ => by ext; simp

theorem pull_apply (q : G' → G) (π : W' → W) (a : M' → M) (b : N →+ N') (c s m) : pull q π a b c s m = b (c (s.map (Prod.map q π)) (a m)) := rfl

theorem cob_pull (q : G' → G) (π : W' → W) (a : M' → M) (b : N →+ N') (c) : cob (pull q π a b c) = pull q π a b (cob c) := by
  ext; simp only [pull_apply, cob_apply]; rw [cob_map, map_cob]

namespace CarrierData
variable (X : CarrierData k G W M N) (X' : CarrierData k G' W' M' N') (A : Subgroup G)

structure Central : Prop where
  comm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a
  triv : ∀ a ∈ A, X.act a = 1

def Good (S : Set W) (m : M) : Prop := ∃ (n : ℕ) (u : Fin n → A) (β : Fin n → N →+ N),
  (∀ i, ∀ y ∈ X.car S, β i y ∈ X.car S ∧ ∀ a ∈ A, β i (X.σ a y) = X.σ a (β i y)) ∧
    ∀ f : M →+ N, (∀ x, f x ∈ X.car S) → ∑ i, β i (X.σ (u i) (f (X.ρ (u i).1⁻¹ m)) - f m) = f m

structure Hom (q : G' →* G) (π : W' → W) (a : M' →+ M) (b : N →+ N') : Prop where
  act : ∀ γ w, π (X'.act γ w) = X.act (q γ) (π w)
  ρ : ∀ γ m, a (X'.ρ γ m) = X.ρ (q γ) (a m)
  σ : ∀ γ, ∀ y ∈ X.car (.range π), b (X.σ (q γ) y) = X'.σ γ (b y)
  car : ∀ S, ∀ y ∈ X.car (π '' S), b y ∈ X'.car S

structure IsCarriedQuasiIso (Y : CarrierData k G W' M' N) (π : W' → W) (a : M' →+ M) : Prop extends X.Hom Y (.id G) π a (.id N) where
  surj : ∀ y, Y.Tot ⊤ y → cob y = 0 → ∃ z b, X.Tot ⊤ z ∧ cob z = 0 ∧ Y.Tot ⊤ b ∧ pull id π a (.id N) z = y - cob b
  inj : ∀ z b, X.Tot ⊤ z → cob z = 0 → Y.Tot ⊤ b → pull id π a (.id N) z = cob b → ∃ c, X.Tot ⊤ c ∧ z = cob c

variable {X X' A} {D D' : Set W → AddSubgroup M} {z : List (G × W) → M → N} {u : G}

theorem Hom.mv {q π a b} (h : X.Hom X' q π a b) (γ) (s : List (G' × W')) :
    (s.map (X'.mv γ)).map (Prod.map q π) = (s.map (Prod.map q π)).map (X.mv (q γ)) := by
  simp [CarrierData.mv, h.act]

theorem Hom.tot {q π a b} (h : X.Hom X' q π a b) (t : X.Tot ⊤ z) : X'.Tot ⊤ (pull q π a b z) where
  nil := by simp [pull_apply, t.nil]
  add := by simp [pull_apply, t.add]
  mem s m := h.car _ _ (labels_map_prodMap q π s ▸ t.mem _ _)
  eqv γ _ s m := by
    rw [pull_apply, h.mv, h.ρ, t.inv]
    exact h.σ _ _ (X.mono (by rw [labels_map_prodMap]; exact Set.image_subset_range _ _) (t.mem _ _))

theorem Central.exists_prism (ce : X.Central A) (hu : u ∈ A) (t : X.Tot A z) (an : Antitone D) (an' : Antitone D') (a : z ∈ ann D) (cl : cob z ∈ ann D') :
    ∃ b, X.Tot A b ∧ b ∈ ann D ∧ ∀ s, ∀ m ∈ D' (lab s), cob (b · m) s = X.σ u (z s (X.ρ u⁻¹ m)) - z s m := by
  have le {s t : List (G × W)} (h : ∀ i ∈ t, ∃ x ∈ s, i = id x ∨ i = X.mv u x) : lab t ⊆ lab s := labels_subset_iff.2 fun i m => by
    obtain ⟨x, mx, rfl | rfl⟩ := h i m <;> simpa [ce.triv u hu] using snd_mem_labels mx
  refine ⟨fun s m => prism id (X.mv u) (z · m) s, ⟨fun _ => rfl, fun s m n => ?_, fun s m => prism_mem fun r h _ => X.mono (le h) (t.mem r m),
    fun γ g s m => ?_⟩, fun s m k => prism_zero fun r h _ => a r m (an (le h) k), fun s m k => ?_⟩
  · rw [← sub_eq_iff_eq_add, ← prism_sub]; simp [t.add]
  · rw [prism_nat (e := id) (e' := X.mv u) (g := X.mv γ) (by simp) (by simp [ce.comm u hu γ g]), map_prism]; simp only [t.eqv γ g]
  · rw [cob_prism, prism_zero fun r h _ => (cob_apply _ _ _).symm.trans (cl r m (an' (le h) k)), ← t.eqv u hu]; simp

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) M]
include p

theorem Central.ex_of_good (ce : X.Central A) (st : X.Stab A D) (st' : X.Stab A D') (l : D ≤ D')
    (h : ∀ S, D' S ≤ D S ⊔ .closure {m | m ∈ D' S ∧ X.Good A S m}) : X.IsRelativelyExact A D D' := .zorn p st l fun D₁ s₁ l₁ l₂ ex => by
  have stab {D} (st : X.Stab A D) {a} (ha : a ∈ A) {S m} (h : m ∈ D S) : X.ρ a m ∈ D S := by simpa [ce.triv a ha] using st.map a ha S m h
  obtain ⟨S, nl, mi⟩ := exists_minimal_of_wellFoundedLT _ ex
  obtain ⟨m₀, ⟨d₀, n, u, β, hβ, q₀⟩, n₀⟩ := Set.not_subset.1 fun k => nl ((h S).trans (sup_le (l₁ _) ((AddSubgroup.closure_le _).2 k)))
  let Q : AddSubgroup M := D' S ⊓ .ofSub {m | ∀ f : M →+ N, (∀ x, f x ∈ X.car S) → ∑ i, β i (X.σ (u i) (f (X.ρ (u i).1⁻¹ m)) - f m) = f m} ⟨_, q₀⟩
    fun x a y b f k => by
      have a := a f k; have b := b f k
      simp only [← sub_eq_add_neg, map_sub, Finset.sum_sub_distrib] at a b ⊢
      linear_combination (norm := abel) a - b
  have Qs {a m} (ha : a ∈ A) (h : m ∈ Q) : X.ρ a m ∈ Q := ⟨stab st' ha h.1, fun f k => by
    have (i : Fin n) : X.ρ (u i).1⁻¹ (X.ρ a m) = X.ρ a (X.ρ (u i).1⁻¹ m) := by simpa using congrArg (X.ρ · m) (ce.comm _ (inv_mem (u i).2) a ha)
    simp only [this]; exact h.2 (f.comp (X.ρ a).toAddMonoidHom) fun _ => k _⟩
  let D₂ (T : Set W) := D₁ T ⊔ ⨆ _ : T ⊆ S, Q
  have l₃ : D₂ ≤ D' := fun T => sup_le (l₂ T) (iSup_le fun l => inf_le_left.trans (st'.anti l))
  have s₂ : X.Stab A D₂ := ⟨fun T U l => sup_le_sup (s₁.anti l) (iSup_const_mono l.trans), fun a ha T => by
    simp only [ce.triv a ha, Equiv.Perm.coe_one, Set.image_id]
    exact show D₂ T ≤ (D₂ T).comap (X.ρ a).toAddMonoidHom from sup_le (fun m h => AddSubgroup.mem_sup_left (stab s₁ ha h))
      (iSup_le fun l m h => AddSubgroup.mem_sup_right (AddSubgroup.mem_iSup_of_mem l (Qs ha h)))⟩
  have di {T m} (h : m ∈ D₂ T) : m ∈ D₁ T ∨ T = S := or_iff_not_imp_right.2 fun ne => by
    refine (sup_le le_rfl (iSup_le fun l => inf_le_left.trans ((st'.anti l).trans ?_)) : D₂ T ≤ D₁ T) h
    obtain ⟨T, rfl⟩ := (S.finite_toSet.subset l).exists_finset_coe
    exact by_contra fun n => ne (l.antisymm (mi n l))
  refine ⟨D₂, s₂, ⟨fun _ => le_sup_left, fun l => n₀ (l _ (AddSubgroup.mem_sup_right (AddSubgroup.mem_iSup_of_mem subset_rfl ⟨d₀, q₀⟩)))⟩, l₃, fun z t a cl => ?_⟩
  choose b tb ab eb using fun i => ce.exists_prism (u i).2 t s₁.anti s₂.anti a cl
  refine IsCo.solve p (c := fun s m => ∑ i, β i (b i s m)) ⟨by simp [(tb _).nil], by simp [(tb _).add, Finset.sum_add_distrib], fun s m h => ?_,
    fun γ g s m h => ?_⟩ s₂ (fun _ => le_sup_left) (fun s m h => by simp [ab _ s m h]) fun s m h => ?_
  · obtain h | e := di h
    exacts [by simp [ab _ s m h], sum_mem fun i _ => e ▸ (hβ i _ (e ▸ (tb i).mem s m)).1]
  · simp only [(tb _).eqv γ g, map_sum]
    obtain h | e := di h
    exacts [by simp [ab _ s m h], Finset.sum_congr rfl fun i _ => (hβ i _ (e ▸ (tb i).mem s m)).2 γ g]
  · simp only [Pi.sub_apply, cob_apply, cob_sum, ← map_cob, eb _ s m h, sub_eq_zero]
    obtain h | e := di h
    · simp [a s m h, a s _ (stab s₁ (inv_mem (u _).2) h)]
    obtain ⟨x, hx, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 h
    simp only [map_add, t.add, a s x hx, a s _ (stab s₁ (inv_mem (u _).2) hx), zero_add]
    exact ((iSup_const_le (a := Q) hy).2 (t.hom s) (e ▸ t.mem s)).symm

theorem Central.ex_of_bijective {B B' : AddSubgroup M} (ce : X.Central A) (hu : u ∈ A) (tr : ∀ y, X.σ u⁻¹ y = y) (l : B ≤ B')
    (st : ∀ a ∈ A, ∀ m ∈ B, X.ρ a m ∈ B) (st' : ∀ a ∈ A, ∀ m ∈ B', X.ρ a m ∈ B') (inj : ∀ m ∈ B', X.ρ u m - m ∈ B → m ∈ B)
    (su : ∀ m ∈ B', ∃ x ∈ B', X.ρ u x - x - m ∈ B) : X.IsRelativelyExact A (fun _ => B) fun _ => B' := fun z t a cl => by
  obtain ⟨b, tb, ab, eb⟩ := ce.exists_prism (inv_mem hu) t antitone_const antitone_const a cl
  choose! f fm fe using su
  have eq (s) {m x} (h : m ∈ B') (k : x ∈ B') (e : X.ρ u x - x - m ∈ B) : b s (f m) = b s x := by
    rw [← sub_eq_zero, ← tb.map_sub]
    refine ab s _ (inj _ (sub_mem (fm m h) k) ?_)
    convert sub_mem (fe m h) e using 1; rw [map_sub]; abel
  refine IsCo.solve p (c := fun s m => b s (f m)) ⟨fun _ => tb.nil _, fun s m h n k => ?_, fun _ _ _ => tb.mem _ _, fun γ g s m h => ?_⟩
    ⟨antitone_const, fun a h _ => st' a h⟩ (fun _ => l) (fun s m h => (eq s (l h) (zero_mem _) (by simpa using h)).trans (tb.map_zero s)) fun s m h => ?_
  · rw [← tb.add]
    refine eq s (add_mem h k) (add_mem (fm m h) (fm n k)) ?_
    convert add_mem (fe m h) (fe n k) using 1; rw [map_add]; abel
  · rw [← tb.eqv γ g]
    have : X.ρ u (X.ρ γ (f m)) = X.ρ γ (X.ρ u (f m)) := by simpa using congrArg (X.ρ · (f m)) (ce.comm u hu γ g)
    exact eq _ (st' γ g m h) (st' γ g _ (fm m h)) (by simpa [this] using st γ g _ (fe m h))
  · have := a s _ (fe m h)
    rw [t.map_sub, t.map_sub, sub_eq_zero] at this
    simp [cob_apply, eb s _ (fm m h), tr, this]

def reach (π : W' → W) (B : AddSubgroup M) (S : Set W) : AddSubgroup M := if S ⊆ .range π then B else ⊥

omit p [Fact p.Prime] [Module (ZMod p) M] in
theorem mem_reach {π : W' → W} {B : AddSubgroup M} {S m} : m ∈ reach π B S ↔ m = 0 ∨ S ⊆ .range π ∧ m ∈ B := by
  unfold reach; split_ifs <;> simp +contextual [*]

theorem ex_of_cech [Module (ZMod p) N] {X : CarrierData k G (Option W) M N} {C B : Set W → Submodule k N} (e : X.car = opt C B) (h : Cech G ⊥ B) :
    X.IsRelativelyExact ⊥ (reach some ⊤) ⊤ := fun z t a cl => by
  have mo : Monotone B := fun S T l => by
    simpa [e, (Option.some_injective W).preimage_image] using X.mono (Set.insert_subset_insert (a := none) (Set.image_mono (f := some) l))
  obtain ⟨f, hf, -⟩ := exists_choice p (fun (m : M) (b : List (G × Option W) → N) => (∀ s, b s ∈ opt ⊥ B (lab s)) ∧ ∀ s, z s m = cob b s)
    (by simp [t.map_zero]) fun _ _ _ _ h k => ⟨fun s => sub_mem (h.1 s) (k.1 s), by simp [t.map_sub, h.2, k.2, cob_sub']⟩
  replace hf (m) := (h.cone mo (z · m) (fun s => by
    by_cases n : none ∈ lab s
    · simpa [e, opt, n] using t.mem s m
    · simpa [opt, n] using a s m (mem_reach.2 (.inr ⟨fun x m => Option.ne_none_iff_exists.1 fun e => n (e ▸ m), trivial⟩)))
    fun s => (cob_apply _ _ _).symm.trans (cl s m trivial)).elim fun b h => hf m b ⟨h.1, fun s => sub_eq_zero.1 (h.2 s)⟩
  have ze (m s) (n : none ∉ lab s) : f m s = 0 := by simpa [opt, n] using (hf m).1 s
  refine ⟨fun s m => f m s, ⟨fun m => ze m _ (by simp), by simp, fun s m => ?_, by simp⟩, fun s m h => ?_, fun s m _ => by simp [cob_apply, (hf m).2]⟩
  · by_cases n : none ∈ lab s
    exacts [by simpa [e, opt, n] using (hf m).1 s, ze m s n ▸ zero_mem _]
  · obtain rfl | h := mem_reach.1 h
    exacts [by simp, ze m s fun n => by simpa using h.1 n]

variable {Y : CarrierData k G W' M' N} {π : W' → W} {a : M' →+ M}

theorem Hom.quasiIso_restriction_of_injective [Module (ZMod p) N] [A.Normal] (h : X.Hom Y (.id G) π a (.id N)) (iπ : Injective π) (ia : Injective a)
    (car : ∀ S : Set W', S.Nonempty → Y.car S ≤ X.car (π '' S)) (ex : X.Stab A (reach π a.range) → X.IsRelativelyExact A (reach π a.range) ⊤) :
    X.IsCarriedQuasiIso Y π a ∧ ∀ y, Y.Tot ⊤ y → cob y = 0 → ∃ z, X.Tot ⊤ z ∧ cob z = 0 ∧ pull id π a (.id N) z = y := by
  have st (A) : X.Stab A (reach π a.range) := ⟨fun S T l m k => mem_reach.2 ((mem_reach.1 k).imp_right (.imp_left (subset_trans l))), fun γ _ S m k => by
    obtain rfl | ⟨l, m, rfl⟩ := mem_reach.1 k
    exacts [by simp, mem_reach.2 (.inr ⟨by rintro _ ⟨_, k, rfl⟩; obtain ⟨w, rfl⟩ := l k; exact ⟨_, h.act γ w⟩, _, h.ρ γ m⟩)]⟩
  replace ex := (ex (st A)).top p (st _) .top
  have re (s : List (G × W')) : reach π a.range (lab (s.map (Prod.map id π))) = a.range := if_pos (by rw [labels_map_prodMap]; exact Set.image_subset_range _ _)
  have k1 {c : List (G × W) → M → N} (k : c ∈ ann (reach π a.range)) : pull id π a (.id N) c = 0 := funext₂ fun s m => k _ _ (by rw [re]; exact ⟨m, rfl⟩)
  have k2 {c} (t : X.Tot ⊤ c) (e : pull id π a (.id N) c = 0) : c ∈ ann (reach π a.range) := fun s m k => by
    obtain rfl | ⟨l, m, rfl⟩ := mem_reach.1 k
    exacts [t.map_zero s, (exists_list l).elim fun s k => k ▸ congrFun₂ e s m]
  have su {y} (t : Y.Tot ⊤ y) : ∃ c, X.Tot ⊤ c ∧ pull id π a (.id N) c = y := by
    let c (s : List (G × W)) (m : M) := y (invFun (List.map (Prod.map id π)) s) (invFun a m)
    have li := leftInverse_invFun ((@injective_id G).prodMap iπ).list_map
    have hc (s m) : c (List.map (Prod.map id π) s) (a m) = y s m := congrArg₂ y (li s) (leftInverse_invFun ia m)
    have c0 (s) : c s 0 = 0 := by simp only [c]; rw [← a.map_zero, leftInverse_invFun ia 0, t.map_zero]
    have mem (s m) : y s m ∈ X.car (π '' lab s) := by cases s; exacts [by simp [t.nil], car _ (by simp) (t.mem _ m)]
    have co : X.IsCo ⊤ (reach π a.range) c := by
      refine ⟨fun m => (congrArg (y · _) (li [])).trans (t.nil _), fun s m k => ?_, fun s m k => ?_, fun γ _ s m k => ?_⟩ <;>
        (obtain rfl | ⟨l, m, rfl⟩ := mem_reach.1 k; simp [c0]; obtain ⟨s, rfl⟩ := exists_list l)
      · rw [re]; rintro _ ⟨n, rfl⟩; simp only [← map_add, hc, t.add]
      · rw [hc, labels_map_prodMap]; exact mem s m
      · rw [hc, show X.σ γ (y s m) = Y.σ γ (y s m) from h.σ γ _ (X.mono (Set.image_subset_range _ _) (mem s m)), ← t.inv, ← hc]; exact (congrArg₂ c (h.mv γ s) (h.ρ γ m)).symm
    obtain ⟨b, t, e⟩ := co.extend p (st _)
    exact ⟨b, t, (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (k1 e))).trans (funext₂ hc)⟩
  have main (y) (ty : Y.Tot ⊤ y) (cl : cob y = 0) : ∃ z, X.Tot ⊤ z ∧ cob z = 0 ∧ pull id π a (.id N) z = y := by
    obtain ⟨c, t, rfl⟩ := su ty
    obtain ⟨b, tb, ab, e⟩ := ex _ t.d (k2 t.d (by rwa [← cob_pull])) (by simp)
    exact ⟨_, t.sub tb, by rwa [cob_sub', ← ann_top], by rw [map_sub, k1 ab, sub_zero]⟩
  refine ⟨⟨h, fun y t cl => (main y t cl).imp fun z h => ⟨0, h.1, h.2.1, .zero, by simpa using h.2.2⟩, fun z b t cl ty e => ?_⟩, main⟩
  obtain ⟨b, tb, rfl⟩ := su ty
  obtain ⟨c, t, -, e⟩ := ex.step t (ann_top.2 cl) tb (k2 (t.sub tb.d) (by rw [map_sub, e, cob_pull, sub_self]))
  exact ⟨c, t, sub_eq_zero.1 (ann_top.1 e)⟩

omit p [Fact p.Prime] [Module (ZMod p) M] in
theorem Hom.quasiIso_of_surjective_of_exact {Y : CarrierData k G W M' N} {D : Set W → AddSubgroup M'} (h : X.Hom Y (.id G) id a (.id N)) (su : Surjective a)
    (hD : ∀ S, D S = ⊤ ∧ X.car S = ⊥ ∨ D S = a.ker ∧ Y.car S ≤ X.car S) (ex : Y.IsRelativelyExact ⊤ ⊥ D) : X.IsCarriedQuasiIso Y id a := by
  have ap (c : List (G × W) → M → N) (s m) : pull id id a (.id N) c s m = c s (a m) := by simp [pull_apply]
  have inj : Injective (pull (@id G) (@id W) a (.id N)) := fun c b e => funext₂ fun s => su.forall.2 fun m => by rw [← ap c, e, ap]
  have key {y} (t : Y.Tot ⊤ y) (k : y ∈ ann D) : ∃ c, X.Tot ⊤ c ∧ pull id id a (.id N) c = y := by
    have hc (s m) : y s (surjInv su (a m)) = y s m := by
      rw [← sub_eq_zero, ← t.map_sub]
      exact k _ _ (by obtain e | e := hD (lab s) <;> simp [e.1, surjInv_eq])
    have mem (s m) : y s m ∈ X.car (lab s) := (hD (lab s)).elim (fun e => by simp [k s m (by simp [e.1])]) (·.2 (t.mem s m))
    refine ⟨fun s m => y s (surjInv su m), ⟨fun _ => t.nil _, fun s => su.forall₂.2 fun m n => by simp only [← map_add, hc, t.add],
      fun _ _ => mem _ _, fun γ _ s => su.forall.2 fun m => ?_⟩, funext₂ fun s m => by rw [ap, hc]⟩
    rw [show X.ρ γ (a m) = _ from (h.ρ γ m).symm, hc, hc, show X.mv γ = Y.mv γ from funext fun x => Prod.ext rfl (h.act γ x.2).symm, t.inv]
    exact (h.σ γ _ (X.mono (by simp) (mem s m))).symm
  refine ⟨h, fun y t cl => ?_, fun z b t cl tb e => ?_⟩
  · obtain ⟨b, tb, -, e⟩ := ex y t t.ann_bot (cl ▸ zero_mem _)
    obtain ⟨c, t, e⟩ := key (t.sub tb.d) e
    exact ⟨c, b, t, inj (by simp [← cob_pull, e, cob_sub', cl]), tb, e⟩
  · obtain ⟨w, tw, -, k⟩ := ex b tb tb.ann_bot fun s m k => by
      rw [← e, ap]
      obtain e | e := hD (lab s)
      exacts [e.2.le (t.mem _ _), by rw [show a m = 0 from e.1.le k, t.map_zero]]
    obtain ⟨c, t, k⟩ := key (tb.sub tw.d) k
    exact ⟨c, t, inj (by simp [← cob_pull, e, k, cob_sub'])⟩

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂.CarrierData
