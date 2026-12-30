import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.KuhnCube
noncomputable section
open scoped Classical
namespace ArtinAllFields.Kron.Lin
open ArtinSoluble.Z.K (cob prism cob_prism cob_cons cob_mem cob_congr cob_sub cob_cob map_cob map_prism prism_mem prism_sub)
open FreeAbelianGroup (of lift)
variable {V L I M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem cob_eq_zero {c : List V → M} {s : List V} (h : ∀ t ⊆ s, t.length + 1 = s.length → c t = 0) : cob c s = 0 :=
  cob_mem (S := (⊥ : AddSubgroup M)) h

theorem exists_rec (Q : List V → N → N → Prop)
    (step : ∀ (s : List V) f, (∀ t : List V, t.length + 1 = s.length → Q t (cob f t) (f t)) → ∃ x, Q s (cob f s) x) :
    ∃ f, ∀ s, Q s (cob f s) (f s) := by
  let F (k : ℕ) : List V → N := k.rec 0 fun _ f s => Classical.epsilon (Q s (cob f s))
  refine ⟨fun s => F (s.length + 1) s, fun s => ?_⟩
  induction hn : s.length using Nat.strong_induction_on generalizing s with | h n ih =>
  have := step s (fun s => F (s.length + 1) s) fun t h => ih _ (by omega) t rfl
  rw [cob_congr (c' := F s.length) fun t _ h => by rw [h]] at this ⊢
  exact Classical.epsilon_spec this

theorem carrier (S : List V → Prop) (C Z : List V → AddSubgroup N) (d : N →+ N) (g : List V → N)
    (mono : ∀ s, S s → ∀ t ⊆ s, S t ∧ C t ≤ C s ∧ Z t ≤ Z s) (nil : g [] ∈ Z []) (hg : ∀ s, S s → g s ∈ C s ∧ d (g s) - cob g s ∈ Z s)
    (ex : ∀ s, S s → s ≠ [] → ∀ x ∈ C s, d x ∈ Z s → ∃ y ∈ C s, x - d y ∈ Z s) :
    ∃ H : List V → N, ∀ s, H s ∈ C s ∧ ((S s → s = []) → H s = 0) ∧ (S s → g s - cob H s - d (H s) ∈ Z s) := by
  refine exists_rec (fun s b x => x ∈ C s ∧ ((S s → s = []) → x = 0) ∧ (S s → g s - b - d x ∈ Z s)) fun s H ih => ?_
  by_cases h : S s → s = []
  · exact ⟨0, zero_mem _, fun _ => rfl, fun k => by simpa [h k]⟩
  obtain ⟨hs, ne⟩ := Classical.not_imp.1 h
  refine (ex s hs ne (g s - cob H s) (sub_mem (hg s hs).1 (cob_mem fun t a b => (mono s hs t a).2.1 (ih t b).1)) ?_).imp
    fun y k => ⟨k.1, fun k => (h k).elim, fun _ => k.2⟩
  have := add_mem (hg s hs).2 (cob_mem (s := s) fun t a b => (mono s hs t a).2.2 ((ih t b).2.2 (mono s hs t a).1))
  simpa [cob_sub, map_cob] using this

abbrev Chain (V : Type) : Type := FreeAbelianGroup (List V)
def bd : Chain V →+ Chain V := lift (cob of)
@[simp] theorem bd_of (s : List V) : bd (of s) = cob of s := by simp [bd]
theorem lift_bd (c : List V → M) (x : Chain V) : lift c (bd x) = lift (cob c) x :=
  DFunLike.congr_fun (show (lift c).comp bd = lift (cob c) by ext; simp [map_cob]) x
theorem lift_bd_eq_zero {c : List V → M} (h : ∀ s, cob c s = 0) (x : Chain V) : lift c (bd x) = 0 :=
  DFunLike.congr_fun (show (lift c).comp bd = 0 by ext; simp [map_cob, h]) x
@[simp] theorem bd_bd (x : Chain V) : bd (bd x) = 0 := lift_bd_eq_zero (fun _ => cob_cob) x

def spanned {α : Type} (f : α → M) (S : α → Prop) : AddSubgroup M := .closure (f '' {a | S a})
section
variable {α : Type} {f : α → M} {S S' : α → Prop} {x : M} {Q : AddSubgroup N}
theorem mem_spanned {a} (h : S a) : f a ∈ spanned f S := AddSubgroup.subset_closure ⟨a, h, rfl⟩
theorem spanned_mono (h : ∀ a, S a → S' a) : spanned f S ≤ spanned f S' := AddSubgroup.closure_mono (Set.image_mono h)
theorem map_spanned (φ : M →+ N) (hx : x ∈ spanned f S) (h : ∀ a, S a → φ (f a) ∈ Q) : φ x ∈ Q :=
  (AddSubgroup.closure_le (Q.comap φ)).2 (Set.image_subset_iff.2 h) hx
theorem kill_spanned (φ : M →+ N) (hx : x ∈ spanned f S) (h : ∀ a, S a → φ (f a) = 0) : φ x = 0 := map_spanned (Q := ⊥) φ hx h
theorem eventually_spanned {𝓕 : Filter I} (φ : I → M →+ N) (hx : x ∈ spanned f S) (h : ∀ a, S a → ∀ᶠ ξ in 𝓕, φ ξ (f a) ∈ Q) :
    ∀ᶠ ξ in 𝓕, φ ξ x ∈ Q := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ m => obtain ⟨a, m, rfl⟩ := m; exact h a m
  | zero => simp
  | add _ _ _ _ a b => filter_upwards [a, b] with ξ a b; rw [map_add]; exact add_mem a b
  | neg _ _ a => simpa using a
end

variable [CompleteLattice L] (ker : I → L)

def kernelCubeValue (c : List L → M) : List I → M
  | [] => c [⊤]
  | ξ :: t => kernelCubeValue (prism (ker ξ ⊓ ·) id c) t

theorem addMonoidHom_map_cube (φ : M →+ N) (c : List L → M) (t) : φ (kernelCubeValue ker c t) = kernelCubeValue ker (fun s => φ (c s)) t := by
  induction t generalizing c with
  | nil => rfl
  | cons ξ t ih => simp only [kernelCubeValue, ih, map_prism]

theorem lattice_cube_sub (c c' : List L → M) (t) : kernelCubeValue ker (fun s => c s - c' s) t = kernelCubeValue ker c t - kernelCubeValue ker c' t := by
  induction t generalizing c c' with
  | nil => rfl
  | cons ξ t ih => simp only [kernelCubeValue, ← ih, ← prism_sub]

theorem lattice_cube_mem_addSubgroup {Q : AddSubgroup M} {c : List L → M} {t : List I}
    (h : ∀ s : List L, s.length = t.length + 1 → (∀ F ∈ s, ⨅ ξ ∈ t, ker ξ ≤ F) → c s ∈ Q) : kernelCubeValue ker c t ∈ Q := by
  induction t generalizing c with
  | nil => exact h _ rfl (by simp)
  | cons ξ t ih =>
    refine ih fun s a b => prism_mem fun r m l => h r (by simp [l, a]) fun F hF => ?_
    have le : ⨅ η ∈ ξ :: t, ker η ≤ ⨅ η ∈ t, ker η := biInf_mono fun _ => List.mem_cons_of_mem _
    obtain ⟨G, hG, rfl | rfl⟩ := m F hF
    exacts [le_inf (iInf₂_le ξ List.mem_cons_self) (le.trans (b _ hG)), le.trans (b _ hG)]

theorem lattice_cube_congr {c c' : List L → M} {t : List I} (h : ∀ s : List L, s.length = t.length + 1 → c s = c' s) : kernelCubeValue ker c t = kernelCubeValue ker c' t := by
  rw [← sub_eq_zero, ← lattice_cube_sub]; exact lattice_cube_mem_addSubgroup (Q := ⊥) ker fun s l _ => sub_eq_zero.2 (h s l)

structure Pos (ker : I → L) where
  core : L → L
  ok : I → Prop
  mono : Monotone core
  le : ∀ F, core F ≤ F
  idem : ∀ F, core (core F) = core F
  proper : ∀ ξ, ok ξ → ker ξ ≠ ⊤
  cone : ∀ W η, core W = W → ok η → W ≤ ker η → ∃ 𝓕 : Filter I, 𝓕.NeBot ∧ (∀ᶠ ξ in 𝓕, ok ξ ∧ W ≤ ker ξ) ∧
    ∀ F, core F = F → W ≤ F → ∀ᶠ ξ in 𝓕, core (ker ξ ⊓ F) = ker ξ ⊓ F

namespace Pos
variable {ker} (p : Pos ker)

def Punct : Prop := p.core ⊤ = ⊤ ∧ ∃ ξ, p.ok ξ
def base (s : List L) : L := p.core (⨅ F ∈ s, F)
def Low (s : List L) : Prop := ∃ ξ, p.ok ξ ∧ ∀ F ∈ s, F ≤ ker ξ
def Null (s : List L) : Prop := p.base s ≠ ⊥ ∨ p.Low s
def Gen (t : List I) : Prop := (∀ ξ ∈ t, p.ok ξ) ∧ ∀ T : Set I, T ⊆ {ξ | ξ ∈ t} → p.core (⨅ ξ ∈ T, ker ξ) = ⨅ ξ ∈ T, ker ξ
def Over (W : L) (t : List I) : Prop := p.Gen t ∧ ∀ ξ ∈ t, W ≤ ker ξ

variable {p} {s s' : List L} {t t' : List I} {W : L}

theorem base_anti (h : s' ⊆ s) : p.base s ≤ p.base s' := p.mono (biInf_mono fun _ m => h m)
theorem base_le {F} (h : F ∈ s) : p.base s ≤ F := (p.le _).trans (iInf₂_le F h)
theorem le_base (g : p.core W = W) (h : ∀ F ∈ s, W ≤ F) : W ≤ p.base s := g.ge.trans (p.mono (le_iInf₂ h))
theorem Low.anti (h : p.Low s) (sub : s' ⊆ s) : p.Low s' := Exists.imp (fun _ h => ⟨h.1, fun F m => h.2 F (sub m)⟩) h
theorem Null.anti (h : p.Null s) (sub : s' ⊆ s) : p.Null s' := Or.imp (ne_bot_of_le_ne_bot · (base_anti sub)) (·.anti sub) h
theorem Gen.anti (h : p.Gen t) (sub : t' ⊆ t) : p.Gen t' := ⟨fun ξ m => h.1 ξ (sub m), fun T k => h.2 T fun _ m => sub (k m)⟩
theorem Gen.good (h : p.Gen t) : p.core (⨅ ξ ∈ t, ker ξ) = ⨅ ξ ∈ t, ker ξ := h.2 _ subset_rfl
theorem Over.mono {W'} (h : p.Over W t) (le : W' ≤ W) : p.Over W' t := ⟨h.1, fun ξ m => le.trans (h.2 ξ m)⟩
theorem Punct.over (h : p.Punct) : p.Over W [] := by simp [Over, Gen, h.1]

theorem exists_cone (g : p.core W = W) (h : ∃ η, p.ok η ∧ W ≤ ker η) :
    ∃ 𝓕 : Filter I, 𝓕.NeBot ∧ ∀ t, p.Over W t → ∀ᶠ ξ in 𝓕, p.Over W (ξ :: t) := by
  obtain ⟨η, h, le⟩ := h
  obtain ⟨𝓕, ne, a, b⟩ := p.cone W η g h le
  refine ⟨𝓕, ne, fun t ht => ?_⟩
  filter_upwards [a, t.finite_toSet.finite_subsets.eventually_all.2 fun T hT => b _ (ht.1.2 T hT) (le_iInf₂ fun ξ m => ht.2 ξ (hT m))]
    with ξ a b
  refine ⟨⟨List.forall_mem_cons.2 ⟨a.1, ht.1.1⟩, fun T hT => ?_⟩, List.forall_mem_cons.2 ⟨a.2, ht.2⟩⟩
  have sub : T \ {ξ} ⊆ {ξ | ξ ∈ t} := fun η m => (List.mem_cons.1 (hT m.1)).resolve_left m.2
  by_cases m : ξ ∈ T
  · rw [show T = insert ξ (T \ {ξ}) by simp [m], iInf_insert]; exact b _ sub
  · exact ht.1.2 T fun η k => sub ⟨k, fun e => m (e ▸ k)⟩

theorem Low.form (h : p.Low s) (ne : s ≠ []) : ∃ η, p.ok η ∧ p.base s ≤ ker η :=
  Exists.imp (fun _ h => ⟨h.1, (base_le (List.head_mem ne)).trans (h.2 _ (List.head_mem ne))⟩) h

theorem low_map {ξ} (h : p.ok ξ) (s : List L) : p.Low (s.map (ker ξ ⊓ ·)) := ⟨ξ, h, by simp⟩

theorem Low.prism_mem (h : p.Low s) {Q : AddSubgroup M} {c : List L → M} (hc : ∀ s, p.Low s → c s ∈ Q) (ξ) :
    prism (ker ξ ⊓ ·) id c s ∈ Q :=
  ArtinSoluble.Z.K.prism_mem fun r m _ => hc r (Exists.imp (fun η h => ⟨h.1, fun F hF => by
    obtain ⟨G, hG, rfl | rfl⟩ := m F hF
    exacts [inf_le_right.trans (h.2 _ hG), h.2 _ hG]⟩) h)

theorem Punct.lattice_cube_cob_comm (hp : p.Punct) {c : List L → M} (hc : ∀ s, p.Low s → c s = 0) (h : ∀ ξ ∈ t, p.ok ξ) : kernelCubeValue ker (cob c) t = cob (kernelCubeValue ker c) t := by
  induction t generalizing c with
  | nil => simpa [kernelCubeValue, cob_cons] using hc [] (by simpa [Low] using hp.2)
  | cons ξ t ih =>
    rw [List.forall_mem_cons] at h
    have : prism (ker ξ ⊓ ·) id (cob c) = fun s => c s - cob (prism (ker ξ ⊓ ·) id c) s := by
      funext s; simp [cob_prism, hc _ (low_map h.1 s)]
    rw [kernelCubeValue, this, lattice_cube_sub, ih (fun s l => l.prism_mem (Q := ⊥) hc ξ) h.2, cob_cons]; rfl

theorem Gen.lattice_cube_eq_zero_of_iInf_ker_ne_bot (h : p.Gen t) (ne : ⨅ ξ ∈ t, ker ξ ≠ ⊥) {c : List L → M} (hc : ∀ s, p.Null s → c s = 0) : kernelCubeValue ker c t = 0 :=
  lattice_cube_mem_addSubgroup (Q := ⊥) ker fun s _ k => hc s (.inl (ne_bot_of_le_ne_bot ne (le_base h.good k)))

theorem Punct.exact (hp : p.Punct) {c : List L → M} (null : ∀ s, p.Null s → c s = 0) (closed : ∀ s, cob c s = 0)
    (cubes : ∀ t, p.Gen t → kernelCubeValue ker c t = 0) : ∃ h : List L → M, (∀ s, p.Null s → h s = 0) ∧ ∀ s, cob h s = c s := by
  let C (W : L) : AddSubgroup (Chain L) := spanned of fun s => ∀ F ∈ s, W ≤ F
  let Z (W : L) : AddSubgroup (Chain L) := spanned of p.Low ⊔ spanned (kernelCubeValue ker of) (p.Over W)
  have low (W s) (h : p.Low s) : of s ∈ Z W := AddSubgroup.mem_sup_left (mem_spanned h)
  have top (s) : of (⊤ :: s) ∈ C (p.base s) := mem_spanned (List.forall_mem_cons.2 ⟨le_top, fun _ => base_le⟩)
  obtain ⟨H, hH⟩ := carrier p.Low (fun s => C (p.base s)) (fun s => Z (p.base s)) (-bd) (fun s => of (⊤ :: s))
    (fun s h t sub => ⟨h.anti sub, spanned_mono fun _ k F m => (base_anti sub).trans (k F m),
      sup_le_sup_left (spanned_mono fun _ k => k.mono (base_anti sub)) _⟩)
    (AddSubgroup.mem_sup_right (mem_spanned (f := kernelCubeValue ker of) hp.over))
    (fun s h => ⟨top s, by simpa [cob_cons] using low _ s h⟩) fun s h ne x hx dx => by
      obtain ⟨𝓕, _, cone⟩ := exists_cone (W := p.base s) (p.idem _) (h.form ne)
      generalize p.base s = W at *
      let P (ξ : I) : Chain L →+ Chain L := lift (prism (ker ξ ⊓ ·) id of)
      obtain ⟨a, ha, b, hb, e⟩ := AddSubgroup.mem_sup.1 (neg_mem_iff.1 dx : bd x ∈ Z W)
      obtain ⟨ξ, hξ, Pb⟩ := ((cone _ hp.over).and (eventually_spanned (Q := Z W) P hb fun t ht => (cone t ht).mono fun ξ k =>
        AddSubgroup.mem_sup_right (by simpa [P, addMonoidHom_map_cube, kernelCubeValue] using mem_spanned (f := kernelCubeValue ker of) k))).exists
      have Pa : P ξ a ∈ Z W := map_spanned _ ha fun r k => by simpa [P] using k.prism_mem (low W) ξ
      refine ⟨-P ξ x, neg_mem (map_spanned _ hx fun r k => ?_), ?_⟩
      · simp only [P, FreeAbelianGroup.lift_apply_of]
        refine prism_mem fun u m _ => mem_spanned fun F hF => ?_
        obtain ⟨G, hG, rfl | rfl⟩ := m F hF
        exacts [le_inf (hξ.2 ξ (by simp)) (k _ hG), k _ hG]
      have := map_spanned (Q := Z W) (.id _ - bd.comp (P ξ) - (P ξ).comp bd) hx fun r _ => by
        simpa [P, map_cob, map_prism, cob_prism] using low W _ (low_map (hξ.1.1 ξ (by simp)) r)
      simpa [← e] using add_mem this (add_mem Pa Pb)
  have kC {s x} (ne : p.base s ≠ ⊥) (h : x ∈ C (p.base s)) : lift c x = 0 := kill_spanned _ h fun r k => by
    simpa using null r (.inl (ne_bot_of_le_ne_bot ne (le_base (p.idem _) k)))
  have kZ (W) : Z W ≤ (lift c).ker := sup_le (fun x h => kill_spanned _ h fun r k => by simpa using null r (.inr k))
    fun x h => kill_spanned _ h fun r k => by simpa [addMonoidHom_map_cube] using cubes r k.1
  refine ⟨fun s => c (⊤ :: s) - cob (fun t => lift c (H t)) s, ?_, fun s => ?_⟩
  · rintro s (h | h)
    · dsimp only
      rw [cob_eq_zero fun t sub _ => kC (ne_bot_of_le_ne_bot h (base_anti sub)) (hH t).1]
      simpa using kC h (top s)
    · simpa [map_cob, lift_bd_eq_zero closed] using kZ _ ((hH s).2.2 h)
  · rw [cob_sub, cob_cob, sub_zero, eq_comm, ← sub_eq_zero, ← cob_cons, closed]

theorem acyclic (g : p.core W = W) (h : ∃ η, p.ok η ∧ W ≤ ker η) (x : Chain I) (hx : x ∈ spanned of (p.Over W)) (dx : bd x = 0) :
    ∃ y ∈ spanned of (p.Over W), x - bd y = 0 := by
  obtain ⟨𝓕, _, cone⟩ := exists_cone g h
  let P (ξ : I) : Chain I →+ Chain I := lift fun t => of (ξ :: t)
  obtain ⟨ξ, hξ⟩ := (eventually_spanned (Q := spanned of (p.Over W)) P hx fun t ht => (cone t ht).mono fun ξ k => by
    simpa [P] using mem_spanned (f := of) k).exists
  refine ⟨_, hξ, ?_⟩
  have : x - bd (P ξ x) - P ξ (bd x) = 0 := kill_spanned (.id _ - bd.comp (P ξ) - (P ξ).comp bd) hx fun r _ => by simp [P, map_cob, cob_cons]
  simpa [dx] using this

theorem Punct.exists_cocycle (hp : p.Punct) {σ : List I → M} (closed : ∀ t, p.Gen t → cob σ t = 0) (deg : ∀ t, ⨅ ξ ∈ t, ker ξ ≠ ⊥ → σ t = 0) :
    ∃ c : List L → M, (∀ s, p.Null s → c s = 0) ∧ (∀ s, cob c s = 0) ∧
      ∀ t, p.Gen t → (∀ r : List I, r.length + 1 = t.length → ⨅ ξ ∈ r, ker ξ ≠ ⊥) → kernelCubeValue ker c t = σ t := by
  let G (W : L) : AddSubgroup (Chain I) := spanned of (p.Over W)
  have anti : Antitone G := fun _ _ le => spanned_mono fun _ k => k.mono le
  have k1 {W x} (h : x ∈ G W) : lift σ (bd x) = 0 := by rw [lift_bd]; exact kill_spanned _ h fun t k => by simpa using closed t k.1
  have k2 {W x} (h : x ∈ G W) (ne : W ≠ ⊥) : lift σ x = 0 :=
    kill_spanned _ h fun t k => by simpa using deg t (ne_bot_of_le_ne_bot ne (le_iInf₂ k.2))
  obtain ⟨Ψ, mem, low, comm, top⟩ : ∃ Ψ : List L → Chain I, (∀ s, Ψ s ∈ G (p.base s)) ∧ (∀ s, p.Low s → Ψ s = 0) ∧
      (∀ s, bd (Ψ s) = cob Ψ s) ∧ Ψ [⊤] = of [] := by
    let g (s : List L) : Chain I := if s.length = 1 then of [] else 0
    have g1 (s W) : g s ∈ G W := by simp only [g]; split_ifs; exacts [mem_spanned hp.over, zero_mem _]
    have g2 (s) : bd (g s) = 0 := by simp only [g]; split_ifs <;> simp
    have g3 (s) : cob g s = 0 := by rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩ <;> simp [g, cob_cons]
    obtain ⟨H, hH⟩ := carrier p.Low (fun s => G (p.base s)) (fun _ => ⊥) bd g (fun s h t sub => ⟨h.anti sub, anti (base_anti sub), le_rfl⟩)
      (by simp [g]) (fun s _ => ⟨g1 _ _, by simp [g2, g3]⟩) fun s h ne => acyclic (p.idem _) (h.form ne)
    refine ⟨fun s => g s - cob H s - bd (H s), fun s => sub_mem (sub_mem (g1 _ _) (cob_mem fun t sub _ => anti (base_anti sub) (hH t).1))
      (map_spanned _ (hH s).1 fun t k => ?_), fun s => (hH s).2.2, fun s => by simp [cob_sub, g2, g3, map_cob], ?_⟩
    · rw [bd_of]; exact cob_mem fun r sub _ => mem_spanned ⟨k.1.anti sub, fun ξ m => k.2 ξ (sub m)⟩
    · simp [g, cob_cons, (hH []).2.1 fun _ => rfl, (hH [⊤]).2.1 fun ⟨ξ, a, b⟩ => (p.proper ξ a (by simpa using b)).elim]
  obtain ⟨H, hH⟩ := carrier p.Gen (fun t => G (⨅ ξ ∈ t, ker ξ)) (fun _ => ⊥) bd (fun t => kernelCubeValue ker Ψ t - of t)
    (fun t h r sub => ⟨h.anti sub, anti (biInf_mono fun _ m => sub m), le_rfl⟩) (by simp [kernelCubeValue, top])
    (fun t h => ⟨sub_mem (lattice_cube_mem_addSubgroup ker fun s _ k => anti (le_base h.good k) (mem s)) (mem_spanned ⟨h, fun ξ m => iInf₂_le ξ m⟩),
      by simp [addMonoidHom_map_cube, comm, hp.lattice_cube_cob_comm low h.1, cob_sub]⟩)
    fun t h ne => acyclic h.good ⟨_, h.1 _ (List.head_mem ne), iInf₂_le _ (List.head_mem ne)⟩
  refine ⟨fun s => lift σ (Ψ s), fun s h => Or.elim h (k2 (mem s)) fun h => by simp [low s h], fun s => by rw [← map_cob, ← comm, k1 (mem s)],
    fun t h short => ?_⟩
  have := congrArg (lift σ) (AddSubgroup.mem_bot.1 ((hH t).2.2 h))
  simpa [k1 (hH t).1, map_cob, cob_eq_zero (s := t) fun r _ l => k2 (hH r).1 (short r l), addMonoidHom_map_cube, sub_eq_zero] using this

end Pos
end ArtinAllFields.Kron.Lin
