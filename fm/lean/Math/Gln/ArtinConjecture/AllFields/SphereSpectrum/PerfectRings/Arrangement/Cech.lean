import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
namespace ArtinAllFields.SphereSpectrum.PerfectRings.ArrangementCech
open ArtinSoluble.Z.K
variable {E V k A ι : Type} [Field E] [AddCommGroup V] [Module E V] [Field k] [AddCommGroup A] [Module k A]
  {F N P Q T : List ι → Submodule k A} {r : ℕ}

def Mon (F : List ι → Submodule k A) : Prop := ∀ ⦃s t⦄, s ⊆ t → F s ≤ F t
def CechExactAt₂ (F N : List ι → Submodule k A) (r : ℕ) : Prop := ExactAt (fun s => (F s : Set A)) (fun s => N s) r
theorem Mon.cob (h : Mon F) {c : List ι → A} {s : List ι} (hc : ∀ t : List ι, t.length + 1 = s.length → c t ∈ F t) : cob c s ∈ F s :=
  cob_mem fun t ht l => h ht (hc t l)
theorem Mon.cons (h : Mon F) (x) : Mon fun s => F (x :: s) := fun _ _ l => h (List.cons_subset_cons x l)

theorem ex_quot (le : N ≤ F) (hF : CechExactAt₂ F ⊥ r) (hN : CechExactAt₂ N ⊥ (r + 1)) : CechExactAt₂ F N r := fun c c1 c2 => by
  obtain ⟨a, a1, a2⟩ := hN (cob c) c2 (by simp)
  obtain ⟨b, b1, b2⟩ := hF (fun s => c s - a s) (fun s l => (F s).sub_mem (c1 s l) (le s (a1 s (by omega)))) (by simpa only [cob_sub] using a2)
  refine ⟨b, b1, fun s l => ?_⟩
  rw [← sub_eq_zero.1 (b2 s l), sub_sub_cancel]; exact a1 s (by omega)

theorem ex_inf (mP : Mon P) (mQ : Mon Q) (hF : ∀ s, F s = P s ⊓ Q s) (hT : ∀ s, T s = P s ⊔ Q s) (eP : CechExactAt₂ P ⊥ r) (eQ : CechExactAt₂ Q ⊥ r)
    (eT : ∀ r, CechExactAt₂ T ⊥ r) : CechExactAt₂ F ⊥ r := fun c c1 c2 => by
  obtain ⟨a, a1, a2⟩ := eP c (fun s l => ((hF s).le (c1 s l)).1) c2
  obtain ⟨b, b1, b2⟩ := eQ c (fun s l => ((hF s).le (c1 s l)).2) c2
  rcases r with _ | r
  · exact ⟨a, by simp, a2⟩
  obtain ⟨t, t1, t2⟩ := eT r (fun s => a s - b s) (fun s l => (hT s).ge (Submodule.sub_mem_sup (a1 s (by omega)) (b1 s (by omega))))
    fun s l => by rw [cob_sub, ← sub_eq_zero.1 (a2 s l)]; exact b2 s l
  choose! x hx y hy e using fun s l => Submodule.mem_sup.1 ((hT s).le (t1 s l))
  refine ⟨fun s => a s - cob x s, fun s l => (hF s).ge ⟨(P s).sub_mem (a1 s l) (mP.cob fun t _ => hx t (by omega)), ?_⟩,
    by simpa [cob_sub] using a2⟩
  have e1 : a s - b s = cob x s + cob y s :=
    (sub_eq_zero.1 (t2 s (by omega))).trans ((cob_congr fun t _ _ => (e t (by omega)).symm).trans cob_add)
  change a s - cob x s ∈ Q s
  rw [sub_eq_iff_eq_add.1 e1, add_assoc, add_sub_cancel_left]
  exact add_mem (mQ.cob fun t _ => hy t (by omega)) (b1 s l)

def Ret (ρ : ι → A →ₗ[k] A) (l : List ι) (F : List ι → Submodule k A) : Prop :=
  ∀ x ∈ l, ∀ s, s ⊆ l → x ∉ s → (F (x :: s)).map (ρ x) ≤ F s ∧ F s ≤ LinearMap.eqLocus (ρ x) .id

theorem cube (ρ : ι → A →ₗ[k] A) {l : List ι} (nd : l.Nodup) (mF : Mon F) (mN : Mon N) (rF : Ret ρ l F) (rN : Ret ρ l N) (c : List ι → A)
    (c1 : ∀ s, s.length = r → c s ∈ F s) (c2 : ∀ s, s.length = r + 1 → cob c s ∈ N s)
    (top : r = l.length → ∀ L, N l ≤ L → (∀ x ∈ l, ∀ t, t ⊆ l → x ∉ t → F t ≤ L) → c l ∈ L) :
    ∃ c' : List ι → A, (∀ s, c' s ∈ F s) ∧ ∀ s, s ⊆ l → s.length = r → c s - cob c' s ∈ N s := by
  induction l generalizing F N r c with
  | nil =>
    refine ⟨fun _ => 0, by simp, fun s hs e => ?_⟩
    obtain rfl := List.subset_nil.1 hs
    simpa using top e.symm _ le_rfl (by simp)
  | cons x l ih =>
    rw [List.nodup_cons] at nd
    suffices ∃ c' : List ι → A, (∀ s, c' s ∈ F s) ∧ ∀ s, s ⊆ x :: l → s.length = r → c s - cob c' s ∈ N (x :: s) by
      obtain ⟨d, d1, d2⟩ := this
      refine ⟨d, d1, fun s hs e => ?_⟩
      by_cases hx : x ∈ s
      · exact mN (by simp [hx]) (d2 s hs e)
      · exact (rN x (by simp) s hs hx).1 ⟨_, d2 s hs e, (rF x (by simp) s hs hx).2 (sub_mem (c1 s e) (mF.cob fun t _ => d1 t))⟩
    rcases r with _ | r
    · refine ⟨fun _ => 0, by simp, fun s _ e => ?_⟩
      obtain rfl := List.length_eq_zero_iff.1 e
      simpa [cob_cons] using c2 [x] rfl
    have sh : ∀ {F}, Mon F → Ret ρ (x :: l) F → Ret ρ l fun s => F (x :: s) := fun m h y hy s hs ys =>
      (h y (by simp [hy]) (x :: s) (List.cons_subset_cons x hs) (by simp [ys, ne_of_mem_of_not_mem hy nd.1])).imp_left
        (Submodule.map_mono (m (List.Perm.swap _ _ _).subset)).trans
    obtain ⟨b, b1, b2⟩ := ih (F := fun s => F (x :: s)) (N := fun s => F s ⊔ N (x :: s)) (r := r) nd.2 (mF.cons x)
      (fun _ _ h => sup_le_sup (mF h) (mN.cons x h)) (sh mF rF) (fun y hy s hs ys => by
        have h1 := rF y (by simp [hy]) s (List.subset_cons_of_subset x hs) ys
        have h2 := sh mN rN y hy s hs ys
        exact ⟨(Submodule.map_sup _ _ _).trans_le (sup_le_sup h1.1 h2.1), sup_le h1.2 h2.2⟩)
      (fun s => c (x :: s)) (fun s e => c1 _ (by simp [e]))
      (fun s e => by simpa [cob_cons] using Submodule.sub_mem_sup (c1 s e) (c2 (x :: s) (by simp [e])))
      fun e L h1 h2 => top (by simp [e]) L (le_sup_right.trans h1) fun y hy t ht yt => by
        classical
        rcases List.mem_cons.1 hy with rfl | hy
        · exact (mF fun z hz => (List.mem_cons.1 (ht hz)).resolve_left (ne_of_mem_of_not_mem hz yt)).trans (le_sup_left.trans h1)
        · exact (mF fun z hz => by simpa [ne_of_mem_of_not_mem hz yt] using ht hz).trans (h2 y hy (l.filter (· ≠ y)) (by simp) (by simp))
    have : ∀ s, ∃ d ∈ F s, s ⊆ x :: l ∧ s.length = r → c (x :: s) - cob b s - d ∈ N (x :: s) := fun s => by
      by_cases H : s ⊆ x :: l ∧ s.length = r; swap; · exact ⟨0, zero_mem _, (absurd · H)⟩
      by_cases hx : x ∈ s
      · exact ⟨c (x :: s) - cob b s, mF (s := x :: s) (by simp [hx])
          (sub_mem (c1 _ (by simp [H.2])) ((mF.cons x).cob fun t _ => b1 t)), by simp⟩
      obtain ⟨d, hd, n, hn, e⟩ := Submodule.mem_sup.1 (b2 s (fun z hz => (List.mem_cons.1 (H.1 hz)).resolve_left (ne_of_mem_of_not_mem hz hx)) H.2)
      exact ⟨d, hd, fun _ => by rwa [← e, add_sub_cancel_left]⟩
    choose d d1 d2 using this
    refine ⟨d, d1, fun s hs e => ?_⟩
    have : cob (fun s => c (x :: s) - cob b s - d s) s ∈ N (x :: s) :=
      cob_mem fun t ht _ => mN.cons x ht (d2 t ⟨List.Subset.trans ht hs, by omega⟩)
    simpa [cob_sub, cob_cons] using add_mem (c2 (x :: s) (by simp [e])) this

variable (E) in
structure IsMayerVietoris (X : Set V → Submodule k A) : Prop where
  mono : Monotone X
  line : ∀ S, ∀ v ∈ S, ∀ a : E, X (insert (a • v) S) ≤ X S
  sup : ∀ S v w, v + w ∈ S → X (insert v (insert w S)) ≤ X (insert v S) ⊔ X (insert w S)
  inf : ∀ S v w, w ∉ E ∙ v → X (insert v S) ⊓ X (insert w S) ≤ X S

def vs (u : ι → V) (s : List ι) : Set V := {v | ∃ i ∈ s, u i = v}
variable {X Y : Set V → Submodule k A} {u : ι → V}
theorem vs_subset_of_subset {s t} (h : s ⊆ t) : vs u s ⊆ vs u t := fun _ ⟨i, hi, e⟩ => ⟨i, h hi, e⟩
@[simp] theorem vs_nil_eq_empty : vs u [] = ∅ := by simp [vs]
theorem vs_cons_eq_insert (x s) : vs u (x :: s) = insert (u x) (vs u s) := by ext; simp [vs, eq_comm]
theorem isMayerVietoris_bot : IsMayerVietoris E (⊥ : Set V → Submodule k A) := ⟨fun _ _ _ => le_rfl, by simp, by simp, by simp⟩

theorem IsMayerVietoris.exact (h : IsMayerVietoris E X) {v} (hv : v ∈ Submodule.span E (.range u)) :
    v ≠ 0 → ∀ S, v ∈ S → ∀ r, CechExactAt₂ (fun s => X (S ∪ vs u s)) ⊥ r := by
  have sm : ∀ (a : E) v, (v ≠ 0 → ∀ S, v ∈ S → ∀ r, CechExactAt₂ (fun s => X (S ∪ vs u s)) ⊥ r) →
      a • v ≠ 0 → ∀ S, a • v ∈ S → ∀ r, CechExactAt₂ (fun s => X (S ∪ vs u s)) ⊥ r := fun a v H ne S hS r => by
    rw [smul_ne_zero_iff] at ne
    have e : ∀ s, X (insert v S ∪ vs u s) = X (S ∪ vs u s) := fun s => by
      rw [Set.insert_union]
      exact le_antisymm (by simpa [ne.1] using h.line (S ∪ vs u s) _ (.inl hS) a⁻¹) (h.mono (Set.subset_insert _ _))
    simpa only [e] using H ne.2 (insert v S) (.inl rfl) r
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    exact fun _ S hS => exactAt_of_cone i (fun s => h.mono (by simp [vs_cons_eq_insert, hS])) fun _ => subset_rfl
  | zero => simp
  | smul a v _ ih => exact sm a v ih
  | add v w _ _ hv hw =>
    by_cases v0 : v = 0; · rwa [v0, zero_add]
    by_cases d : w ∈ E ∙ v
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 d
      simpa only [add_smul, one_smul] using sm (1 + a) v hv
    intro _ S hS r
    have m : ∀ S, Mon fun s => X (S ∪ vs u s) := fun S _ _ l => h.mono (Set.union_subset_union_right S (vs_subset_of_subset l))
    refine ex_inf (m _) (m _) (fun s => ?_) (fun s => ?_) (hv v0 (insert v S) (.inl rfl) r)
      (hw (by rintro rfl; simp at d) (insert w S) (.inl rfl) r) (hv v0 (insert v (insert w S)) (.inl rfl)) <;> simp only [Set.insert_union]
    · exact le_antisymm (le_inf (h.mono (Set.subset_insert _ _)) (h.mono (Set.subset_insert _ _))) (h.inf _ _ _ d)
    · exact le_antisymm (h.sup _ _ _ (.inl hS)) (sup_le (h.mono (Set.insert_subset_insert (Set.subset_insert _ _))) (h.mono (Set.subset_insert _ _)))

theorem extend (hX : IsMayerVietoris E X) (hY : IsMayerVietoris E Y) (le : Y ≤ X) (ne : ∀ i, u i ≠ 0) {l : List ι} (sp : Submodule.span E (vs u l) = ⊤)
    (c : List ι → A) (c1 : ∀ s, s.length = r → c s ∈ X (vs u s)) (c2 : ∀ s, s.length = r + 1 → cob c s ∈ Y (vs u s))
    (H : ∃ c' : List ι → A, (∀ s, c' s ∈ X (vs u s)) ∧ ∀ s, s ⊆ l → s.length = r → c s - cob c' s ∈ Y (vs u s)) :
    ∃ c' : List ι → A, (∀ s, c' s ∈ X (vs u s)) ∧ ∀ s, s.length = r → c s - cob c' s ∈ Y (vs u s) := by
  classical
  obtain ⟨a, a1, a2⟩ := H
  let w : {i // i ∈ l} → V := fun i => u i
  let Z : List ι → Set V → Submodule k A := fun s => if s ⊆ l then Y else X
  have hZ : ∀ s, IsMayerVietoris E (Z s) ∧ Y ≤ Z s ∧ Z s ≤ X := fun s => by
    simp only [Z]; split_ifs; exacts [⟨hY, le_rfl, le⟩, ⟨hX, le, le_rfl⟩]
  have ex := exactAt_of_double (S := fun s t => Z s (vs u s ∪ vs w t)) (N := fun s t => Y (vs u s ∪ vs w t)) r
    (fun s s' t t' hs ht a ha => (hZ s').1.mono (Set.union_subset_union (vs_subset_of_subset hs) (vs_subset_of_subset ht)) (by
      by_cases h : s' ⊆ l
      · simpa only [Z, h, List.Subset.trans hs h] using ha
      · simpa only [Z, if_neg h] using (hZ s).2.2 _ ha))
    (fun s s' t t' hs ht a ha => hY.mono (Set.union_subset_union (vs_subset_of_subset hs) (vs_subset_of_subset ht)) ha)
    (by
      rintro (_ | ⟨i, s⟩) j -
      · exact fun c c1 _ => ⟨fun _ => 0, by simp, by simpa [Z] using c1⟩
      have m : u i ∈ Submodule.span E (.range w) :=
        Submodule.span_mono (s := vs u l) (t := .range w) (fun _ ⟨j, hj, e⟩ => ⟨⟨j, hj⟩, e⟩) (sp.ge trivial)
      exact ex_quot (fun _ => (hZ _).2.1 _) ((hZ (i :: s)).1.exact m (ne i) (vs u (i :: s)) (by simp [vs_cons_eq_insert]) _)
        (hY.exact m (ne i) (vs u (i :: s)) (by simp [vs_cons_eq_insert]) _))
    (by
      intro t i ht _
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil t ht
      have e : ∀ s, vs u (x.1 :: s) ∪ vs w t = vs u s ∪ vs w t := fun s => by
        rw [vs_cons_eq_insert, Set.insert_union]; exact Set.insert_eq_of_mem (.inr ⟨x, hx, rfl⟩)
      exact exactAt_of_cone x.1 (fun s => by simp [e, Z, x.2]) (fun s => by simp [e]) _)
  simp only [vs_nil_eq_empty, Set.union_empty] at ex
  obtain ⟨b, b1, b2⟩ := ex (fun s => c s - cob a s) (fun s e => by
    simp only [Z]; split_ifs with h
    exacts [a2 s h e, (X _).sub_mem (c1 s e) (cob_mem fun t ht _ => hX.mono (vs_subset_of_subset ht) (a1 t))]) (by simpa [cob_sub] using c2)
  refine ⟨fun s => a s + if s.length + 1 = r then b s else 0, fun s => add_mem (a1 s) ?_, fun s e => ?_⟩
  · split_ifs with e; exacts [(hZ s).2.2 _ (b1 s e), zero_mem _]
  · rw [cob_add, cob_congr (c := fun s => ite _ _ _) (c' := b) fun t _ l => if_pos (l.trans e), ← sub_sub]; exact b2 s e

def IsPoleRemoval {n : ℕ} (b : Fin n → V) (ρ : Fin n → A →ₗ[k] A) (X : Set V → Submodule k A) : Prop :=
  ∀ j S, S ⊆ b '' {j}ᶜ → (X (insert (b j) S)).map (ρ j) ≤ X S ∧ X S ≤ LinearMap.eqLocus (ρ j) .id

theorem main (hX : IsMayerVietoris E X) (hY : IsMayerVietoris E Y) (le : Y ≤ X) (ne : ∀ i, u i ≠ 0) {n} (b : Module.Basis (Fin n) E V) (e : Fin n → ι)
    (he : ∀ i, u (e i) = b i) {ρ} (rX : IsPoleRemoval b ρ X) (rY : IsPoleRemoval b ρ Y) (c : List ι → A) (c1 : ∀ s, s.length = r → c s ∈ X (vs u s))
    (c2 : ∀ s, s.length = r + 1 → cob c s ∈ Y (vs u s))
    (top : r = n → c (.ofFn e) ∈ X (.range b) → c (.ofFn e) ∈ Y (.range b) ⊔ ⨆ j, X (b '' {j}ᶜ)) :
    ∃ c' : List ι → A, (∀ s, c' s ∈ X (vs u s)) ∧ ∀ s, s.length = r → c s - cob c' s ∈ Y (vs u s) := by
  classical
  have inj : Function.Injective e := fun i j h => b.injective (by rw [← he, h, he])
  have all : vs u (.ofFn e) = .range b := by ext; simp [vs, he]
  have R : ∀ {X}, IsPoleRemoval b ρ X → Ret (Function.extend e ρ 0) (.ofFn e) fun s => X (vs u s) := fun h x hx s hs xs => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    simp only [inj.extend_apply, vs_cons_eq_insert, he]
    apply h
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hs m)
    exact ⟨i, by rintro rfl; exact xs m, (he i).symm⟩
  refine extend hX hY le ne (l := .ofFn e) (all ▸ b.span_eq) c c1 c2 (cube _ (List.nodup_ofFn.2 inj) (fun _ _ h => hX.mono (vs_subset_of_subset h))
    (fun _ _ h => hY.mono (vs_subset_of_subset h)) (R rX) (R rY) c c1 c2 fun l L h1 h2 => ?_)
  refine (sup_le (all ▸ h1) (iSup_le fun j => ?_) : _ ≤ L) (top (by simpa using l) (all ▸ c1 _ l.symm))
  refine (hX.mono ?_).trans (h2 (e j) (by simp) ((List.ofFn e).filter (· ≠ e j)) (by simp) (by simp))
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨e i, by simpa [inj.eq_iff] using hi, he i⟩

theorem lower_inj (hX : Monotone X) (hY : Monotone Y) {n} {b : Fin n → V} {ρ} (rX : IsPoleRemoval b ρ X) (rY : IsPoleRemoval b ρ Y) {f}
    (mem : f ∈ Y (.range b)) (J : Finset (Fin n)) (z : f ∈ ⨆ j ∈ J, X (b '' {j}ᶜ)) : f ∈ ⨆ j, Y (b '' {j}ᶜ) := by
  have R : ∀ {X : Set V → Submodule k A}, Monotone X → IsPoleRemoval b ρ X → ∀ j T, ∀ f ∈ X (b '' T), ρ j f ∈ X (b '' (T \ {j})) :=
    fun m h j T f hf => (h j _ (Set.image_mono fun _ t => t.2)).1 ⟨f, m (by rw [← Set.image_insert_eq]; exact Set.image_mono (by simp)) hf, rfl⟩
  induction J using Finset.induction generalizing f with
  | empty => simp at z; simp [z]
  | insert j J _ ih =>
    have y := R hY rY j .univ f (by simpa using mem)
    have le : ⨆ i ∈ insert j J, X (b '' {i}ᶜ) ≤ (⨆ i ∈ J, X (b '' {i}ᶜ)).comap (.id - ρ j) := iSup₂_le fun i hi g hg => by
      change g - ρ j g ∈ ⨆ i ∈ J, X (b '' {i}ᶜ)
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [show ρ i g = g from (rX i _ subset_rfl).2 hg]; simp
      · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (sub_mem hg (hX (Set.image_mono fun _ t => t.1) (R hX rX j _ g hg))))
    rw [← sub_add_cancel f (ρ j f)]
    exact add_mem (ih (sub_mem mem (hY (Set.image_subset_range _ _) y)) (le z))
      (Submodule.mem_iSup_of_mem j (hY (Set.image_mono fun _ t => t.2) y))

theorem exists_basis [FiniteDimensional E V] (sp : Submodule.span E (.range u) = ⊤) :
    ∃ (b : Module.Basis (Fin (Module.finrank E V)) E V) (e : _ → ι), ∀ i, u (e i) = b i := by
  let b := Module.Basis.ofSpan sp.ge
  choose e he using fun i => Module.Basis.ofSpan_subset sp.ge ⟨i, rfl⟩
  let q := b.indexEquiv (Module.finBasis E V)
  exact ⟨b.reindex q, fun i => e (q.symm i), fun i => by rw [Module.Basis.reindex_apply, he]⟩
end ArtinAllFields.SphereSpectrum.PerfectRings.ArrangementCech
