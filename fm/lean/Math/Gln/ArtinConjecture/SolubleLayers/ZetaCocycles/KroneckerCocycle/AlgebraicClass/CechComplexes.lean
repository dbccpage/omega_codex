import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Equivariant
noncomputable section
open Set
namespace ArtinSoluble.Z.K.AlgClass
variable {T I I' : Type} (P : Set T → Submodule ℂ (T → ℂ)) (X : Set T) (U : I → Set T) (r : ℕ)

def null : Submodule ℂ (T → ℂ) where
  carrier := {f | ∀ z ∈ X, f z = 0}
  zero_mem' _ _ := rfl
  add_mem' a b z hz := by simp [a z hz, b z hz]
  smul_mem' c _ a z hz := by simp [a z hz]

theorem mem_null {X : Set T} {f} : f ∈ null X ↔ ∀ z ∈ X, f z = 0 := Iff.rfl
theorem null_anti : Antitone (null (T := T)) := fun _ _ h _ hf z hz => hf z (h hz)

theorem cob_add' {B : Type} [AddCommGroup B] (c c' : List I → B) : cob (c + c') = cob c + cob c' := map_add cobHom c c'
theorem cob_zero' {B : Type} [AddCommGroup B] : cob (0 : List I → B) = 0 := map_zero cobHom
theorem cob_smul' {B : Type} [AddCommGroup B] [Module ℂ B] (a : ℂ) (c : List I → B) : cob (a • c) = a • cob c :=
  funext fun _ => cob_smul a

def cechCocycles : Submodule ℂ (List I → T → ℂ) where
  carrier := {c | (∀ s : List I, s.length = r → c s ∈ P (X ∩ meet U s)) ∧
    ∀ s : List I, s.length = r + 1 → cob c s ∈ null (X ∩ meet U s)}
  zero_mem' := by simp [cob_zero']
  add_mem' a b := ⟨fun s l => add_mem (a.1 s l) (b.1 s l), fun s l => by rw [cob_add']; exact add_mem (a.2 s l) (b.2 s l)⟩
  smul_mem' c _ a := ⟨fun s l => Submodule.smul_mem _ c (a.1 s l), fun s l => by
    rw [cob_smul']; exact Submodule.smul_mem _ c (a.2 s l)⟩

def bd : Submodule ℂ (List I → T → ℂ) where
  carrier := {c | ∃ e : List I → T → ℂ, (∀ s, s.length + 1 = r → e s ∈ P (X ∩ meet U s)) ∧
    ∀ s, s.length = r → ∀ z ∈ X ∩ meet U s, c s z = cob e s z}
  zero_mem' := ⟨0, by simp [cob_zero']⟩
  add_mem' := fun ⟨e, a, b⟩ ⟨e', a', b'⟩ =>
    ⟨e + e', fun s l => add_mem (a s l) (a' s l), fun s l z hz => by simp [cob_add', b s l z hz, b' s l z hz]⟩
  smul_mem' := fun c _ ⟨e, a, b⟩ =>
    ⟨c • e, fun s l => Submodule.smul_mem _ c (a s l), fun s l z hz => by simp [cob_smul', b s l z hz]⟩

abbrev IsCechExactAt : Prop := cechCocycles P X U r ≤ bd P X U r

variable {P X U r} {P' : Set T → Submodule ℂ (T → ℂ)} {X' U₀ : Set T} {c c' b : List I → T → ℂ}

theorem sub_meet {s t : List I} (h : t ⊆ s) : X ∩ meet U s ⊆ X ∩ meet U t := inter_subset_inter_right _ (meet_anti h)

theorem ex_iff : IsCechExactAt P X U r ↔ ExactAt (fun s => (P (X ∩ meet U s) : Set (T → ℂ))) (fun s => null (X ∩ meet U s)) r := by
  simp only [ExactAt, SetLike.mem_coe, mem_null, Pi.sub_apply, sub_eq_zero]
  exact ⟨fun h c a b => h ⟨a, b⟩, fun h c a => h c a.1 a.2⟩

theorem cechCocycles_mono (h : P ≤ P') : cechCocycles P X U r ≤ cechCocycles P' X U r := fun _ a => ⟨fun s l => h _ (a.1 s l), a.2⟩
theorem bd_mono (h : P ≤ P') : bd P X U r ≤ bd P' X U r := fun _ ⟨e, a, b⟩ => ⟨e, fun s l => h _ (a s l), b⟩

theorem bd_congr (h : c ∈ bd P X U r) (eq : ∀ s, s.length = r → ∀ z ∈ X ∩ meet U s, c' s z = c s z) : c' ∈ bd P X U r :=
  let ⟨e, a, b⟩ := h; ⟨e, a, fun s l z hz => (eq s l z hz).trans (b s l z hz)⟩

theorem map_mem_cechCocycles (h : c ∈ cechCocycles P X U r) (D : (T → ℂ) →ₗ[ℂ] T → ℂ) (h0 : ∀ s, ∀ f ∈ null (X ∩ meet U s), D f ∈ null (X ∩ meet U s))
    (h1 : ∀ s, s.length = r → D (c s) ∈ P' (X ∩ meet U s)) : (fun s => D (c s)) ∈ cechCocycles P' X U r :=
  ⟨h1, fun s l => by rw [← map_cob]; exact h0 _ _ (h.2 s l)⟩

theorem bd_map (h : c ∈ bd P X U r) (D : (T → ℂ) →ₗ[ℂ] T → ℂ) (h0 : ∀ s, ∀ f ∈ null (X ∩ meet U s), D f ∈ null (X ∩ meet U s))
    (h1 : ∀ s, ∀ f ∈ P (X ∩ meet U s), D f ∈ P (X ∩ meet U s)) : (fun s => D (c s)) ∈ bd P X U r := by
  obtain ⟨e, a, b⟩ := h
  refine ⟨fun s => D (e s), fun s l => h1 _ _ (a s l), fun s l z hz => ?_⟩
  rw [← map_cob, ← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  exact h0 s _ (fun z hz => sub_eq_zero.2 (b s l z hz)) z hz

section
variable (hP : Antitone P)
include hP

theorem cechCocycles_anti (h : X' ⊆ X) : cechCocycles P X U r ≤ cechCocycles P X' U r := fun _ a =>
  ⟨fun s l => hP (inter_subset_inter_left _ h) (a.1 s l), fun s l z hz => a.2 s l z ⟨h hz.1, hz.2⟩⟩

theorem bd_anti (h : X' ⊆ X) : bd P X U r ≤ bd P X' U r := fun _ ⟨e, a, b⟩ =>
  ⟨e, fun s l => hP (inter_subset_inter_left _ h) (a s l), fun s l z hz => b s l z ⟨h hz.1, hz.2⟩⟩

theorem coboundary_mem_cechCocycles (h : ∀ s, s.length + 1 = r → b s ∈ P (X ∩ meet U s)) : cob b ∈ cechCocycles P X U r :=
  ⟨fun s l => cob_mem fun t ht l' => hP (sub_meet ht) (h t (l'.trans l)), by simp⟩

theorem cechBoundaries_le_cechCocycles (h0 : ∀ s, null (X ∩ meet U s) ≤ P (X ∩ meet U s)) : bd P X U r ≤ cechCocycles P X U r := by
  rintro c ⟨e, a, b⟩
  have : ∀ s, s.length = r → (c - cob e) s ∈ null (X ∩ meet U s) := fun s l z hz => sub_eq_zero.2 (b s l z hz)
  exact (Submodule.sub_mem_iff_left _ (coboundary_mem_cechCocycles hP a)).1
    ⟨fun s l => h0 s (this s l), fun s l => cob_mem fun t ht l' => null_anti (sub_meet ht) (this t (by omega))⟩

theorem ex_of_sub (f : I' → I) (h : IsCechExactAt P X (U ∘ f) r) (h' : ∀ s, s ≠ [] → ∀ j, IsCechExactAt P (X ∩ meet U s) (U ∘ f) j) : IsCechExactAt P X U r := by
  have := exactAt_of_double (S := fun s t => P (X ∩ meet U s ∩ meet (U ∘ f) t))
    (N := fun s t => null (X ∩ meet U s ∩ meet (U ∘ f) t)) r
    (fun _ _ _ _ a b => hP (inter_subset_inter (sub_meet a) (meet_anti b)))
    (fun _ _ _ _ a b => null_anti (inter_subset_inter (sub_meet a) (meet_anti b)))
    (fun s j e => ex_iff.1 <| by
      rcases eq_or_ne s [] with rfl | hs
      · subst e; simpa using h
      · exact h' s hs j)
    fun t i ht _ => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil t ht
      have : ∀ s, X ∩ meet U s ∩ meet (U ∘ f) t ⊆ X ∩ meet U (f x :: s) ∩ meet (U ∘ f) t := fun s z hz => by
        rw [meet_cons]; exact ⟨⟨hz.1.1, hz.2 x hx, hz.1.2⟩, hz.2⟩
      exact exactAt_of_cone (f x) (fun s => hP (this s)) (fun s => null_anti (this s)) i
  exact ex_iff.2 (by simpa using this)

theorem mayer (hX : U₀ ⊆ X) (ex : IsCechExactAt P X (Option.elim' U₀ U) (r + 1)) (hc : c ∈ cechCocycles P X U (r + 1))
    (hb : ∀ s, s.length = r → b s ∈ P (U₀ ∩ meet U s)) (e : ∀ s, s.length = r + 1 → ∀ z ∈ U₀ ∩ meet U s, c s z = cob b s z) :
    ∃ E : List I → T → ℂ, (∀ s, s.length = r → E s ∈ P (X ∩ meet U s)) ∧
      (∀ s, s.length = r + 1 → ∀ z ∈ X ∩ meet U s, c s z = cob E s z) ∧ E - b ∈ bd P U₀ U r := by
  classical
  have cs : ∀ s : List (Option I), none ∈ s ∨ ∃ t : List I, s = t.map some := fun s => by
    induction s with
    | nil => simp
    | cons x s ih =>
      rcases x with _ | x; · simp
      rcases ih with h | ⟨t, rfl⟩; exacts [.inl (by simp [h]), .inr ⟨x :: t, rfl⟩]
  have glue : ∀ (u : List (Option I) → T → ℂ) (v : List I → T → ℂ), ∃ w : List (Option I) → T → ℂ,
      (∀ s, none ∈ s → w s = u s) ∧ ∀ t, w (t.map some) = v t := fun u v =>
    ⟨fun s => if none ∈ s then u s else v s.reduceOption, fun s h => if_pos h, by simp [List.reduceOption]⟩
  have ms : ∀ t : List I, meet (Option.elim' U₀ U) (t.map some) = meet U t := fun t => meet_map _ t
  obtain ⟨B, B0, B1⟩ := glue 0 b
  obtain ⟨C, C0, C1⟩ := glue (cob B) c
  have sb : ∀ {s} {t : List I}, none ∈ s → t.map some ⊆ s → X ∩ meet (Option.elim' U₀ U) s ⊆ U₀ ∩ meet U t :=
    fun h ht z hz => ⟨hz.2 _ h, ms _ ▸ meet_anti ht hz.2⟩
  obtain ⟨E, E1, E2⟩ := @ex C ⟨fun s l => by
    rcases cs s with h | ⟨s, rfl⟩
    · rw [C0 s h]
      refine cob_mem fun t ht l' => ?_
      rcases cs t with h' | ⟨t, rfl⟩
      · simp [B0 t h']
      · rw [B1]; exact hP (sb h ht) (hb t (by simpa [l] using l'))
    · rw [C1, ms]; exact hc.1 s (by simpa using l), fun s l z hz => by
    rcases cs s with h | ⟨s, rfl⟩
    · refine Eq.trans ?_ (congrFun (cob_cob (c := B) (s := s)) z)
      rw [cob_apply, cob_apply (cob B)]
      refine cob_congr fun t ht l' => ?_
      rcases cs t with h' | ⟨t, rfl⟩
      · rw [C0 t h']
      · simp only [C1, cob_map, B1]; exact e t (by simpa [l] using l') z (sb h ht hz)
    · simp only [cob_map, C1]; exact hc.2 s (by simpa using l) z (ms s ▸ hz)⟩
  have sn : ∀ s : List I, U₀ ∩ meet U s ⊆ X ∩ meet (Option.elim' U₀ U) (none :: s.map some) := fun s z hz => by
    rw [meet_cons, ms]; exact ⟨hX hz.1, hz⟩
  refine ⟨fun s => E (s.map some), fun s l => ms s ▸ E1 _ (by simpa), fun s l z hz => ?_,
    fun s => E (none :: s.map some), fun s l => hP (sn s) (E1 _ (by simpa)), fun s l z hz => ?_⟩
  · rw [← C1, ← cob_map]; exact E2 _ (by simpa) z (by rwa [ms])
  · have := E2 _ (by simpa) z (sn s hz)
    simp only [C0 _ List.mem_cons_self, cob_cons, B0 _ List.mem_cons_self, B1, cob_map, Pi.zero_apply, cob_zero,
      Pi.sub_apply] at this ⊢
    linear_combination -this

theorem mayer_inj (hr : r ≠ 0) (hX : U₀ ⊆ X) (ex : IsCechExactAt P X (Option.elim' U₀ U) r) (hc : c ∈ cechCocycles P X U r)
    (h : c ∈ bd P U₀ U r) : c ∈ bd P X U r := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  obtain ⟨b, hb, e⟩ := h
  obtain ⟨E, h1, h2, -⟩ := mayer hP hX ex hc (fun s l => hb s (by omega)) e
  exact ⟨E, fun s l => h1 s (by omega), h2⟩

theorem mayer_surj (hX : U₀ ⊆ X) (ex : IsCechExactAt P X (Option.elim' U₀ U) (r + 1)) (hb : b ∈ cechCocycles P U₀ U r) :
    ∃ c ∈ cechCocycles P X U r, c - b ∈ bd P U₀ U r := by
  obtain ⟨E, h1, h2, h3⟩ := mayer hP hX ex (zero_mem _) hb.1 fun s l z hz => (hb.2 s l z hz).symm
  exact ⟨E, ⟨h1, fun s l z hz => (h2 s l z hz).symm⟩, h3⟩

end

theorem exists_linear_equivariant {Γ A B : Type} [Group Γ] [MulAction Γ I] [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (σ : Representation ℂ Γ A) {ρ : Representation ℂ Γ B}
    (A₀ : Submodule ℂ A) (st : ∀ γ, ∀ α ∈ A₀, σ γ α ∈ A₀) {S N : List I → Submodule ℂ B}
    (hS : IsPresheaf ρ fun s => (S s).toAddSubgroup) (hN : IsPresheaf ρ fun s => (N s).toAddSubgroup) (le : ∀ s, N s ≤ S s)
    {d : ℕ} (hd : d ≠ 0) (ex : ∀ r < d, ExactAt (fun s => (S s : Set B)) (fun s => N s) r) (Q : A → (List I → B) → Prop)
    (lin : ∀ α ∈ A₀, ∀ α' ∈ A₀, ∀ c c' (k : ℂ), Q α c → Q α' c' → Q (k • α + α') (k • c + c'))
    (total : ∀ α ∈ A₀, ∃ c, Q α c) (smul : ∀ γ, ∀ α ∈ A₀, ∀ c, Q α c → Q (σ γ α) (cochainRep ρ I γ c))
    (uniq : ∀ α ∈ A₀, ∀ c c', Q α c →
      (Q α c' ↔ IsCob (fun s => (S s).toAddSubgroup) (fun s => (N s).toAddSubgroup) d (c - c'))) :
    ∃ c : List I → A →ₗ[ℂ] B, (∀ (γ : Γ) s α, c (s.map (γ • ·)) (σ γ α) = ρ γ (c s α)) ∧ ∀ α ∈ A₀, Q α fun s => c s α := by
  obtain ⟨p, hp⟩ := A₀.subtype.exists_leftInverse_of_injective A₀.ker_subtype
  have choice : ∀ Q : A → (List I → B) → Prop,
      (∀ α ∈ A₀, ∀ α' ∈ A₀, ∀ c c' (k : ℂ), Q α c → Q α' c' → Q (k • α + α') (k • c + c')) → (∀ α ∈ A₀, ∃ c, Q α c) →
      ∃ c : List I → A →ₗ[ℂ] B, ∀ α, Q (p α) fun s => c s α := fun Q lin total => by
    obtain ⟨f, hf⟩ := exists_linear_choice (R := ℂ) (fun (α : A₀) c => Q α c)
      (fun a b a' b' h h' => by simpa using lin a a.2 a' a'.2 b b' 1 h h')
      (fun k a b h => by simpa [sub_smul] using lin a a.2 a a.2 b b (k - 1) h h) fun a => total a a.2
    exact ⟨fun s => .proj s ∘ₗ f ∘ₗ p, fun α => hf _⟩
  replace hp : ∀ α ∈ A₀, (p α).1 = α := fun α h => congrArg Subtype.val (LinearMap.congr_fun hp ⟨α, h⟩)
  let hom (S : List I → Submodule ℂ B) (s : List I) : AddSubgroup (A →ₗ[ℂ] B) :=
    { carrier := {f | (s = [] → f = 0) ∧ ∀ α ∈ A₀, f α ∈ S s}
      zero_mem' := by simp
      add_mem' := fun a b => ⟨fun h => by simp [a.1 h, b.1 h], fun α h => add_mem (a.2 α h) (b.2 α h)⟩
      neg_mem' := by simp }
  have pre : ∀ {S : List I → Submodule ℂ B}, (IsPresheaf ρ fun s => (S s).toAddSubgroup) → IsPresheaf (σ.linHom ρ) (hom S) :=
    fun h => ⟨fun _ a => a.1 rfl, fun s t e f a => ⟨fun n => a.1 (by simpa [n] using e), fun α m => h.mono e (a.2 α m)⟩,
      fun γ s f a => ⟨fun n => by rw [a.1 (by simpa using n), map_zero], fun α m => h.smul γ s _ (a.2 _ (st _ α m))⟩⟩
  have ca : ∀ (c : List I → A →ₗ[ℂ] B) s α, cob c s α = cob (fun t => c t α) s := fun c s α =>
    map_cob (LinearMap.applyₗ (R := ℂ) α) c s
  have cb : ∀ r (c : List I → A →ₗ[ℂ] B), (0 = r → c [] = 0) →
      (∀ α ∈ A₀, IsCob (fun s => (S s).toAddSubgroup) (fun s => (N s).toAddSubgroup) r fun s => c s α) →
      IsCob (hom S) (hom N) r c := fun r c c0 h => by
    obtain ⟨e, he⟩ := choice (fun α e => (∀ s, s.length + 1 = r → e s ∈ S s) ∧ ∀ s, s.length = r → c s α - cob e s ∈ N s)
      (fun α _ α' _ e e' k a b => ⟨fun s l => add_mem (Submodule.smul_mem _ k (a.1 s l)) (b.1 s l), fun s l => by
        simpa [cob_add', cob_smul', smul_sub, add_sub_add_comm] using add_mem (Submodule.smul_mem _ k (a.2 s l)) (b.2 s l)⟩) h
    refine ⟨e, fun s l => ⟨?_, fun α _ => (he α).1 s l⟩, fun s l => ⟨?_, fun α m => ?_⟩⟩
    · rintro rfl; ext α; exact hS.nil _ ((he α).1 _ l)
    · rintro rfl; simp [c0 l]
    · simpa [ca, hp α m] using (he α).2 s l
  obtain ⟨c, hc⟩ := choice Q lin total
  replace hc : ∀ α ∈ A₀, Q α fun s => c s α := fun α m => by simpa only [hp α m] using hc α
  obtain ⟨c', eq, e, e1, e2⟩ := exists_equivariant (c := c) free (pre hS) (pre hN) (fun s f a => ⟨a.1, fun α m => le s (a.2 α m)⟩) hd
    (fun r hr c a b => cb r c (fun l => (a [] l).1 rfl) fun α m =>
      ex r hr _ (fun s l => (a s l).2 α m) fun s l => ca c s α ▸ (b s l).2 α m)
    fun γ => cb _ _ (fun l => (hd l.symm).elim) fun α m => by
      have := smul γ _ (st γ⁻¹ α m) _ (hc _ (st γ⁻¹ α m))
      rw [Representation.self_inv_apply] at this
      exact (uniq α m _ _ this).1 (hc α m)
  exact ⟨c', fun γ s α => by simp [eq γ s], fun α m => (uniq α m _ _ (hc α m)).2
    ⟨fun s => e s α, fun s l => (e1 s l).2 α m, fun s l => by simpa [ca] using (e2 s l).2 α m⟩⟩

end ArtinSoluble.Z.K.AlgClass
