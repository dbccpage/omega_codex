import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.EmptySupport.BijectiveChainMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K)) (π : Submodule R (GA K N → W))

def HasFiniteRelativeHomology (ok bd : List (SubspaceFlagVertex K N) → Prop) : Prop :=
  ∀ (v : (pSys X S π ok bd).Valid) (i : ℤ), Module.Finite R (v.isDifferentialGraded₂.cx.homology i)

omit [Fact p.Prime] [NumberField K] in
theorem good_or {P Q : List (SubspaceFlagVertex K N) → Prop} (a : Good P) (b : Good Q) : Good (fun s => P s ∨ Q s) :=
  ⟨fun _ _ ne ts h => h.imp (a.anti ne ts) (b.anti ne ts), fun γ s h => h.imp (a.act γ s) (b.act γ s)⟩

variable {X S π}

theorem hasFiniteRelativeHomology_triple_middle [IsNoetherianRing R] {Z Y Y' : List (SubspaceFlagVertex K N) → Prop} (gZ : Good Z) (gY : Good Y) (gY' : Good Y')
    (zy : ∀ s, Z s → Y s) (yy : ∀ s, Y s → Y' s) (h₁ : HasFiniteRelativeHomology X S π Y Z) (h₃ : HasFiniteRelativeHomology X S π Y' Y) : HasFiniteRelativeHomology X S π Y' Z := by
  intro v₂ i
  have v₁ : (pSys X S π Y Z).Valid := valid_pSys (gY.pair gZ)
  have v₃ : (pSys X S π Y' Y).Valid := valid_pSys (gY'.pair gY)
  obtain ⟨hi, hr, inj, ex, su⟩ := triple v₁ v₂ v₃ zy yy
  obtain ⟨w, se⟩ := shortExact_toHom v₁.isDifferentialGraded₂ v₂.isDifferentialGraded₂ v₃.isDifferentialGraded₂ hi hr inj ex su
  exact fin_mid se i (h₁ v₁ i) (h₃ v₃ i)

theorem hasFiniteRelativeHomology_triple_right [IsNoetherianRing R] {Z Y Y' : List (SubspaceFlagVertex K N) → Prop} (gZ : Good Z) (gY : Good Y) (gY' : Good Y')
    (zy : ∀ s, Z s → Y s) (yy : ∀ s, Y s → Y' s) (h₁ : HasFiniteRelativeHomology X S π Y Z) (h₂ : HasFiniteRelativeHomology X S π Y' Z) : HasFiniteRelativeHomology X S π Y' Y := by
  intro v₃ i
  have v₁ : (pSys X S π Y Z).Valid := valid_pSys (gY.pair gZ)
  have v₂ : (pSys X S π Y' Z).Valid := valid_pSys (gY'.pair gZ)
  obtain ⟨hi, hr, inj, ex, su⟩ := triple v₁ v₂ v₃ zy yy
  obtain ⟨w, se⟩ := shortExact_toHom v₁.isDifferentialGraded₂ v₂.isDifferentialGraded₂ v₃.isDifferentialGraded₂ hi hr inj ex su
  exact fin_right se i (h₂ v₂ i) (h₁ v₁ (i + 1))

theorem hasFiniteRelativeHomology_excision {P Q : List (SubspaceFlagVertex K N) → Prop} (gP : Good P) (gQ : Good Q) (h : HasFiniteRelativeHomology X S π Q fun s => Q s ∧ P s) :
    HasFiniteRelativeHomology X S π (fun s => Q s ∨ P s) P := by
  intro w i
  have v : (pSys X S π Q fun s => Q s ∧ P s).Valid := valid_pSys (gQ.pair (good_and gQ gP))
  have hm : (pSys X S π Q fun s => Q s ∧ P s).IsMap (pSys X S π (fun s => Q s ∨ P s) P) id id id :=
    isMap_pSys (fun _ _ q => .inl q) fun _ _ _ z => z.2
  have em {s f} (m : f ∈ (pSys X S π Q fun s => Q s ∧ P s).sub s) :
      (pSys X S π Q fun s => Q s ∧ P s).map (pSys X S π (fun s => Q s ∨ P s) P) id id (Sys.of _ s f) = Sys.of _ s f :=
    (hm.map_of m).trans (by simp)
  refine finite_of_bij v.isDifferentialGraded₂ w.isDifferentialGraded₂ (hm.isHom v w) ⟨?_, fun y => LinearMap.mem_range.1 ?_⟩ i (h v i)
  · rw [← LinearMap.ker_eq_bot, hm.ker v w, Submodule.span_eq_bot]
    rintro _ ⟨s, f, m, z, rfl⟩
    rw [mem_sub_pSys] at m
    rw [id, mem_null_pSys] at z
    refine Sys.of_null (mem_null_pSys.2 ?_)
    split_ifs at m with hq
    · exact z.imp_left fun hp => ⟨hq, hp⟩
    · exact .inr m
  · induction y using Sys.Ch.ind with
    | of s f m =>
      rw [mem_sub_pSys] at m
      by_cases hq : Q s
      · refine ⟨_, em (mem_sub_pSys.2 ?_)⟩
        rw [if_pos hq]
        split_ifs at m
        · exact m
        · exact m ▸ zero_mem _
      · refine ⟨0, ?_⟩
        rw [map_zero]
        refine (Sys.of_null (mem_null_pSys.2 ?_)).symm
        split_ifs at m with hqp
        · exact .inl (hqp.resolve_left hq)
        · exact .inr m
    | add _ _ a b => exact add_mem a b

omit [Fact p.Prime] [NumberField K] in
theorem shT_union {T T' : Finset ℕ} {s : List (SubspaceFlagVertex K N)} : shT (T ∪ T') s ↔ shT T s ∧ shT T' s := by
  simp only [shT, Finset.mem_union]
  exact ⟨fun h => ⟨fun d hd => h d (.inl hd), fun d hd => h d (.inr hd)⟩, fun h d hd => hd.elim (h.1 d) (h.2 d)⟩

omit [Fact p.Prime] in
theorem hasFiniteRelativeHomology_empty_union : HasFiniteRelativeHomology X S π (unionP []) fun _ => False := by
  intro v i
  have : Subsingleton (pSys X S π (unionP []) fun _ => False).Ch := by
    refine ⟨fun a b => ?_⟩
    have z : ∀ x : (pSys X S π (unionP []) fun _ => False).Ch, x = 0 := fun x => by
      induction x using Sys.Ch.ind with
      | of s f m =>
        rw [mem_sub_pSys, if_neg (by simp [unionP])] at m
        rw [m]; exact Sys.of_null (zero_mem _)
      | add _ _ a b => rw [a, b, add_zero]
    rw [z a, z b]
  exact finite_of_subsingleton v.isDifferentialGraded₂ i

theorem hasFiniteRelativeHomology_union_mayerVietoris [IsNoetherianRing R] (ok : Finset ℕ → Prop) (hu : ∀ T T', ok T → ok T' → ok (T ∪ T'))
    (col : ∀ T, ok T → HasFiniteRelativeHomology X S π (shT T) fun _ => False) :
    ∀ L : List (Finset ℕ), (∀ T ∈ L, ok T) → HasFiniteRelativeHomology X S π (unionP L) fun _ => False := by
  suffices key : ∀ n (L : List (Finset ℕ)), L.length = n → (∀ T ∈ L, ok T) → HasFiniteRelativeHomology X S π (unionP L) fun _ => False from
    fun L => key _ L rfl
  intro n
  induction n with
  | zero =>
    intro L hL _
    rw [List.length_eq_zero_iff] at hL
    subst hL
    exact hasFiniteRelativeHomology_empty_union
  | succ n ih =>
    intro L hL hok
    obtain ⟨T, L', rfl⟩ : ∃ T L', L = T :: L' := by
      cases L with
      | nil => simp at hL
      | cons T L' => exact ⟨T, L', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
    have okT := hok T (List.mem_cons_self ..)
    have obj582 : ∀ T' ∈ L', ok T' := fun T' m => hok T' (List.mem_cons_of_mem _ m)
    have eU : unionP (T :: L') = fun s : List (SubspaceFlagVertex K N) => shT T s ∨ unionP L' s := by
      funext s; simp [unionP]
    have eI : (fun s : List (SubspaceFlagVertex K N) => shT T s ∧ unionP L' s) = unionP (L'.map (T ∪ ·)) := by
      funext s
      apply propext
      simp only [unionP, List.mem_map]
      constructor
      · rintro ⟨a, T', m, b⟩; exact ⟨_, ⟨T', m, rfl⟩, shT_union.2 ⟨a, b⟩⟩
      · rintro ⟨_, ⟨T', m, rfl⟩, h⟩; exact ⟨(shT_union.1 h).1, T', m, (shT_union.1 h).2⟩
    have hP : HasFiniteRelativeHomology X S π (unionP L') fun _ => False := ih L' hL obj582
    have hI : HasFiniteRelativeHomology X S π (fun s => shT T s ∧ unionP L' s) fun _ => False := by
      rw [eI]
      exact ih _ (by simp [hL]) fun T'' m => by
        obtain ⟨T', m', rfl⟩ := List.mem_map.1 m
        exact hu _ _ okT (obj582 T' m')
    have gT := good_shT (K := K) (N := N) T
    have gL := good_union (K := K) (N := N) L'
    have gF := good_false (K := K) (N := N)
    have hQ : HasFiniteRelativeHomology X S π (shT T) fun s => shT T s ∧ unionP L' s :=
      hasFiniteRelativeHomology_triple_right gF (good_and gT gL) gT (fun _ h => h.elim) (fun _ h => h.1) hI (col T okT)
    have hX : HasFiniteRelativeHomology X S π (fun s => shT T s ∨ unionP L' s) (unionP L') := hasFiniteRelativeHomology_excision gL gT hQ
    rw [eU]
    exact hasFiniteRelativeHomology_triple_middle gF gL (good_or gT gL) (fun _ h => h.elim) (fun _ h => .inr h) hP hX

end ArtinAllFieldsProofs.NeatLevelResolution
