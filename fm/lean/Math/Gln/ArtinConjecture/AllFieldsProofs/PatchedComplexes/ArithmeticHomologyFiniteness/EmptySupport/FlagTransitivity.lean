import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.EmptySupport.MayerVietoris
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Shapiro
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

theorem exists_equiv_flag {K : Type} [Field K] (T : Finset ℕ) : ∀ {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f f' : ℕ → Submodule K V), (∀ d ∈ T, ∀ d' ∈ T, d ≤ d' → f d ≤ f d') → (∀ d ∈ T, ∀ d' ∈ T, d ≤ d' → f' d ≤ f' d') →
    (∀ d ∈ T, Module.finrank K (f d) = Module.finrank K (f' d)) →
    ∃ g : V ≃ₗ[K] V, ∀ d ∈ T, (f d).map g.toLinearMap = f' d := by
  induction T using Finset.induction_on_max with
  | empty => intro V _ _ _ f f' _ _ _; exact ⟨LinearEquiv.refl K V, by simp⟩
  | insert a T₀ lt ih =>
    intro V _ _ _ f f' mf mf' dim
    have ha : a ∈ insert a T₀ := Finset.mem_insert_self a T₀
    have hT (d) (m : d ∈ T₀) : d ∈ insert a T₀ := Finset.mem_insert_of_mem m
    set A := f a
    set A' := f' a
    have le (d) (m : d ∈ T₀) : f d ≤ A := mf d (hT d m) a ha (lt d m).le
    have le' (d) (m : d ∈ T₀) : f' d ≤ A' := mf' d (hT d m) a ha (lt d m).le
    let e₀ : A ≃ₗ[K] A' := LinearEquiv.ofFinrankEq A A' (dim a ha)
    let c₀ : ℕ → Submodule K A' := fun d => ((f d).comap A.subtype).map e₀.toLinearMap
    let c' : ℕ → Submodule K A' := fun d => (f' d).comap A'.subtype
    have fc (d) (m : d ∈ T₀) : Module.finrank K ((f d).comap A.subtype) = Module.finrank K (f d) :=
      (Submodule.comapSubtypeEquivOfLe (le d m)).finrank_eq
    have fc' (d) (m : d ∈ T₀) : Module.finrank K ((f' d).comap A'.subtype) = Module.finrank K (f' d) :=
      (Submodule.comapSubtypeEquivOfLe (le' d m)).finrank_eq
    obtain ⟨h, hh⟩ := ih c₀ c'
      (fun d m d' m' l => Submodule.map_mono (Submodule.comap_mono (mf d (hT d m) d' (hT d' m') l)))
      (fun d m d' m' l => Submodule.comap_mono (mf' d (hT d m) d' (hT d' m') l))
      (fun d m => by
        rw [LinearEquiv.finrank_map_eq, fc d m, fc' d m]
        exact dim d (hT d m))
    obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (e₀.trans h)
    refine ⟨g, fun d m => ?_⟩
    have fin : Module.finrank K ((f d).map g.toLinearMap) = Module.finrank K (f' d) :=
      (LinearEquiv.finrank_map_eq g (f d)).trans (dim d m)
    refine Submodule.eq_of_le_of_finrank_eq ?_ fin
    rintro _ ⟨x, hx, rfl⟩
    rcases Finset.mem_insert.1 m with rfl | m
    · have := hg ⟨x, hx⟩
      simp only [LinearEquiv.coe_coe] at this ⊢
      rw [← this]
      exact ((e₀.trans h) ⟨x, hx⟩).2
    · have hxA : x ∈ A := le d m hx
      have := hg ⟨x, hxA⟩
      simp only [LinearEquiv.coe_coe] at this ⊢
      rw [← this]
      have mem : (e₀.trans h) ⟨x, hxA⟩ ∈ c' d := by
        rw [← hh d m]
        refine ⟨e₀ ⟨x, hxA⟩, ⟨⟨x, hxA⟩, hx, rfl⟩, rfl⟩
      exact mem

variable {K : Type} [Field K] {N : ℕ}

def std (N d : ℕ) : CoordSubspace K N := Submodule.span K (Set.range fun j : {j : Fin N // j.val < d} => (Pi.single j.1 (1 : K) : Fin N → K))

theorem finrank_std {d : ℕ} (h : d ≤ N) : Module.finrank K (std (K := K) N d) = d := by
  have li := (Pi.linearIndependent_single_one (Fin N) K).comp (Subtype.val : {j : Fin N // j.val < d} → Fin N)
    Subtype.val_injective
  have e := finrank_span_eq_card li
  rw [show ((fun i => Pi.single i (1 : K)) ∘ (Subtype.val : {j : Fin N // j.val < d} → Fin N)) = fun j => Pi.single j.1 1
    from rfl] at e
  rw [std, e]
  simp [Fintype.card_subtype, Fin.card_filter_val_lt, h]

theorem std_mono {d d' : ℕ} (h : d ≤ d') : std (K := K) N d ≤ std N d' :=
  Submodule.span_mono (Set.range_subset_iff.2 fun j => ⟨⟨j.1, lt_of_lt_of_le j.2 h⟩, rfl⟩)

def standardFlagOfType (N : ℕ) (T : Finset ℕ) : Set (CoordSubspace K N) := (std N ·) '' ↑T

theorem isChain_standardFlagOfType (T : Finset ℕ) : IsChain (· ≤ ·) (standardFlagOfType (K := K) N T) := by
  rintro _ ⟨d, -, rfl⟩ _ ⟨d', -, rfl⟩ -
  rcases le_total d d' with h | h
  · exact .inl (std_mono h)
  · exact .inr (std_mono h)

theorem proper_standardFlagOfType {T : Finset ℕ} (hT : ∀ d ∈ T, 1 ≤ d ∧ d + 1 ≤ N) : ∀ F ∈ standardFlagOfType (K := K) N T, F ≠ ⊥ ∧ F ≠ ⊤ := by
  rintro _ ⟨d, m, rfl⟩
  have := hT d m
  have e := finrank_std (K := K) (N := N) (d := d) (by omega)
  refine ⟨fun b => ?_, fun t => ?_⟩
  · have b' : std (K := K) N d = ⊥ := b
    rw [b', finrank_bot] at e; omega
  · have t' : std (K := K) N d = ⊤ := t
    rw [t', finrank_top, Module.finrank_fin_fun] at e; omega

theorem exists_move_std [NumberField K] {T : Finset ℕ} (hT : ∀ d ∈ T, d ≤ N) {s : List (SubspaceFlagVertex K N)} (ne : s ≠ []) (h : shT T s) :
    ∃ γ : GeneralLinearOver K N, ∀ v ∈ s.map (γ • ·), standardFlagOfType N T ⊆ v.fl := by
  let F : ℕ → CoordSubspace K N := fun d => if hd : d ∈ T then (h d hd).choose else ⊥
  have hF (d) (hd : d ∈ T) : Module.finrank K (F d) = d ∧ Shares s (F d) := by
    have e : F d = (h d hd).choose := dif_pos hd
    rw [e]; exact (h d hd).choose_spec
  obtain ⟨v₀, m₀⟩ := List.exists_mem_of_ne_nil s ne
  have mono : ∀ d ∈ T, ∀ d' ∈ T, d ≤ d' → F d ≤ F d' := by
    intro d hd d' hd' l
    rcases v₀.chain.total ((hF d hd).2 v₀ m₀) ((hF d' hd').2 v₀ m₀) with c | c
    · exact c
    · have := Submodule.finrank_mono c
      rw [(hF d hd).1, (hF d' hd').1] at this
      obtain rfl : d = d' := le_antisymm l this
      exact le_rfl
  obtain ⟨g, hg⟩ := exists_equiv_flag T F (std N) mono (fun d _ d' _ l => std_mono l)
    (fun d hd => (hF d hd).1.trans (finrank_std (hT d hd)).symm)
  obtain ⟨γ, hγ⟩ : IsUnit (LinearMap.toMatrix' g.toLinearMap) :=
    LinearMap.isUnit_toMatrix'_iff.2 ((Module.End.isUnit_iff _).2 g.bijective)
  have hl : γ.val.mulVecLin = g.toLinearMap := hγ ▸ Matrix.toLin'_toMatrix' _
  refine ⟨γ, fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
  rintro _ ⟨d, hd, rfl⟩
  refine ⟨F d, (hF d hd).2 u hu, ?_⟩
  show (F d).map γ.val.mulVecLin = std N d
  rw [hl]; exact hg d hd

variable [NumberField K] {p : ℕ} [Fact p.Prime] (X : Side p K)
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K)) (π : Submodule R (GA K N → W))

theorem col_bij {T : Finset ℕ} (hT : ∀ d ∈ T, d ≤ N) :
    (colSys X S π (standardFlagOfType N T)).IsMap (pSys X S π (shT T) fun _ => False) Subtype.val id id ∧
    Function.Bijective ((colSys X S π (standardFlagOfType N T)).map (pSys X S π (shT T) fun _ => False) id id) := by
  have v := valid_col X S π (standardFlagOfType N T)
  have w : (pSys X S π (shT T) fun _ => False).Valid := valid_pSys ((good_shT T).pair good_false)
  have carry_sh {s : List (SubspaceFlagVertex K N)} (c : ∀ v ∈ s, standardFlagOfType N T ⊆ v.fl) : shT T s :=
    fun d hd => ⟨std N d, finrank_std (hT d hd), fun v hv => c v hv ⟨d, hd, rfl⟩⟩
  have subcol {s : List (SubspaceFlagVertex K N)} {a : GA K N → W} :
      a ∈ (colSys X S π (standardFlagOfType N T)).sub s ↔ if ∀ v ∈ s, standardFlagOfType N T ⊆ v.fl then a ∈ coef S (cong p K N) π else a = 0 := by
    simp only [colSys]; split_ifs <;> simp
  have m : (colSys X S π (standardFlagOfType N T)).IsMap (pSys X S π (shT T) fun _ => False) Subtype.val id id := by
    refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun s _ a ha => ?_,
      fun s _ a _ z => ?_⟩
    · rw [List.map_id, id, mem_sub_pSys]
      rw [subcol] at ha
      split_ifs at ha with c
      · rw [if_pos (carry_sh c)]; exact ha
      · split_ifs <;> simp [ha]
    · rw [List.map_id, id, mem_null_pSys]
      refine .inr (funext fun x => z x ?_)
      simp [Side.alive, Side.Allows]
  have carry_of {s : List (SubspaceFlagVertex K N)} (h : (colSys X S π (standardFlagOfType N T)).sub s ≠ ⊥) : ∀ v ∈ s, standardFlagOfType N T ⊆ v.fl := by
    by_contra c
    exact h (by simp only [colSys]; rw [if_neg c])
  refine ⟨m, End.injective_map m v w (fun s a ha => ?_) (fun s γ ne h h' => ?_), fun y => LinearMap.mem_range.1 ?_⟩
  · rw [mem_null_pSys] at ha
    rcases ha with ha | rfl
    · exact ha.elim
    · exact zero_mem _
  · have c := carry_of h
    have c' := carry_of h'
    have mem : γ ∈ flagStabilizer (standardFlagOfType N T) := by
      refine mem_flagStabilizer.2 fun E hE => ?_
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil s ne
      have ne' : s.map ((pSys X S π (shT T) fun _ => False).act γ) ≠ [] := by simpa using ne
      refine End.eq_of_shares ne' (shares_move' (fun v hv => c v hv hE) γ) (fun v hv => c' v hv hE) (finrank_move γ E)
    exact ⟨⟨γ, mem⟩, rfl⟩
  · induction y using Sys.Ch.ind with
    | of s a ha =>
      by_cases ne : s = []
      · subst ne; rw [Sys.of_eq_zero (.inl rfl)]; exact zero_mem _
      rw [mem_sub_pSys] at ha
      split_ifs at ha with hs
      · obtain ⟨γ, hγ⟩ := exists_move_std hT ne hs
        have ha' : a ∈ (pSys X S π (shT T) fun _ => False).sub s := by rw [mem_sub_pSys, if_pos hs]; exact ha
        rw [← w.of_act γ ha']
        have hc : (pSys X S π (shT T) fun _ => False).ρ γ a ∈ (colSys X S π (standardFlagOfType N T)).sub
            (s.map ((pSys X S π (shT T) fun _ => False).act γ)) := by
          rw [subcol, if_pos (show ∀ v ∈ List.map ((pSys X S π (shT T) fun _ => False).act γ) s, standardFlagOfType N T ⊆ v.fl from
            fun v hv => hγ v hv)]
          have := w.sub_act γ s a ha'
          rw [mem_sub_pSys] at this
          split_ifs at this
          · exact this
          · exact absurd ((good_shT T).act γ s hs) ‹_›
        exact ⟨_, (m.map_of hc).trans (by simp)⟩
      · rw [ha, Sys.of_null (zero_mem _)]; exact zero_mem _
    | add _ _ a b => exact add_mem a b

theorem finiteHomology_sharedFlagType {T : Finset ℕ} (hT : ∀ d ∈ T, d ≤ N)
    (fin : ∀ i, Module.Finite R ((valid_col X S π (standardFlagOfType N T)).isDifferentialGraded₂.cx.homology i)) : HasFiniteRelativeHomology X S π (shT T) fun _ => False := by
  intro w i
  obtain ⟨m, bij⟩ := col_bij X S π hT
  exact finite_of_bij _ w.isDifferentialGraded₂ (m.isHom (valid_col X S π _) w) bij i (fin i)

end ArtinAllFieldsProofs.NeatLevelResolution
