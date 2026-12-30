import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.EmptySupport.TripleSequence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

section
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]
  (h : IsDifferentialGraded R M) (k : IsDifferentialGraded R N)

theorem isIso_toHom {f : M →ₗ[R] N} (hf : IsHom 0 f) (bij : Function.Bijective f) : IsIso (h.toHom k f) := by
  have (i : ℤ) : IsIso ((h.toHom k f).f i) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun a b e => h.val_injective (bij.1 ?_), fun y => ?_⟩
    · exact (h.val_toHom k hf a).symm.trans ((congrArg (k.val i) e).trans (h.val_toHom k hf b))
    · obtain ⟨x, e⟩ := bij.2 (k.val i y)
      exact ⟨⟨h.part (-i) x, h.part_mem _ _⟩, k.val_injective ((h.val_toHom k hf _).trans
        ((hf.deg.map_part h k (-i) x).trans (by rw [e, add_zero, k.part_self (k.val_mem y)])))⟩
  exact HomologicalComplex.Hom.isIso_of_components _

theorem finite_of_bij {f : M →ₗ[R] N} (hf : IsHom 0 f) (bij : Function.Bijective f) (i : ℤ)
    (fin : Module.Finite R (h.cx.homology i)) : Module.Finite R (k.cx.homology i) := by
  have := isIso_toHom h k hf bij
  exact Module.Finite.equiv (HomologicalComplex.homologyMapIso (asIso (h.toHom k f)) i).toLinearEquiv

theorem finite_of_bij' {f : M →ₗ[R] N} (hf : IsHom 0 f) (bij : Function.Bijective f) (i : ℤ)
    (fin : Module.Finite R (k.cx.homology i)) : Module.Finite R (h.cx.homology i) := by
  have := isIso_toHom h k hf bij
  exact Module.Finite.equiv (HomologicalComplex.homologyMapIso (asIso (h.toHom k f)) i).symm.toLinearEquiv

theorem finite_of_subsingleton [Subsingleton M] (i : ℤ) : Module.Finite R (h.cx.homology i) := by
  have z : IsZero (h.cx.X i) := by
    have : Subsingleton (h.cx.X i) := ⟨fun a b => h.val_injective (Subsingleton.elim _ _)⟩
    exact ModuleCat.isZero_of_subsingleton _
  have : Subsingleton (h.cx.homology i) :=
    ModuleCat.isZero_iff_subsingleton.mp (IsZero.of_epi (h.cx.homologyπ i) (IsZero.of_mono (h.cx.iCycles i) z))
  exact Module.Finite.of_finite
end

section
variable {K : Type} [Field K] {N : ℕ}

def shT (T : Finset ℕ) (s : List (SubspaceFlagVertex K N)) : Prop := ∀ d ∈ T, ∃ F : CoordSubspace K N, Module.finrank K F = d ∧ Shares s F

def unionP (L : List (Finset ℕ)) (s : List (SubspaceFlagVertex K N)) : Prop := ∃ T ∈ L, shT T s

def L₀ (N : ℕ) : List (Finset ℕ) := (List.range (N - 1)).map fun d => {d + 1}

structure Good (P : List (SubspaceFlagVertex K N) → Prop) : Prop where
  anti : ∀ ⦃t s : List (SubspaceFlagVertex K N)⦄, t ≠ [] → t ⊆ s → P s → P t
  act : ∀ (γ : GeneralLinearOver K N) s, P s → P (s.map (γ • ·))

theorem Good.pair {ok bd : List (SubspaceFlagVertex K N) → Prop} (a : Good ok) (b : Good bd) : IsPair ok bd :=
  ⟨a.anti, b.anti, a.act, b.act⟩

theorem good_false : Good (fun _ : List (SubspaceFlagVertex K N) => False) := ⟨fun _ _ _ _ h => h, fun _ _ h => h⟩

theorem good_and {P Q : List (SubspaceFlagVertex K N) → Prop} (a : Good P) (b : Good Q) : Good (fun s => P s ∧ Q s) :=
  ⟨fun _ _ ne ts h => ⟨a.anti ne ts h.1, b.anti ne ts h.2⟩, fun γ s h => ⟨a.act γ s h.1, b.act γ s h.2⟩⟩

theorem shares_move' {s : List (SubspaceFlagVertex K N)} {F : CoordSubspace K N} (h : Shares s F) (γ : GeneralLinearOver K N) :
    Shares (s.map (γ • ·)) (CoordSubspace.move γ F) :=
  List.forall_mem_map.2 fun _ m => ⟨F, h _ m, rfl⟩

theorem finrank_move (γ : GeneralLinearOver K N) (F : CoordSubspace K N) : Module.finrank K (CoordSubspace.move γ F) = Module.finrank K F :=
  (Submodule.equivMapOfInjective γ.val.mulVecLin (Matrix.mulVec_injective_of_isUnit γ.isUnit) F).finrank_eq.symm

theorem good_shT (T : Finset ℕ) : Good (shT (K := K) (N := N) T) :=
  ⟨fun _ _ _ ts h d hd => let ⟨F, e, sh⟩ := h d hd; ⟨F, e, fun v hv => sh v (ts hv)⟩,
   fun γ _ h d hd => let ⟨F, e, sh⟩ := h d hd; ⟨_, (finrank_move γ F).trans e, shares_move' sh γ⟩⟩

theorem good_union (L : List (Finset ℕ)) : Good (unionP (K := K) (N := N) L) :=
  ⟨fun _ _ ne ts ⟨T, m, h⟩ => ⟨T, m, (good_shT T).anti ne ts h⟩, fun γ s ⟨T, m, h⟩ => ⟨T, m, (good_shT T).act γ s h⟩⟩

theorem unionP_L₀ {s : List (SubspaceFlagVertex K N)} : unionP (L₀ N) s ↔ ∃ F : CoordSubspace K N, F ≠ ⊥ ∧ F ≠ ⊤ ∧ Shares s F := by
  constructor
  · rintro ⟨T, m, h⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 m
    obtain ⟨F, e, sh⟩ := h (d + 1) (Finset.mem_singleton_self _)
    rw [List.mem_range] at hd
    refine ⟨F, fun b => ?_, fun t => ?_, sh⟩
    · rw [b, finrank_bot] at e; omega
    · rw [t, finrank_top, Module.finrank_fin_fun] at e; omega
  · rintro ⟨F, b, t, sh⟩
    have h0 : Module.finrank K F ≠ 0 := fun e => b (Submodule.finrank_eq_zero.1 e)
    have hN : Module.finrank K F ≤ N := (Submodule.finrank_le F).trans_eq (Module.finrank_fin_fun K)
    have hN' : Module.finrank K F ≠ N := fun e => t (Submodule.eq_top_of_finrank_eq (e.trans (Module.finrank_fin_fun K).symm))
    refine ⟨{Module.finrank K F}, List.mem_map.2 ⟨Module.finrank K F - 1, List.mem_range.2 (by omega), ?_⟩, ?_⟩
    · congr 1; omega
    · intro d hd
      rw [Finset.mem_singleton] at hd
      exact ⟨F, hd.symm, sh⟩
end

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K)) (π : Submodule R (GA K N → W))

theorem valid_share : (pSys X S π (unionP (L₀ N)) fun _ => False).Valid := valid_pSys ((good_union _).pair good_false)

abbrev sharedSubspaceComplex : ArtinAllFields.OperatorCalculus.Cx R := (valid_share X S π).isDifferentialGraded₂.cx

omit [Fact p.Prime] in
theorem mem_alive_empty_iff_shares_trivial {s : List (SubspaceFlagVertex K N)} {x : GA K N} : x ∈ X.alive ∅ s ↔ ∀ F, Shares s F → F = ⊥ ∨ F = ⊤ := by
  simp [Side.alive, Side.Allows]

omit [Fact p.Prime] in
theorem mem_alive_univ_support {s : List (SubspaceFlagVertex K N)} {x : GA K N} : x ∈ X.alive .univ s := by
  simp [Side.alive, Side.Allows]

theorem finite_empty_of [IsNoetherianRing R] (i : ℤ) (hU : Module.Finite R ((functionChainComplex X S π .univ).homology i))
    (hB : Module.Finite R ((sharedSubspaceComplex X S π).homology (i + 1))) : Module.Finite R ((functionChainComplex X S π ∅).homology i) := by
  have v₁ := valid_share X S π
  have v₂ := X.valid_sys (S := S) (U := cong p K N) (π := π) (A := .univ)
  have v₃ := X.valid_sys (S := S) (U := cong p K N) (π := π) (A := ∅)
  obtain ⟨-, hr, -, -, su⟩ := X.exact_rel (S := S) (U := cong p K N) (π := π) (Set.empty_subset (Set.univ : Set (Pos K)))
  have hrm : (X.sys (coef S (cong p K N) π) .univ).IsMap (X.sys (coef S (cong p K N) π) ∅) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m,
      fun _ _ _ _ z => by rw [List.map_id]; exact fun a m => z a fun F s => (m F s).imp_right (.imp_right fun h => h.elim)⟩
  have him : (pSys X S π (unionP (L₀ N)) fun _ => False).IsMap (X.sys (coef S (cong p K N) π) .univ) id id id := by
    refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun s _ a m => ?_,
      fun s _ a _ z => ?_⟩
    · rw [mem_sub_pSys] at m
      show a ∈ coef S (cong p K N) π
      split_ifs at m
      · exact m
      · exact m ▸ zero_mem _
    · rw [mem_null_pSys] at z
      obtain (z | rfl) := z
      · exact z.elim
      · exact zero_mem _
  let ii := (pSys X S π (unionP (L₀ N)) fun _ => False).map (X.sys (coef S (cong p K N) π) .univ) id id
  let r := (X.sys (coef S (cong p K N) π) .univ).map (X.sys (coef S (cong p K N) π) ∅) id id
  have ei {s f} (m : f ∈ (pSys X S π (unionP (L₀ N)) fun _ => False).sub s) : ii (Sys.of _ s f) = Sys.of _ s f :=
    (him.map_of m).trans (by simp)
  have er {s f} (m : f ∈ (X.sys (coef S (cong p K N) π) .univ).sub s) : r (Sys.of _ s f) = Sys.of _ s f :=
    (hrm.map_of m).trans (by simp)
  have inj : Function.Injective ii := by
    rw [← LinearMap.ker_eq_bot, him.ker v₁ v₂, Submodule.span_eq_bot]
    rintro _ ⟨s, f, -, z, rfl⟩
    refine Sys.of_null (mem_null_pSys.2 (.inr ?_))
    funext x
    exact z x (mem_alive_univ_support X)
  have ex : Function.Exact ii r := by
    refine LinearMap.exact_of_comp_eq_zero_of_ker_le_range (Sys.hom_ext fun s ne f m => ?_) ?_
    · have m' : f ∈ (X.sys (coef S (cong p K N) π) .univ).sub s := by
        have := him.sub s ne f m; rwa [List.map_id] at this
      rw [LinearMap.comp_apply, ei m, er m', LinearMap.zero_apply]
      refine Sys.of_null fun x hx => ?_
      rw [mem_sub_pSys] at m
      split_ifs at m with hs
      · obtain ⟨F, b, t, sh⟩ := unionP_L₀.1 hs
        exact ((mem_alive_empty_iff_shares_trivial X).1 hx F sh).elim (fun e => (b e).elim) fun e => (t e).elim
      · rw [m]; rfl
    · rw [hrm.ker v₂ v₃, Submodule.span_le]
      rintro _ ⟨s, f, m, z, rfl⟩
      by_cases hs : unionP (L₀ N) s
      · refine ⟨_, ei (mem_sub_pSys.2 ?_)⟩
        rw [if_pos hs]; exact m
      · have f0 : f = 0 := by
          funext x
          refine z x ((mem_alive_empty_iff_shares_trivial X).2 fun F sh => ?_)
          by_contra c
          exact hs (unionP_L₀.2 ⟨F, fun e => c (.inl e), fun e => c (.inr e), sh⟩)
        rw [f0, Sys.of_null (zero_mem _)]
        exact zero_mem _
  obtain ⟨w, se⟩ := shortExact_toHom v₁.isDifferentialGraded₂ v₂.isDifferentialGraded₂ v₃.isDifferentialGraded₂ (him.isHom v₁ v₂) hr inj ex su
  exact fin_right se i hU hB

end ArtinAllFieldsProofs.NeatLevelResolution
