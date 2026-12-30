import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.ConjugateGeneratorsFinite
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.CommutatorsAndCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.FreeFinitelyGenerated

namespace AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
open AbsoluteGrothendieck.SecondMomentDistributions
variable (p : ℕ) [Fact p.Prime]

theorem mark_fin {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (hP : ProP p F) {n : ℕ}
    (x : Fin n → F) (hG : Gens p x)
    (hx : ∀ (k : ℕ) (χ : F →* Multiplicative (ZMod (p ^ k))), IsLocallyConstant χ → χ (List.ofFn x).prod = 1)
    (N : Subgroup F) (hNo : IsOpen (N : Set F)) (hNn : N.Normal) :
    ∃ x' : Fin n → F, (∀ c, IsConj (x c) (x' c)) ∧ (List.ofFn x').prod ∈ N := by
  obtain ⟨k, hk⟩ := hP N hNo hNn
  have hidx : N.index ≠ 0 := by rw [hk]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : N.FiniteIndex := ⟨hidx⟩
  have hQ : IsPGroup p (F ⧸ N) := IsPGroup.of_card (n := k) (by rw [← hk]; rfl)
  let y : Fin n → F ⧸ N := fun c => (x c : F ⧸ N)
  have hlc : ∀ {M : Type} [Group M] (χ : F ⧸ N →* M), IsLocallyConstant (χ.comp (QuotientGroup.mk' N)) :=
    fun χ => isLocallyConstant_of_open_le_ker _ N hNo fun w hw => by
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff w).2 hw, map_one]
  have hy : Subgroup.closure (Set.range y) = ⊤ := by
    by_contra hne
    obtain ⟨χ, hχ1, hχ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ge_char p (F ⧸ N) hQ _ hne
    apply hχ1
    have h0 := hG (χ.comp (QuotientGroup.mk' N)) (hlc χ) fun i => hχ _ (Subgroup.subset_closure ⟨i, rfl⟩)
    ext q
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h0 q)
  have hprod : (List.ofFn y).prod ∈ commutator (F ⧸ N) := by
    apply mem_commutator_of_characters_eq_one hQ
    intro j χ
    have := hx j (χ.comp (QuotientGroup.mk' N)) (hlc χ)
    rw [MonoidHom.comp_apply, map_prod_ofFn] at this
    exact this
  obtain ⟨u, hu⟩ := exists_prod_conj_eq_one hQ y hy hprod
  choose v hv using fun c => QuotientGroup.mk_surjective (u c)
  refine ⟨fun c => v c * x c * (v c)⁻¹, fun c => isConj_iff.2 ⟨v c, rfl⟩, ?_⟩
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_prod_ofFn]
  have e : (fun i => QuotientGroup.mk' N (v i * x i * (v i)⁻¹)) = fun c => u c * y c * (u c)⁻¹ := by
    funext c
    show QuotientGroup.mk' N (v c * x c * (v c)⁻¹) = u c * (x c : F ⧸ N) * (u c)⁻¹
    simp only [map_mul, map_inv, QuotientGroup.mk'_apply, hv]
  rw [e]
  exact hu

theorem markingTheorem_holds₂ : MarkingTheorem p := by
  intro F _ _ _ _ _ _ n x hP hG hx
  let ι := {N : Subgroup F // IsOpen (N : Set F) ∧ N.Normal}
  let S : ι → Set (Fin n → F) := fun N => {x' | (∀ c, IsConj (x c) (x' c)) ∧ (List.ofFn x').prod ∈ N.1}
  have hC : IsClosed {x' : Fin n → F | ∀ c, IsConj (x c) (x' c)} := by
    have : {x' : Fin n → F | ∀ c, IsConj (x c) (x' c)} =
        Set.range (fun u : Fin n → F => fun c => u c * x c * (u c)⁻¹) := by
      ext x'
      simp only [Set.mem_setOf_eq, Set.mem_range, isConj_iff]
      constructor
      · intro h
        choose u hu using h
        exact ⟨u, funext hu⟩
      · rintro ⟨u, rfl⟩ c
        exact ⟨u c, rfl⟩
    rw [this]
    exact (isCompact_range (continuous_pi fun c =>
      ((continuous_apply c).mul continuous_const).mul (continuous_apply c).inv)).isClosed
  have hprodc : Continuous fun x' : Fin n → F => (List.ofFn x').prod := by
    have : (fun x' : Fin n → F => (List.ofFn x').prod) = fun x' => ((List.finRange n).map fun i => x' i).prod := by
      funext x'
      rw [List.ofFn_eq_map]
    rw [this]
    exact continuous_list_prod (f := fun i (a : Fin n → F) => a i) _ fun i _ => continuous_apply i
  have hS : ∀ N : ι, IsClosed (S N) := fun N =>
    hC.inter ((Subgroup.isClosed_of_isOpen _ N.2.1).preimage hprodc)
  have hne : ∀ N : ι, (S N).Nonempty := fun N => by
    obtain ⟨x', h1, h2⟩ := mark_fin p hP x hG hx N.1 N.2.1 N.2.2
    exact ⟨x', h1, h2⟩
  have hdir : Directed (· ⊇ ·) S := by
    intro N M
    have := N.2.2
    have := M.2.2
    refine ⟨⟨N.1 ⊓ M.1, N.2.1.inter M.2.1, inferInstance⟩, ?_, ?_⟩
    · rintro x' ⟨h1, h2⟩
      exact ⟨h1, (Subgroup.mem_inf.1 h2).1⟩
    · rintro x' ⟨h1, h2⟩
      exact ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have : Nonempty ι := ⟨⟨⊤, isOpen_univ, inferInstance⟩⟩
  obtain ⟨x', hx'⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir hne
    (fun N => (hS N).isCompact) hS
  rw [Set.mem_iInter] at hx'
  refine ⟨x', (hx' ⟨⊤, isOpen_univ, inferInstance⟩).1, ?_⟩
  by_contra hne1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := (List.ofFn x').prod)) (Set.mem_compl_singleton_iff.2 (Ne.symm hne1))
  have h3 := (hx' ⟨N.toSubgroup, N.isOpen', N.isNormal'⟩).2
  exact hN h3 (Set.mem_singleton _)

end AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
