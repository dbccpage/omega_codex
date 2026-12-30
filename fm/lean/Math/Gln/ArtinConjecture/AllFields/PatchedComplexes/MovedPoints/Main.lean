import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Tower
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MovedPoints
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
open scoped PolarWords
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n k : ℕ} {O Γ Γ' R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] [CommRing R] [CommRing R']
  {Pa : Patched E O} {e : ℕ → Bool} {z : List (S.LevelClassGroup → S.𝔸 O (k + 1))} {δ : S.Tor (n + 1) →ₜ* Γ} {y : (ℕ → Iwasawa O Γ) →+* R}
  {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} (H : Pa.Imports)

theorem MovedWordValuesOverField.descend {K K' : Type} [Field K] [Field K'] {y : _ →+* K} (g : K →+* K') (u : IsUltraMove Pa z (δ.comp (EisensteinContinuation₃.head S _ _)) y)
    (o : MovedWordValuesOverField Pa z e δ (g.comp y) w) : MovedWordValuesOverField Pa z e δ y w := by
  have c : OperatorCalculus.Cuts y _ _ := o.1.of_ker (fun a h => by simpa using h) fun a h => by simpa using h
  exact ⟨c, (Ideal.map_eq_bot_iff_of_injective g.injective).1 ((c.ideal_map g).symm.trans o.2),
    o.3.imp fun _ h f r a b => (val_field c g).1 (by rw [map_mul]; exact h f _ a (u.isLimitValue_map g b))⟩

include H
section
variable [IsLocalRing R] (h : Pa.IsGoodPt z e δ y) (hw : Pa.IsMoveWord z e δ y w)
include h hw

theorem at_stalk [IsCNL R'] [PerfectField (ResidueField R')] (g : R →+* R') [IsLocalHom g] :
    ∃ (R₀ : Type) (_ : CommRing R₀) (_ : IsCNL R₀) (y₀ : _ →+* R₀) (ι : R₀ →+* R'), IsLocalHom ι ∧ ι.comp y₀ = g.comp y ∧ Pa.IsGoodPt z e δ y₀ ∧
      ∃ 𝔞 val, Out Pa z e δ y₀ (((eisFrom S _ O (k + 1)).map (push O δ)).map (base y₀)) w 𝔞 val := by
  have h₁ := (good_map (isUltraMove_of_isGoodPt H h) g).2 h
  have w₁ := (word_map (isUltraMove_of_isGoodPt H h) g).2 (isMoveWord_iff.1 hw)
  obtain ⟨R₀, _, _, _, y₀, ι, st, loc, -, eq, ul⟩ := lowStalk (S := S) (good_p h₁) (g.comp y)
  have u₀ : IsUltraMove Pa z (δ.comp (EisensteinContinuation₃.head S _ _)) y₀ := ⟨H, h.1, h₁.ultra.imp fun _ h => ⟨h.1, ul _ _ _ h.2⟩⟩
  rw [← eq] at h₁ w₁
  have h₀ := (good_map u₀ ι).1 h₁
  exact ⟨R₀, _, ‹_›, y₀, ι, loc, eq, h₀, tow H (Nat.le_of_succ_le_succ h.le) h₀ st (good_free h₀) ((word_map u₀ ι).1 w₁)⟩

theorem closed : MovedWordValuesOverField Pa z e δ ((residue R).comp y) w := by
  obtain ⟨K, _, _, ⟨g⟩⟩ : ∃ (K : Type) (_ : Field K), PerfectField K ∧ Nonempty (ResidueField R →+* K) :=
    ⟨AlgebraicClosure (ResidueField R), inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  have : IsCNL K := {}
  have := perfect (r := .id K) Function.surjective_id
  obtain ⟨R₀, _, _, y₀, ι, _, eq, h₀, _, _, o⟩ := at_stalk H h hw (g.comp (residue R))
  have := o.field H h₀ (good_free h₀).map_le ι
  rw [eq] at this
  exact .descend g ((isUltraMove_of_isGoodPt H h).map _) this

theorem cuts_nil [IsNoetherianRing R] [FFinite p R] (nil : IsNilpotent ((eisFrom S _ O (k + 1)).map ((base y).pull δ))) :
    OperatorCalculus.Cuts y (Pa.onSeq δ e w) (topDeg F (n + 1)) ∧ OperatorCalculus.ideal y (Pa.onSeq δ e w) (topDeg F (n + 1)) ≠ ⊤ := by
  obtain ⟨R', _, _, g, _, _, inj⟩ : ∃ (R' : Type) (_ : CommRing R') (_ : IsCNL R') (g : R →+* R'), PerfectField (ResidueField R') ∧ IsLocalHom g ∧ Function.Injective g := by
    have := charP (good_p h)
    obtain ⟨R', _, g, r, ⟨_, su, -, fl⟩, eq⟩ := exists_isStalk p ((algebraMap _ (AlgebraicClosure (ResidueField R))).comp (residue R))
    have : IsLocalHom (r.comp g) := by rw [eq]; infer_instance
    let := g.toAlgebra
    have loc : IsLocalHom (algebraMap R R') := isLocalHom_of_comp g r
    have : Module.Flat R R' := fl
    have : Module.FaithfullyFlat R R' := .of_flat_of_isLocalHom
    exact ⟨R', _, ‹_›, g, perfect su, loc, FaithfulSMul.algebraMap_injective R R'⟩
  obtain ⟨R₀, _, _, y₀, ι, _, eq, h₀, _, _, ⟨_, o, -⟩, -⟩ := at_stalk H h hw g
  have ev (a) : ι (y₀ a) = g (y a) := RingHom.congr_fun eq a
  have ri : OperatorCalculus.Riesz y (Pa.onSeq δ e w) := o.3.of_ker (fun a ha => nil.imp fun m hm => inj (by
    have := Ideal.pow_mem_pow (Ideal.mem_map_of_mem ι (Ideal.Quotient.eq_zero_iff_mem.1 ha)) m
    rw [ev, Ideal.map_map, show ι.comp (base y₀) = g.comp (base y) from congrArg base eq, ← Ideal.map_map, ← Ideal.map_pow,
      show ((eisFrom S _ O (k + 1)).map (push O δ)).map (base y) = _ from Ideal.map_map (push O δ).toRingHom (base y)] at this
    erw [hm] at this
    simpa using this)) fun a ha => (isUnit_map_iff g _).1 <| ev a ▸
      ((isUnit_map_iff (residue R₀) (y₀ a)).1 (ha.map (Ideal.Quotient.factor (good_free h₀).map_le))).map ι
  have f := closed H h hw
  have c : OperatorCalculus.Cuts y (Pa.onSeq δ e w) (topDeg F (n + 1)) := f.1.of_residue ri
  exact ⟨c, fun k => by have := f.2; rw [c.ideal_map, k, Ideal.map_top] at this; exact top_ne_bot this⟩
end

variable [IsCNL R]

theorem wordsDefineIdeal_movedModuleIdeal (h : Pa.IsGoodPt z e δ y) : ∀ w, Pa.IsMoveWord z e δ y w → WordsDefineIdeal Pa e δ y w (Pa.movedModuleIdeal z e δ y) := by
  refine Classical.epsilon_spec (p := fun I => ∀ w, Pa.IsMoveWord z e δ y w → WordsDefineIdeal Pa e δ y w I) ?_
  obtain ⟨w₀, h₀⟩ := exists_exact H h
  have f := closed H h (isMoveWord_iff.2 h₀.mono)
  obtain ⟨I, d⟩ := OperatorCalculus.exists_defines (x := y) (J := maximalIdeal R) f.1
  refine ⟨I, fun w hw => ?_⟩
  obtain ⟨J, d'⟩ := OperatorCalculus.exists_defines (x := y) (J := maximalIdeal R) (closed H h hw).1
  exact f.unique H h (isMoveWord_iff.1 hw) (good_free h).2 d d' ▸ d'

theorem Word.df (hw : Word Pa z e δ y ⊥ w) (h : Pa.IsGoodPt z e δ y) : WordsDefineIdeal Pa e δ y w (Pa.movedModuleIdeal z e δ y) := wordsDefineIdeal_movedModuleIdeal H h w (isMoveWord_iff.2 hw.mono)

end ArtinAllFields.CyclicPatchedModules.MovedPoints
