import Gln.ArtinConjecture.AllFields.PatchedComplexes.LevelRaising.AdditionalPrime
import Gln.ArtinConjecture.AllFields.PatchedComplexes.LevelRaising.Arithmetic
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPoint
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O}

theorem Patched.Imports.raise (H : Pa.Imports) {T : F.Lev} (hS : S.Polar) (hT : T.Polar) (le : S ≤ T) [IsLocalRing R] [IsArtinianRing R]
    {δ : T.Tor (n + 2) →ₜ* Γ} (par : IsPar δ) {δ₀} (hδ : δ₀ = δ.comp (S.toTor T _ le_rfl)) {x : Pt O Γ R} (seed : T.IsSeedPt (x.pull δ).centre)
    (unr : T.Unr S (x.pull δ)) (reg : T.IsRegularPt (x.pull δ).centre) (on : Pa.toEnds.IsPointOfLocus (fun _ => true) (x.pull δ₀))
    (roots : ∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ →
      Pa.toEnds.hecke (x.pull δ₀) (F.prime w) = ∏ i, (1 - Polynomial.C (x.chr (δ (T.emb i (T.loc w φ))) : R) * Polynomial.X))
    {z} (hz : Pa.IsSeedWord δ₀ x.centre z) :
    Pa.toEnds.IsPointOfLocus (fun _ => true) (x.pull δ) ∧ ∃ z', Pa.IsSeedWord δ x.centre z' ∧ ∀ (a : Name T T _) r,
      OperatorCalculus.Val x (Pa.on δ₀ (fun _ => true) z) (topDeg F (n + 2)) ((Pa.ch δ₀).op _ a) r →
      OperatorCalculus.Val x (Pa.on δ (fun _ => true) z') (topDeg F (n + 2)) ((Pa.ch δ).op _ a) r := by
  have cu := H.cuts hS (fun _ => true) hz (LevelRaising.nil_of_seed on.nil.seed).1 fun _ => not_not.1
  have bot := (H.ideal_eq hS (fun _ => true) hz on.nil).trans on.eq_bot
  choose v hv using cu.exists_val
  have uniq {f r} (h : OperatorCalculus.Val x (Pa.on δ₀ (fun _ => true) z) (topDeg F (n + 2)) f r) : v f = r := sub_eq_zero.1 (bot.le ((hv f).iff.1 h))
  let vZ (V : F.Lev) l := v ((Pa.ch δ₀).Z _ V l)
  let vH w i := v ((Pa.ch δ₀).hecke _ (F.prime w) i)
  let P (V : F.Lev) := ∃ 𝒮, (∀ J, (fun _ => J) ∈ 𝒮 ↔ (fun _ => J) ∈ T.ends (fun _ => true) (n + 2)) ∧
    ∃ z, LevelRaising.Raised (Pa.ch (δ.comp (V.toTor T _ le_rfl))) x (topDeg F (n + 2)) vZ vH 𝒮 z
  obtain ⟨𝒮, cs, z₁, h⟩ : P T := by
    refine LevelRaising.induction_full hS.1 hT.1 le ⟨S.ends _ _, LevelRaising.const_mem_ends _, z, ?_⟩ ?_
    · rw [← hδ]
      exact ⟨isSupport_ends _, hz.letter, fun l m => (LevelRaising.isUnit_val H hS le_rfl hz cu bot (hz.letter l m) (hv _)).2 (hz.unit l m),
        LevelRaising.good_of_cuts cu bot, fun _ _ _ _ => OperatorCalculus.RankOneValues.val_iff.1 (hv _), fun _ _ _ => OperatorCalculus.RankOneValues.val_iff.1 (hv _)⟩
    rintro V hV SV w m hw ⟨𝒮, cs, z₁, h⟩
    obtain ⟨φ, fr⟩ : ∃ φ : F.G, w.IsFrob F.G φ := let ⟨φ, h⟩ := w.exists_isFrob F.K; ⟨⟨φ, h.1⟩, h⟩
    have wS : w ∉ S := fun h => hw (SV h)
    rw [show δ.comp (V.toTor T _ le_rfl) = (δ.comp ((V.add w).toTor T _ le_rfl)).comp (V.toTor _ _ le_rfl) from
      ContinuousMonoidHom.ext fun t => congrArg δ (funext fun i => (levelNormHom_levelNormHom V (V.add w) T le_rfl le_rfl (fun _ h => .inl h.1) (t i)).symm)] at h
    refine ⟨_, fun J => (LevelRaising.const_mem_raise (V.le_add w) 𝒮 J).trans (cs J), h.add hw fr ((H.ample hV Γ).basic _ _ h.supp)
      ((H.ample hV Γ).level hw φ fr _ _ h.supp) (fun k => ?_) ?_ (fun g i => of O (δ (T.emb i (T.loc w g)))) (fun g i => ?_) (fun g hg i => ?_)
      (fun i k ne => ?_) fun i => ?_⟩
    · exact LevelRaising.infinite_order unr reg seed.eis_le le m wS fr (Fld.Lev.Sd.lower_toCl SV φ ▸ (lower SV).toMonoidHom.isOfFinOrder k)
    · rw [Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal, ← map_natCast (x.pull δ)]; exact seed.eis_le p_mem_eis
    · refine congrArg (fun t => of O (δ t)) ((torMap_emb _ _ _).trans (congrArg _ ?_))
      by_cases hg : g ∈ w.D ⊓ F.G
      · exact levelNormHom_loc _ _ _ (V.mem_add_self w) hg.2
      · rw [loc_of_not_mem_D _ hg, loc_of_not_mem_D _ hg, map_one]
    · rw [← Pt.coe_chr, ← Pt.chr_pull, unr w wS g hg]; rfl
    · simpa [Pt.pull_apply] using LevelRaising.distinct unr reg seed.eis_le m wS fr i k ne
    · refine (uniq (H.val_hecke hS hz on.nil wS i)).trans ?_
      rw [roots w m wS φ fr, ← Polynomial.coeff_map, Polynomial.map_prod]
      simp [Pt.coe_chr]
  rw [show δ.comp (T.toTor T _ le_rfl) = δ by rw [toTor_self]; rfl] at h
  replace h := h.support H hT.1 reg (isSupport_ends _) cs
  obtain ⟨z₂, h₂⟩ := H.exists_seedWord hT.1 (𝔰 := x.centre) hT.hypP par seed
  obtain ⟨y, ln⟩ := h.good.line
  obtain ⟨a, k⟩ := ln.sandwich (OperatorCalculus.RankOneValues.rho _ _ (Pa.on δ (fun _ => true) z₂))
  obtain ⟨z', e, s₁, s₂⟩ : ∃ z', Pa.on δ (fun _ => true) z' = (Pa.ch δ).word _ z₁ ^ a * Pa.on δ (fun _ => true) z₂ * (Pa.ch δ).word _ z₁ ^ a ∧
      (∀ l ∈ z', l ∈ z₁ ∨ l ∈ z₂) ∧ z₂ ⊆ z' := by
    clear k
    induction a with
    | zero => exact ⟨z₂, by rw [pow_zero, one_mul, mul_one], fun _ => .inr, fun _ => id⟩
    | succ a ih =>
      obtain ⟨z', e, s₁, s₂⟩ := ih
      refine ⟨z₁ ++ z' ++ z₁, ?_, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨fun _ => .inl, s₁⟩, fun _ => .inl⟩, fun l m => by simp [s₂ m]⟩
      nth_rw 1 [pow_succ']
      simp only [Patched.on, Chains.word] at e ⊢
      simp only [List.map_append, List.prod_append, e, pow_succ, mul_assoc]
  have sw : Pa.IsSeedWord δ x.centre z' := { h₂ with
    letter := fun l m => (s₁ l m).elim (h.letter l) (h₂.letter l)
    unit := fun l m => (s₁ l m).elim (fun m k => (LevelRaising.isUnit_val H hS le hz cu bot (h.letter l m) (hv _)).1 (h.unit l m) (by
      rw [hδ]; exact (Submodule.sub_mem_iff_right _ k).1 (LevelRaising.tail_congr hS.1 hT.1 le unr seed.eis_le (h.letter l m)))) (h₂.unit l)
    polar := fun i => (h₂.polar i).imp fun l k => ⟨List.map_subset _ s₂ k.1, k.2⟩ }
  have nil := (LevelRaising.nil_of_seed seed).2
  have ne := LevelRaising.T_ne_top H hT (fun _ => true) nil
  rw [← H.ideal_eq hT _ sw nil, Ideal.ne_top_iff_one, OperatorCalculus.mem_ideal, OperatorCalculus.RankOneValues.val_iff, map_zero] at ne
  rw [← map_pow, ← map_mul, ← map_mul, ← e] at k
  refine ⟨⟨nil, eq_bot_iff.2 fun r m => ?_⟩, z', sw, fun b r m => ?_⟩
  · rw [← H.ideal_eq hT _ sw nil, OperatorCalculus.mem_ideal, OperatorCalculus.RankOneValues.val_iff, map_zero] at m
    exact ln.val_zero ((k ne _ _).1 m)
  obtain rfl := uniq m
  refine OperatorCalculus.RankOneValues.val_iff.2 ((k ne _ _).2 ?_)
  cases b with
  | zeta V le l hl => exact h.zeta V le l hl
  | hecke w hw i => exact h.hecke w hw i

end ArtinAllFields.CyclicPatchedModules
