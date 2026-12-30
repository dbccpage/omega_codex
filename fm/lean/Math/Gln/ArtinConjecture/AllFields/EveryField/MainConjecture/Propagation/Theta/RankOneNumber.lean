import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Value.Fibre
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.UniversalComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
open ArtinSoluble hiding eps
open CategoryTheory IsLocalRing
open Sh (Tame Datum StageRingProduct)
open Pat (OO StageIndex₂ StageUltrafilter₃)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} (𝔫 : Sh.Num F)

theorem exists_local (dp : S.IsDeep) (v : Tame S) {G : Type} [CommGroup G] (zp : ∀ g, ∃ f : Multiplicative ℤ_[p] →* G, f (.ofAdd 1) = g) (a b : G) :
    ∃ c : v.1.1.H →* G, c (S.proj v.1 v.φ) = a ∧ c (S.proj v.1 v.τ) = b := by
  have d := (dp _ (S.mem_primes.1 v.1.2)).resolve_left v.2
  have t := Sh.FixedFieldPlaces.isTau_tau v.2
  have φ := Sh.FixedFieldPlaces.isFrob_frob v.1.1
  obtain ⟨f, fτ, fφ, -⟩ := Marked.IsDeep.exists_coords (K := F.K) (q := ⟨v.1.1.place, Gal.tau v.1.1, Gal.frob v.1.1⟩) ⟨{ moving := d.1, isTau := t, isFrob := φ }, d⟩
  have key (l : ℤ_[p] × ℤ_[p] →+ ℤ_[p]) (cont : Continuous l) :
      ∃ c : v.1.1.H →* Multiplicative ℤ_[p], c (S.proj v.1 v.φ) = .ofAdd (l (0, 1)) ∧ c (S.proj v.1 v.τ) = .ofAdd (l (1, 0)) := by
    let f₁ : v.1.1.D →ₜ* Multiplicative ℤ_[p] := .comp ⟨l.toMultiplicative, cont⟩ f
    obtain ⟨g, hg⟩ := Cl.exists_lift (S := .univ) (fun a ne => (not_forall.1 (mt IsFiniteZpModule.eq_one ne)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) f₁ (by simp)
    have k (x : v.1.1.D) : g (S.proj v.1 (S.loc v.1.1.place x)) = .ofAdd (l (f x).toAdd) := by
      rw [S.loc_place, S.proj_incl, show cl v.1.1.D .univ x = toCl _ _ x from dif_pos x.2, hg]; rfl
    exact ⟨g.toMonoidHom, (k ⟨_, φ.mem_D, φ.1⟩).trans (by rw [fφ _ rfl]; rfl), (k ⟨_, Place.I_le_D _ t.1.1, t.1.2⟩).trans (by rw [fτ _ rfl]; rfl)⟩
  obtain ⟨c, h⟩ := key (.snd _ _) continuous_snd
  obtain ⟨c', h'⟩ := key (.fst _ _) continuous_fst
  obtain ⟨a, rfl⟩ := zp a
  obtain ⟨b, rfl⟩ := zp b
  exact ⟨a.comp c * b.comp c', by simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, h, h']; simp⟩

theorem exists_numbered {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {y : Datum 1 (StageRingProduct R) S} (ok : y.Ok) (s : ∀ v i, IsNilpotent (y.s v 0 i - 1)) :
    ∃ z : Datum 1 (StageRingProduct R) S, z.Ok ∧ z.Numbered ∧ z.η = y.η ∧ z.s = y.s ∧ 𝔫.ordWild z = 𝔫.ordWild y := by
  obtain ⟨G, _, ι, im, zp⟩ := Sh.FixedFieldPlaces.exists_group ok.ring
  choose d hd using fun h => (im (y.δ 0 h)).2 fun i => (Sh.FixedFieldPlaces.nil_iff (ok.ring _) _).2 ((ok.small i).δ 0 h)
  choose a ha using fun v => (im _).2 (s v)
  choose b hb using fun v => (im (1 + y.η v 0)).2 fun i => by rw [Pi.add_apply, Pi.one_apply, add_sub_cancel_left]; exact (Sh.FixedFieldPlaces.nil_iff (ok.ring _) _).2 ((ok.small i).η v 0)
  choose c cφ cτ using fun v => exists_local ok.deep v zp (a v / d v.φ) (b v / d v.τ)
  obtain ⟨δ, e⟩ : ∃ δ : S.H →* (StageRingProduct R)ˣ, ∀ h, δ h = ι ((∏ v, c v (S.proj v.1 h)) * d h) :=
    ⟨ι.toHomUnits.comp (∏ v, (c v).comp (S.proj v.1).toMonoidHom) * y.δ 0, fun h => by rw [ι.map_mul, hd, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.finset_prod_apply]; rfl⟩
  have one (v : Tame S) {h g} (k : h = S.loc v.1.1.place g) : δ h = ι (c v (S.proj v.1 h) * d h) := by
    rw [e, Fintype.prod_eq_single v fun u n => by simp only [k, S.loc_place, S.proj_incl_of_ne fun h => n (Subtype.ext (Subtype.ext h)), map_one]]
  have o : (⟨fun _ => δ, y.η, y.s⟩ : Datum 1 (StageRingProduct R) S).Ok :=
    ⟨ok.deep, ok.ring, fun i => ⟨fun _ h => (Sh.FixedFieldPlaces.nil_iff (ok.ring _) _).1 ((im _).1 ⟨_, (e h).symm⟩ i), (ok.small i).η⟩⟩
  refine ⟨_, o, ⟨fun v => funext (Fin.forall_fin_one.2 ?_), fun v _ => ?_⟩, rfl, rfl, Sh.HomotopyMultiplicities.ordWild_congr 𝔫 o ok (Fin.forall_fin_one.2 fun x => Units.ext ?_)⟩
  · simp [Sh.esym, one v (h := v.φ) rfl, cφ, ha, Finset.powersetCard_one]
  · simp [Datum.poly, one v (h := v.τ) rfl, cτ, hb]
  rw [e, Finset.prod_eq_one fun v _ => ?_, one_mul, hd]
  rw [show 𝔫.toH S x = _ from 𝔫.lim_part S (fun _ => Cx.wild p 𝔫.K) fun _ => x, S.proj_part, if_neg, map_one]
  exact fun h => (Filter.Eventually.exists h).elim fun m k => v.2 ((𝔫.stagePlace_wild _ m).1.1 k)

theorem sharp_congr {N} {R : ℕ → Type} [∀ j, CommRing (R j)] {y z : Datum N (StageRingProduct R) S} (η : z.η = y.η) (s : z.s = y.s) : 𝔫.sharp z = 𝔫.sharp y := by
  cases y; cases z; subst η s; delta Sh.Num.sharp Sh.Num.symAt Sh.Num.symMod Sh.Num.chartMod; rfl

open HomologicalComplex in
theorem eigen_zero {k : Type} [Field k] {Y Z : ArtinAllFields.OperatorCalculus.Cx k} {c : Y ⟶ Z} {T U a} (h : Sh.Isog 1 c) (e : T ≫ c = c ≫ U) (r : ArtinAllFields.OperatorCalculus.RankAt (.id k) U 0 0)
    (v : Module.End.HasEigenvalue (homologyMap T 0).hom a) : a = 0 := by
  obtain ⟨g, ⟨h⟩, -⟩ := h
  have := (h.compLeft T).homologyMap_eq 0
  rw [one_smul, Category.comp_id, reassoc_of% e, homologyMap_comp, homologyMap_comp, ArtinAllFields.OperatorCalculus.Mod.homologyMap_null r, Limits.zero_comp, Limits.comp_zero] at this
  rw [← this] at v
  exact (v.isNilpotent_of_isNilpotent .zero).eq_zero

variable {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [IsLocalRing R] [IsDomain R] {𝔣 : RankInduction₂.Frame W 0 S} {𝔫}

variable (W) in
theorem rev_one (v) : ¬ IsUnit (-(RankInduction₂.uT (OO W) F 0).rev v 1 - 1) := by
  have e {A : Type} [CommRing A] (P : RankInduction₂.Dat F 0 A) : -P.rev v 1 - 1 = -P.a v 0 := by simp [RankInduction₂.Dat.rev, RankInduction₂.Dat.Q, RankInduction₂.poly, Polynomial.coeff_one]
  rw [e, IsUnit.neg_iff]; exact Ser.X_mem _

attribute [local irreducible] Sh.patchingFunctor Sh.tot in
theorem exists_datum (dp : S.IsDeep) {g : RankInduction₂.𝕋 (OO W) F 0 →+* R} {θ} (v : IsOpChar 𝔣 𝔫 g θ) : ∃ y : Datum 1 (StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ)) S, y.Ok ∧ ∀ T : 𝔣.Ops 𝔫, Central 𝔫 T →
    (∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.RankAt (.id _) ((T i).on (𝔫.X.principalSeriesAt (Sh.TruncatedStageRing 𝔣.Λ i.1) (𝔫.lev S i.2) (𝔫.stageCharacter₂ y i)) ∅) 0 0) → θ T = 0 := by
  have o := 𝔣.small.ok dp (LValueAlgebra.p_Λ 𝔣)
  obtain ⟨y, ok, nb, η, s, w⟩ := exists_numbered 𝔫 o fun u i => by
    have : 𝔣.y.s u 0 - 1 ∈ maximalIdeal _ := fun h => rev_one W ⟨u.1.1, u.2⟩ <| by
      have := h.map (𝔣.ι.comp ((Pat.ultraLimitHom _).comp (Pi.constRingHom _ _)))
      rwa [RingHom.map_sub, RingHom.map_one, show 𝔣.ι.comp _ (𝔣.y.s u 0) = _ from 𝔣.s u 0, Fin.val_zero, pow_succ, pow_zero, one_mul, neg_one_mul] at this
    exact ⟨i.1 + 1, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow this _)⟩
  refine ⟨y, ok, fun T cen rk => ?_⟩
  obtain ⟨k, _, f, inj⟩ : ∃ (k : Type) (_ : Field k) (f : R →+* k), Function.Injective f := ⟨FractionRing R, inferInstance, _, IsFractionRing.injective _ _⟩
  have ev := v.occurs k f (.single T 1) fun _ m => (Finset.mem_singleton.1 (Finsupp.support_single_subset m)).symm ▸ cen
  rw [show Sh.top (0 + 1) 𝔫.K = 0 by simp [Sh.top], RankInduction₂.Frame.act, Finsupp.linearCombination_single, one_smul, Finsupp.sum_single_index (zero_mul _), one_mul] at ev
  have ae := LValueAlgebra.ae' 𝔣 (f.comp g)
  have cmp := 𝔫.compare_ord ok ae (.inl rfl) nb
  rw [w, sharp_congr 𝔫 η s] at cmp
  obtain ⟨c, e, car, iso⟩ := cmp
  rw [show y.disc = 1 by simp [Datum.disc, Sh.disc], RingHom.map_one, one_pow] at iso
  refine inj ((eigen_zero iso (car T) ?_ ev).trans f.map_zero.symm)
  unfold Sh.Num.patchedOperatorEnd Sh.Num.patchedFlagComplex
  apply ae.map_rankAt
  exact .of_forall rk

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
