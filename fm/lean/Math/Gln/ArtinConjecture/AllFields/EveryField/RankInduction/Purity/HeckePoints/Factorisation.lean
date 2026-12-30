import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.HeckePoints.Relations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.HeckePoints.SeriesEvaluation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.HeckePoints.HeckeData
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.DeformationProblems
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
noncomputable section
open scoped Classical ArtinAllFields.EF.RankInduction₂.Fr
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.HeckePoints₂
open IsLocalRing Polynomial Gal
open Pat (OO ultraLimitHom StageIndex₂)
open Summands₂ (Mon)
variable {p n a c : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {k R O W : Type} [Field k] [CommRing R] [CommRing O] [ArtinSoluble.CA.IsCNL O] {A B : TamePrime F → k[X]} {w : Bool}

theorem small_coord_part [IsLocalRing R] (g : R →+* k) {P : Dat F n R} (sm : ∀ i, P.co i ∈ maximalIdeal R) (m : ∀ v, Mon a (A v)) (d : ∀ v, A v ∣ (P.map g).Q v) :
    ∀ i, IsIntegralNonunit g ((part (P.map g) c a w A).co i) := by
  have key (v) (l : Fin (a + 1)) : IsIntegralNonunit g ((A v).coeff l) ∧ IsIntegralNonunit g ((poly ((P.map g).η v) %ₘ A v).coeff l) := by
    have int (l) : g.IsIntegralElem ((A v).coeff l) := letI := g.toAlgebra; isIntegral_coeff_of_dvd (P.Q v) _ (Summands₂.mon_Q ..).monic (m v).monic (Summands₂.Q_map g P v ▸ d v) l
    obtain ⟨Z, κ, _, _, i, j, r, inj, rfl, z, s, li⟩ := exists_closure g
    obtain ⟨Q, e, dg, mo⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := i) _).2 fun l => li _ (int l)) (m v).monic
    have d := d v
    rw [Summands₂.Q_map, ← map_map, ← e, map_dvd_map i inj mo] at d
    have za (l) : r (j (P.a v l)) = 0 := z _ (sm (.a v l))
    have ze (l) : r (j (P.η v l)) = 0 := z _ (sm (.η v l))
    rw [Summands₂.η_map, ← map_map, ← e, ← map_modByMonic _ mo, coeff_map, coeff_map]
    refine ⟨s _ ?_, s _ ?_⟩ <;> rw [← coeff_map]
    · obtain ⟨t, -, h⟩ := (dvd_prime_pow prime_X (n + 1)).1 (show Q.map r ∣ _ by simpa [Dat.Q, poly, Polynomial.map_sum, za] using Polynomial.map_dvd r d)
      replace h := eq_of_monic_of_associated (mo.map r) (monic_X_pow t) h
      rw [← mo.natDegree_map r, h, natDegree_X_pow, (mon_iff.1 (m v)).natDegree_eq] at dg
      rw [h, dg, coeff_X_pow, if_neg l.2.ne]
    · simp [map_modByMonic _ mo, poly, Polynomial.map_sum, ze]
  rintro ((_ | ⟨v, x, i⟩) | ⟨v, i⟩ | ⟨v, i⟩)
  · cases w
    exacts [show IsIntegralNonunit g 0 from g.map_zero ▸ small_map_of_mem_maximalIdeal₂ g (zero_mem _), small_map_of_mem_maximalIdeal₂ g (sm (.par .w))]
  · simpa [Dat.co, Par.co, part] using small_map_of_mem_maximalIdeal₂ g (sm (.par (.δ v x (sh c i))))
  exacts [(key v i).2, (key v i).1]

theorem uT_map_eq_of_coords {g : 𝕋 O F n →+* k} {P : Dat F n k} (h : ∀ i, g (Ser.X O i) = P.co i) : (uT O F n).map g = P := by
  rw [uT, Rep.dat_map_of, funext h, Rep.dat_of_co]

theorem st_inj [ArtinSoluble.CA.IsCNL R] : Function.Injective (algebraMap R (Sh.StageRingProduct (Sh.TruncatedStageRing R))) := fun _ _ h => Rep.krull fun m => congrFun h (m, 0)

variable [CommRing W] [IsScal p W] (𝔣 : Frame W n S)

theorem lim_onto [ArtinSoluble.CA.IsCNL R] : Function.Surjective (ultraLimitHom R) := by apply ArtinAllFields.EF.Sh.Tot.ultralimit_surjective

theorem frame_ser : ∃ (u : Ser (OO W) (Fin 𝔣.r) →+* OO 𝔣.Λ) (ι : Ser (OO W) (Fin 𝔣.r) →ₐ[OO W] 𝕋 (OO W) F n), Function.Surjective u ∧ (∀ y, 𝔣.ι (u y) = ι y) ∧
    (∀ c, u (algebraMap _ _ (ultraLimitHom W c)) = ultraLimitHom _ (MvPowerSeries.C ∘ c)) ∧ ∀ j, u (Ser.X _ j) = Fr.const _ (.X j) := by
  obtain ⟨e, a, b⟩ := Fr.exists_ser W (Fin 𝔣.r)
  replace a c := e.symm_apply_eq.2 (a c).symm
  exact ⟨e.symm.toRingHom, ⟨𝔣.ι.comp e.symm.toRingHom, (@lim_onto W _ {}).forall.2 fun c => (congrArg 𝔣.ι (a c)).trans (𝔣.scalar c)⟩, e.symm.surjective, fun _ => rfl, a,
    fun j => e.symm_apply_eq.2 (b j).symm⟩

structure IsPart (oo : OO 𝔣.Λ →+* R) (f : R →+* k) (g : 𝕋 (OO W) F a →+* k) (P : Dat F a k) : Prop where
  eq : (uT _ F a).map g = P
  ov : ∀ (𝔣' : Frame W a S) (oo' : OO 𝔣'.Λ →+* R), (∀ c : StageIndex₂ → W, oo' (ultraLimitHom _ (MvPowerSeries.C ∘ c)) = oo (ultraLimitHom _ (MvPowerSeries.C ∘ c))) →
    Agree P 𝔣'.y ((f.comp oo').comp (Fr.const _)) → f (oo' (Fr.const _ (.X 𝔣'.w))) = P.w → f.comp oo' = g.comp 𝔣'.ι

theorem exists_glue {C : Cut n} {g₀ : 𝕋 (OO W) F n →+* k} {oo : OO 𝔣.Λ →+* R} {f : R →+* k} (fin : oo.Finite) (ov : f.comp oo = g₀.comp 𝔣.ι) (ker : rel₀ _ n S ≤ RingHom.ker g₀)
    (ha : ∀ v, Mon C.k (A v)) (hb : ∀ v, Mon C.k' (B v)) (mul : ∀ v, ((uT _ F n).map g₀).Q v = A v * B v) :
    ∃ g : C.𝕋₃ (OO W) F →+* k, g.comp (C.in₀ _ _).toRingHom = g₀ ∧ C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker g ∧
      IsPart 𝔣 oo f (g.comp (C.in₁ _ _).toRingHom) (part ((uT _ F n).map g₀) C.c _ true A) ∧ IsPart 𝔣 oo f (g.comp (C.in₂ _ _).toRingHom) (part ((uT _ F n).map g₀) C.c' _ false B) := by
  obtain ⟨u, ι, su, uι, uC, -⟩ := frame_ser 𝔣
  have mem (i) : (uT (OO W) F n).co i ∈ maximalIdeal _ := by rw [uT, Rep.dat_co_of]; exact Ser.X_mem i
  have sm : ∀ i, IsIntegralNonunit g₀ (Sum.elim (fun i => g₀ (Ser.X _ i)) (Sum.elim (part ((uT _ F n).map g₀) C.c C.k true A).co (part ((uT _ F n).map g₀) C.c' C.k' false B).co) i) := by
    rintro (i | i | i)
    exacts [small_map_of_mem_maximalIdeal₂ g₀ (Ser.X_mem i), small_coord_part g₀ mem ha (fun v => ⟨_, mul v⟩) i, small_coord_part g₀ mem hb (fun v => Dvd.intro_left _ (mul v).symm) i]
  obtain ⟨G, GX, G₀, G₁⟩ := exists_extend g₀ sm ι (fin.comp (.of_surjective u su)) f fun y => (RingHom.congr_fun ov (u y)).trans (congrArg g₀ (uι y))
  have ev {σ : Type} (j : σ → TCo F n ⊕ TCo F C.k ⊕ TCo F C.k') (i) := (congrArg G (Ser.ev_X (O := OO W) (fun i => Ser.X_mem (O := OO W) (j i)) i)).trans (GX _)
  have e₀ := G₀ (C.in₀ _ _) (ev .inl)
  have e₁ : (uT _ F _).map (G.comp (C.in₁ _ _).toRingHom) = part ((uT _ F n).map g₀) C.c _ true A := uT_map_eq_of_coords (ev (.inr ∘ .inl))
  have e₂ : (uT _ F _).map (G.comp (C.in₂ _ _).toRingHom) = part ((uT _ F n).map g₀) C.c' _ false B := uT_map_eq_of_coords (ev (.inr ∘ .inr))
  have w0 : G (C.in₂ _ _ (uT (OO W) F _).w) = 0 := congrArg (fun P : Dat F C.k' k => P.w) e₂
  have pr : C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker G := by
    refine sup_le (sup_le (Ideal.map_le_iff_le_comap.2 bot_le) (Ideal.map_le_iff_le_comap.2 ((Ideal.span_singleton_le_iff_mem _).2 w0)))
      (Ideal.span_le.2 fun r h => part_eqn ha hb mul (r := G r) ?_)
    rw [← e₁, ← e₂, ← e₀]
    exact Summands₂.eqn_map G C h
  obtain ⟨k₁, k₂⟩ := rel₀_parts (S := S) pr (by rwa [e₀])
  have key {a} (φ : 𝕋 (OO W) F a →ₐ[OO W] C.𝕋₃ (OO W) F) (ker : rel₀ _ a S ≤ RingHom.ker (G.comp φ.toRingHom)) {P} (e : (uT _ F a).map (G.comp φ.toRingHom) = P)
      (sm : ∀ i, IsIntegralNonunit g₀ (P.co i)) : IsPart 𝔣 oo f (G.comp φ.toRingHom) P := by
    subst e
    refine ⟨rfl, fun 𝔣' oo' sc ag hw => ?_⟩
    obtain ⟨u', ι', su', uι', uC', uX'⟩ := frame_ser 𝔣'
    have X (j) : ι' (Ser.X _ j) = 𝔣'.ι (Fr.const _ (.X j)) := by rw [← uι', uX']
    refine RingHom.ext (su'.forall.2 fun y => (G₁ (φ.comp ι') (oo'.comp u') ((@lim_onto W _ {}).forall.2 fun c => ?_) (fun j => ?_) (fun j => ?_) y).symm.trans
      (congrArg (G ∘ φ) (uι' y)).symm)
    · exact (congrArg oo' (uC' c)).trans ((sc c).trans (congrArg oo (uC c)).symm)
    · have := sm (𝔣'.var j)
      rw [Rep.dat_co_map, uT, Rep.dat_co_of] at this
      rwa [AlgHom.comp_apply, (X j).trans (𝔣'.ι_X j)]
    · rw [AlgHom.comp_apply, X, oo'.comp_apply, uX']; exact (frame_var 𝔣' ker (f.comp oo') ag hw j).symm
  exact ⟨G, e₀, pr, key _ k₁ e₁ fun i => sm (.inr (.inl i)), key _ k₂ e₂ fun i => sm (.inr (.inr i))⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.HeckePoints₂
