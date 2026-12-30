import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open IsLocalRing Filter ArtinSoluble.CA
open ArtinSoluble hiding eps
variable {p N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {U A B : Type} [CommRing U] [CommRing A] [CommRing B]

structure Datum.Alike (y z : Datum N A S) : Prop where
  δ : ∀ i a, (y.δ i (S.part {v | Gal.Wild v.1} a) : A) = z.δ i (S.part {v | Gal.Wild v.1} a)
  η : ∀ v i, y.η v i = z.η v i
namespace Datum.Alike
variable {y z w : Datum N A S} (h : y.Alike z)
include h
theorem symm : z.Alike y := ⟨fun _ _ => (h.δ ..).symm, fun _ _ => (h.η ..).symm⟩
theorem trans (k : z.Alike w) : y.Alike w := ⟨fun _ _ => (h.δ ..).trans (k.δ ..), fun _ _ => (h.η ..).trans (k.η ..)⟩
theorem map (f : A →+* B) : (y.map f).Alike (z.map f) := ⟨fun i a => congrArg f (h.δ i a), fun i a => congrArg f (h.η i a)⟩
end Datum.Alike

def Datum.gens (y : Datum N A S) : Set A := {r | r = p ∨ (∃ i a, r = (y.δ i (S.part {v | Gal.Wild v.1} a) : A) - 1) ∨ ∃ v i, r = y.η v i}

structure Datum.IsUniv [IsLocalRing U] (u : Datum N U S) : Prop where
  small : u.Small
  res : ∀ a : U, ∃ c : Fin p, a - c.1 ∈ maximalIdeal U
  gen : maximalIdeal U = .span u.gens
  ex : ∀ {B : Type} [CommRing B] [IsCNL B], ¬ IsUnit (p : B) → ∀ {y : Datum N B S}, y.Small → ∃ g : U →+* B, (u.map g).Alike y

open PowerSeries in
theorem HomotopyMultiplicities.exists_zpow [IsCNL B] (j : ℤ_[p] →+* B) {r : B} (h : r ∈ maximalIdeal B) :
    ∃ f : Multiplicative ℤ_[p] →* B, (∀ a, f a - 1 ∈ maximalIdeal B) ∧ f (.ofAdd 1) - 1 = r := by
  obtain ⟨ev, e⟩ : ∃ ev : PowerSeries B →+* B, ev X = r := by
    letI : WithIdeal B := ⟨maximalIdeal B⟩
    obtain ⟨_, _⟩ := (IsAdic.isAdicComplete_iff (I := maximalIdeal B) rfl).1 inferInstance
    exact ⟨eval₂Hom (φ := .id B) continuous_id (WithIdeal.isTopologicallyNilpotent_of_mem h), by rw [coe_eval₂Hom, eval₂_X]⟩
  letI := j.toAlgebra
  refine ⟨⟨⟨fun a => ev (PowerSeries.binomialSeries B a.toAdd), by simp⟩, fun _ _ => by simp⟩, fun a => Ideal.mem_of_dvd _ ?_ h, ?_⟩
  · have := congrArg ev (eq_X_mul_shift_add_const (PowerSeries.binomialSeries B a.toAdd))
    rw [binomialSeries_constantCoeff, map_one, map_add, map_mul, map_one, e] at this
    exact ⟨_, sub_eq_of_eq_add this⟩
  · have := binomialSeries_nat (R := ℤ_[p]) (A := B) 1
    rw [Nat.cast_one] at this
    simp [this, e]

variable (N S) in
open Iwasawa in
theorem exists_univ : ∃ (U : Type) (_ : CommRing U) (_ : IsCNL U) (_ : Algebra ℤ_[p] U) (u : Datum N U S), u.IsUniv := by
  let W := (S.part {v | Gal.Wild v.1}).toMonoidHom
  have WW (a) : W (W a) = W a := S.ext_proj fun v => (S.proj_part ..).trans (by
    split_ifs with h; exacts [rfl, ((S.proj_part ..).trans (if_neg h)).symm])
  have : IsFiniteZpModule p W.range := .subgroup _ (isCompact_range (S.part _).continuous).isClosed
  let Γ := (Fin N → W.range) × (Tame S × Fin N → Multiplicative ℤ_[p])
  have : IsFiniteZpModule p Γ := inferInstance
  let d (i : Fin N) : S.H →* Γ := (MonoidHom.inl _ _).comp ((MonoidHom.mulSingle (fun _ => W.range) i).comp W.rangeRestrict)
  let e (a : Tame S × Fin N) : Multiplicative ℤ_[p] →* Γ := (MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => Multiplicative ℤ_[p]) a)
  let u : Datum N (Iwasawa ℤ_[p] Γ) S := ⟨fun i => (univChar _ Γ).comp (d i), fun v i => of _ (e (v, i) (.ofAdd 1)) - 1, 0⟩
  have nu (g : Γ) : ¬ IsUnit (of ℤ_[p] g - 1) := by rw [Iwasawa.isUnit_iff]; simp
  refine ⟨_, inferInstance, ⟨⟩, inferInstance, u, ⟨fun _ _ => nu _, fun _ _ => nu _⟩, fun a => ?_, le_antisymm (fun a m => ?_) (Ideal.span_le.2 ?_), fun {B} _ _ hp y sm => ?_⟩
  · obtain ⟨c, l, h⟩ := PadicInt.exists_mem_range (aug _ _ a)
    exact ⟨⟨c, l⟩, fun x => h (by simpa using x.map (aug _ _))⟩
  · obtain ⟨c, h⟩ : (p : ℤ_[p]) ∣ aug _ _ a := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]; exact mt (Iwasawa.isUnit_iff a).2 m
    let s : Set Γ := {g | (∃ i a, g = d i a) ∨ ∃ a, g = e a (.ofAdd 1)}
    have all (H : Subgroup Γ) (c : IsClosed (H : Set Γ)) (l : s ⊆ H) (g) : g ∈ H := by
      have h1 : g.1 ∈ H.comap (.inl _ _) := Subgroup.pi_mem_of_mulSingle_mem _ fun i => by
        obtain ⟨a, h⟩ := W.rangeRestrict_surjective (g.1 i)
        rw [← h]; exact l (.inl ⟨i, a, rfl⟩)
      have h2 : g.2 ∈ H.comap (.inr _ _) := Subgroup.pi_mem_of_mulSingle_mem _ fun i =>
        PadicInt.denseRange_natCast.induction_on (p := fun z => e i (.ofAdd z) ∈ H) (g.2 i).toAdd
          (c.preimage (continuous_const.prodMk ((continuous_mulSingle (A := fun _ => Multiplicative ℤ_[p]) i).comp continuous_ofAdd)))
          fun n => by rw [← nsmul_one, ofAdd_nsmul, map_pow]; exact H.pow_mem (l (.inr ⟨i, rfl⟩)) _
      exact Prod.fst_mul_snd g ▸ H.mul_mem h1 h2
    have k : RingHom.ker (aug ℤ_[p] Γ) ≤ .span u.gens := by
      rw [ker_aug, ← Set.eq_univ_of_forall (s := ((Subgroup.closure s).topologicalClosure : Set Γ))
        (all _ (Subgroup.isClosed_topologicalClosure _) (Subgroup.subset_closure.trans subset_closure)), augIdeal_topologicalClosure, augIdeal_le]
      rintro _ (⟨i, a, rfl⟩ | ⟨a, rfl⟩)
      · have : d i a = d i (W a) := by simp only [d, MonoidHom.comp_apply, show W.rangeRestrict (W a) = W.rangeRestrict a from Subtype.ext (WW a)]
        rw [this]; exact Ideal.subset_span (.inr (.inl ⟨i, a, rfl⟩))
      · exact Ideal.subset_span (.inr (.inr ⟨a.1, a.2, rfl⟩))
    exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right (algebraMap ℤ_[p] _ c) (.span u.gens) (Ideal.subset_span (.inl rfl)))).1 (k (by simp [h]))
  · rintro _ (rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)
    exacts [fun x => PadicInt.p_nonunit (p := p) (by simpa only [map_natCast] using x.map (aug _ _)), nu _, nu _]
  have : PComplete p B := .of_mem (maximalIdeal B) hp
  let G := (Units.map (residue B).toMonoidHom).ker
  have mG (x : Bˣ) : x ∈ G ↔ (x : B) - 1 ∈ maximalIdeal B := by rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]; exact Units.ext_iff
  have zp (r : B) (h : r ∈ maximalIdeal B) : ∃ f : Multiplicative ℤ_[p] →* G, ((f (.ofAdd 1)).1 : B) - 1 = r := by
    obtain ⟨f, m, e⟩ := HomotopyMultiplicities.exists_zpow (padicIntHom p B) h
    exact ⟨f.toHomUnits.codRestrict G fun a => (mG _).2 (m a), e⟩
  choose f hf using fun a : Tame S × Fin N => zp _ (sm.η a.1 a.2)
  let δ (i) : W.range →* G := ((y.δ i).comp W.range.subtype).codRestrict G fun _ => (mG _).2 (sm.δ _ _)
  let χ : Γ →* G := (MonoidHom.noncommPiCoprod δ fun _ _ _ _ _ => .all _ _).coprod (MonoidHom.noncommPiCoprod f fun _ _ _ _ _ => .all _ _)
  have h := ArtinAllFields.Pt.ofChr_of (padicIntHom p B) (η := G.subtype.comp χ) ⟨maximalIdeal B, inferInstance, hp, fun g => (mG _).1 (χ g).2⟩
  refine ⟨ArtinAllFields.Pt.ofChr (padicIntHom p B) (G.subtype.comp χ), fun i a => (h _).trans ?_, fun v i => (map_sub ..).trans ?_⟩
  · simp [χ, d, Γ]; erw [MonoidHom.noncommPiCoprod_mulSingle]; exact congrArg (fun a => (y.δ i a : B)) (WW a)
  · rw [h]; simp [χ, e, Γ]; erw [MonoidHom.noncommPiCoprod_mulSingle]; exact hf (v, i)

namespace Datum.IsUniv
variable [IsCNL U] {u : Datum N U S} (h : u.IsUniv)
include h

theorem p_mem : ¬ IsUnit (p : U) := h.gen.ge (Ideal.subset_span (.inl rfl))
theorem finite : Finite (ResidueField U) := .of_surjective (fun c : Fin p => residue U c.1) <|
  residue_surjective.forall.2 fun a => (h.res a).imp fun _ k => (Ideal.Quotient.eq.2 k).symm
theorem map_le [IsLocalRing B] (hp : ¬ IsUnit (p : B)) {g : U →+* B} {y} (a : (u.map g).Alike y) (sm : y.Small) : maximalIdeal U ≤ (maximalIdeal B).comap g := by
  rw [h.gen, Ideal.span_le]
  rintro _ (rfl | ⟨i, b, rfl⟩ | ⟨v, i, rfl⟩) <;> show ¬ IsUnit (g _)
  · rwa [map_natCast]
  · rw [map_sub, map_one]; have := sm.δ i (S.part {v | Gal.Wild v.1} b); rwa [← a.δ] at this
  · have := sm.η v i; rwa [← a.η] at this
theorem isLocalHom [IsLocalRing B] (hp : ¬ IsUnit (p : B)) {g : U →+* B} {y} (a : (u.map g).Alike y) (sm : y.Small) : IsLocalHom g :=
  ⟨fun _ k => by_contra fun n => h.map_le hp a sm n k⟩

theorem split (a : StageIndex₂ → U) : ∃ c : ℕ, ∃ b ∈ Ideal.span (Pi.constRingHom StageIndex₂ U '' u.gens), ∀ᶠ i in StageUltrafilter₃, a i = (c + b) i := by
  obtain ⟨c, e⟩ := Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall (f := StageUltrafilter₃) fun i => h.res (a i))
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal U))
  rw [← Ideal.map_span, ← h.gen]
  obtain ⟨b, hb⟩ := (e.mono fun i m => (Submodule.mem_span_range_iff_exists_fun U).1 (hg.ge m)).choice
  refine ⟨c, ∑ k, (b · k) * Pi.constRingHom StageIndex₂ U (g k), sum_mem fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hg.le (Submodule.subset_span ⟨k, rfl⟩))),
    hb.mono fun i e => ?_⟩
  simpa using sub_eq_iff_eq_add'.1 e.symm

theorem lim_ext [IsLocalRing B] [IsNoetherianRing B] (hp : ¬ IsUnit (p : B)) {n : ℕ → ℕ} {x x' : StageRingProduct (fun j => TruncatedStageRing U (n j)) →+* B} (ae : FactorsThroughGerm x) (ae' : FactorsThroughGerm x')
    {y : Datum N B S} (sm : y.Small) (a : (u.map (x.comp (algebraMap U _))).Alike y) (a' : (u.map (x'.comp (algebraMap U _))).Alike y) : x = x' := by
  let r : (StageIndex₂ → U) →+* StageRingProduct fun j => TruncatedStageRing U (n j) := RingHom.pi fun i => (algebraMap U _).comp (Pi.evalRingHom _ i)
  have eq : ∀ g ∈ u.gens, x' (algebraMap U _ g) = x (algebraMap U _ g) := by
    rintro _ (rfl | ⟨i, b, rfl⟩ | ⟨v, i, rfl⟩)
    · simp only [map_natCast]
    · simp only [map_sub, map_one, sub_left_inj]; exact (a'.trans a.symm).δ i b
    · exact (a'.trans a.symm).η v i
  have key (k : ℕ) : ∀ z, x (r z) - x' (r z) ∈ maximalIdeal B ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro z
      obtain ⟨c, b, m, e⟩ := h.split z
      have cg {x : _ →+* B} (ae : FactorsThroughGerm x) : x (r z) = c + x (r b) := by
        simpa only [map_sub, map_add, map_natCast, sub_eq_zero] using ae (r z - r (c + b)) (e.mono fun i e => sub_eq_zero.2 (congrArg (algebraMap U _) e))
      rw [cg ae, cg ae', add_sub_add_left_eq_sub]
      obtain ⟨l, f, g, rfl⟩ := Submodule.mem_span_set'.1 m
      simp only [map_sum, ← Finset.sum_sub_distrib, smul_eq_mul, map_mul]
      refine sum_mem fun i _ => ?_
      obtain ⟨s, hs, e⟩ := (g i).2
      rw [← e, show r (Pi.constRingHom StageIndex₂ U s) = algebraMap U _ s from rfl, eq s hs, ← sub_mul, pow_succ]
      exact Ideal.mul_mem_mul (ih _) (h.map_le hp a sm (h.gen.ge (Ideal.subset_span hs)))
  refine (RingHom.cancel_right (f := r) (Function.Surjective.piMap fun _ => Ideal.Quotient.mk_surjective)).1 (RingHom.ext fun z => sub_eq_zero.1 ?_)
  exact (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal B).ne_top).le (Ideal.mem_iInf.2 fun k => key k z)

theorem exists_lim : ∃ x : StageRingProduct (TruncatedStageRing U) →+* U, FactorsThroughGerm x ∧ x.comp (algebraMap U _) = .id U := by
  have s (U : Type) [CommRing U] [IsCNL U] (res : ∀ a : U, ∃ c : Fin p, a - c.1 ∈ maximalIdeal U) :
      (∀ a : UltraRing U, ∃ c : Fin p, a - c.1 ∈ maximalIdeal _) ∧ Function.Bijective (algebraMap U (UltraRing U)) := by
    have k (a : UltraRing U) : ∃ c : Fin p, a - c.1 ∈ maximalIdeal _ := by
      obtain ⟨a, rfl⟩ := UltraRing.mk_surjective a
      refine (Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall (f := NatHyperfilter) fun i => res (a i))).imp fun c e => ?_
      rw [← map_natCast UltraRing.mk, ← map_sub]; exact UltraRing.mk_mem_maximalIdeal.2 e
    have : IsHausdorff ((maximalIdeal U).map (algebraMap U (UltraRing U))) (UltraRing U) := by rw [← UltraRing.maximalIdeal_eq]; infer_instance
    refine ⟨k, FaithfulSMul.algebraMap_injective _ _, surjective_of_mk_map_comp_surjective (I := maximalIdeal U) _ (Ideal.Quotient.mk_surjective.forall.2 fun a => ?_)⟩
    obtain ⟨c, m⟩ := k a
    exact ⟨c.1, (Ideal.Quotient.eq.2 (by rwa [map_natCast, ← UltraRing.maximalIdeal_eq])).symm⟩
  have : IsCNL (UltraRing U) := ⟨⟩
  let e := RingEquiv.ofBijective ((Pat.ultraLimitHom U).comp (Pi.constRingHom StageIndex₂ U)) ((s _ (s U h.res).1).2.comp (s U h.res).2)
  exact ⟨e.symm.toRingHom.comp (Sh.lim U), FactorsThroughGerm.comp (A := OO U) (factorsThroughGerm_of_isLim (A := UltraRing (UltraRing U)) (isLim_lim U)) _, RingHom.ext fun a => e.symm_apply_eq.2 (lim_red U fun _ => a)⟩

theorem exists_stages {R : ℕ → Type} [∀ j, CommRing (R j)] {y : Datum N (StageRingProduct R) S} (ok : y.Ok) : ∃ n₀ : ℕ → ℕ, ∀ n ≥ n₀, ∀ i : StageIndex₂,
    ∃ φ : TruncatedStageRing U (n i.1) →+* R i.1, (u.map (φ.comp (algebraMap U _))).Alike (y.at_ i) := by
  have l := fun j => (ok.ring j).isLocal
  have a := fun j => (ok.ring j).artinian
  choose n₀ z using fun j => (isArtinianRing_iff_isNilpotent_maximalIdeal (R j)).1 (a j)
  refine ⟨n₀, fun n le i => ?_⟩
  have : IsCNL (R i.1) := ⟨⟩
  have hp := (ok.ring i.1).nil.not_isUnit
  obtain ⟨g, e⟩ := h.ex hp (ok.small i)
  exact ⟨Ideal.Quotient.lift _ g fun r m => (z i.1).le (Ideal.le_comap_pow g _ (Ideal.pow_right_mono (h.map_le hp e (ok.small i)) _
    (Ideal.pow_le_pow_right (Nat.le_succ_of_le (le i.1)) m))), e⟩

end Datum.IsUniv
end ArtinAllFields.EF.Sh
