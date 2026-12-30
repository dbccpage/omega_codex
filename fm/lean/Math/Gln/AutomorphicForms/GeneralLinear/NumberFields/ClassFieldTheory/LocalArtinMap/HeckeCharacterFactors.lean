import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.LocalCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.FinitePlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.SatakeLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)
open GeneralLinearForms.WeilForms (IC Unram heckeCharacterSystem s_hecke)
open GeneralLinearForms.WeilForms.Hecke (eta up exists_eta characterAt_iff unram_ae prime_eq)
open GaussianFoundations.Ideles (primeClass atFin fin pnorm)

namespace LocalArtinMap₄
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {R : Family}

theorem dual {X A : Type} [CommGroup X] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]
    (e : X →* (A →ₜ* Circle)) (Φ : X →* Circle) (h : ∀ χ, (∀ x, e χ x = 1) → Φ χ = 1) : ∃ x, ∀ χ, e χ x = Φ χ := by
  let C (V : OpenSubgroup A) : Set A := ⋂ χ, ⋂ _ : ∀ x ∈ V, e χ x = 1, {x | e χ x = Φ χ}
  have cl (V) : IsClosed (C V) := isClosed_iInter fun χ => isClosed_iInter fun _ => isClosed_eq (e χ).continuous continuous_const
  have mono {V W} (le : V ≤ W) : C V ⊆ C W := Set.iInter_mono fun χ => Set.iInter_mono' fun a => ⟨fun x hx => a x (le hx), subset_rfl⟩
  suffices ne : ∀ V, (C V).Nonempty by
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C (fun V W => ⟨V ⊓ W, mono inf_le_left, mono inf_le_right⟩) ne (fun V => (cl V).isCompact) cl
    simp only [C, Set.mem_iInter] at hx
    exact ⟨x, fun χ => hx ⟨(e χ).toMonoidHom.ker, (small (C := ⊤) isCompact_univ isOpen_univ (e χ)).1⟩ χ fun _ => id⟩
  intro V
  let P : Subgroup (X × (A ⧸ V.toSubgroup →* ℂˣ)) :=
    { carrier := {z | ∀ x : A, z.2 x = Circle.toUnits (e z.1 x)}
      one_mem' := by simp
      mul_mem' := fun a b x => by simp [a x, b x]
      inv_mem' := fun {z} a x => by rw [Prod.snd_inv, Prod.fst_inv, MonoidHom.inv_apply, a x, map_inv, ← map_inv]; rfl }
  obtain ⟨g, g1, g2⟩ := Main.Top.converseParameterLists_xt_holds _ (MonoidHom.snd _ _).ker P ((Φ.comp (.fst _ _)).comp (Subgroup.subtype _)) (by
    rintro ⟨⟨χ, φ⟩, rfl : φ = 1⟩ m
    exact h χ fun x => Circle.ext (congrArg Units.val (m x)).symm)
  have : NeZero ((Monoid.exponent (A ⧸ V.toSubgroup) : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (CommGroup.monoidHomMonoidHomEquiv (A ⧸ V.toSubgroup) ℂ (Circle.toUnits.comp (g.comp (.inr _ _))))
  refine ⟨x⁻¹, Set.mem_iInter₂.2 fun χ a => ?_⟩
  let φ := QuotientGroup.lift V.toSubgroup (Circle.toUnits.comp (e χ).toMonoidHom) fun y hy => (congrArg Circle.toUnits (a y hy)).trans (map_one _)
  have b : e χ x = g (1, φ) := Circle.ext (congrArg Units.val ((congrArg φ hx).trans (CommGroup.apply_monoidHomMonoidHomEquiv ..)))
  show e χ x⁻¹ = _
  rw [map_inv, inv_eq_iff_mul_eq_one, b, ← show g (χ, 1) = Φ χ from g1 ⟨_, rfl⟩, ← map_mul]
  exact g2 _ fun y => by simp [φ]

theorem separate {x y : (kv v)ˣ} (h : ∀ χ, loc v χ x = loc v χ y) : x = y := (SteinbergRankThree.isClosedEmbedding_atFin v).injective (WeilForms.CharacterSeparation₂.ext s_hecke h)

theorem system_eq {χ : IC K →ₜ* Circle} (h : Unram χ v) : system (eta χ) v = heckeCharacterSystem χ v :=
  congrArg (fun z => ({z} : Multiset ℂ)) ((characterAt_iff χ v _).1 (Classical.epsilon_spec ⟨_, (characterAt_iff χ v _).2 ⟨h, rfl⟩⟩)).2
theorem has_iff {χ : IC K →ₜ* Circle} {Y : RealIsobaricSum K} : Has Y (system (eta χ)) ↔ Has Y (heckeCharacterSystem χ) :=
  and_congr_right fun _ => eventually_congr ((unram_ae χ).mono fun _ h => by rw [system_eq h])
theorem ok (χ : (Ad K)ˣ →* ℂ) : IsGoodFieldOrRankOne (system χ) := .inr (.of_forall fun _ => rfl)
theorem rank_eq {χ : (Ad K)ˣ →* ℂ} {Y : RealIsobaricSum K} (h : Has Y (system χ)) : Y.rank = 1 :=
  have : Infinite (Pl K) := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
  (Twisted.AsaiFrobeniusLemmas.card h.2.exists.choose_spec).symm
theorem exists_has (χ : IC K →ₜ* Circle) : ∃ Y, Has Y (system (eta χ)) ∧ ∀ v, Unram χ v → Y.HasIsobaricSatakeParameters v (heckeCharacterSystem χ v) := ((s_hecke.2 K).2 χ).2.1.imp fun _ h => ⟨has_iff.2 h.1, h.2⟩
theorem lawsAt (L : Laws R) (t : K →+* PadicAlgCl p) : LawsAt R t := (L.2.choose_spec K).2.2 p t
theorem char (L : Laws R) (χ : IC K →ₜ* Circle) : (Automorphic.IsChar 1 fun g : CompletionLanglandsSubgroup t => R t (system (eta χ)) g) ∧
    ∀ v, PlaceOf t v → HasArtinLFactor t v (R t (system (eta χ))) (lr (system (eta χ)) v) :=
  have ⟨Y, h, _⟩ := exists_has χ
  rank_eq h ▸ L.1 K p t Y _ h (ok _)

theorem exists_param (L : Laws R) (t : K →+* PadicAlgCl p) : ∃ Φ : (IC K →ₜ* Circle) →* (CompletionLanglandsSubgroup t →ₜ* Circle), ∀ χ g, (Φ χ g : ℂ) = R t (system (eta χ)) g := by
  have A := lawsAt L t
  have w (χ) := A.hecke _ (WeilForms.Hecke.isChar χ)
  refine ⟨MonoidHom.mk' (fun χ => ⟨MonoidHom.mk' (fun g => ⟨_, mem_sphere_zero_iff_norm.2 ((char L χ).1.norm_eq g)⟩) fun g h => Circle.ext ((char L χ).1.map_mul g h),
    (char L χ).1.continuous.subtype_mk _⟩) fun χ ψ => ContinuousMonoidHom.ext fun g => Circle.ext (congrFun ((A.congr _ _ (w _) (ok _) ?_).symm.trans (A.mul _ _ (w χ) (w ψ) (ok _) (ok _))) _),
    fun _ _ => rfl⟩
  filter_upwards [unram_ae χ, unram_ae ψ, unram_ae (χ * ψ)] with u a b c
  rw [system_eq a, system_eq b, system_eq c]
  simp [heckeCharacterSystem, ch, ten]

theorem unram_of (L : Laws R) (t : K →+* PadicAlgCl p) {χ : IC K →ₜ* Circle} : (lr (system (eta χ)) v).card ≤ 1 ∧
    ((lr (system (eta χ)) v).card = 1 → (∀ z ∈ lr (system (eta χ)) v, ‖z‖ = 1) → Unram χ v) := by
  obtain ⟨Y, h, f⟩ := (s_lr K (Descent.unr K)).full _ ((lawsAt L t).hecke _ (WeilForms.Hecke.isChar χ))
  rw [rank_eq h] at f
  exact ⟨(f v).1, fun a b => ((s_hecke.2 K).2 χ).2.2 Y v _ (has_iff.1 h) ((f v).2 a b)⟩

theorem unr_iff (L : Laws R) (h : PlaceOf t v) {χ : IC K →ₜ* Circle} : (Unram χ v → Unr t v (R t (system (eta χ))) (heckeCharacterSystem χ v)) ∧ ∀ a, Unr t v (R t (system (eta χ))) a → Unram χ v :=
  have ⟨Y, y, s⟩ := exists_has χ
  ⟨fun u => (lawsAt L t).good Y _ v _ y (ok _) h (s v u), fun _ u =>
    have ⟨_, a, b⟩ := UnramifiedCriterion.roots (Uniq.isOpen_embeddingStabilizer t) ((lawsAt L t).deg v h) (char L χ).1 ((char L χ).2 v h) u
    (unram_of L t).2 a b⟩

theorem lr_eq (L : Laws R) (h : PlaceOf t v) (χ : IC K →ₜ* Circle) : lr (system (eta χ)) v = if ∃ e, IsUnramifiedWithValueAt (eta χ) v e then system (eta χ) v else 0 := by
  split_ifs with u
  · obtain ⟨Y, y, s⟩ := exists_has χ
    have := ((characterAt_iff χ v _).1 u.choose_spec).1
    exact (((s_lr K (Descent.unr K)).sat Y _ y).2 v _ (s v this)).trans (system_eq this).symm
  by_contra n
  obtain ⟨le, un⟩ := unram_of (v := v) (χ := χ) L t
  have c := le.antisymm (Multiset.card_pos.2 n)
  refine u ⟨_, (characterAt_iff χ v _).2 ⟨un c ?_, rfl⟩⟩
  obtain ⟨z, e⟩ := Multiset.card_eq_one.1 c
  obtain ⟨_, ν, _, _, m⟩ := Well.exists_mean (Uniq.isOpen_embeddingStabilizer t)
  obtain ⟨g, hg, d⟩ := ((lawsAt L t).deg v h).2
  have hL := (char L χ).2 v h
  have b := MeasureTheory.norm_integral_le_of_norm_le_const (μ := ν) (.of_forall fun τ => ((char L χ).1.norm_eq (⟨(g.1, 1), hg⟩ * Well.ι τ)).le)
  rw [m v _ _ hL ⟨(g.1, 1), hg⟩ 1 (by simpa using d)] at b
  rw [e] at hL b ⊢
  obtain ⟨k, hk⟩ := hL.1 z (by simp)
  have q1 : 1 < q v := one_lt_two.trans_le ((Main.Top.numberFieldPlaces_residueCard_holds K).1 v)
  have z0 : ‖z‖ ≠ 0 := by rw [hk]; positivity
  have fl : ⌊-2 * Real.logb (q v) ‖z‖⌋₊ = k := by rw [hk, Real.logb_rpow (by positivity) q1.ne', show -2 * (-(k : ℝ) / 2) = k by ring, Nat.floor_natCast]
  simp only [Multiset.map_singleton, Multiset.sum_singleton, sp, fl, QuaternionForms.spinChar_at_one, norm_mul, norm_pow, norm_div, norm_real, norm_norm, div_self z0, one_pow, one_mul,
    MeasureTheory.probReal_univ] at b
  obtain rfl : k = 0 := by simpa using (le_abs_self _).trans b
  simpa using hk

end LocalArtinMap₄

end GeneralLinearForms.Deligne
