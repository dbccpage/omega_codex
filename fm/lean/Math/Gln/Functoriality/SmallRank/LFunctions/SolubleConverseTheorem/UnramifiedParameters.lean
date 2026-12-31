import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.ComplexParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open NumberField Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace SolubleTowers.CvP
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
open SolubleTowers.Cv
variable {x y : Pt} {s : G}
def ex (φ : Par x) : ℝ := (φ.map fun a => ((locOf x).dim a.1 : ℝ) * a.2).sum
theorem ex_bind {α : Type} (M : Multiset α) (f : α → Par x) : ex (M.bind f) = (M.map fun a => ex (f a)).sum := by
  simp only [ex, Multiset.map_bind, Multiset.sum_bind]
theorem sum_dim_restriction_eq_dim (o : Ov x y s) (a : IrrF x) : ((restrictIndecomposable x y s a).map (locOf y).dim).sum = (locOf x).dim a := by
  have := dim_restrictParameter weil o {(a, 0)}
  simpa [restrictParameter₂, parameterDim] using this
theorem ex_res (o : Ov x y s) (φ : Par x) : ex (resP x y s φ) = ex φ := by
  refine (ex_bind _ _).trans (congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_))
  rw [← sum_dim_restriction_eq_dim o a.1, ex, Multiset.map_map, Nat.cast_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_right]
  rfl
theorem ex_norm {n : ℕ} {φ : Par x} (V : WeilDeligneRep₂ x.k x.P ℂ n) (e : V.par = φ) : ex φ = 0 ↔ ∀ w, ‖(V.ρ w).det‖ = 1 := by
  subst e
  refine ⟨fun h w => (LocalCoefficients.Det.norm_det V w).trans (by
    show (x.q : ℝ) ^ (_ * ex V.par) = 1
    rw [h]; simp), fun h => ?_⟩
  obtain ⟨m, d, q1, -⟩ := weil.phi x
  have a := LocalCoefficients.Det.norm_det V ⟨_, m⟩
  rw [h, ← Real.rpow_zero x.q] at a
  have := (Real.rpow_right_inj (LocalCoefficients.Det.qpos _) (by exact_mod_cast q1.ne')).1 a
  simp only [d] at this
  push_cast at this
  exact neg_eq_zero.1 ((neg_one_mul _).symm.trans this.symm)
theorem exponent_parameter_eq_zero_of_unitary (Z : SupercuspidalCorrespondenceExists) {A : Isob x.k} (u : AutomorphicTensorProduct.Unit A) : ex (LocalLanglandsCorrespondence.parI x A) = 0 := by
  refine (ex_bind _ _).trans (Multiset.sum_eq_zero fun r hr => ?_)
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hr
  obtain ⟨ω, c⟩ := π.f.exists_cc
  obtain ⟨V, e⟩ := LocalCoefficients.Det.ex_wd _ (LocalCoefficients.Det.parOps Z _ x π.f).2.2.2.2.1
  refine (ex_norm V e).2 fun w => ?_
  have L := LocalCoefficients.locF_holds _ _ π.f x.v
  rw [((LocalCoefficients.recs Z).1 x).cc _ _ _ _ V.ρ L.1.1 (L.2.2.2.2.2.1 ω c) V.smooth
    ((LocalCoefficients.wlf.par.chP x _ V).symm.trans (congrArg _ e)) w, Hecke.loc_apply]
  exact AutomorphicTensorProduct.ComplexGammaQuotient.cc_norm _ (u π hπ) c _
theorem unr_res (l : x.IsLocalExtension y) (hI : LocalInertiaGroup x.k x.P ≤ Gal y.k) {φ : Par x} (h : Unr (l := locOf y) (resP x y 1 φ)) :
    Unr (l := locOf x) φ := fun a ha => by
  have o : Ov x y 1 := ⟨l.1, one_mem _, by rw [one_smul, l.2]⟩
  have H : ∀ c ∈ boundedConstituents y.k y.P (restrictConjCharacter y.W 1 a.1.1.1), a.1.2 = 0 ∧ IsUnramifiedIrreducible c := fun c hc =>
    h ((c, a.1.2), a.2) (Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hc)⟩)
  obtain ⟨n, n0, b⟩ := a.1.1.isB (b := True)
  have d := (o.res weil b).sum_boundedConstituents
  have val : ∀ g ∈ LocalInertiaGroup x.k x.P, a.1.1.1 g = (boundedConstituents y.k y.P (restrictConjCharacter y.W 1 a.1.1.1)).card := fun g hg => by
    have m : g ∈ LocalInertiaGroup y.k y.P := ⟨l.2 ▸ hg.1, hI hg⟩
    have := congrFun d g
    rw [multiset_map_sum_apply₃, restrictConjCharacter_of_mem ((weil.le y).1 m), Multiset.map_congr rfl fun c hc => (H c hc).2 g m] at this
    simpa using this.symm
  have c0 : (boundedConstituents y.k y.P (restrictConjCharacter y.W 1 a.1.1.1)).card ≠ 0 := fun e => by
    have := val 1 (one_mem _)
    rw [b.one, e] at this
    exact n0.ne' (by exact_mod_cast this)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero fun e => c0 (Multiset.card_eq_zero.2 e)
  refine ⟨(H c hc).1, ?_⟩
  have hn : ∀ w ∈ x.W, ∀ u ∈ LocalInertiaGroup x.k x.P, w⁻¹ * u * w ∈ LocalInertiaGroup x.k x.P := fun w hw u hu => ⟨by
    have := mem_Dec.1 ((weil.le x).2 hw).1
    show _ ∈ Ine x.P
    rw [← mem_Ine_smul, this]; exact hu.1,
    (Gal x.k).mul_mem ((Gal x.k).mul_mem ((Gal x.k).inv_mem (LocalLanglandsCorrespondence.ga.W_le_gal x hw)) hu.2) (LocalLanglandsCorrespondence.ga.W_le_gal x hw)⟩
  obtain ⟨V, f, hV⟩ := irr_avg le_rfl hn a.1.1
  haveI : Fintype (_ ⧸ V) := Fintype.ofFinite _
  have t : IsIrreducibleCharTrivialOn x (LocalInertiaGroup x.k x.P) a.1.1.1 := by
    by_contra t
    have := hV V le_rfl t 1
    simp only [one_mul, fun q : _ ⧸ V => val _ q.out.2] at this
    simp [Multiset.card_eq_zero.not.1 c0] at this
  obtain ⟨m, ρ, ir, e, t⟩ := t
  obtain rfl : m = 1 := ir.eq_one fun g g' => by
    have m : g * g' * (g' * g)⁻¹ ∈ (LocalInertiaGroup x.k x.P).subgroupOf x.W := (weil.ker x _ (g * g' * (g' * g)⁻¹).2).1.1 (by
      have : dg weil x (g * g' * (g' * g)⁻¹) = 1 := by
        rw [map_mul, map_inv, map_mul, map_mul, mul_comm (dg weil x g'), mul_inv_cancel]
      exact congrArg Multiplicative.toAdd this)
    rw [← map_mul, ← map_mul, ← one_mul (ρ (g' * g)), ← t (g * g' * (g' * g)⁻¹) m, ← map_mul, inv_mul_cancel_right]
  intro g hg
  rw [e, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ ((weil.le x).1 hg), t _ hg]; simp
theorem one_dim {φ : Par x} (sm : LocalLanglandsCorrespondence.SmP φ) (ud : ex φ = 0) (d : parameterDim (l := locOf x) φ = 1) :
    ∃ χ : Chr x, Continuous χ ∧ IsUnitaryLocalCharacter χ ∧ φ = parameterOfQuasicharacter x χ ∧ chP x φ = chQ x χ := by
  have i := LocalLanglandsCorrespondence.recs.isWeilChar_paramChar φ
  rw [d] at i
  obtain ⟨χ, c, e⟩ := LocalLanglandsCorrespondence.ga.ic1 i
  obtain ⟨V, eV⟩ := LocalCoefficients.Det.ex_wd _ d
  have eρ : chP x φ = WeilDeligneTheory.ch V.ρ := eV ▸ LocalCoefficients.wlf.par.chP x _ V
  have n := (ex_norm V eV).1 ud
  have b : IsSmoothCharacterBounded True x.k x.P 1 (chP x φ) := ⟨V.ρ, V.smooth, fun _ => ⟨1, fun g i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← Matrix.det_fin_one (V.ρ g), n]⟩, eρ⟩
  refine ⟨χ, c, fun z => ?_, ?_, e⟩
  · obtain ⟨w, rfl⟩ := LocalLanglandsCorrespondence.ga.rc.surj x z
    have := congrFun (e.symm.trans eρ) w
    rw [chQ, WeilDeligneTheory.ch, subgroupExtendByZero_coe, subgroupExtendByZero_coe, Matrix.trace_fin_one, ← Matrix.det_fin_one (V.ρ w)] at this
    rw [this, n]
  · have : dec x.k x.P (chP x φ) = {(⟨_, b.isIrr⟩, 0)} := LocalLanglandsCorrespondence.ga.dec_eq i (by simp [LocalLanglandsCorrespondence.ga.chi])
    rw [parameterOfQuasicharacter, ← e, parameterOfCharacter, this, Multiset.map_singleton]
    refine LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.par_eq LocalLanglandsCorrespondence.exP sm (fun a ha => by rw [Multiset.mem_singleton.1 ha]; norm_num) ?_
    rw [chP.eq_1 x {_}, Multiset.map_singleton, Multiset.sum_singleton, segment_zero_eq_one, mul_one]
end SolubleTowers.CvP
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open NumberField Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace SolubleTowers.CvP
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
open SolubleTowers.Cv
variable {K K₁ : Fld} [NumberField K] [NumberField K₁]
theorem restrict_character_system_eq_compNorm (h : K ≤ K₁) (ω : Hecke K) : CharacterSystemRestriction K₁ (LocalLanglandsCorrespondence.hq ω) = LocalLanglandsCorrespondence.hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ω) := funext fun P => by
  by_cases hP : P.IsMaximal
  · rw [CharacterSystemRestriction, LocalLanglandsCorrespondence.hq, LocalLanglandsCorrespondence.hq, dif_pos hP, dif_pos hP]
    exact (LocalLanglandsCorrespondence.ga.restrict_reciprocityChar_eq_comp_norm (LocalCoefficients.BaseChangeRankOne.lePt h P hP) _ h).trans (congrArg _ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc h ω P hP).symm)
  · rw [CharacterSystemRestriction, LocalLanglandsCorrespondence.hq, LocalLanglandsCorrespondence.hq, dif_neg hP, dif_neg hP]; funext g; simp [restrictConjCharacter, subgroupExtendByZero₃]
theorem character_system_at_point (x : Pt) (ω : Hecke x.k) : LocalLanglandsCorrespondence.hq ω x.P = chQ x (ω.loc x.v) := by
  obtain ⟨k, fd, v, P, m, ov⟩ := x
  have e : (WeilDeligneTheory.ptP k fd P m).v = v := IsDedekindDomain.HeightOneSpectrum.ext ov
  subst e
  exact dif_pos m
end SolubleTowers.CvP
namespace SolubleTowers.Cv
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.CvP
theorem cvP (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hS : SyA) (hD : DeepEx) (hW : WsA) (hX : ExactLiftsAreWeakLifts) (hA : CyclicInductionAndBaseChange) : CvP := by
  intro K K₁ _ _ p s σ η C pp F _ h S S₁ Θ ad uS u₁ wb fl
  have U := LocalLanglandsCorrespondence.uniP_of_in I
  have uS' : AutomorphicTensorProduct.Unit {S} := fun π m => Multiset.mem_singleton.1 m ▸ uS
  have rk : rank S₁ = S.rk := ((I.wops K K₁ C.le {S} 0 S₁ 0).2 wb).2.1.trans (by simp [rank])
  choose φ sm ch using small U Z hS hD h fl.1 fl.2.2
  let y : AutomorphicTensorProduct.Pl K → Pt := fun v => PolarisedDeformation.pt K₁ (ptV K v).P (ptV K v).max
  have l : ∀ v, (ptV K v).IsLocalExtension (y v) := fun v => ⟨C.le, rfl⟩
  have o : ∀ v, Ov (ptV K v) (y v) 1 := fun v => ⟨C.le, one_mem _, (one_smul _ _).symm⟩
  have cr : ∀ v, restrictConjCharacter (y v).W 1 (Θ (ptV K v).P) = chP (y v) (LocalLanglandsCorrespondence.parI (y v) S₁) := fun v =>
    (congrFun fl.2.1 _).trans (isobaric_system_at_point (y v) S₁)
  have re : ∀ v, resP _ (y v) 1 (φ v) = LocalLanglandsCorrespondence.parI (y v) S₁ := fun v =>
    LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.par_eq LocalLanglandsCorrespondence.exP (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.smooth_parameter_restrict (sm v)) (smallParameter_of_unitary U Z (y v) u₁) (by rw [LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over (o v), ch, cr])
  have ud : ∀ v, ex (φ v) = 0 := fun v => by rw [← ex_res (o v), re]; exact exponent_parameter_eq_zero_of_unitary Z u₁
  have dm : ∀ v, parameterDim (l := locOf _) (φ v) = S.rk := fun v => Nat.cast_injective (R := ℂ) (by
    rw [← LocalLanglandsCorrespondence.ga.isWeilChar_apply_one (LocalLanglandsCorrespondence.recs.isWeilChar_paramChar (φ v)), ch, LocalLanglandsCorrespondence.ga.isWeilChar_apply_one (fl.1.1 _ (ptV K v).max), rk])
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have go : GalOver K K₁ := ⟨C.le, fun g hg a ha => ((LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.tr_gal C hg) a).1 ha⟩
  have un : ∀ v, und C.le (y v).v = v := fun v =>
    CMBaseChange.und_eq_of_under_eq C.le _ v _ (ptV K v).ov (y v).ov
  refine ⟨φ, ⟨fun v => ⟨sm v, ud v, dm v, ch v⟩, ?_⟩, fun v sp => ?_, fun r1 ω e v => ?_⟩
  · have sph : ∀ᶠ w in cofinite, SphI S₁ w := (Filter.eventually_all_finset S₁.toFinset).2 (fun π _ =>
      (I.glob K₁ _ π.f (y (Classical.arbitrary _)).v π.2).2.2.2.2.2.2.2.2.2.2.2.2) |>.mono fun w H π m => H π (Multiset.mem_toFinset.2 m)
    filter_upwards [CMBaseChange.eventually_unramifiedIn C.le, (BaseChangeAndInduction.ev_ov' (h := C.le)).1 sph] with v a b
    refine unr_res (l v) ((CMBaseChange.unramifiedIn_iff_inertia_inf_le go C.le _ (ptV K v).max v (ptV K v).ov).1 a) ?_
    rw [re]
    intro c hc
    obtain ⟨π, m, hc⟩ := Multiset.mem_bind.1 hc
    exact (LocalCoefficients.Det.parOps Z _ (y v) π.f).2.2.2.2.2.1.1 (b _ (un v) π m) c hc
  · obtain ⟨A, uA, wA, xA⟩ := (hA K K₁ p s σ η C pp ad).2.1 S uS
    obtain rfl : A = S₁ := I.smo _ _ _ uA u₁ ((wA.and wb).mono fun w H => H.1.trans H.2.symm)
    have hD : (ptV K v).D = (y v).D := le_antisymm (fun g m =>
      ⟨m.1, (CMBaseChange.splitIn_iff_decomposition_inf_le go C.le _ (ptV K v).max v (ptV K v).ov).1 sp m⟩) fun g m => ⟨m.1, Gal_anti C.le m.2⟩
    have e := LocalLanglandsCorrespondence.exT Z I.glob LocalLanglandsCorrespondence.M.rt LocalLanglandsCorrespondence.M.rs _ _ (l v) {S} A hD xA
    have p1 : LocalLanglandsCorrespondence.parI (ptV K v) {S} = S.f.par (ptV K v) := Multiset.singleton_bind _ _
    refine LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.par_eq LocalLanglandsCorrespondence.exP (sm v) (U Z K S v uS).1 (funext fun g => ?_)
    rw [← p1]
    refine Eq.trans ?_ (congrFun ((cr v).trans e) g)
    rw [← ch, ← LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.w_eq (l v) hD]
    by_cases hg : g ∈ (ptV K v).W
    · rw [restrictConjCharacter_of_mem hg]; simp
    · rw [restrictConjCharacter_of_not_mem hg, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_eq_zero_of_not_mem _ hg]
  · subst e
    obtain ⟨χ, c, u, e, e'⟩ := one_dim (sm v) (ud v) (dm v)
    refine ⟨χ, c, u, e, MonoidHom.ext fun z => ?_⟩
    have u' : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le ω)) := fun π m => Multiset.mem_singleton.1 m ▸ LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm C.le uS
    have q := ((hW K 0 0).2.2.2.2.1 ω).2
    have q' := ((hW K₁ 0 0).2.2.2.2.1 (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le ω)).2
    have wA := (hX K K₁ C.le _ _).2.1 uS' ⟨u', q'.trans ((restrict_character_system_eq_compNorm C.le ω).symm.trans (congrArg _ q.symm))⟩
    obtain rfl : _ = S₁ := I.smo _ _ _ u' u₁ ((wA.and wb).mono fun w H => H.1.trans H.2.symm)
    have E := congrFun (fl.2.1.trans (q'.trans (restrict_character_system_eq_compNorm C.le ω).symm)) (ptV K v).P
    obtain ⟨w, rfl⟩ := LocalLanglandsCorrespondence.ga.rc.surj _ z
    have m : ((w ^ p : (ptV K v).W) : G) ∈ WW K₁ (ptV K v).P := by
      show _ ∈ (y v).W
      rw [(weil.sub _ _ (l v)).1]
      refine ⟨(w ^ p).2, show ((w ^ p : (ptV K v).W) : G) ∈ Gal K₁ from (hξ ((⟨w, LocalLanglandsCorrespondence.ga.W_le_gal _ w.2⟩ : Gal K) ^ p)).1 ?_⟩
      rw [map_pow]
      exact Multiplicative.toAdd.injective (by simp)
    have := congrFun E (w ^ p : (ptV K v).W)
    rw [CharacterSystemRestriction, CharacterSystemRestriction, restrictConjCharacter_of_mem m, restrictConjCharacter_of_mem m, ← ch, e', character_system_at_point (ptV K v) ω, inv_one, one_mul, mul_one, chQ, chQ, subgroupExtendByZero_coe,
      subgroupExtendByZero_coe] at this
    rw [MonoidHom.pow_apply, MonoidHom.pow_apply, ← map_pow χ, ← map_pow (lch ω v)]
    rw [map_pow (weilReciprocityMap (ptV K v))] at this
    exact Units.ext this
end SolubleTowers.Cv
end
end
