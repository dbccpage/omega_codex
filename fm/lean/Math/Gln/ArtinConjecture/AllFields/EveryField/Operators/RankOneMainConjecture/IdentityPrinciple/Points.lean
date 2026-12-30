import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.IdentityPrinciple.FiniteOrderTwists
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.IdentityPrinciple.Ultrapower
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneIdentityPrinciple
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Filter Topology Function
open scoped PowerSeries
open Iwasawa (of)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.EF.Op.EulerCycleRatio (boundaryValueAtZeta evZ)
open ArtinAllFields.EF.Op.EulerCycleRatio.WildLevelCharacter (HasSides)
variable {p k : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {B : L.Base p} [ov : B.Over F.G] {𝔨 : GlobalChoices₂ B} {S : F.Lev} {R O G : Type} [CommRing R] [IsCNL R] [CommRing O] [IsCNL O]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p R] [PComplete p O]

theorem exists_chars {e : R →+* ℂ_[p]} (pt : IsPoint e) (η : G →* Rˣ) (sm : ∀ g, IsResiduallyOne (η g).1) : ∃ χ : Chars G ℂ_[p], ∀ g, (χ g).1 = e (η g) := by
  obtain ⟨M, ρ, a, b, h⟩ := pt
  refine ⟨⟨(Units.map e.toMonoidHom).comp η, Units.isEmbedding_val₀.continuous_iff.2
    (continuous_of_continuousAt_one (e.toMonoidHom.comp ((Units.coeHom R).comp η)) (Metric.tendsto_nhds.2 fun r pos => ?_))⟩, fun _ => rfl⟩
  obtain ⟨n, lt⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul M).eventually_lt_const ((mul_zero M).trans_lt pos)).exists
  obtain ⟨V, hV⟩ := open Iwasawa in AdicCont.of_sub_one_mem (χ := η) (PComplete.mem_maximalIdeal p R) (fun g => isPrincipalUnit_iff.1 (sm g)) n
  filter_upwards [V.mem_nhds_one] with g m
  simpa [dist_eq_norm] using (h n _ (hV g m)).trans_lt lt

local instance instIsCNLPowerSeries_artinConjecture : IsCNL R⟦X⟧ := {}
local instance instIsCNLSubtypeUltraPadicComplexMemSubringWW_artinConjecture (𝒞 : Fam.Coef p) : IsCNL 𝒞.WW := {}

open FixedSeq in
theorem toCl_congr (𝔫 : Sh.Num F) (fx : ∀ w ∈ S, w.IsFixed) {g h : F.G} (e : toAbsoluteGalois p g = toAbsoluteGalois p h) : S.toCl g = S.toCl h := by
  have fld : IsFixedField F.G := fun g e => 𝔫.eq.ge (show toAbsoluteGalois p g ∈ 𝔫.fld.fixingSubgroup from e ▸ one_mem _)
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  show ArtinSoluble.toCl F.G S.set _ = 1
  rw [← cl_coe]
  by_contra h
  obtain ⟨U, hU, -⟩ := Cl.residually_p _ _ _ h
  exact hU (mem_classField.1 (isFixedField_of_unramOutside fld S.isLevel.1 fx (unram_classField U) _ (by simp [e]))).2

theorem sides_mul (𝔫 : Sh.Num F) (fx : ∀ w ∈ S, w.IsFixed) {w χ} (h : HasSides B F w χ) (θ : Chars S.LevelClassGroup ℂ_[p]) {m : ℕ} [NeZero m] (fin : ∀ g, (θ g).1 ^ m = 1) :
    ∃ χ', HasSides B F w χ' ∧ ∀ g, (χ g : ℂ_[p]) * θ (S.toCl g) = (χ' g : ℂ_[p]) := by
  have inj := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  obtain ⟨z, pr⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) m
  choose i lt e using fun g => (pr.map_of_injective inj).eq_pow_of_pow_eq_one (fin g)
  refine ⟨fun g => χ g * z ^ i (S.toCl g), fun K le v => ?_, fun g => by rw [← e, ← map_pow]; exact (map_mul (algebraMap (PadicAlgCl p) ℂ_[p]) ..).symm⟩
  have : B.Over K.K.toSubgroup := ⟨le_trans (α := Subgroup _) le ov.1, le_trans (α := Subgroup _) le ov.2⟩
  let ξ : Fam.Ch K.K := (θ.comp S.toCl).comp (Fld.res le)
  have t : Tendsto (fun u : v.Kˣ => (B.comp v.emb ξ u).1) (𝓝 1) (𝓝 1) := (Units.continuous_val.comp (map_continuous (B.comp v.emb ξ))).tendsto' _ _ (congrArg Units.val (map_one (B.comp v.emb ξ)))
  have iso : ∀ᶠ x : ℂ_[p] in 𝓝 1, ∀ j ∈ Finset.range m, algebraMap _ ℂ_[p] z ^ j ≠ 1 → x ≠ algebraMap _ _ z ^ j :=
    (eventually_all_finset _).2 fun j _ => eventually_imp_distrib_left.2 fun ne => eventually_ne_nhds ne.symm
  filter_upwards [h K le v, t.eventually iso] with u h iso g hg
  have eq : B.comp v.emb ξ u = θ (S.toCl g) := by
    rw [Base.comp, ClassFieldTheory₃.onUnits_eq _ (mk_art_eq_artin _ u).symm]
    exact congrArg θ (toCl_congr 𝔫 fx (by exact (Fam.Hecke.toAbsoluteGalois_dec ..).trans hg.symm))
  rw [inj (a₁ := z ^ _) (a₂ := 1) (by rw [map_pow, map_one]; exact not_not.1 fun ne => iso _ (Finset.mem_range.2 (lt _)) ne (by rw [eq, e])), mul_one, h g hg]

variable (R S) in
def inf : S.LevelClassGroup →* R⟦X⟧ˣ := ((onePow R).comp unitLog₂).comp (S.desc F.ε)

theorem map_inf (f : O →+* R) (g) : (inf S O g).1.map f = inf S R g := PowerSeries.ext fun n => by
  have : f.comp (padicIntHom p O) = padicIntHom p R := by first | exact Subsingleton.elim .. | simp | exact padicIntHom_unique ..
  exact RingHom.congr_fun this _

theorem map_alg (f : O →+* R) [IsLocalHom f] (a) : 𝕆.map f (algebraMap O _ a) = algebraMap R _ (f a) := by rw [← 𝕆.of_C, 𝕆.map_of, PowerSeries.map_C, 𝕆.of_C]
theorem sm_of_sm_constantCoeff {s : R⟦X⟧} (h : IsResiduallyOne s.constantCoeff) : IsResiduallyOne s := isPrincipalUnit_iff.2 fun u => isPrincipalUnit_iff.1 h (by simpa using u.map PowerSeries.constantCoeff)
theorem isPrincipalUnit_inf (g) : IsResiduallyOne (inf S R g).1 := sm_of_sm_constantCoeff (show residue R (padicIntHom p R (PowerSeries.binomialSeries ℤ_[p] (unitLog₂ (S.desc F.ε g)).toAdd).constantCoeff) = 1 by simp)

variable (𝒞 : Fam.Coef p) (c : Iwasawa 𝒞.WW S.LevelClassGroup)

def Same [Ints p O] (x : OneSidedWeightCharacter k 𝔨 S O) (a b : 𝔸 O S.LevelClassGroup) : Prop := Bdry.IsOver (x.ev a) ∧ Bdry.IsOver (x.ev b) ∧ ∀ᶠ n in atTop, ∀ ζ χ, x.IsAt n ζ χ →
  algebraMap _ (Ultra ℂ_[p]) (boundaryValueAtZeta ζ (x.ev a)) = 𝒞.isPoint_ultralimitRing.evHom χ c * algebraMap _ _ (boundaryValueAtZeta ζ (x.ev b))

variable {𝒞 c}

theorem Same.eq [Ints p O] {x : OneSidedWeightCharacter k 𝔨 S O} {a b} (h : Same 𝒞 c x a b) [ι : Big p R] {f : x.O →+* R} [IsLocalHom f] (he : ∀ a, ι.e (f a) = algebraMap ℂ_[p] _ (Ints.e a))
    {w : 𝒞.WW →+* R} [IsLocalHom w] (hw : ∀ a, ι.e (w a) = a.1) (σ : Iwasawa 𝒞.WW S.LevelClassGroup →+* R⟦X⟧) (σa : ∀ a, σ (algebraMap 𝒞.WW _ a) = .C (w a))
    (σg : ∀ g, σ (of _ g) = (inf S R g).1 * .C (f (x.ψ g))) : 𝕆.map f (x.ev a) = 𝕆.of R (σ c) * 𝕆.map f (x.ev b) := by
  have sm (g) := isPrincipalUnit_iff.2 (x.small g)
  have := pt_local p σ (fun a u => .of_map w a (by rw [σa] at u; exact u.map PowerSeries.constantCoeff)) fun g => by rw [σg]; exact (isPrincipalUnit_inf g).mul (sm_of_sm_constantCoeff ((sm g).map f))
  obtain ⟨ζ, pr, far⟩ := MC.Val.exists_far p
  refine eq_mul he far h.1 h.2.1 _ ?_
  filter_upwards [h.2.2, (tendsto_nhdsWithin_iff.1 far).2] with n h (lt : ‖ζ n - 1‖ < 1)
  obtain ⟨e, eq, eX, eC, le⟩ := MC.Val.exists_hom x.O lt
  obtain ⟨e', eq', eX', eC', le'⟩ := RankOneIdentityPrinciple.exists_hom R ((norm_algebraMap' (Ultra ℂ_[p]) _).trans_lt lt)
  obtain ⟨χ, hχ : ∀ g, _ = e ((inf S x.O g).1 * .C (x.ψ g).1)⟩ := exists_chars (point_ser e le (by rwa [eX]) fun a m => by rw [eC]; exact MC.Val.norm_lt p m)
    (inf S x.O * (Units.map (PowerSeries.C (R := x.O)).toMonoidHom).comp x.ψ) fun g => (isPrincipalUnit_inf g).mul (sm_of_sm_constantCoeff (sm g))
  have pt := point_ser e' le' (by rwa [eX', norm_algebraMap']) fun a m => by rw [eC']; exact RankOneIdentityPrinciple.norm_lt p m
  have E : 𝒞.isPoint_ultralimitRing.evHom χ = e'.comp σ := by
    refine IsPoint.ext (p := p) (𝒞.isPoint_ultralimitRing.isPoint_evHom χ) (pt.comp σ) (fun a => (ev_algebraMap (p := p) _ a χ).trans ?_) fun g => (ev_of (p := p) _ g χ).trans ?_
    · rw [RingHom.comp_apply, σa, eC', hw]; rfl
    · rw [RingHom.comp_apply, σg, hχ, ← eq, ← ser_map he, map_mul, map_inf, PowerSeries.map_C, eq']
  replace h := h _ χ ⟨pr n, fun g => by rw [hχ, map_mul, eC, ← eq, inf, MonoidHom.comp_apply, S.desc_toCl S.has_ε]; rfl⟩
  rw [E, RingHom.comp_apply, ← eq'] at h
  exact h

theorem Same.eq_at [Ints p O] {x : OneSidedWeightCharacter k 𝔨 S O} {a b} (h : Same 𝒞 c x a b) {R' : Type} [CommRing R'] [IsCNL R'] [PComplete p R'] [ι : Big p R'] {f' : x.O →+* R'} (l : IsLocalHom f')
    (he : ∀ a, ι.e (f' a) = algebraMap ℂ_[p] _ (Ints.e a)) {f : O →+* R} [IsLocalHom f] {j : R →+* R'} [IsLocalHom j] {w : 𝒞.WW →+* R} [IsLocalHom w]
    {Φ : Iwasawa 𝒞.WW S.LevelClassGroup →+* 𝕀 R S.LevelClassGroup} (Φa : ∀ a, Φ (algebraMap 𝒞.WW _ a) = algebraMap R⟦X⟧ _ (.C (w a))) (Φg : ∀ g, Φ (of _ g) = algebraMap _ _ (inf S R g).1 * of _ g)
    {y : 𝔸 R S.LevelClassGroup →+* 𝕆 R'} (ya : ∀ r, y (algebraMap (𝕆 R) _ r) = 𝕆.map j r) (hw : ∀ a, ι.e (j (w a)) = a.1) (sq : j.comp f = f'.comp x.i)
    (yg : ∀ g, y (of _ g) = algebraMap R' _ (f' (x.ψ g))) : y (measureRingMap f a) = y (inc _ _ (Φ c) * measureRingMap f b) := by
  have sm (g) := isPrincipalUnit_iff.2 (x.small g)
  have sy (g) : IsResiduallyOne (y (of _ g)) := by rw [yg]; exact ((sm g).map f').alg
  obtain ⟨V, Va, Vg⟩ := (exists_pt p (PowerSeries.map j) ((PowerSeries.C.comp f').toMonoidHom.comp ((Units.coeHom _).comp x.ψ)) fun g => sm_of_sm_constantCoeff ((sm g).map f')).exists
  have eg (g) : evAt x.ψ (of _ g) = algebraMap x.O _ (x.ψ g) :=
    ArtinAllFields.Pt.ofChr_of _ ⟨maximalIdeal _, inferInstance, PComplete.mem_maximalIdeal p _, fun g => by exact isPrincipalUnit_iff.1 (sm g).alg⟩ g
  have e₁ : ∀ a, y (measureRingMap f a) = 𝕆.map f' (x.ev a) := pt_ext p (y.comp (measureRingMap f)) ((𝕆.map f').comp x.ev)
    (fun r => by simp only [RingHom.comp_apply, OneSidedWeightCharacter.ev, measureRingMap, Iwasawa.mapCoeff_algebraMap, ya, evAt, ArtinAllFields.Pt.ofChr_algebraMap, RingHom.id_apply, 𝕆.map_map, sq]) fun g => by
      simp only [RingHom.comp_apply, OneSidedWeightCharacter.ev, measureRingMap, Iwasawa.mapCoeff_of, eg, map_alg]; exact ⟨yg g, sy g⟩
  have e₂ : ∀ u, y (inc _ _ u) = 𝕆.of _ (V u) := pt_ext p (y.comp (inc R S.LevelClassGroup)) ((𝕆.of R').comp V)
    (fun r => by simp only [RingHom.comp_apply, inc, Iwasawa.mapCoeff_algebraMap, ya, Va, 𝕆.map_of]) fun g => by
      simp only [RingHom.comp_apply, inc, Iwasawa.mapCoeff_of, Vg]; exact ⟨(yg g).trans (𝕆.of_C _).symm, sy g⟩
  rw [map_mul, e₁, e₁, e₂]
  exact h.eq he (w := j.comp w) hw (V.comp Φ) (fun a => by rw [RingHom.comp_apply, Φa, Va, PowerSeries.map_C]; rfl) fun g => by rw [RingHom.comp_apply, Φg, map_mul, Va, Vg, map_inf]; rfl

theorem exists_wittExtension_range_ge (A : Rng p) (𝒞 : Fam.Coef p) : ∃ (O : Type) (_ : CommRing O) (_ : IsCNL O) (_ : PComplete p O) (κ : Ints p O) (i : A.O →+* O), κ.e.comp i = Ints.e ∧ 𝒞.Br ≤ κ.e.range := by
  obtain ⟨ι, _, s, gen⟩ := 𝒞.exists_gens
  have wr (w : Z.WittSubring p) : ∃ a : A.O, Ints.e a = w.1 := ⟨_, Fits.e_witt ⟨w.1, w.2⟩⟩
  choose a wr using wr
  obtain ⟨O, _, _, _, κ, i, _, e, h⟩ := Ints.exists_larger (O := A.O) (Set.finite_range fun i => (s i).1) <| Set.forall_mem_range.2 fun i => by
    let := (Ints.e (p := p) (O := A.O)).toAlgebra
    let N := Submodule.span A.O (Set.range fun i => (s i).1)
    have le (x) (m : x ∈ 𝒞.Br) : x ∈ N := by
      obtain ⟨w, rfl⟩ := gen x m
      exact sum_mem fun i _ => by rw [← wr]; exact N.smul_mem (a _) (Submodule.subset_span ⟨i, rfl⟩)
    have m (i) : (s i).1 ∈ 𝒞.Br := le_sup_left.trans 𝒞.unramifiedCompositumRing_eq_sup.ge (s i).2
    exact isIntegral_of_smul_mem_submodule N (N.ne_bot_iff.2 ⟨1, le _ (one_mem _), one_ne_zero⟩) (Submodule.fg_span (Set.finite_range _)) (s i).1
      ((Submodule.span_le (p := N.comap (LinearMap.mulLeft A.O (s i).1))).2 (Set.range_subset_iff.2 fun j => le _ (mul_mem (m i) (m j))))
  refine ⟨O, _, ‹_›, ‹_›, κ, i, e, fun x m => ?_⟩
  obtain ⟨w, rfl⟩ := gen x m
  exact sum_mem fun j _ => mul_mem ⟨_, (Ints.e_map e _).trans (wr _)⟩ (h _ ⟨j, rfl⟩)

theorem ident (𝔫 : Sh.Num F) (fx : ∀ w ∈ S, w.IsFixed) (A : Rng p) (ψ : S.LevelClassGroup →* A.O) (sm : ∀ g, IsResiduallyOne (ψ g)) (big : 20 ≤ k) (even : Even k) {χ}
    (wt : HasSides B F (fun t => if t = 𝔨.s then k else 0) χ) (eψ : ∀ g, Ints.e (ψ (S.toCl g)) = (χ g : ℂ_[p])) (un : IsUnit c) {a b} (h : ∀ x : OneSidedWeightCharacter k 𝔨 S A.O, Same 𝒞 c x a b) :
    ∃ u, IsUnit u ∧ a = inc _ _ u * b := by
  have small {O : Type} [CommRing O] [IsCNL O] [Ints p O] (a) (m : a ∈ maximalIdeal O) : ‖(algebraMap ℂ_[p] (Ultra ℂ_[p])).comp Ints.e a‖ < 1 := (norm_algebraMap' (Ultra ℂ_[p]) (Ints.e (p := p) a)).trans_lt (Ints.norm_lt_iff.2 m)
  obtain ⟨O, _, _, _, κ, i, ei, br⟩ := exists_wittExtension_range_ge A 𝒞
  obtain ⟨R, _, _, _, ι, hR⟩ := exists_big p O
  obtain ⟨f, _, ef⟩ := exists_lift (R := R) small fun a : A.O => (hR _).2 ⟨_, fun _ => ⟨_, Ints.e_map ei a⟩, .const _⟩
  obtain ⟨w, _, ew⟩ := exists_lift (R := R) (e := 𝒞.WW.subtype) (fun _ => RankOneIdentityPrinciple.norm_lt p (ι := ⟨_, 𝒞.isPoint_ultralimitRing, Subtype.val_injective, inferInstance⟩))
    fun z => (hR _).2 ((𝒞.mem_ultralimitRing.1 z.2).imp fun _ => .imp_left fun h m => br (h m))
  have : IsLocalHom (algebraMap R⟦X⟧ (𝕀 R S.LevelClassGroup)) := ⟨fun a u => by simpa using u.map (Iwasawa.aug R⟦X⟧ S.LevelClassGroup)⟩
  obtain ⟨Φ, Φa, Φg⟩ := (exists_pt p (((algebraMap R⟦X⟧ (𝕀 R S.LevelClassGroup)).comp PowerSeries.C).comp w) ((algebraMap R⟦X⟧ _).toMonoidHom.comp ((Units.coeHom _).comp (inf S R)) * of _)
    fun g => ((isPrincipalUnit_inf g).map (algebraMap R⟦X⟧ _)).mul (isPrincipalUnit_of p g)).exists
  have := ι.inj.isDomain; have := ι.pid; have := Ints.isDomain p A.O; have := Ints.isDiscreteValuationRing_integers₂ p A.O
  refine RankOneIdentityPrinciple.descend p f (fun a b e => Ints.inj (p := p) ((algebraMap ℂ_[p] (Ultra ℂ_[p])).injective ((ef a).symm.trans ((congrArg _ e).trans (ef b))))) (un.map Φ).unit
    (separate p (((algebraMap R (𝕆 R)).comp f).toMonoidHom.comp ψ) (fun g => ((sm g).map f).alg) fun U => ?_)
  obtain ⟨O', _, _, _, κ', i', _, ei', z⟩ := MC.Val.exists_ext p O (Monoid.exponent (S.LevelClassGroup ⧸ U.toSubgroup))
  obtain ⟨R', _, _, _, ι', hR'⟩ := exists_big p O'
  obtain ⟨f', lf, ef'⟩ := exists_lift (R := R') small fun a : O' => (hR' _).2 ⟨_, fun _ => ⟨a, rfl⟩, .const _⟩
  obtain ⟨j, _, ej⟩ := exists_lift (R := R') (e := ι.e) (fun _ => RankOneIdentityPrinciple.norm_lt p)
    fun r => (hR' _).2 (((hR _).1 ⟨r, rfl⟩).imp fun _ => .imp_left fun h m => Exists.elim (h m) fun _ e => ⟨_, (Ints.e_map ei' _).trans e⟩)
  obtain ⟨I, eI⟩ : ∃ I : A.O →+* O', κ'.e.comp I = Ints.e := ⟨i'.comp i, by rw [← RingHom.comp_assoc, ei', ei]⟩
  have := ι'.inj.isDomain; have := Ints.isLocalHom eI
  refine ⟨O', 𝕆 R', _, _, 𝕆.map j, (algebraMap R' _).comp f', inferInstance, fun a b e => 𝕆.ext fun k => ι.inj ?_, fun a b e => κ'.inj ?_, z, fun η y ya yg => ?_⟩
  · simpa only [𝕆.coeff_map, ej] using congrArg (fun x => ι'.e (𝕆.coeff k x)) e
  · simp only [RingHom.comp_apply, ← 𝕆.of_C] at e
    apply (algebraMap ℂ_[p] (Ultra ℂ_[p])).injective
    simpa only [𝕆.coeff_of, le_refl, if_true, Int.toNat_zero, PowerSeries.coeff_zero_C, ef', RingHom.comp_apply] using congrArg (fun x => ι'.e (𝕆.coeff 0 x)) e
  obtain ⟨θ, eθ⟩ := exists_chars κ'.point (η.comp (QuotientGroup.mk' _)) (isPrincipalUnit_finiteOrderCharacter p η)
  obtain ⟨χ', wt', eχ⟩ := sides_mul 𝔫 fx wt θ (m := Monoid.exponent (S.LevelClassGroup ⧸ U.toSubgroup)) fun g => by
    rw [eθ, ← map_pow, ← Units.val_pow_eq_pow_val, MonoidHom.comp_apply, ← map_pow, Monoid.pow_exponent_eq_one, map_one]; exact map_one _
  let := (I.comp (algebraMap ℤ_[p] _)).toAlgebra
  let := (I.comp (algebraMap (Witt p) _)).toAlgebra
  have : Fits p O' := ⟨fun w => (Ints.e_map eI _).trans (Fits.e_witt w)⟩
  let x : OneSidedWeightCharacter k 𝔨 S A.O := ⟨⟨⟨O'⟩, I, Ints.e_map eI⟩, big, even, (I.toMonoidHom.comp ψ).toHomUnits * η.comp (QuotientGroup.mk' _), fun g => isPrincipalUnit_iff.1 (((sm g).map I).mul (isPrincipalUnit_finiteOrderCharacter p η g)),
    χ', wt', fun g => by rw [← eχ, eθ, ← eψ, ← Ints.e_map eI]; exact map_mul κ'.e ..⟩
  refine (h x).eq_at (f' := f') (w := w) lf ef' Φa Φg ya (fun a => (ej _).trans (ew a))
    (RingHom.ext fun a => ι'.inj ((ej _).trans ((ef a).trans ((ef' (I a)).trans (congrArg (algebraMap ℂ_[p] (Ultra ℂ_[p])) (Ints.e_map eI a))).symm))) fun g => (yg g).trans ?_
  show 𝕆.map j (algebraMap R _ (f (ψ g))) * algebraMap R' _ (f' (η g)) = algebraMap R' _ (f' (I (ψ g) * η g))
  rw [map_alg, ← map_mul]
  exact congrArg _ (ι'.inj (by simp only [map_mul, ej, ef, ef', RingHom.comp_apply, Ints.e_map eI]))

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneIdentityPrinciple
