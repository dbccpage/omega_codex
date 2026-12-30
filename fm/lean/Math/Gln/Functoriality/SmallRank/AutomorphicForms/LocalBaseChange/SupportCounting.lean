import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.QuadraticBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
instance instCharCusp : Fact AutomorphicRepresentationsGL.CharCusp := ⟨AutomorphicRepresentationsGL.charCusp⟩
variable {K : Fld} [NumberField K]
def trivialCuspForm (K : Fld) [NumberField K] : CF K := cf (Hecke.one K).cusp one_pos
theorem unitary_trivialCuspForm : AutomorphicTensorProduct.Unit ({trivialCuspForm K} : Isob K) := by
  intro π hπ
  rw [Multiset.mem_singleton] at hπ; subst hπ
  exact (Hecke.one K).unitary_fin one_pos fun x => by simp [Hecke.one]
theorem hecke_one_loc₂ (v : AutomorphicTensorProduct.Pl K) : (Hecke.one K).loc v = 1 := by
  have := Classical.epsilon_spec (p := fun c : (AdelicSymplecticBasics.Fv K v)ˣ →* ℂˣ => ∀ x, c x = (Hecke.one K).χ (localIdeleEmbedding₂ v x)) ⟨1, fun x => rfl⟩
  ext x; rw [Hecke.loc, this x]; rfl
theorem trivialCuspForm_loc_eq_one (v : AutomorphicTensorProduct.Pl K) : LocalCoefficients.BaseChangeRankOne.One ((trivialCuspForm K).f.loc v) 1 := by
  have := LocalCoefficients.BaseChangeRankOne.one_loc (Hecke.one K) v
  rwa [hecke_one_loc₂] at this
theorem localClass_trivial_character (v : AutomorphicTensorProduct.Pl K) : localComponentClass (trivialCuspForm K).f v = ch 1 := by
  have h1 := trivialCuspForm_loc_eq_one (K := K) v
  have h2 : LocalCoefficients.BaseChangeRankOne.One (LocalCoefficients.chr (ptV K v) 1) (1 : (AdelicSymplecticBasics.Fv K v)ˣ →* ℂˣ) := LocalCoefficients.BaseChangeRankOne.one_chr _
  exact LocalHarmonicAnalysis.LinkedSegments.cl_eq_of_rIso (h1.good continuous_const) (h1.iso h2)
theorem satake_trivialHeckeChar (v : AutomorphicTensorProduct.Pl K) : sat ((Hecke.one K).cusp.loc v) = {1} := by
  have h1 := LocalCoefficients.BaseChangeRankOne.one_loc (Hecke.one K) v
  rw [hecke_one_loc₂] at h1
  have hh : ∀ t, HeckeM ((Hecke.one K).cusp.loc v) t ↔ t 0 = 1 := fun t => by
    rw [h1.hecke continuous_const t]; simp [LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar]
  have := Classical.epsilon_spec (p := fun t => ∃ α, HeckeM ((Hecke.one K).cusp.loc v) α ∧ t = ms α) ⟨_, fun _ => 1, (hh _).2 rfl, rfl⟩
  obtain ⟨α, hα, e⟩ := this
  rw [sat, e]
  have : α = fun _ => 1 := funext fun i => by rw [Subsingleton.elim i 0]; exact (hh α).1 hα
  subst this; rfl
theorem satake_trivialCuspForm (v : AutomorphicTensorProduct.Pl K) : sat ((trivialCuspForm K).f.loc v) = {1} := satake_trivialHeckeChar v
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {K : Fld} [NumberField K]
def om1 (π : CF K) : Hecke K := π.f.exists_cc.choose
def omL : List (CF K) → Hecke K
  | [] => Hecke.one K
  | π :: l => (om1 π).mul (omL l)
def omI (A : Isob K) : Hecke K := omL A.toList
theorem localChar_listCentralChar (l : List (CF K)) (v : AutomorphicTensorProduct.Pl K) : lch (omL l) v = (l.map fun π => lch (om1 π) v).prod := by
  induction l with
  | nil => exact hecke_one_loc₂ v
  | cons π l ih => rw [omL, BaseChangeAndInduction.localCharacter_mul, ih, List.map_cons, List.prod_cons]
theorem localChar_globalCentralChar (π : CF K) (v : AutomorphicTensorProduct.Pl K) : lch (om1 π) v = cc (localComponentClass π.f v) := by
  have h := π.f.exists_cc.choose_spec
  have L := (LocalCoefficients.locF_holds K π.rk π.f v).2.2.2.2.2.1 _ h
  exact (cc_cl (x := ptV K v) (LocalCoefficients.locF_holds K π.rk π.f v).1.1 L).symm
theorem multisetCentralChar_isobaricSupport (hgl : Glob) (A : Isob K) (v : AutomorphicTensorProduct.Pl K) : ccM (isobaricSupport A v) = (A.map fun π => cc (localComponentClass π.f v)).prod := by
  rw [ccM, isobaricSupport, Multiset.map_bind, Multiset.prod_bind]
  exact congrArg _ (Multiset.map_congr rfl fun π _ => by rw [← ccM, multisetCentralChar_support (gl_pos hgl π v).1])
theorem localChar_isobaricCentralChar (hgl : Glob) (A : Isob K) (v : AutomorphicTensorProduct.Pl K) : lch (omI A) v = ccM (isobaricSupport A v) := by
  rw [omI, localChar_listCentralChar, multisetCentralChar_isobaricSupport hgl]
  conv_rhs => rw [← Multiset.coe_toList A]
  rw [Multiset.map_coe, Multiset.prod_coe]
  exact congrArg _ (List.map_congr_left fun π _ => localChar_globalCentralChar π v)
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
theorem prod_map_nu_eq_nu_sum {x : Pt} (Z : Multiset ℂ) : (Z.map (nu x)).prod = nu x Z.sum := by
  induction Z using Multiset.induction_on with
  | empty => simp [nu_zero]
  | cons z Z ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.sum_cons, nu_add]
theorem prod_map_cpow_neg_eq_cpow_neg_sum (q : ℂ) (hq : q ≠ 0) (Z : Multiset ℂ) : (Z.map fun z => q ^ (-z)).prod = q ^ (-Z.sum) := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons z Z ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.sum_cons, neg_add, Complex.cpow_add _ _ hq]
theorem qne {K : Fld} [NumberField K] (v : AutomorphicTensorProduct.Pl K) : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
theorem cc_sph (hgl : Glob) {K : Fld} [NumberField K] (π : CF K) (v : AutomorphicTensorProduct.Pl K) (hs : (π.f.loc v).Sph) :
    ∃ t : ℂ, cc (localComponentClass π.f v) = nu _ t ∧ ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t) = (sat (π.f.loc v)).prod := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hsph, -⟩ := hgl K π.rk π.f v π.2
  obtain ⟨-, Z, hZ, hsupp⟩ := hsph hs
  refine ⟨Z.sum, ?_, ?_⟩
  · rw [← multisetCentralChar_support (gl_pos hgl π v).1, hsupp, ccM, Multiset.map_map]
    rw [← prod_map_nu_eq_nu_sum]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => centralChar_charClass (nu_cont z))
  · rw [hZ, prod_map_cpow_neg_eq_cpow_neg_sum _ (qne v)]
theorem exists_centralChar_eq_absValuePow_of_spherical (hgl : Glob) {K : Fld} [NumberField K] (A : Isob K) (v : AutomorphicTensorProduct.Pl K) (hs : SphI A v) :
    ∃ t : ℂ, ccM (isobaricSupport A v) = nu _ t ∧ ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t) = (satI A v).prod := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, by simp [ccM, isobaricSupport, nu_zero], by simp [satI]⟩
  | cons π A ih =>
    obtain ⟨t, ht, hq⟩ := ih fun ρ hρ => hs ρ (Multiset.mem_cons_of_mem hρ)
    obtain ⟨t', ht', hq'⟩ := cc_sph hgl π v (hs π (Multiset.mem_cons_self π A))
    refine ⟨t' + t, ?_, ?_⟩
    · rw [isobaricSupport, Multiset.cons_bind, ccM, Multiset.map_add, Multiset.prod_add, ← ccM, multisetCentralChar_support (gl_pos hgl π v).1,
        ← ccM, ← isobaricSupport, ht, ht', nu_add]
    · rw [satI, Multiset.cons_bind, Multiset.prod_add, ← satI, ← hq, ← hq', neg_add, Complex.cpow_add _ _ (qne v)]
theorem eventually_isobaric_spherical (hgl : Glob) {K : Fld} [NumberField K] (A : Isob K) : ∀ᶠ v in cofinite, SphI A v := by
  have := (A.toFinset.eventually_all (l := cofinite) (p := fun π v => (π.f.loc v).Sph)).2 fun π _ =>
    (hgl K π.rk π.f (Classical.arbitrary _) π.2).2.2.2.2.2.2.2.2.2.2.2.2
  exact this.mono fun v h π hπ => h π (Multiset.mem_toFinset.2 hπ)
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem q_pow_cpow (q : ℝ) (hq : 0 < q) (f : ℕ) (t : ℂ) : (((q ^ f : ℝ)) : ℂ) ^ (-t) = ((q : ℂ) ^ (-t)) ^ f := by
  have h1 : ((q ^ f : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hq f).ne'
  have h2 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2, ← Complex.exp_nat_mul,
    ← Complex.ofReal_log (pow_pos hq f).le, Real.log_pow, ← Complex.ofReal_log hq.le]
  push_cast; ring_nf
theorem nu_eq_of_q {x : Pt} {t t' : ℂ} (h : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-t) = ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-t')) :
    nu x t = nu x t' := MonoidHom.ext fun b => Units.ext (by rw [QuadraticCharacterInduction.nu_apply, QuadraticCharacterInduction.nu_apply, h])
theorem centralCharacter_weakBaseChange (hgl : Glob) {h : k ≤ k'} {A : Isob k} {A' : Isob k'} (hA : WBC h A A') (w : AutomorphicTensorProduct.Pl k') :
    ccM (isobaricSupport A' w) = cN h w (ccM (isobaricSupport A (und h w))) := by
  have ae : ∀ᶠ w in cofinite, lch (omI A') w = lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (omI A)) w := by
    filter_upwards [hA, eventually_isobaric_spherical hgl A', BaseChangeAndInduction.eventually_placeUnder (h := h) (eventually_isobaric_spherical hgl A)] with w e1 e2 e3
    rw [localChar_isobaricCentralChar hgl, BaseChangeAndInduction.localCharacter_nmH_eq_characterCompNorm rfl, localChar_isobaricCentralChar hgl]
    obtain ⟨t', ht', hq'⟩ := exists_centralChar_eq_absValuePow_of_spherical hgl A' w e2
    obtain ⟨t, ht, hq⟩ := exists_centralChar_eq_absValuePow_of_spherical hgl A (und h w) e3
    rw [ht', ht, BaseChangeAndInduction.characterCompNorm_nu rfl]
    refine nu_eq_of_q (x := ptV k' w) ?_
    show ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-t') = ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-t)
    rw [hq', e1, Multiset.prod_map_pow, Multiset.map_id', ← hq, BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, q_pow_cpow _ (SymplecticTransfer.residueCard_pos₃ _)]
  have := LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar ae
  rw [← localChar_isobaricCentralChar hgl, this, BaseChangeAndInduction.localCharacter_nmH_eq_characterCompNorm rfl, localChar_isobaricCentralChar hgl]
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem mul_one' {x : Pt} (a : Chr x) : a * (1 : Chr x) = a := mul_one a
theorem isobaricSupport_trivialCuspForm {K : Fld} [NumberField K] (v : AutomorphicTensorProduct.Pl K) : isobaricSupport ({trivialCuspForm K} : Isob K) v = {ch 1} := by
  rw [isobaricSupport, Multiset.singleton_bind, localClass_trivial_character, (cuspidal_charClass continuous_const).supp]
theorem isobaricSatake_trivialCuspForm {K : Fld} [NumberField K] (v : AutomorphicTensorProduct.Pl K) : satI ({trivialCuspForm K} : Isob K) v = {1} := by
  rw [satI, Multiset.singleton_bind, satake_trivialCuspForm]
theorem weakBaseChange_one₃ (h : k ≤ k') : WBC h {trivialCuspForm k} {trivialCuspForm k'} :=
  Eventually.of_forall fun w => by rw [isobaricSatake_trivialCuspForm, isobaricSatake_trivialCuspForm]; simp
theorem classScalarProduct_singleton_right {x : Pt} (S : Multiset (Cl x)) (a : Cl x) : ip S {a} = S.count a := by
  rw [classScalarProduct_comm, scalarProduct_singleton_left]
theorem count_charClass_compNorm_baseChange (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (hA : WBC C.le A A') {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hw : ov C.le v = {w}) (χ : Chr (ptV k v)) (hχ : Continuous χ) :
    (isobaricSupport A' w).count (ch (cN C.le w χ)) = ∑ j ∈ Finset.range d, (isobaricSupport A v).count (ch (χ * lch η v ^ j)) := by
  have := inner_support_baseChange LG hgl hP WO C dp uA unitary_trivialCuspForm uA' unitary_trivialCuspForm hA (weakBaseChange_one₃ C.le) hw χ hχ
  simp only [isobaricSupport_trivialCuspForm, Multiset.map_singleton, twist_charClass, mul_one', classScalarProduct_singleton_right] at this
  exact this
theorem count_support_automorphicInduction (LG : GammaComparisonOverExtensions) (hgl : Glob) (WO : WeakLiftFormalProperties) {h : k ≤ k'} {B : Isob k'} {A : Isob k}
    (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A) (hB : IsWeakAutomorphicInduction h B A) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov h v = {w})
    (χ : Chr (ptV k v)) (hχ : Continuous χ) : (isobaricSupport A v).count (ch χ) = (isobaricSupport B w).count (ch (cN h w χ)) := by
  have := inner_support_automorphicInduction LG hgl WO uB uA unitary_trivialCuspForm unitary_trivialCuspForm hB (weakBaseChange_one₃ h) hw χ hχ
  simp only [isobaricSupport_trivialCuspForm, Multiset.map_singleton, twist_charClass, mul_one', classScalarProduct_singleton_right] at this
  exact this
theorem rank_isobaricSupport_eq_rank (hgl : Glob) {K : Fld} [NumberField K] (A : Isob K) (v : AutomorphicTensorProduct.Pl K) : rk (isobaricSupport A v) = rank A := by
  rw [rk, isobaricSupport, Multiset.map_bind, Multiset.sum_bind, rank]
  congr 1
  refine Multiset.map_congr rfl fun π _ => ?_
  obtain ⟨-, -, -, hd, -⟩ := hgl K π.rk π.f v π.2
  rw [← rk, rk_supp (gl_pos hgl π v).1, hd]
theorem rk_add {x : Pt} (S T : Multiset (Cl x)) : rk (S + T) = rk S + rk T := by
  simp [rk, Multiset.map_add, Multiset.sum_add]
theorem eq_of_le_rk {x : Pt} {S Y : Multiset (Cl x)} (hle : Y ≤ S) (hrk : rk S ≤ rk Y) (hS : AllCuspidal S) : S = Y := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 hle
  rw [rk_add] at hrk
  have h0 : rk R = 0 := by omega
  suffices R = 0 by rw [this, add_zero]
  refine Multiset.eq_zero_of_forall_notMem fun a ha => ?_
  have h1 := (hS a (Multiset.mem_add.2 (Or.inr ha))).pos
  have h2 : dm a ≤ rk R := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ ha)
  omega
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem sum_count_of_sub {α : Type*} [DecidableEq α] (m : Multiset α) (U : Finset α) (h : ∀ a ∈ m, a ∈ U) :
    ∑ u ∈ U, m.count u = m.card := by
  rw [← Multiset.toFinset_sum_count_eq]
  refine (Finset.sum_subset (fun a ha => h a (Multiset.mem_toFinset.1 ha)) fun a _ ha => ?_).symm
  exact Multiset.count_eq_zero.2 fun h' => ha (Multiset.mem_toFinset.2 h')
theorem orbit_card (P : AutomorphicTensorProduct.Places) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hw : ov C.le v = {w}) (X : Multiset (Chr (ptV k v))) (hX : ∀ ψ ∈ X, Continuous ψ) (χ0 : Chr (ptV k v))
    (h0 : Continuous χ0) :
    (X.filter fun ψ => cN C.le w χ0 = cN C.le w ψ).card = ∑ j ∈ Finset.range d, X.count (χ0 * lch η v ^ j) := by
  have hwv : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  have hv : ¬ SplitIn C.le v := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton P C dp v).2 ⟨w, hw⟩
  have ord := BaseChangeAndInduction.orderOf_localCharacter_of_not_split P C dp hv
  set U := (Finset.range d).image fun j => χ0 * lch η v ^ j
  have hf : (X.filter fun ψ => cN C.le w χ0 = cN C.le w ψ) = X.filter (· ∈ U) := by
    refine Multiset.filter_congr fun ψ hψ => ?_
    rw [BaseChangeAndInduction.characterCompNorm_eq_iff P C dp hwv h0 (hX ψ hψ), Finset.mem_image]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j % d, Finset.mem_range.2 (Nat.mod_lt _ dp.pos), ?_⟩
      rw [← ord, pow_mod_orderOf]
    · rintro ⟨j, -, rfl⟩; exact ⟨j, rfl⟩
  rw [hf, ← sum_count_of_sub _ U fun a ha => (Multiset.mem_filter.1 ha).2]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun j hj => ?_
    exact Multiset.count_filter_of_pos (Finset.mem_image.2 ⟨j, hj, rfl⟩)
  · intro i hi j hj e
    have e' : lch η v ^ i = lch η v ^ j := mul_left_cancel e
    rw [← ord] at hi hj
    exact pow_injOn_Iio_orderOf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) e'
end BaseChangeAndInduction.LocalBaseChange₃
end
end
