import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.LocalCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.ChevalleyCongruenceTheorem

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
variable {K : Type} [Field K] [NumberField K]

theorem power (S : Finset (Pl K)) {N : ℕ} (hN : 0 < N) : ∃ T : Finset (Pl K), Disjoint T S ∧
    ∀ x : K, ConverseTheoremPreliminaries.SU S x → (∀ u ∈ T, u.valuation K (x - 1) < 1) → ∃ z : K, z ^ N = x ^ Units.torsionOrder K := by
  obtain ⟨R, hR, hRx⟩ := Main.Top.sUnitsModPowersFinite_holds K S N hN
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (N : K) := ⟨by exact_mod_cast hN.ne'⟩
  choose T hT h2 using Proofs₂.ChevalleyUnitCongruence.one_rho Main.Top.powerOfLocallyAlmostEverywherePower_holds S (CyclotomicField N K) N hN _ (IsCyclotomicExtension.zeta_spec N K _)
  refine ⟨R.biUnion T, (Finset.disjoint_biUnion_left _ _ _).2 fun ρ _ => hT ρ, fun x hx h => ?_⟩
  obtain ⟨ρ, hρ, y, hy, rfl⟩ := hRx x hx
  obtain ⟨w, hw⟩ := h2 ρ y hy 1 fun u hu => by simpa using h u (Finset.mem_biUnion.2 ⟨ρ, hρ, hu⟩)
  obtain ⟨z, hz⟩ := Pairs.Chevalley.descend hN (hR ρ hρ).1 hw
  exact ⟨z * y ^ Units.torsionOrder K, by rw [mul_pow, hz, mul_pow, pow_right_comm]⟩

def principal (u : Pl K) : OpenSubgroup (kv u)ˣ := GaussianFoundations.Ideles.near (kv u) one_pos

theorem exponent (u : Pl K) : ∃ d > 0, ∀ x ∈ units u, x ^ d ∈ principal u := by
  have : CompactSpace (units u) := isCompact_iff_compactSpace.1 isCompact_units
  have := ((principal u).toSubgroup.subgroupOf (units u)).quotient_finite_of_isOpen ((principal u).isOpen.preimage continuous_subtype_val)
  exact ⟨((principal u).toSubgroup.subgroupOf (units u)).index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun x hx =>
    Subgroup.mem_subgroupOf.1 (Subgroup.pow_index_mem _ (⟨x, hx⟩ : units u))⟩

theorem mem_units {u : Pl K} {x : Kˣ} : fin u (GaussianFoundations.Ideles.diag x) ∈ units u ↔ ‖algebraMap K (kv u) x‖ = 1 := by rw [← GaussianFoundations.Ideles.fin_diag]; rfl

theorem chevalley (S : Finset (Pl K)) {n : ℕ} (hn : 0 < n) : ∃ T : Finset (Pl K), Disjoint T S ∧
    ∀ x : Kˣ, (∀ u ∉ S, fin u (GaussianFoundations.Ideles.diag x) ∈ units u) → (∀ u ∈ T, fin u (GaussianFoundations.Ideles.diag x) ∈ principal u) → ∃ z, z ^ n = x := by
  have m0 := Units.torsionOrder_pos K
  have : Infinite (Pl K) := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨u, hu, h1⟩ := (S.eventually_cofinite_notMem.and ((eventually_all_finset ((Polynomial.nthRootsFinset (Units.torsionOrder K) (1 : K)).erase 1)).2
    fun r hr => GaussianFoundations.Ideles.eventually_norm_eq_one (sub_ne_zero.2 (Finset.ne_of_mem_erase hr)))).exists
  obtain ⟨d, d0, hd⟩ := exponent u
  have hN : 0 < d * n * Units.torsionOrder K := by positivity
  obtain ⟨T, hT, h2⟩ := power S hN
  have near (w : Pl K) (x : Kˣ) (h : fin w (GaussianFoundations.Ideles.diag x) ∈ principal w) : ‖algebraMap K (kv w) (x - 1)‖ < 1 := by
    rw [map_sub, map_one, ← GaussianFoundations.Ideles.fin_diag]; exact h.2
  refine ⟨insert u T, Finset.disjoint_insert_left.2 ⟨hu, hT⟩, fun x hx h => ?_⟩
  obtain ⟨z, hz⟩ := h2 x ⟨x.ne_zero, fun w hw => by rw [← GaussianFoundations.Ideles.valued_algebraMap, ← WeilForms.Hecke.norm_one_iff]; exact mem_units.1 (hx w hw)⟩ fun w hw => by
    rw [← GaussianFoundations.Ideles.valued_algebraMap, ← Valued.toNormedField.norm_lt_one_iff]; exact near w x (h w (Finset.mem_insert_of_mem hw))
  lift z to Kˣ using isUnit_iff_ne_zero.2 fun e => pow_ne_zero _ x.ne_zero (by rw [← hz, e, zero_pow hN.ne'])
  have a := div_mem (h u (Finset.mem_insert_self ..)) (pow_mem (hd _ (mem_units (x := z).2 (by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne', ← norm_pow, ← map_pow, hz, map_pow, norm_pow, mem_units.1 (hx u hu), one_pow]))) n)
  simp only [← map_pow, ← map_div] at a
  refine ⟨z ^ d, by_contra fun ne => (h1 _ (Finset.mem_erase.2 ⟨fun e => ne (div_eq_one.1 (Units.val_eq_one.1 e)).symm, (Polynomial.mem_nthRootsFinset m0 _).2 ?_⟩)).not_lt (near u _ a)⟩
  push_cast
  rw [div_pow, ← pow_mul, ← pow_mul, ← mul_assoc, hz, div_self (pow_ne_zero _ x.ne_zero)]

theorem grunwald (S : Finset (Pl K)) (ξ : ∀ u : Pl K, (kv u)ˣ →ₜ* Circle) (h : ∀ u ∈ S, IsOfFinOrder (ξ u)) :
    ∃ χ : IC K →ₜ* Circle, IsOpen {x | eta χ x = 1} ∧ ∀ u ∈ S, loc u χ = ξ u := by
  obtain ⟨T, hT, hc⟩ := chevalley S (n := ∏ u ∈ S, orderOf (ξ u)) (Finset.prod_pos fun u hu => (h u hu).orderOf_pos)
  let U : Subgroup (GaussianFoundations.Ideles.Idele K) := (⨅ u ∉ S, (units u).comap (fin u)) ⊓ ⨅ u ∈ T, (principal u).toSubgroup.comap (fin u)
  have mem (x) : x ∈ U ↔ (∀ u ∉ S, fin u x ∈ units u) ∧ ∀ u ∈ T, fin u x ∈ principal u := by simp [U, Subgroup.mem_iInf]
  let f : GaussianFoundations.Ideles.Idele K →* Circle := ∏ u ∈ S, (ξ u).toMonoidHom.comp (fin u)
  have ef (x) : f x = ∏ u ∈ S, ξ u (fin u x) := MonoidHom.finsetProd_apply ..
  obtain ⟨g, g1, g2⟩ := Main.Top.converseParameterLists_xt_holds _ U GaussianFoundations.Ideles.diag.range (f.comp U.subtype) (by
    rintro ⟨_, hx⟩ ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := hc x ((mem _).1 hx).1 ((mem _).1 hx).2
    refine (ef _).trans (Finset.prod_eq_one fun u hu => ?_)
    show ξ u (fin u (GaussianFoundations.Ideles.diag _)) = 1
    rw [map_pow, map_pow, map_pow, ← pow_apply, orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem (fun u => orderOf (ξ u)) hu)]; rfl)
  have near {u : Pl K} {V : Set (kv u)ˣ} (o : IsOpen V) (m : 1 ∈ V) : ∀ᶠ x in nhds 1, fin u x ∈ V := (o.preimage (GaussianFoundations.Ideles.continuous_fin u)).mem_nhds (by simpa using m)
  have k : ∀ᶠ x in nhds 1, g x = 1 := by
    filter_upwards [GaussianFoundations.Ideles.units_nhds, (eventually_all_finset T).2 fun u _ => near (principal u).isOpen (one_mem _),
      (eventually_all_finset S).2 fun u _ => near (have := disconnected (v := u); (small isCompact_units isOpen_units (ξ u)).1) (map_one _)] with x a b c
    exact (g1 ⟨x, (mem x).2 ⟨fun u _ => a u, b⟩⟩).trans ((ef x).trans (Finset.prod_eq_one c))
  have c : Continuous g := continuous_of_continuousAt_one g (continuousAt_const.congr (k.mono fun _ => Eq.symm))
  obtain ⟨χ, e⟩ := exists_eta (η := Circle.coeHom.comp g) ⟨continuous_subtype_val.comp c,
    fun _ => Circle.norm_coe _, fun x => congrArg Subtype.val (g2 _ ⟨x, rfl⟩)⟩
  refine ⟨χ, e ▸ (Circle.coeHom.comp g).ker.isOpen_of_mem_nhds (k.mono fun x hx => congrArg Subtype.val hx), fun u hu => ContinuousMonoidHom.ext fun x => ?_⟩
  have ne {w : Pl K} (hw : w ∉ S) : fin w (atFin u x) = 1 := GaussianFoundations.Ideles.fin_ne (ne_of_mem_of_not_mem hu hw).symm x
  refine (Circle.ext (DFunLike.congr_fun e (atFin u x))).trans ((g1 ⟨_, (mem _).2 ⟨fun w hw => ne hw ▸ one_mem _, fun w hw => ne (Finset.disjoint_left.1 hT hw) ▸ one_mem _⟩⟩).trans ((ef _).trans ?_))
  exact (Finset.prod_eq_single_of_mem u hu fun w _ hw => (congrArg _ (GaussianFoundations.Ideles.fin_ne hw x)).trans (map_one _)).trans (congrArg _ (GaussianFoundations.Ideles.fin_self x))

theorem grunwald_one (S : Finset (Pl K)) {v : Pl K} {ξ : (kv v)ˣ →ₜ* Circle} (h : IsOfFinOrder ξ) :
    ∃ χ : IC K →ₜ* Circle, IsOpen {x | eta χ x = 1} ∧ loc v χ = ξ ∧ ∀ u ∈ S, u ≠ v → loc u χ = 1 := by
  obtain ⟨χ, o, e⟩ := grunwald (insert v S) (Pi.mulSingle v ξ) fun u _ => by
    obtain rfl | n := eq_or_ne u v
    · rwa [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne n]; exact .one
  exact ⟨χ, o, (e v (Finset.mem_insert_self ..)).trans (Pi.mulSingle_eq_same ..), fun u hu n => (e u (Finset.mem_insert_of_mem hu)).trans (Pi.mulSingle_eq_of_ne n _)⟩

end LocalArtinMap₄
open LocalArtinMap₄

theorem s_grunwald (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_grunwald K := by
  refine ⟨fun S ξ h => ?_, fun v ξ => ?_⟩
  · obtain ⟨χ, o, e⟩ := grunwald S ξ h
    exact ⟨_, WeilForms.Hecke.isChar χ, o, fun u hu x => by rw [cu_eta_eq_loc, e u hu]⟩
  obtain ⟨y, h⟩ := split ξ
  obtain ⟨χ, -, e, -⟩ := grunwald_one ∅ h
  refine ⟨⟨_, WeilForms.Hecke.isChar (χ * nrm K y), fun x => by rw [cu_eta_eq_loc, map_mul, e, div_mul_cancel]⟩, _, y, h, fun x => ?_⟩
  have n : 0 < ‖x.val‖ := norm_pos_iff.2 x.ne_zero
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 n.ne'), ← ofReal_log n.le, ← mul_assoc, ← ofReal_mul, ← Circle.coe_exp, mul_comm _ y, ← loc_nrm, ← Circle.coe_mul]
  exact congrArg _ (div_mul_cancel _ _).symm

end GeneralLinearForms.Deligne
