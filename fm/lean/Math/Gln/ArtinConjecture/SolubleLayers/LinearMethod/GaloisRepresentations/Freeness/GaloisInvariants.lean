import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness.InflationRestriction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness.Nakayama
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.CoordinateSigns
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.LatticeAtGaussPoint
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.KidaCongruence
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Rep.Free
open ArtinSoluble.R.Red LagrangianBundles.BundleAsymmetry Matrix Lines Function Module ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} {y : D.Pt X} {A k : Type} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k]
  [CharP k p] {Q : Finset D.Probe} {B : D.Layer} {ρ : MatRep D.GK (ZMod p) k} {j : R.Relabel D} {Z : Set (Place p)} {b : Bool}

variable (D) in
def sign (C : Type) [CommRing C] (b : Bool) : D.GK →* C := (Units.coeHom C).comp (D.branch C b)

variable (Q B ρ j) in
def cf := j.jInverseLinear B Q k k ∘ₗ sf B.U.toSubgroup (marksL B Q) (layerRows B Q ρ)

variable (A Q B ρ j Z) in
def SelmerCocycleImage := ((up B ρ).selmerCocyclesTrivialOn A (lev Q B) Z).map (cf Q B ρ j)

variable (B) in
theorem isGaloisExt_base : IsGaloisExt D.K.toSubgroup B.U.toSubgroup := ⟨B.le_K, fun _ h => B.conj_mem _ (D.setting_le_conjugationFixedField h)⟩

theorem primes_eq (s : B.Splits Q) : primes B.U.toSubgroup (marksL B Q) = primes D.K.toSubgroup (marksK Q) := by
  ext w
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨z, g, hg, rfl⟩
    exact ⟨z.1, g * B.lift z.2, mul_mem (B.le_K hg) (B.lift z.2).2, mul_smul ..⟩
  · exact fun ⟨q, h⟩ => s.isReps.surj w ⟨q, q.2, h⟩

theorem up_twist : (ρ.twist (D.branch k b)).res (isGaloisExt_base B).le = up B ρ := MonoidHom.ext fun g => by
  change (D.branch k b ⟨g, B.le_K g.2⟩ : k) • up B ρ g = up B ρ g
  rw [branch_Kω _ b (B.le_Kω g.2)]; exact one_smul ..

theorem act_Co (s : B.Splits Q) {h} (hh : h ∈ LevelCocycles₂ A Q B ρ) (g) : R.Moduli.act (ρ.twist (D.branch k b)) (isGaloisExt_base B) g h ∈ LevelCocycles₂ A Q B ρ := by
  rw [LevelCocycles₂, ← up_twist (b := b), lev, primes_eq s] at hh ⊢
  exact R.Moduli.act_mem _ _ (ArtinSoluble.Bundle.level (isLevel_pPlaces _) _).stable hh g

theorem res_Co (s : B.Splits Q) {h} (hh : h ∈ (ρ.twist (D.branch k b)).cocycles A (pPlaces p ∪ primes D.K.toSubgroup (marksK Q))) :
    h ∘ Subgroup.inclusion (isGaloisExt_base B).le ∈ LevelCocycles₂ A Q B ρ := by
  rw [LevelCocycles₂, ← up_twist (b := b), lev, primes_eq s]
  exact R.Moduli.res_mem _ _ hh

variable (H : Ctx y A ρ) (s : B.Sufficient y Q)
include H s

theorem cf_eq_zero_iff_mem_range_cobd {h} (hh : h ∈ LevelCocycles₂ A Q B ρ) : cf Q B ρ j h = 0 ↔ h ∈ LinearMap.range (cobd (up B ρ).lin) :=
  (map_eq_zero_iff (j.jInverseLinear B Q k k) j.inverse_injective).trans
    ⟨ArtinSoluble.Bundle.point_inj (H.lined s) (H.pt s).detects hh, fun ⟨x, e⟩ => e ▸ (H.lined s).sf_coboundary_eq_zero x⟩

theorem mem_trivialOn_of_image {h} (hh : h ∈ LevelCocycles₂ A Q B ρ) : cf Q B ρ j h ∈ SelmerCocycleImage A Q B ρ j Z → h ∈ trivialOn (up B ρ).lin Z
  | ⟨_, m, e⟩ => (Submodule.sub_mem_iff_right _ m.2).1
    ((H.lined s).rep.range_cobd_le Z ((cf_eq_zero_iff_mem_range_cobd (j := j) H s (sub_mem m.1 hh)).1 (by rw [map_sub, e, sub_self]))).2

theorem finrank_add : 2 * Fintype.card (B.Places Q) ≤ finrank k (SelmerCocycleImage A Q B ρ j ∅) + finrank k (SelmerCocycleImage A Q B ρ j (pPlaces p)) := by
  have l := H.lined s
  choose c hc using fun i => (l.line i).exists_fixed
  have bal := (ArtinSoluble.Bundle.lined_tate l hc).bal
  have e (Z) : SelmerCocycleImage A Q B ρ j Z = ((up B ρ).lineSpace A (pPlaces p) Z (marksL B Q) (layerRows B Q ρ)).map (j.jInverseLinear B Q k k) := Submodule.map_comp ..
  have d (M) := (Submodule.equivMapOfInjective (j.jInverseLinear B Q k k) j.inverse_injective M).finrank_eq
  have fd (Z) : FiniteDimensional k (SelmerCocycleImage A Q B ρ j Z) := e Z ▸ inferInstance
  have le : SelmerCocycleImage A Q B ρ j D.E.ConjugatePlaces ⊓ SelmerCocycleImage A Q B ρ j (pPlaces p \ D.E.ConjugatePlaces) ≤ SelmerCocycleImage A Q B ρ j (pPlaces p) := by
    rintro _ ⟨⟨h, m, rfl⟩, t⟩
    exact ⟨h, ⟨m.1, fun w hw => (em _).elim (m.2 w) fun n => mem_trivialOn_of_image H s m.1 t w ⟨hw, n⟩⟩, rfl⟩
  refine le_trans ?_ (Nat.add_le_add_left (Submodule.finrank_mono le) _)
  rw [e ∅, ← ArtinSoluble.Bundle.point_sup l (H.pt s) bal, Submodule.map_sup, ← e, ← e, Submodule.finrank_sup_add_finrank_inf_eq, e, e, ← d, ← d,
    ArtinSoluble.Bundle.point_L l (H.pt s), ArtinSoluble.Bundle.point_L ⟨l.odd, bal, l.rep, l.new, l.line⟩ (H.pt s), two_mul]

theorem linedK : (ρ.twist (D.branch k b)).Lined A D.E (pPlaces p) D.E.ConjugatePlaces (marksK Q) (baseFieldRows k Q) := by
  refine ⟨D.p_ne_two, .tilde D.K_le_E (isLevel_pPlaces _), isRep_branch H.rep b, ⟨(·.1.isDeep), (·.1.notMem_pPlaces),
    fun q r g hg e => Subtype.ext (s.splits.distinct _ q.2 _ r.2 ⟨g, hg, e⟩)⟩, fun q => ?_⟩
  have := ((H.lined s).line (q, 1)).conj (P := ρ (B.lift 1)⁻¹) (P' := ρ (B.lift 1)) (by rw [← map_mul, mul_inv_cancel, map_one])
  rw [R.Moduli.res_marked ρ (R.Moduli.φ_mem s.splits _ q.2)] at this
  rw [inK_frobenius, MatRep.twist_apply, branch_Kω _ b (D.K1_le_Kω q.1.φ_mem_K1)]
  convert this using 1
  · simp [← map_mul]
  · simp [← map_mul, mul_assoc]
  · change _ = (ρ _ * ρ _) 0
    ext; simp [← map_mul, one_eq_pi_single]

theorem pointK : (ρ.twist (D.branch k b)).IsBundlePoint A (pPlaces p) (marksK Q) (baseFieldRows k Q) := by
  choose c hc using fun i => ((linedK (b := b) H s).line i).exists_fixed
  exact point_of (isGaloisExt_base B) (linedK H s) (up_twist (ρ := ρ) ▸ H.lined s) (up_twist (ρ := ρ) ▸ H.pt s) (primes_eq s.splits) D.E.v_mem hc

variable (hl : j.lam = 1)
include hl

theorem cocycleCoefficient_apply {h} (hh : h ∈ LevelCocycles₂ A Q B ρ) (i g) :
    cf Q B ρ j h i g = if i.elim id id ∈ Q then j.sgn i • co B ρ i.isRight (i.elim id id) (g * (j.shift i)⁻¹) h else 0 := by
  obtain ⟨n, hn⟩ := B.exists_exponent
  have e : (j.fibre B i).symm (B.toGal g) = B.toGal (g * (j.shift i)⁻¹) := by
    rw [Equiv.symm_apply_eq, j.fibre_toGal, map_mul, j.toGal_pw_eq_zpow_of_odd (hn _) odd_one (by simp [hl])]; simp
  split_ifs with m
  · rw [← H.co_congr (R.Moduli.φ_mem s.splits _ m) hh _ ((B.toGal_lift _).trans e)]
    cases i <;> exact dif_pos m
  · cases i <;> exact dif_neg m

theorem cf_rs_eq_cf_top {h} (hh : h ∈ LevelCocycles₂ A Q ⊤ ρ) : cf Q B ρ j (rs B h) = cf Q ⊤ ρ j h := by
  ext i g
  rw [cocycleCoefficient_apply H s hl (restrict_mem_levelCocycles hh), cocycleCoefficient_apply H (s.of_le le_top) hl hh]
  exact ite_congr rfl (fun m => by rw [coord_restrict₂ (R.Moduli.φ_mem s.splits _ m)]) fun _ => rfl

attribute [-simp] Bool.cond_eq_ite Nat.factorization_def WithZero.inv_exp le_max_iff lt_max_iff lt_min_iff max_lt_iff min_le_iff min_lt_iff Set.image_insert_eq Function.Embedding.coe_trans iInf_of_isEmpty iSup_of_empty' Submodule.norm_coe Circle.norm_coe Associates.mk_eq_mk_iff_associated Associates.quot_mk_eq_mk Associates.quotient_mk_eq_mk TensorProduct.congr_symm Finsupp.ofSupportFinite_coe ENNReal.edist_eq_top_iff exteriorPower.finrank_eq Rat.padicValuation_cast ContinuousLinearMap.coe_le_coe_iff stdSimplex.add_eq_one List.tfae_cons_of_mem WeakPseudoEMetricSpace.edist_self in
theorem cf_act_eq_sign_smul {h} (hh : h ∈ LevelCocycles₂ A Q B ρ) (g) :
    cf Q B ρ j (R.Moduli.act (ρ.twist (D.branch k b)) (isGaloisExt_base B) g h) = sign D k b g • R.Bundle.act g (cf Q B ρ j h) := by
  ext i x
  simp only [Pi.smul_apply, R.Bundle.act_apply]
  rw [cocycleCoefficient_apply H s hl (act_Co s.splits hh g), cocycleCoefficient_apply H s hl hh]
  split_ifs with m
  swap; simp
  have m := R.Moduli.φ_mem s.splits _ m
  rw [smul_comm, co_eq m, co_eq m, R.Moduli.act_apply, MatRep.twist_apply, smul_mulVec, mulVec_smul, R.Moduli.mulVec_rep]
  refine congrArg₂ (fun a c => j.sgn i • sign D k b g • (ρ a *ᵥ h c) 0) (by group) (Subtype.ext ?_)
  simp [el, mul_assoc]

theorem cf_comp_inclusion_mem_range_inf_Fl {h} (hh : h ∈ (ρ.twist (D.branch k b)).cocycles A (pPlaces p ∪ primes D.K.toSubgroup (marksK Q))) :
    cf Q B ρ j (h ∘ Subgroup.inclusion (isGaloisExt_base B).le) ∈ LinearMap.range (eqv Q (sign D k b)) ⊓ SelmerCocycleImage A Q B ρ j ∅ := by
  have m := res_Co s.splits hh
  refine ⟨⟨_, eq_eqv (v := cf Q B ρ j _) (j.isFn_inverse _) fun g => ?_⟩, _, ⟨m, fun _ => False.elim⟩, rfl⟩
  rw [← cf_act_eq_sign_smul H s hl m, ← sub_eq_zero, ← map_sub, cf_eq_zero_iff_mem_range_cobd H s (sub_mem (act_Co s.splits m g) m), R.Moduli.act_res _ _ hh.mul, up_twist]
  exact ⟨_, rfl⟩

theorem Fl_top_inf_Fl_le : SelmerCocycleImage A Q ⊤ ρ j ∅ ⊓ SelmerCocycleImage A Q B ρ j (pPlaces p) ≤ SelmerCocycleImage A Q ⊤ ρ j (pPlaces p) := by
  rintro _ ⟨⟨h, m, rfl⟩, t⟩
  rw [← cf_rs_eq_cf_top H s hl m.1] at t
  have G : IsGaloisExt (⊤ : D.Layer).U.toSubgroup B.U.toSubgroup := ⟨le_top (a := B), fun g x => (isGaloisExt_base B).conj_mem g ((isGaloisExt_base ⊤).le x)⟩
  have := mem_trivialOn_of_image H s (restrict_mem_levelCocycles m.1) t
  have := trivial_of_res (K := (⊤ : D.Layer).U) (L := B.U) (ρ := up ⊤ ρ) (S := pPlaces p) G (H.pt s).reg m.1 this
  exact ⟨h, ⟨m.1, this⟩, rfl⟩

theorem exists_eqv_mem_Fl_top_sub_mem : ∀ v ∈ SelmerCocycleImage A Q B ρ j ∅, (∀ g, sign D k b g • R.Bundle.act g v - v ∈ SelmerCocycleImage A Q B ρ j (pPlaces p)) →
    ∃ a, eqv Q (sign D k b) a ∈ SelmerCocycleImage A Q ⊤ ρ j ∅ ∧ eqv Q (sign D k b) a - v ∈ SelmerCocycleImage A Q B ρ j (pPlaces p) := by
  rintro _ ⟨h, m, rfl⟩ t
  have := exists_base (isGaloisExt_base B) (linedK (b := b) H s) (pointK H s) (isLevel_pPlaces _).toIsPrimeSet (T := lev Q B) (h := h)
  rw [up_twist] at this
  obtain ⟨c, hc, z⟩ := this (H.pt s).reg m.1 fun g => mem_trivialOn_of_image (j := j) H s (sub_mem (act_Co s.splits m.1 g) m.1)
    (by rw [map_sub, cf_act_eq_sign_smul H s hl m.1]; exact t g)
  have s' := s.of_le le_top
  obtain ⟨⟨a, e⟩, ha⟩ := cf_comp_inclusion_mem_range_inf_Fl H s' hl hc
  refine ⟨a, e ▸ ha, _, ⟨sub_mem (res_Co s.splits hc) m.1, z⟩, ?_⟩
  rw [map_sub, e, ← cf_rs_eq_cf_top H s hl (res_Co s'.splits hc)]; rfl

theorem finrank_comap_Fl_top : finrank k ((SelmerCocycleImage A Q ⊤ ρ j ∅).comap (eqv Q (sign D k b))) = Q.card + D.K.toSubgroup.relIndex D.E.E * p := by
  replace s := s.of_le le_top
  have l := linedK (b := b) H s
  have inj := injGlob (ρ := ρ.twist (D.branch k b)) (isGaloisExt_base ⊤) (up_twist (ρ := ρ) ▸ (H.pt s).reg _ D.E.v_mem)
  have := ArtinSoluble.Bundle.finiteDimensional_selmerCocycles l ∅
  have d := ArtinSoluble.Bundle.finrank_selmer_add_finrank_coboundaries l ∅
  let f := cf Q ⊤ ρ j ∘ₗ LinearMap.funLeft k _ (Subgroup.inclusion (isGaloisExt_base ⊤).le)
  set M := (ρ.twist (D.branch k b)).selmerCocyclesTrivialOn A (pPlaces p ∪ primes D.K.toSubgroup (marksK Q)) ∅
  have z {h} (m : h ∈ M) := cf_eq_zero_iff_mem_range_cobd (j := j) H s (res_Co s.splits m.1)
  rw [← up_twist (b := b)] at z
  have ker : M ⊓ LinearMap.ker f = LinearMap.range (cobd (ρ.twist (D.branch k b)).lin) :=
    le_antisymm (fun h m => R.Moduli.cobd_of_res _ (isGaloisExt_base ⊤) inj m.1.1.mul ((z m.1).1 m.2)) fun h c =>
      have m : h ∈ M := (l.rep.mono Set.subset_union_left).range_cobd_le _ c
      ⟨m, (z m).2 (by obtain ⟨x, rfl⟩ := c; exact ⟨x, rfl⟩)⟩
  have im : M.map f = LinearMap.range (eqv Q (sign D k b)) ⊓ SelmerCocycleImage A Q ⊤ ρ j ∅ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun h m => cf_comp_inclusion_mem_range_inf_Fl H s hl m.1) ?_
    rintro _ ⟨⟨a, e⟩, h, m, rfl⟩
    have := R.Moduli.exists_extension (S := lev Q ⊤) (h := h) _ (isGaloisExt_base ⊤) inj l.rep.cont D.Kω.isOpen unram_top
    rw [up_twist] at this
    obtain ⟨c, hc, rfl⟩ := this m.1 fun g => (cf_eq_zero_iff_mem_range_cobd (j := j) H s (sub_mem (act_Co s.splits m.1 g) m.1)).1
      (by rw [map_sub, cf_act_eq_sign_smul H s hl m.1, ← e, act_eqv, sub_self])
    exact ⟨c, ⟨by rwa [lev, primes_eq s.splits] at hc, fun _ => False.elim⟩, rfl⟩
  rw [← ArtinSoluble.Bundle.rank_nullity M f, ker, im, ArtinSoluble.Bundle.finrank_Y l (pointK H s), ← Submodule.map_comap_eq,
    ← (Submodule.equivMapOfInjective (eqv Q (sign D k b)) (fun a c e => funext fun i => by simpa using congrFun₂ e (i.map (↑) (↑)) 1) _).finrank_eq] at d
  simpa using d.symm

end ArtinSoluble.L.Rep.Free
