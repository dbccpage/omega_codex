import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
noncomputable section
open NumberField Filter Topology MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
namespace ArtinSoluble.X.A12.P3.SmoothApproximation
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {h h' w : RamanujanSelberg.G k r → ℂ}

namespace PoincareLemmaSymmetricSpace
open AdelicBox
open scoped Pointwise

scoped instance discrete : DiscreteTopology (RationalGeneralLinear k r) := by
  obtain ⟨U, o, ⟨x, m⟩, sub⟩ := exists_isOpen_subset_adelicBox k
  have : ∀ᶠ g : RamanujanSelberg.G k r in 𝓝 1, ∀ i j, g.val i j - (1 : RamanujanSelberg.G k r).val i j + x ∈ U := eventually_all.2 fun i => eventually_all.2 fun j =>
    (((Units.continuous_val.matrix_elem i j).sub continuous_const).add continuous_const).continuousAt.eventually_mem (o.mem_nhds (by simpa))
  refine discreteTopology_of_isOpen_singleton_one (Subgroup.isOpen_of_mem_nhds ⊥ (g := 1) (((continuous_subtype_val.tendsto (1 : RationalGeneralLinear k r)).eventually this).mono ?_))
  rintro ⟨_, a, rfl⟩ h
  obtain rfl : a = 1 := Units.ext <| Matrix.ext fun i j => sub_eq_zero.1 <| (existsUnique_algebraMap_add_mem_adelicBox k x).unique
    (by simpa [Matrix.one_apply] using sub (h i j)) (by simpa using sub m)
  exact Subtype.ext (map_one _)

scoped instance countable : Countable (RationalGeneralLinear k r) :=
  have : SecondCountableTopology (RationalGeneralLinear k r) := @TopologicalSpace.Subtype.secondCountableTopology _ _ _ ArtinGaloisProofs.a12_unimod.scG
  have : HereditarilyLindelofSpace (RationalGeneralLinear k r) := SecondCountableTopology.toHereditarilyLindelof
  have : LindelofSpace (RationalGeneralLinear k r) := HereditarilyLindelof.to_Lindelof
  countable_of_Lindelof_of_discrete

scoped instance prob : IsProbabilityMeasure (Z.μU.restrict Z.DU) := ⟨(Measure.restrict_apply_univ _).trans Z.one⟩

scoped instance instSecondCountableTopologyG_artinConjecture : SecondCountableTopology (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.scG
scoped instance instSecondCountableTopologySubtypeGMemSubgroupUA : SecondCountableTopology (AdelicUpperUnipotent k r) := TopologicalSpace.Subtype.secondCountableTopology _
scoped instance instFirstCountableTopologyG_artinConjecture : FirstCountableTopology (RamanujanSelberg.G k r) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
scoped instance instSigmaCompactSpaceG : SigmaCompactSpace (RamanujanSelberg.G k r) := sigmaCompactSpace_of_locallyCompact_secondCountable
scoped instance instIsFiniteMeasureSubtypeGMemSubgroupUARestrictμUDU : IsFiniteMeasure (Z.μU.restrict Z.DU) := ⟨(prob Z).1.trans_lt ENNReal.one_lt_top⟩
scoped instance instSigmaFiniteSubtypeGMemSubgroupUARestrictμUDU : SigmaFinite (Z.μU.restrict Z.DU) := IsFiniteMeasure.toSigmaFinite _
scoped instance instSFiniteSubtypeGMemSubgroupUARestrictμUDU : SFinite (Z.μU.restrict Z.DU) := instSFiniteOfSigmaFinite
scoped instance instIsFiniteMeasureOnCompactsGμ : IsFiniteMeasureOnCompacts Z.μ := Z.h.1
scoped instance instIsMulLeftInvariantGμ : Z.μ.IsMulLeftInvariant := Z.h.2
scoped instance instSigmaFiniteGμ : SigmaFinite Z.μ := .of_isFiniteMeasureOnCompacts _
scoped instance instSFiniteGRestrictμD : SFinite (Z.μ.restrict Z.D) := instSFiniteOfSigmaFinite
scoped instance instSMulInvariantMeasureSubtypeGMemSubgroupGQμ : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ := ⟨fun a s _ => measure_preimage_mul Z.μ a.1 s⟩

theorem exists_sat {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] {Γ : Subgroup G} [Countable Γ] {μ : Measure G} [SMulInvariantMeasure Γ G μ]
    {D C : Set G} (fd : IsFundamentalDomain Γ D μ) (m : MeasurableSet C) (f : μ C < ⊤) :
    ∃ E, MeasurableSet E ∧ μ.restrict D E ≠ ⊤ ∧ ∀ (a : Γ) g, a.1 * g ∈ C → g ∈ E := by
  refine ⟨⋃ a : Γ, a • C, .iUnion m.const_smul, ?_, fun a g n => Set.mem_iUnion.2 ⟨a⁻¹, Set.mem_inv_smul_set_iff.2 n⟩⟩
  rw [Measure.restrict_apply₀' fd.nullMeasurableSet, Set.iUnion_inter]
  exact (((measure_iUnion_le _).trans (fd.measure_eq_tsum _).ge).trans_lt f).ne

theorem finite {C : Set (RamanujanSelberg.G k r)} (c : IsCompact C) : {a : RationalGeneralLinear k r | a.1 ∈ C}.Finite :=
  have : T2Space (RamanujanSelberg.G k r) := by
    first | infer_instance | exact (RamanujanSelberg.AdelicModelIsomorphism.e : RamanujanSelberg.G k r ≃ₜ* RamanujanSelberg.GK k r).toHomeomorph.symm.t2Space
  have : T1Space (RamanujanSelberg.G k r) := T2Space.t1Space
  IsCompact.finite_of_discrete (X := RationalGeneralLinear k r) ((Subgroup.isClosed_of_discreteTopology (U := RationalGeneralLinear k r)).isClosedEmbedding_subtypeVal.isCompact_preimage c)

variable (k r) in
theorem cocpt : ∃ C : Set (RamanujanSelberg.G k r), IsCompact C ∧ ∀ u : AdelicUpperUnipotent k r, ∃ a : RationalGeneralLinear k r, a.1 * u.1 ∈ C := by
  obtain ⟨B, c, sub⟩ := exists_isCompact_adelicBox_subset k
  obtain ⟨C, c, l⟩ := WhittakerFunctionals.cpt_GL (A := RamanujanSelberg.Ad k) (ι := Fin r) ((c.insert 0).insert 1)
  refine ⟨C, c, fun u => ?_⟩
  have m : u.1 ∈ ArtinGaloisProofs.a12_unimod.Uset k r := by rw [← ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq]; exact u.2
  have ru : SymplecticTransfer.Rad (fun i : Fin r => -(i : ℤ)) u.1.val := fun a b h => by
    obtain rfl | h := (show b ≤ a by simpa using h).eq_or_lt
    exacts [by simp [m.2], by simp [m.1 h, h.ne']]
  obtain ⟨γ, h1, h2⟩ := WhittakerFunctionals.rad_reduce (algebraMap k (RamanujanSelberg.Ad k)) (C := B)
    (fun x => (existsUnique_algebraMap_add_mem_adelicBox k x).exists.imp fun _ h => by rw [add_comm]; exact sub h) _ ru r
  have R := SymplecticTransfer.Rad.mul (g := γ.map (algebraMap k (RamanujanSelberg.Ad k))) (fun a b h => by simp [h1 a b h, Matrix.one_apply]) ru
  refine ⟨⟨_, γ.nonsingInvUnit (by simp [h1.det]), rfl⟩, l _ R.det fun a b => ?_⟩
  obtain h | h := lt_or_ge (-(b : ℤ)) (-a)
  · exact .inr (.inr (h2 a b h (by omega)))
  · refine Set.mem_of_eq_of_mem (R a b h) ?_
    rw [Matrix.one_apply]; split_ifs <;> simp

noncomputable def ker (h : RamanujanSelberg.G k r → ℂ) (x g : RamanujanSelberg.G k r) : ℂ := ∑' a : RationalGeneralLinear k r, h (x⁻¹ * a.1 * g)

theorem ker_left (a : RationalGeneralLinear k r) (x g) : ker h (a.1 * x) g = ker h x g := by
  rw [ker, ← (Equiv.mulLeft a).tsum_eq]; simp [ker, mul_assoc]

theorem ker_right (a : RationalGeneralLinear k r) (x g) : ker h x (a.1 * g) = ker h x g := by
  rw [ker, ← (Equiv.mulRight a⁻¹).tsum_eq]; simp [ker, mul_assoc]

theorem p_eq : Z.P h = fun g => ∫ u in Z.DU, ker h u.1 g * Z.χ u.1 ∂Z.μU := rfl
theorem norm_χ (u) : ‖Z.χ u‖ = 1 := Circle.norm_coe _

theorem cont_χ : Continuous fun u : AdelicUpperUnipotent k r => Z.χ u.1 := continuous_subtype_val.comp <| Z.cont.comp <|
  continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    .if_const _ ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j) continuous_const

variable (c : Continuous h) (s : HasCompactSupport h)
include s

theorem locFin : LocallyFinite fun a : RationalGeneralLinear k r => Function.support fun x : RamanujanSelberg.G k r × RamanujanSelberg.G k r => h (x.1⁻¹ * a.1 * x.2) := fun x => by
  obtain ⟨A, a, m⟩ := exists_compact_mem_nhds x.1
  obtain ⟨B, b, n⟩ := exists_compact_mem_nhds x.2
  refine ⟨A ×ˢ B, prod_mem_nhds m n, (finite ((a.mul s).mul b.inv)).subset fun γ ⟨y, e, l⟩ => ?_⟩
  exact Set.mem_of_eq_of_mem (x := γ.1) (by group) (Set.mul_mem_mul (Set.mul_mem_mul l.1 (subset_tsupport h e)) (Set.inv_mem_inv.2 l.2))

theorem summable (x g : RamanujanSelberg.G k r) : Summable fun a : RationalGeneralLinear k r => h (x⁻¹ * a.1 * g) := summable_of_hasFiniteSupport ((locFin s).point_finite (x, g))

include c

theorem cont_ker {T : Type} [TopologicalSpace T] {x g : T → RamanujanSelberg.G k r} (a : Continuous x) (b : Continuous g) : Continuous fun t => ker h (x t) (g t) :=
  ((continuous_finsum (fun _ => c.comp ((continuous_fst.inv.mul continuous_const).mul continuous_snd)) (locFin s)).comp (a.prodMk b)).congr
    fun t => (tsum_eq_finsum ((locFin s).point_finite (x t, g t))).symm

theorem dom (cw : Continuous w) (iw : ∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) : ∃ (B : ℝ) (b : RamanujanSelberg.G k r → ℝ), (∀ p, MemLp b p (Z.μ.restrict Z.D)) ∧
    (∀ g, b g ≤ B) ∧ ∀ (u : AdelicUpperUnipotent k r) g, ‖ker h u.1 g * w g‖ ≤ b g := by
  obtain ⟨C, hC, cov⟩ := cocpt k r
  have hS := hC.mul s
  obtain ⟨B, B0, hB⟩ := ((hC.prod hS).image ((cont_ker c s continuous_fst continuous_snd).mul cw.snd')).isBounded.exists_pos_norm_le
  simp only [Set.forall_mem_image, Prod.forall, Set.mem_prod, Pi.mul_apply] at hB
  obtain ⟨E, mE, fE, hE⟩ := exists_sat Z.fd hS.measurableSet hS.measure_lt_top
  refine ⟨B, E.indicator fun _ => B, fun p => memLp_indicator_const _ mE _ (.inr fE), Set.indicator_le_self' fun _ _ => B0.le, fun u g => ?_⟩
  obtain ⟨a, m⟩ := cov u
  rw [← ker_left a]
  generalize a.1 * u.1 = x at m
  by_cases! z : ∀ a : RationalGeneralLinear k r, h (x⁻¹ * a.1 * g) = 0
  · exact le_trans (by simp [ker, z]) (Set.indicator_nonneg (fun _ _ => B0.le) g)
  obtain ⟨a, z⟩ := z
  have n : a.1 * g ∈ C * tsupport h := ⟨x, m, _, subset_tsupport h z, by simp [mul_assoc]⟩
  rw [Set.indicator_of_mem (hE a g n), ← ker_right a, ← iw a]
  exact hB _ _ ⟨m, n⟩

theorem integrable (g) : Integrable (fun u : AdelicUpperUnipotent k r => ker h u.1 g * Z.χ u.1) (Z.μU.restrict Z.DU) := by
  obtain ⟨B, b, -, -, l⟩ := dom Z c s continuous_one fun _ _ => rfl
  exact .of_bound ((cont_ker c s continuous_subtype_val continuous_const).mul (cont_χ Z)).aestronglyMeasurable (b g)
    (.of_forall fun u => by simpa [norm_χ] using l u g)

theorem unfold (cw : Continuous w) (iw : ∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) (x) : Z.R h w x = ∫ g in Z.D, ker h x g * w g ∂Z.μ := by
  have := Z.h
  have C : Continuous fun g => h (x⁻¹ * g) * w g := (c.comp (continuous_const_mul _)).mul cw
  have I := C.integrable_of_hasCompactSupport (μ := Z.μ) (s.comp_homeomorph (.mulLeft x⁻¹)).mul_right
  rw [Fix.R, ← integral_mul_left_eq_self _ x⁻¹]
  simp only [mul_inv_cancel_left]
  rw [Z.fd.integral_eq_tsum'' _ I, ← integral_tsum]
  · simp only [Subgroup.smul_def, smul_eq_mul, iw, tsum_mul_right, ker, mul_assoc]
  · exact fun a => (C.comp (continuous_const_mul a.1)).aestronglyMeasurable
  · exact (Z.fd.lintegral_eq_tsum'' fun g => ‖h (x⁻¹ * g) * w g‖ₑ).symm.trans_ne I.2.ne

end PoincareLemmaSymmetricSpace
open scoped PoincareLemmaSymmetricSpace

theorem p_add (c : Continuous h) (s : HasCompactSupport h) (c' : Continuous h') (s' : HasCompactSupport h') : Z.P (h + h') = Z.P h + Z.P h' := by
  ext g
  simp only [PoincareLemmaSymmetricSpace.p_eq, Pi.add_apply, ← integral_add (PoincareLemmaSymmetricSpace.integrable Z c s g) (PoincareLemmaSymmetricSpace.integrable Z c' s' g)]
  simp only [PoincareLemmaSymmetricSpace.ker, Pi.add_apply, (PoincareLemmaSymmetricSpace.summable s _ _).tsum_add (PoincareLemmaSymmetricSpace.summable s' _ _), add_mul]

theorem p_l2 (c : Continuous h) (s : HasCompactSupport h) (sph : ∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g) : Z.L2 Sg (Z.P h) := by
  obtain ⟨B, b, m, hB, l⟩ := PoincareLemmaSymmetricSpace.dom Z c s continuous_one fun _ _ => rfl
  have l (g) (u : AdelicUpperUnipotent k r) : ‖PoincareLemmaSymmetricSpace.ker h u.1 g * Z.χ u.1‖ ≤ b g := by simpa [PoincareLemmaSymmetricSpace.norm_χ] using l u g
  have C : Continuous (Z.P h) := continuous_of_dominated (fun g => (PoincareLemmaSymmetricSpace.integrable Z c s g).1) (fun g => .of_forall fun u => (l g u).trans (hB g))
    (integrable_const B) (.of_forall fun u => (PoincareLemmaSymmetricSpace.cont_ker c s continuous_const continuous_id).mul continuous_const)
  refine ⟨C, fun a g => by simp only [PoincareLemmaSymmetricSpace.p_eq, PoincareLemmaSymmetricSpace.ker_right], fun v n x m g => by simp only [Fix.P, ← mul_assoc, sph v n x m],
    (m 2).mono' C.aestronglyMeasurable (.of_forall fun g => ?_)⟩
  exact (norm_integral_le_of_norm_le_const (.of_forall (l g))).trans (by rw [probReal_univ, mul_one])

theorem p_adj (c : Continuous h) (s : HasCompactSupport h) (hw : Z.L2 Sg w) :
    Z.WhittakerCoefficientAt (Z.R h w) 1 = ∫ g in Z.D, w g * star (Z.P (fun x => star (h x)) g) ∂Z.μ := by
  have := Z.h
  obtain ⟨B, b, m, -, l⟩ := PoincareLemmaSymmetricSpace.dom Z c s hw.1 hw.2.1
  simp only [Fix.WhittakerCoefficientAt, mul_one, PoincareLemmaSymmetricSpace.unfold Z c s hw.1 hw.2.1, ← integral_mul_const, Complex.inv_eq_conj (PoincareLemmaSymmetricSpace.norm_χ Z _)]
  rw [integral_integral_swap]
  · simp only [Fix.P, ← tsum_star]
    simp only [Complex.star_def, ← integral_conj, ← integral_const_mul, map_mul, Complex.conj_conj, PoincareLemmaSymmetricSpace.ker, mul_assoc, mul_left_comm]
  · refine ((memLp_one_iff_integrable.1 (m 1)).comp_snd _).mono' (Continuous.aestronglyMeasurable ?_)
      (.of_forall fun ⟨u, g⟩ => by simpa [PoincareLemmaSymmetricSpace.norm_χ] using l u g)
    exact ((PoincareLemmaSymmetricSpace.cont_ker c s continuous_subtype_val.fst' continuous_snd).mul hw.1.snd').mul (PoincareLemmaSymmetricSpace.cont_χ Z).fst'.star

end ArtinSoluble.X.A12.P3.SmoothApproximation
