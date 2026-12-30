import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.BorderedMatrices
import Gln.Functoriality.SmallRank.PadicGroups.Characters.SupercuspidalCoefficients
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
set_option linter.all false
open MeasureTheory Matrix Filter
open scoped Topology
noncomputable section
namespace ArtinGaloisProofs.SplitInversionFormula
variable {x y : LocalCorrespondence.LF} {n m : ℕ}
local instance instBorelSpaceK_artinConjecture_1 : BorelSpace x.K := ⟨rfl⟩
local instance instBorelSpaceK_artinConjecture_2 : BorelSpace y.K := ⟨rfl⟩
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO : BorelSpace (RamanujanSelberg.KO y.v m) := ⟨rfl⟩
def rp (σ : LocalCorrespondence.Irr x n) : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v) := ⟨σ.V, σ.π⟩
theorem supercuspidal_rep_of_supercuspidal {σ : LocalCorrespondence.Irr x n} (hn : 0 < n) (h : σ.SC) : AutomorphicRepresentationsGL.SC (rp σ) := by
  refine ⟨hn, ⟨σ.smooth, ?_⟩, ?_⟩
  · have := σ.irr
    refine ⟨?_, fun p hp => ?_⟩
    · show Nontrivial σ.V
      by_contra hN
      rw [not_nontrivial_iff_subsingleton] at hN
      obtain ⟨a, b, hab⟩ := (IsSimpleOrder.toNontrivial : Nontrivial (Subrepresentation σ.π)).exists_pair_ne
      exact hab (Subrepresentation.toSubmodule_injective (SetLike.ext fun v => by rw [Subsingleton.elim v 0]; simp))
    · rcases IsSimpleOrder.eq_bot_or_eq_top (⟨p, hp⟩ : Subrepresentation σ.π) with e | e
      · exact Or.inl (congrArg Subrepresentation.toSubmodule e)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule e)
  · rintro c ⟨b, hb⟩ v
    have hcn : c.val + 1 < n := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.1 hb)) b.isLt
    refine Submodule.span_mono ?_ ((h (c.val + 1) (Nat.succ_pos _) hcn).ge (Submodule.mem_top (x := v)))
    rintro _ ⟨u, a, rfl⟩
    refine ⟨RamanujanSelberg.uni u, SymplecticTransfer.mem_unipotentRadicalGL.2 fun i j hij => ?_, a, rfl⟩
    show (1 + RamanujanSelberg.blk u) i j = _
    rw [Matrix.add_apply, RamanujanSelberg.blk, of_apply, dif_neg, add_zero]
    rintro ⟨h1, h2⟩
    rw [if_pos (Fin.le_def.2 (by omega)), if_neg (fun hj => by have := Fin.le_def.1 hj; omega)] at hij
    omega

theorem lc_act (σ : LocalCorrespondence.Irr x n) (a : σ.V) : IsLocallyConstant fun g : x.G n => σ.π g a := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
  have h1 : {h | σ.π h a = a} ∈ 𝓝 (1 : x.G n) := (σ.smooth a).mem_nhds (by simp)
  have h2 : Tendsto (fun h : x.G n => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    have := (continuous_const_mul g⁻¹).tendsto g; rwa [inv_mul_cancel] at this
  filter_upwards [h2 h1] with h hh
  have : σ.π (g⁻¹ * h) a = a := hh
  calc σ.π h a = σ.π g (σ.π (g⁻¹ * h) a) := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    _ = σ.π g a := by rw [this]

theorem avg {T V : Type} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [T2Space T] [AddCommGroup V] [Module ℂ V]
    (μ : Measure T) {B : Set T} (hB : IsCompact B) {f : T → V} (hf : IsLocallyConstant f) {c : T → ℂ}
    (hc : IntegrableOn c B μ) : ∃ A : V, ∀ L : V →ₗ[ℂ] ℂ, ∫ b in B, c b * L (f b) ∂μ = L A := by
  classical
  have hfin : (f '' B).Finite := by
    have := isCompact_iff_compactSpace.1 hB
    rw [Set.image_eq_range]
    exact (hf.comp_continuous continuous_subtype_val).range_finite
  refine ⟨∑ v ∈ hfin.toFinset, (∫ b in B ∩ f ⁻¹' {v}, c b ∂μ) • v, fun L => ?_⟩
  have hms : ∀ v, MeasurableSet (B ∩ f ⁻¹' {v}) := fun v => hB.measurableSet.inter (hf.isOpen_fiber v).measurableSet
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  have hU : B = ⋃ v ∈ hfin.toFinset, B ∩ f ⁻¹' {v} := by
    ext b; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
    exact ⟨fun h => ⟨f b, hfin.mem_toFinset.2 ⟨b, h, rfl⟩, h, rfl⟩, fun ⟨v, _, h, _⟩ => h⟩
  have hi : ∀ v ∈ hfin.toFinset, IntegrableOn (fun b => c b * L (f b)) (B ∩ f ⁻¹' {v}) μ := fun v _ => by
    refine IntegrableOn.congr_fun (f := fun b => c b * L v) ((hc.mono_set Set.inter_subset_left).mul_const _) (fun b hb => ?_) (hms v)
    show c b * L v = c b * L (f b)
    rw [show f b = v from hb.2]
  conv_lhs => rw [hU]
  rw [integral_biUnion_finset _ (fun v _ => hms v) ?_ hi]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [← integral_mul_const]
    refine setIntegral_congr_fun (hms v) fun b hb => ?_
    show c b * L (f b) = c b * L v
    rw [show f b = v from hb.2]
  · intro v _ w _ hvw
    exact Set.disjoint_left.2 fun b hb hb' => hvw (hb.2.symm.trans hb'.2)

open SimpleTraceFormula.SupercuspidalOrbitalVanishing in
theorem coef_supp {σ : LocalCorrespondence.Irr x (m + 1)} (h : σ.SC) (ℓ : σ.V →ₗ[ℂ] ℂ) (hl : ∀ᶠ g in 𝓝 (1 : x.G (m + 1)), ∀ b, ℓ (σ.π g b) = ℓ b)
    (a : σ.V) : ∃ C : Set (x.G (m + 1)), IsCompact C ∧ ∀ g, g.val.det = 1 → ℓ (σ.π g a) ≠ 0 → g ∈ C := by
  obtain ⟨C, hC, hs⟩ := SimpleTraceFormula.SupercuspidalOrbitalVanishing.cc (supercuspidal_rep_of_supercuspidal (Nat.succ_pos m) h) ℓ a hl
  have hT : (vd '' C).Finite := (hC.image isLocallyConstant_detValuation.continuous).finite_of_discrete
  have hK : {k : ℤ | -(k * ((m + 1 : ℕ) : ℤ)) ∈ vd '' C}.Finite :=
    hT.preimage fun a _ b _ e => mul_right_cancel₀ (by omega : ((m + 1 : ℕ) : ℤ) ≠ 0) (neg_injective e)
  refine ⟨⋃ k ∈ hK.toFinset, (fun c => SimpleTraceFormula.SupercuspidalOrbitalVanishing.z0 x.v (m + 1) ^ k * c) '' C,
    hK.toFinset.finite_toSet.isCompact_biUnion fun k _ => hC.image (by fun_prop), fun g hg hne => ?_⟩
  obtain ⟨k, c, hc, rfl⟩ := hs g hne
  refine Set.mem_biUnion (x := k) ?_ ⟨c, hc, rfl⟩
  have h0 : vd (SimpleTraceFormula.SupercuspidalOrbitalVanishing.z0 x.v (m + 1) ^ k * c) = 0 := detValuation_eq_iff.2 (by rw [hg]; simp)
  rw [detValuation_mul, vd_z0_zpow] at h0
  simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact ⟨c, hc, by push_cast at h0 ⊢; linarith⟩

structure Nice (D : LocalCorrespondence.Ms y) (f : y.G m → ℂ) : Prop where
  cont : Continuous f
  fin : {a : Fin m → ℤ | ∃ k : RamanujanSelberg.KO y.v m, LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ≠ 0}.Finite
theorem Nice.ev_cont {D : LocalCorrespondence.Ms y} {f : y.G m → ℂ} (h : Nice D f) (a : Fin m → ℤ) :
    Continuous fun k : RamanujanSelberg.KO y.v m => LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) := by
  have hd : (diagonal fun i => (D.ϖ ^ a i).val).det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _
  set d := GeneralLinearGroup.mkOfDetNeZero _ hd
  have e : (fun k : RamanujanSelberg.KO y.v m => LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val)) = fun k => f (d * k.1) := by
    funext k; exact LocalCorrespondence.LocalFunctionalEquation.ev_val f (d * k.1)
  rw [e]
  exact h.cont.comp (continuous_const.mul continuous_subtype_val)
theorem Nice.summable {D : LocalCorrespondence.Ms y} {f : y.G m → ℂ} (h : Nice D f) : Summable fun a : Fin m → ℤ =>
    (∏ i, (y.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) *
      ∫ k, LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk m := by
  refine summable_of_ne_finset_zero (s := h.fin.toFinset) fun a ha => ?_
  rw [Set.Finite.mem_toFinset] at ha
  simp only [Set.mem_setOf_eq, not_exists, not_not] at ha
  rw [show (fun k : RamanujanSelberg.KO y.v m => LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val)) = fun _ => 0 from funext ha]
  simp
theorem unipotentQuotientIntegral_add₂ {D : LocalCorrespondence.Ms y} {f g : y.G m → ℂ} (hf : Nice D f) (hg : Nice D g) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun h => f h + g h) = LocalCorrespondence.iwasawaIntegral₂ D f + LocalCorrespondence.iwasawaIntegral₂ D g := by
  have := D.haarK m
  have := LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL y m
  have : CompactSpace (RamanujanSelberg.KO y.v m) := by
    rw [LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL]; exact inferInstanceAs (CompactSpace (SymplecticTransfer.IntegralGLSubgroup y.v (Fin m)))
  rw [LocalCorrespondence.iwasawaIntegral₂, LocalCorrespondence.iwasawaIntegral₂, LocalCorrespondence.iwasawaIntegral₂, ← hf.summable.tsum_add hg.summable]
  refine tsum_congr fun a => ?_
  rw [← mul_add, ← integral_add ((hf.ev_cont a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hg.ev_cont a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  congr 1; congr 1; funext k
  simp only [LocalCorrespondence.ev]; split_ifs <;> simp
theorem unipotentQuotientIntegral_const_mul₅ (D : LocalCorrespondence.Ms y) (c : ℂ) (f : y.G m → ℂ) : LocalCorrespondence.iwasawaIntegral₂ D (fun h => c * f h) = c * LocalCorrespondence.iwasawaIntegral₂ D f := by
  rw [LocalCorrespondence.iwasawaIntegral₂, LocalCorrespondence.iwasawaIntegral₂, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [mul_left_comm, ← integral_const_mul c]
  congr 1; congr 1; funext k
  simp only [LocalCorrespondence.ev]; split_ifs <;> simp
end ArtinGaloisProofs.SplitInversionFormula
