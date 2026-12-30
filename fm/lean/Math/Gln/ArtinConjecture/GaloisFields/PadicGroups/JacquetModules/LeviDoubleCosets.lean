import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModuleHypotheses
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.ShintaniFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.JacquetOperatorsCommute

section abs
variable {G : Type} [Group G] {K : Subgroup G} {W : Type} [AddCommGroup W] [Module ℂ W] (τ : G →* Module.End ℂ W)

def op {φ : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) : Module.End ℂ W :=
  ∑ δ ∈ hφ.2.toFinset, φ δ.out • τ δ.out

theorem op_apply {φ : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (y : W) :
    op τ hφ y = ∑ᶠ δ : G ⧸ K, φ δ.out • τ δ.out y := by
  rw [op, LinearMap.sum_apply, finsum_eq_sum_of_support_subset]
  · rfl
  · intro δ h
    simp only [Function.mem_support, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
    exact fun h' => h (by rw [h', zero_smul])

variable {τ} {y : W}

theorem op_fix {φ : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (hy : ∀ k ∈ K, τ k y = y) {a : G} (ha : a ∈ K) :
    τ a (op τ hφ y) = op τ hφ y := by
  have hs : (Function.support fun δ : G ⧸ K => φ δ.out • τ δ.out y).Finite := hφ.2.subset fun δ h => by
    simp only [Function.mem_support, Set.mem_ofPred_eq] at h ⊢
    exact fun h' => h (by rw [h', zero_smul])
  rw [op_apply]
  conv_rhs => rw [← finsum_comp_equiv (MulAction.toPerm a : Equiv.Perm (G ⧸ K))]
  change (τ a).toAddMonoidHom (∑ᶠ δ : G ⧸ K, φ δ.out • τ δ.out y) = _
  rw [AddMonoidHom.map_finsum _ hs]
  refine finsum_congr fun δ => ?_
  obtain ⟨k, hk, e⟩ := UnitarySimilitudeShimura.CC.out_smul (K := K) a δ
  simp only [MulAction.toPerm_apply, LinearMap.toAddMonoidHom_coe]
  rw [e, (hφ.1 k hk _).2, (hφ.1 a ha _).1, map_zsmul]
  simp only [map_mul, Module.End.mul_apply, hy k hk]

variable (τ) in
def ev (y : W) : (G ⧸ K →₀ ℤ) →ₗ[ℤ] W := Finsupp.linearCombination ℤ fun δ => τ δ.out y

theorem ev_hecke_eq_ev_op {φ : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (hy : ∀ k ∈ K, τ k y = y) (X : G ⧸ K →₀ ℤ) :
    ev τ y (UnitarySimilitudeShimura.CC.CosetHeckeOperator K φ X) = ev τ (op τ hφ y) X := by
  suffices h : (ev τ y).comp (UnitarySimilitudeShimura.CC.CosetHeckeOperator K φ) = ev τ (op τ hφ y) from LinearMap.congr_fun h X
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [UnitarySimilitudeShimura.CC.CosetHeckeOperator, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_support_subset (s := hφ.2.toFinset)]
  · rw [map_sum, op, LinearMap.sum_apply, ev, ev, Finsupp.linearCombination_single, one_smul, map_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    obtain ⟨k, hk, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := K) (x.out * δ.out)
    rw [map_zsmul, Finsupp.linearCombination_single, one_smul, LinearMap.smul_apply, map_zsmul, e]
    simp only [map_mul, Module.End.mul_apply, hy k hk]
  · intro δ h
    simp only [Function.mem_support, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
    exact fun h' => h (by rw [h', zero_smul])

theorem ev_one (hy : ∀ k ∈ K, τ k y = y) : ev τ y (Finsupp.single ((1 : G) : G ⧸ K) 1) = y := by
  obtain ⟨k, hk, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := K) (1 : G)
  rw [ev, Finsupp.linearCombination_single, one_smul, e, one_mul, hy k hk]

theorem op_comm {φ ψ : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (hψ : UnitarySimilitudeShimura.HFn K ψ) (h : UnitarySimilitudeShimura.conv K φ ψ = UnitarySimilitudeShimura.conv K ψ φ)
    (hy : ∀ k ∈ K, τ k y = y) : op τ hφ (op τ hψ y) = op τ hψ (op τ hφ y) := by
  set e : G ⧸ K →₀ ℤ := Finsupp.single ((1 : G) : G ⧸ K) 1
  have key : ∀ {φ ψ : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (hψ : UnitarySimilitudeShimura.HFn K ψ),
      op τ hφ (op τ hψ y) = ev τ y (UnitarySimilitudeShimura.CC.CosetHeckeOperator K ψ (UnitarySimilitudeShimura.CC.CosetHeckeOperator K φ e)) := fun hφ hψ => by
    rw [ev_hecke_eq_ev_op hψ hy, ev_hecke_eq_ev_op hφ (fun k hk => op_fix hψ hy hk),
      ev_one fun k hk => op_fix hφ (fun k hk => op_fix hψ hy hk) hk]
  rw [key hφ hψ, key hψ hφ]
  exact congrArg _ (LinearMap.congr_fun (UnitarySimilitudeShimura.CC.Hk_comm_of_conv_comm hψ hφ h) e)

end abs

variable {x : LocalCorrespondence.LF} {n : ℕ}
open ArtinGalois.CyclicBaseChangeInputs

def idem (x : LocalCorrespondence.LF) (n i : ℕ) : Matrix (Fin n) (Fin n) x.K := diagonal fun a => if a.val < i then 1 else 0

theorem lev_iff {i : ℕ} {g : GL (Fin n) x.K} : IsLev i g ↔ idem x n i * g.val = g.val * idem x n i := by
  constructor
  · intro h; refine Matrix.ext fun a b => ?_
    rw [idem, diagonal_mul, mul_diagonal]
    by_cases ha : a.val < i <;> by_cases hb : b.val < i <;> simp only [ha, hb, if_true, if_false, one_mul, zero_mul, mul_one, mul_zero]
    · exact h a b (by simp [ha, hb])
    · exact (h a b (by simp [ha, hb])).symm
  · intro h a b hab
    have := congrFun (congrFun h a) b
    rw [idem, diagonal_mul, mul_diagonal] at this
    by_cases ha : a.val < i <;> by_cases hb : b.val < i <;> simp only [ha, hb, not_true_eq_false, not_false_eq_true, iff_self, iff_false, false_iff] at hab <;>
      simp only [ha, hb, if_true, if_false, one_mul, zero_mul, mul_one, mul_zero] at this
    · exact this
    · exact this.symm

def Lev (x : LocalCorrespondence.LF) (n i : ℕ) : Subgroup (GL (Fin n) x.K) where
  carrier := {g | IsLev i g}
  one_mem' := lev_iff.2 (by simp)
  mul_mem' {a b} ha hb := lev_iff.2 (by rw [Units.val_mul, ← mul_assoc, lev_iff.1 ha, mul_assoc, lev_iff.1 hb, mul_assoc])
  inv_mem' {a} ha := lev_iff.2 (by
    have h : Commute (a : Matrix (Fin n) (Fin n) x.K) (idem x n i) := (lev_iff.1 ha).symm
    exact h.units_inv_left.symm.eq)

theorem mem_lev {i : ℕ} {g : GL (Fin n) x.K} : g ∈ Lev x n i ↔ IsLev i g := Iff.rfl

theorem lev_all {i : ℕ} (h : ¬(0 < i ∧ i < n)) (g : GL (Fin n) x.K) : g ∈ Lev x n i := fun a b hab => by
  have := a.isLt; have := b.isLt
  exfalso; omega

theorem diag_lev (i : ℕ) (d : Fin n → x.Kˣ) : diagonalGL₂ d ∈ Lev x n i := fun a b hab => by
  refine diagonal_apply_ne _ ?_
  rintro rfl; tauto

theorem lp_lev (i j : ℕ) (ϖ : x.Kˣ) : (lp j ϖ : GL (Fin n) x.K) ∈ Lev x n i := diag_lev _ _

theorem lm_lev (i j : ℕ) (ϖ : x.Kˣ) : (lm i j ϖ : GL (Fin n) x.K) ∈ Lev x n i := diag_lev _ _

theorem lo_eq (i : ℕ) : IntegralLeviSubgroup (x := x) (n := n) i = RamanujanSelberg.KO x.v n ⊓ Lev x n i :=
  le_antisymm ((Subgroup.closure_le _).2 fun _ h => ⟨h.2, h.1⟩) fun _ h => Subgroup.subset_closure ⟨h.2, h.1⟩

theorem cartan {i : ℕ} {g : GL (Fin n) x.K} (hg : g ∈ Lev x n i) : ∃ k ∈ RamanujanSelberg.KO x.v n ⊓ Lev x n i,
    ∃ t, ∃ k' ∈ RamanujanSelberg.KO x.v n ⊓ Lev x n i, g = k * SymplecticTransfer.dg t * k' := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  by_cases h : 0 < i ∧ i < n
  · let β : SymplecticTransfer.Blocks n := ⟨2, fun a => if a.val < i then 0 else 1,
      fun a b hab => by
        have : a.val ≤ b.val := hab
        dsimp only; split_ifs <;> omega,
      fun r => by
        fin_cases r
        · exact ⟨⟨0, by omega⟩, by simp [h.1]⟩
        · exact ⟨⟨i, h.2⟩, by simp⟩⟩
    have e : ∀ {g : GL (Fin n) x.K}, g ∈ Lev x n i ↔ g ∈ LocalHarmonicAnalysis.Sph.LL β x.v := fun {g} => by
      rw [LocalHarmonicAnalysis.Sph.mem_LL_iff]
      refine forall₂_congr fun a b => imp_congr_left ?_
      by_cases ha : a.val < i <;> by_cases hb : b.val < i <;> simp [β, ha, hb]
    obtain ⟨k, hk, t, k', hk', e'⟩ := LocalHarmonicAnalysis.Sph.cartan_decomposition_LL (e.1 hg)
    exact ⟨k, ⟨hk.1, e.2 hk.2⟩, t, k', ⟨hk'.1, e.2 hk'.2⟩, e'⟩
  · obtain ⟨k, hk, t, k', hk', e'⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL g
    exact ⟨k, ⟨hk, lev_all h k⟩, t, k', ⟨hk', lev_all h k'⟩, e'⟩

def tr (i : ℕ) (g : Lev x n i) : Lev x n i := ⟨LocalHarmonicAnalysis.GelfandKazhdan.trG g.1, fun a b hab => g.2 b a (by tauto)⟩

abbrev LeviIntegralPoints₃ (x : LocalCorrespondence.LF) (n i : ℕ) : Subgroup (Lev x n i) := (RamanujanSelberg.KO x.v n).subgroupOf (Lev x n i)

theorem gelfand {i : ℕ} {φ ψ : Lev x n i → ℤ} (hφ : UnitarySimilitudeShimura.HFn (LeviIntegralPoints₃ x n i) φ) (hψ : UnitarySimilitudeShimura.HFn (LeviIntegralPoints₃ x n i) ψ) :
    UnitarySimilitudeShimura.conv (LeviIntegralPoints₃ x n i) φ ψ = UnitarySimilitudeShimura.conv (LeviIntegralPoints₃ x n i) ψ φ := by
  have hK : ∀ k ∈ LeviIntegralPoints₃ x n i, tr i k ∈ LeviIntegralPoints₃ x n i := fun k hk => by
    simp only [Subgroup.mem_subgroupOf, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hk ⊢
    exact LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_integralGL _ hk
  refine UnitarySimilitudeShimura.CC.gelfand (tr i) (fun a b => Subtype.ext (LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose.mul a.1 b.1))
    (fun a => Subtype.ext (Units.ext (transpose_transpose _))) hK (fun g => ?_) hφ hψ
  obtain ⟨k, hk, t, k', hk', e⟩ := cartan g.2
  refine ⟨tr i ⟨k', hk'.2⟩ * (⟨k, hk.2⟩)⁻¹, mul_mem (hK _ hk'.1) (inv_mem (by exact hk.1)),
    (⟨k', hk'.2⟩)⁻¹ * tr i ⟨k, hk.2⟩, mul_mem (inv_mem (by exact hk'.1)) (hK _ hk.1), Subtype.ext ?_⟩
  change LocalHarmonicAnalysis.GelfandKazhdan.trG g.1 = LocalHarmonicAnalysis.GelfandKazhdan.trG k' * k⁻¹ * g.1 * (k'⁻¹ * LocalHarmonicAnalysis.GelfandKazhdan.trG k)
  rw [e, LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose.mul, LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose.mul,
    show LocalHarmonicAnalysis.GelfandKazhdan.trG (SymplecticTransfer.dg t) = SymplecticTransfer.dg t from Units.ext (diagonal_transpose _)]
  group

def LeviDoubleCoset {i : ℕ} (l : Lev x n i) : Set (Lev x n i) := {g | ∃ a ∈ LeviIntegralPoints₃ x n i, ∃ b ∈ LeviIntegralPoints₃ x n i, g = a * l * b}

theorem hfn {i : ℕ} (l : Lev x n i) : UnitarySimilitudeShimura.HFn (LeviIntegralPoints₃ x n i) (fun g => if g ∈ LeviDoubleCoset l then 1 else 0) := by
  refine ⟨fun k hk g => ⟨?_, ?_⟩, ?_⟩
  · refine if_congr ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨k⁻¹ * a, mul_mem (inv_mem hk) ha, b, hb, ?_⟩,
      fun ⟨a, ha, b, hb, e⟩ => ⟨k * a, mul_mem hk ha, b, hb, ?_⟩⟩ rfl rfl
    · rw [show g = k⁻¹ * (k * g) by group, e]; group
    · rw [e]; group
  · refine if_congr ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k⁻¹, mul_mem hb (inv_mem hk), ?_⟩,
      fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k, mul_mem hb hk, ?_⟩⟩ rfl rfl
    · rw [show g = (g * k) * k⁻¹ by group, e]; group
    · rw [e]; group
  · have ho : IsOpen (RamanujanSelberg.KO x.v n : Set (GL (Fin n) x.K)) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open
    have hc : IsCompact (RamanujanSelberg.KO x.v n : Set (GL (Fin n) x.K)) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact
    have := QuotientGroup.discreteTopology ho
    have h := (hc.image (f := fun k => (QuotientGroup.mk (k * l.1) : GL (Fin n) x.K ⧸ RamanujanSelberg.KO x.v n))
      (continuous_quotient_mk'.comp (continuous_id.mul continuous_const))).finite_of_discrete
    refine Set.Finite.of_finite_image (f := fun δ : Lev x n i ⧸ LeviIntegralPoints₃ x n i =>
      (QuotientGroup.mk δ.out.1 : GL (Fin n) x.K ⧸ RamanujanSelberg.KO x.v n)) (h.subset ?_) ?_
    · rintro _ ⟨δ, hδ, rfl⟩
      simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hδ
      obtain ⟨a, ha, b, hb, e⟩ := hδ
      refine ⟨a.1, ha, ?_⟩
      change QuotientGroup.mk (a.1 * l.1) = (QuotientGroup.mk δ.out.1 : GL (Fin n) x.K ⧸ RamanujanSelberg.KO x.v n)
      rw [e, Subgroup.coe_mul, Subgroup.coe_mul]
      exact (QuotientGroup.mk_mul_of_mem (s := RamanujanSelberg.KO x.v n) (a.1 * l.1) (b := b.1) hb).symm
    · intro δ _ ε _ e
      rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' ε, QuotientGroup.eq]
      exact Subgroup.mem_subgroupOf.2 (by simpa using QuotientGroup.eq.1 e)

end ArtinGaloisProofs.JacquetOperatorsCommute
