import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegree.FiniteSchurOrthogonality
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.ContragredientFunctional
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SmoothIrreducible
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.Periods
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SchurOrthogonalityConstant
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.ContragredientWhittakerVector ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ}

structure CompactInductionModel (σ : LocalCorrespondence.Irr x n) (L : Lam x n) where
  T : σ.V →ₗ[ℂ] (x.G n → L.V)
  inj : Function.Injective T
  rng : Set.range T = cIndSet L
  tr : ∀ g a h, T (σ.π g a) h = T a (h * g)

abbrev Kg (x : LocalCorrespondence.LF) (n : ℕ) : Subgroup (x.G n) := SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)
abbrev PrincipalCongruenceLevel₅ (x : LocalCorrespondence.LF) (n M : ℕ) : Subgroup (x.G n) := SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) M

theorem mem_Kg_iff_mem_KO {g : x.G n} : g ∈ Kg x n ↔ g ∈ IntegralPointsGL x n := by rw [mem_maximalCompact_iff_mem_integralGL, LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL]

theorem mem_centerMulCompact_of_mem_integralMaximalCompact {g : x.G n} (h : g ∈ Kg x n) : g ∈ CenterMulIntegralPoints x n := mem_centreCompact_of_mem_integralGL (mem_maximalCompact_iff_mem_integralGL.1 (mem_Kg_iff_mem_KO.1 h))

theorem scalar_mem_centerMulCompact (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n) ∈ CenterMulIntegralPoints x n :=
  ⟨z, 1, mem_maximalCompact_iff_mem_integralGL.2 (one_mem _), by rw [mul_one]⟩

theorem mem_ZK_of_Fa_ne_zero {L : Lam x n} {a : L.V} {g : x.G n} (h : CosetSupportedFunction L a g ≠ 0) : g ∈ CenterMulIntegralPoints x n := by
  by_contra hn
  exact h (if_neg hn)

theorem cosetVector_apply_one (L : Lam x n) (a : L.V) : CosetSupportedFunction L a 1 = a := by
  have h1 : (1 : x.G n) ∈ CenterMulIntegralPoints x n := one_mem (ZKs x n)
  rw [CosetSupportedFunction, if_pos h1, L.one, LinearMap.id_apply]

theorem rho_inv_id {L : Lam x n} {g : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) (v : L.V) : L.ρ g⁻¹ (L.ρ g v) = v := by
  rw [← LinearMap.comp_apply, ← L.mul _ (centreCompact_inv_mem hg) _ hg, inv_mul_cancel, L.one, LinearMap.id_apply]

theorem center (L : Lam x n) (z : x.Kˣ) : ∃ κ : ℂ, ∀ v, L.ρ (RamanujanSelberg.blockScalarDiagonal n z) v = κ • v := by
  haveI := L.nontriv
  obtain ⟨κ, hκ⟩ := Module.End.exists_eigenvalue (L.ρ (RamanujanSelberg.blockScalarDiagonal n z) : Module.End ℂ L.V)
  refine ⟨κ, ?_⟩
  rcases L.irr (Module.End.eigenspace (L.ρ (RamanujanSelberg.blockScalarDiagonal n z) : Module.End ℂ L.V) κ) (fun g hg v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [← LinearMap.comp_apply, ← L.mul _ (scalar_mem_centerMulCompact z) _ hg, scalarMatrix_mul_eq_mul, L.mul _ hg _ (scalar_mem_centerMulCompact z), LinearMap.comp_apply,
      hv, map_smul]) with h | h
  · exact absurd h hκ
  · exact fun v => Module.End.mem_eigenspace_iff.1 (h ▸ Submodule.mem_top)

theorem irreducible_integralMaximalCompact (L : Lam x n) (S : Submodule ℂ L.V) (h : ∀ k ∈ Kg x n, ∀ a ∈ S, L.ρ k a ∈ S) : S = ⊥ ∨ S = ⊤ := by
  refine L.irr S ?_
  rintro _ ⟨z, k, hk, rfl⟩ a ha
  obtain ⟨κ, hκ⟩ := center L z
  rw [L.mul _ (scalar_mem_centerMulCompact z) _ (mem_centerMulCompact_of_mem_integralMaximalCompact (mem_Kg_iff_mem_KO.2 hk)), LinearMap.comp_apply, hκ]
  exact S.smul_mem _ (h k (mem_Kg_iff_mem_KO.2 hk) a ha)

variable {σ : LocalCorrespondence.Irr x n} {L : Lam x n} (M : CompactInductionModel σ L)

theorem CompactInductionModel.mem (v : σ.V) : M.T v ∈ cIndSet L := M.rng ▸ Set.mem_range_self v

def CompactInductionModel.iota : L.V →ₗ[ℂ] σ.V where
  toFun a := Function.invFun M.T (CosetSupportedFunction L a)
  map_add' a b := M.inj (by
    have e : ∀ c, M.T (Function.invFun M.T (CosetSupportedFunction L c)) = CosetSupportedFunction L c := fun c =>
      Function.invFun_eq (show CosetSupportedFunction L c ∈ Set.range M.T from M.rng ▸ Fa_mem_cIndSet L c)
    rw [map_add, e, e, e]; funext g; simp only [CosetSupportedFunction, Pi.add_apply]; split_ifs <;> simp)
  map_smul' c a := M.inj (by
    have e : ∀ d, M.T (Function.invFun M.T (CosetSupportedFunction L d)) = CosetSupportedFunction L d := fun d =>
      Function.invFun_eq (show CosetSupportedFunction L d ∈ Set.range M.T from M.rng ▸ Fa_mem_cIndSet L d)
    rw [map_smul, e, e]; funext g; simp only [CosetSupportedFunction, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp)

theorem CompactInductionModel.T_iota (a : L.V) : M.T (M.iota a) = CosetSupportedFunction L a :=
  Function.invFun_eq (show CosetSupportedFunction L a ∈ Set.range M.T from M.rng ▸ Fa_mem_cIndSet L a)

theorem CompactInductionModel.iota_rho {g : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) (a : L.V) : σ.π g (M.iota a) = M.iota (L.ρ g a) := by
  refine M.inj (funext fun h => ?_)
  rw [M.tr, M.T_iota, M.T_iota]
  unfold CosetSupportedFunction
  by_cases hh : h ∈ CenterMulIntegralPoints x n
  · rw [if_pos (centreCompact_mul_mem hh hg), if_pos hh, L.mul _ hh _ hg, LinearMap.comp_apply]
  · rw [if_neg fun h2 => hh (by simpa [mul_assoc] using centreCompact_mul_mem h2 (centreCompact_inv_mem hg)), if_neg hh]

include M in
theorem CompactInductionModel.sig_center (z : x.Kˣ) {κ : ℂ} (hκ : ∀ v, L.ρ (RamanujanSelberg.blockScalarDiagonal n z) v = κ • v) (v : σ.V) :
    σ.π (RamanujanSelberg.blockScalarDiagonal n z) v = κ • v := by
  refine M.inj (funext fun g => ?_)
  rw [M.tr, map_smul, Pi.smul_apply, ← scalarMatrix_mul_eq_mul, (M.mem v).1 _ (scalar_mem_centerMulCompact z), hκ]

def CompactInductionModel.fr (φ : L.V →ₗ[ℂ] σ.V) (v : σ.V) (g : x.G n) : σ.V := σ.π g⁻¹ (φ (M.T v g))

variable {φ : L.V →ₗ[ℂ] σ.V}

theorem CompactInductionModel.fr_out (hφ : ∀ k ∈ CenterMulIntegralPoints x n, ∀ a, φ (L.ρ k a) = σ.π k (φ a)) (v : σ.V) (g : x.G n) :
    M.fr φ v (Quotient.mk (QuotientGroup.rightRel (ZKs x n)) g).out = M.fr φ v g := by
  set o := (Quotient.mk (QuotientGroup.rightRel (ZKs x n)) g).out with ho
  have h : g * o⁻¹ ∈ CenterMulIntegralPoints x n :=
    QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel (ZKs x n)) g)
  unfold CompactInductionModel.fr
  conv_rhs => rw [show g = g * o⁻¹ * o by group, (M.mem v).1 _ h, hφ _ h, ← Module.End.mul_apply, ← map_mul]
  congr 2
  group

theorem CompactInductionModel.fr_fin (φ : L.V →ₗ[ℂ] σ.V) (v : σ.V) :
    (Function.support fun q : Quotient (QuotientGroup.rightRel (ZKs x n)) => M.fr φ v q.out).Finite := by
  obtain ⟨C, hC⟩ := (M.mem v).2.1
  refine Set.Finite.subset (C.finite_toSet.image fun c => Quotient.mk (QuotientGroup.rightRel (ZKs x n)) c) fun q hq => ?_
  obtain ⟨c, hc, k, hk, he⟩ := hC q.out fun h0 => hq (by simp [CompactInductionModel.fr, h0])
  refine ⟨c, hc, ?_⟩
  rw [← Quotient.out_eq q]
  refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
  rw [he, mul_inv_cancel_right]
  exact hk

def CompactInductionModel.frob (φ : L.V →ₗ[ℂ] σ.V) : σ.V →ₗ[ℂ] σ.V where
  toFun v := ∑ᶠ q : Quotient (QuotientGroup.rightRel (ZKs x n)), M.fr φ v q.out
  map_add' v w := by
    rw [← finsum_add_distrib (M.fr_fin φ v) (M.fr_fin φ w)]
    exact finsum_congr fun q => by simp [CompactInductionModel.fr]
  map_smul' c v := by
    rw [smul_finsum' _ (M.fr_fin φ v)]
    exact finsum_congr fun q => by simp [CompactInductionModel.fr]

theorem CompactInductionModel.frob_comm (hφ : ∀ k ∈ CenterMulIntegralPoints x n, ∀ a, φ (L.ρ k a) = σ.π k (φ a)) (g : x.G n) (v : σ.V) :
    M.frob φ (σ.π g v) = σ.π g (M.frob φ v) := by
  let e : Quotient (QuotientGroup.rightRel (ZKs x n)) ≃ Quotient (QuotientGroup.rightRel (ZKs x n)) :=
    Quotient.congr (Equiv.mulRight g) (fun u w => by
      show QuotientGroup.rightRel (ZKs x n) u w ↔ QuotientGroup.rightRel (ZKs x n) (u * g) (w * g)
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, show w * g * (u * g)⁻¹ = w * u⁻¹ by group])
  show (∑ᶠ q : Quotient (QuotientGroup.rightRel (ZKs x n)), M.fr φ (σ.π g v) q.out) =
    σ.π g (∑ᶠ q : Quotient (QuotientGroup.rightRel (ZKs x n)), M.fr φ v q.out)
  conv_rhs => rw [← finsum_comp_equiv e]
  rw [← LinearMap.toAddMonoidHom_coe (σ.π g),
    AddMonoidHom.map_finsum (σ.π g).toAddMonoidHom ((M.fr_fin φ v).preimage e.injective.injOn)]
  refine finsum_congr fun q => ?_
  have he : e q = Quotient.mk (QuotientGroup.rightRel (ZKs x n)) (q.out * g) := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  simp only [he, LinearMap.toAddMonoidHom_coe]
  rw [M.fr_out hφ]
  simp only [CompactInductionModel.fr, M.tr]
  rw [← Module.End.mul_apply, ← map_mul]
  congr 2
  group

theorem CompactInductionModel.frob_iota (hφ : ∀ k ∈ CenterMulIntegralPoints x n, ∀ a, φ (L.ρ k a) = σ.π k (φ a)) (a : L.V) :
    M.frob φ (M.iota a) = φ a := by
  show (∑ᶠ q : Quotient (QuotientGroup.rightRel (ZKs x n)), M.fr φ (M.iota a) q.out) = _
  rw [finsum_eq_single _ (Quotient.mk (QuotientGroup.rightRel (ZKs x n)) 1)]
  · rw [M.fr_out hφ]
    simp [CompactInductionModel.fr, M.T_iota, cosetVector_apply_one]
  · intro q hq
    by_contra h0
    have h2 : CosetSupportedFunction L a q.out ≠ 0 := fun h => h0 (by simp [CompactInductionModel.fr, M.T_iota, h])
    refine hq ?_
    rw [← Quotient.out_eq q]
    refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
    rw [one_mul]
    exact centreCompact_inv_mem (mem_ZK_of_Fa_ne_zero h2)

theorem CompactInductionModel.decomp (v : σ.V) : M.frob M.iota v = v := by
  have hφ : ∀ k ∈ CenterMulIntegralPoints x n, ∀ a, M.iota (L.ρ k a) = σ.π k (M.iota a) := fun k hk a => (M.iota_rho hk a).symm
  refine M.inj (funext fun g => ?_)
  show ((LinearMap.proj g).comp M.T) (∑ᶠ q : Quotient (QuotientGroup.rightRel (ZKs x n)), M.fr M.iota v q.out) = _
  rw [← LinearMap.toAddMonoidHom_coe, AddMonoidHom.map_finsum _ (M.fr_fin M.iota v),
    finsum_eq_single _ (Quotient.mk (QuotientGroup.rightRel (ZKs x n)) g)]
  · rw [M.fr_out hφ]
    simp [CompactInductionModel.fr, M.tr, M.T_iota, cosetVector_apply_one]
  · intro q hq
    by_contra h0
    have h2 : CosetSupportedFunction L (M.T v q.out) (g * q.out⁻¹) ≠ 0 := fun h => h0 (by simp [CompactInductionModel.fr, M.tr, M.T_iota, h])
    refine hq ?_
    rw [← Quotient.out_eq q]
    exact Quotient.sound (QuotientGroup.rightRel_apply.2 (mem_ZK_of_Fa_ne_zero h2))

theorem comm_scalar (hU : WhittakerFunctionalUnique) {ψ : AddChar x.K Circle} (hc : Continuous ψ) (hψ : ψ ≠ 1)
    {Λ : σ.V →ₗ[ℂ] ℂ} (hW : IsWhittakerFunctional ψ σ Λ) (h0 : Λ ≠ 0) (Φ : σ.V →ₗ[ℂ] σ.V)
    (hΦ : ∀ g v, Φ (σ.π g v) = σ.π g (Φ v)) : ∃ κ : ℂ, ∀ v, Φ v = κ • v := by
  obtain ⟨κ, hκ⟩ := hU x ψ hc hψ n σ Λ (Λ ∘ₗ Φ) hW (fun u h1 h2 b => by
    simp only [LinearMap.comp_apply, hΦ]; exact hW u h1 h2 (Φ b)) h0
  refine ⟨κ, fun v => ?_⟩
  have key : ∀ g, Λ (σ.π g (Φ v - κ • v)) = 0 := fun g => by
    rw [map_sub, map_smul, ← hΦ]
    have := LinearMap.congr_fun hκ (σ.π g v)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at this
    simp [this]
  let S : Subrepresentation σ.π :=
    { toSubmodule :=
        { carrier := {w | ∀ g, Λ (σ.π g w) = 0}
          add_mem' := fun {a b} ha hb g => by simp [ha g, hb g]
          zero_mem' := fun g => by simp
          smul_mem' := fun c a ha g => by simp [ha g] }
      apply_mem_toSubmodule := fun h a ha g => by
        show Λ (σ.π g (σ.π h a)) = 0
        rw [← Module.End.mul_apply, ← map_mul]; exact ha _ }
  have hirr : IsSimpleOrder (Subrepresentation σ.π) := σ.irr
  rcases hirr.eq_bot_or_eq_top S with h | h
  · have hm : (Φ v - κ • v) ∈ S.toSubmodule := key
    rw [h] at hm
    exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 hm)
  · refine absurd (LinearMap.ext fun w => ?_) h0
    have hm : w ∈ S.toSubmodule := by rw [h]; exact Submodule.mem_top
    simpa using hm 1

theorem CompactInductionModel.hom_scalar (hU : WhittakerFunctionalUnique) {ψ : AddChar x.K Circle} (hc : Continuous ψ) (hψ : ψ ≠ 1)
    {Λ : σ.V →ₗ[ℂ] ℂ} (hW : IsWhittakerFunctional ψ σ Λ) (h0 : Λ ≠ 0) (φ : L.V →ₗ[ℂ] σ.V)
    (hφ : ∀ k ∈ Kg x n, ∀ a, φ (L.ρ k a) = σ.π k (φ a)) : ∃ κ : ℂ, ∀ a, φ a = κ • M.iota a := by
  have hφ' : ∀ k ∈ CenterMulIntegralPoints x n, ∀ a, φ (L.ρ k a) = σ.π k (φ a) := by
    rintro _ ⟨z, k, hk, rfl⟩ a
    obtain ⟨c, hcz⟩ := center L z
    rw [L.mul _ (scalar_mem_centerMulCompact z) _ (mem_centerMulCompact_of_mem_integralMaximalCompact (mem_Kg_iff_mem_KO.2 hk)), LinearMap.comp_apply, hcz, map_smul, hφ _ (mem_Kg_iff_mem_KO.2 hk), map_mul,
      Module.End.mul_apply, M.sig_center z hcz]
  obtain ⟨κ, hκ⟩ := comm_scalar hU hc hψ hW h0 (M.frob φ) (M.frob_comm hφ')
  exact ⟨κ, fun a => by rw [← M.frob_iota hφ' a, hκ]⟩

def CompactInductionModel.P (Λ : σ.V →ₗ[ℂ] ℂ) (t : x.G n) : Module.Dual ℂ L.V := Λ ∘ₗ (σ.π t).comp M.iota

theorem CompactInductionModel.lam_van {ψ : AddChar x.K Circle} {Λ : σ.V →ₗ[ℂ] ℂ} (hW : IsWhittakerFunctional ψ σ Λ) {t : x.G n}
    (hs : ∀ v g, Λ (σ.π g v) ≠ 0 → ∃ u : x.G n, IsUpperUnitriangularLocal u ∧ M.T v (t⁻¹ * u * g) ≠ 0) (v : σ.V)
    (h : ∀ u : x.G n, IsUpperUnitriangularLocal u → M.P Λ t (M.T v (t⁻¹ * u)) = 0) : Λ v = 0 := by
  rw [← M.decomp v]
  show Λ.toAddMonoidHom (∑ᶠ q : Quotient (QuotientGroup.rightRel (ZKs x n)), M.fr M.iota v q.out) = 0
  rw [AddMonoidHom.map_finsum _ (M.fr_fin M.iota v)]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  set c := q.out with hc
  show Λ (σ.π c⁻¹ (M.iota (M.T v c))) = 0
  by_contra h0
  obtain ⟨u, hu, h1⟩ := hs _ _ h0
  rw [M.T_iota] at h1
  have hk := mem_ZK_of_Fa_ne_zero h1
  have e : c⁻¹ = u⁻¹ * (t * (t⁻¹ * u * c⁻¹)) := by group
  have hu' : IsUpperUnitriangularLocal u⁻¹ := inv_mem (s := Uni x n) hu
  apply h0
  rw [e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, M.iota_rho hk, ← (M.mem v).1 _ hk,
    hW _ hu'.1 hu'.2, show t⁻¹ * u * c⁻¹ * c = t⁻¹ * u by group]
  have := h u hu
  simp only [CompactInductionModel.P, LinearMap.comp_apply] at this
  rw [this, mul_zero]

include M in
theorem CompactInductionModel.lvl (w : σ.V) : ∃ l, ∀ g ∈ PrincipalCongruenceLevel₅ x n l, σ.π g w = w ∧ L.ρ g = LinearMap.id := by
  let b := Module.finBasis ℂ L.V
  have hn : ∀ v : σ.V, {g | σ.π g v = v} ∈ 𝓝 (1 : x.G n) := fun v => (σ.smooth v).mem_nhds (by simp)
  obtain ⟨l, hl⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (Filter.inter_mem (hn w)
    (Filter.iInter_mem.2 fun i => hn (M.iota (b i))))
  refine ⟨l, fun g hg => ⟨(hl g hg).1, b.ext fun i => ?_⟩⟩
  have hz : g ∈ CenterMulIntegralPoints x n := mem_centerMulCompact_of_mem_integralMaximalCompact (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ l hg)
  have h1 : σ.π g (M.iota (b i)) = M.iota (b i) := Set.mem_iInter.1 (hl g hg).2 i
  have h2 := congrFun (congrArg M.T h1) 1
  rw [M.iota_rho hz, M.T_iota, M.T_iota, cosetVector_apply_one, cosetVector_apply_one] at h2
  simpa using h2

instance congruenceLevel_normal (l : ℕ) : ((PrincipalCongruenceLevel₅ x n l).subgroupOf (Kg x n)).Normal :=
  ⟨fun g hg k => SymplecticTransfer.principalCongruenceSubgroupGL_conj k.2 hg⟩

instance congruenceQuotient_fintype (l : ℕ) : Fintype (↥(Kg x n) ⧸ (PrincipalCongruenceLevel₅ x n l).subgroupOf (Kg x n)) := by
  haveI : CompactSpace (Kg x n) := isCompact_iff_compactSpace.1 SymplecticTransfer.integralGLSubgroup_compact
  haveI : Finite (↥(Kg x n) ⧸ (PrincipalCongruenceLevel₅ x n l).subgroupOf (Kg x n)) :=
    Subgroup.quotient_finite_of_isOpen _ ((SymplecticTransfer.principalCongruenceSubgroupGL_open l).preimage continuous_subtype_val)
  exact Fintype.ofFinite _

def rK (L : Lam x n) : Kg x n →* Module.End ℂ L.V where
  toFun k := L.ρ k.1
  map_one' := L.one
  map_mul' a b := L.mul _ (mem_centerMulCompact_of_mem_integralMaximalCompact a.2) _ (mem_centerMulCompact_of_mem_integralMaximalCompact b.2)

def finiteQuotientRepresentation (L : Lam x n) (l : ℕ) (h : ∀ g ∈ PrincipalCongruenceLevel₅ x n l, L.ρ g = LinearMap.id) :
    (↥(Kg x n) ⧸ (PrincipalCongruenceLevel₅ x n l).subgroupOf (Kg x n)) →* Module.End ℂ L.V :=
  QuotientGroup.lift _ (rK L) fun k hk => h k.1 hk

theorem rH_eq_rho_out (l : ℕ) (h : ∀ g ∈ PrincipalCongruenceLevel₅ x n l, L.ρ g = LinearMap.id) (q) :
    finiteQuotientRepresentation L l h q = L.ρ ((q.out : Kg x n) : x.G n) := by
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rfl

end ArtinGaloisProofs.SchurOrthogonalityConstant
