import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.GeneralisedEigenspace
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.CommutingOperators
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.BlockWeight
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.GenEigenPartAdditive
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet ArtinGaloisProofs.JacquetOperatorsCommute
variable {x : LocalCorrespondence.LF} {n : ℕ}
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (GL (Fin n) x.K) V} {π' : Representation ℂ (GL (Fin n) x.K) V'}

def IsSmoothRepresentation (π : Representation ℂ (GL (Fin n) x.K) V) : Prop := ∀ a, IsOpen {g | π g a = a}

def Eqv (π : Representation ℂ (GL (Fin n) x.K) V) (π' : Representation ℂ (GL (Fin n) x.K) V') (T : V →ₗ[ℂ] V') : Prop :=
  ∀ g a, T (π g a) = π' g (T a)

theorem cyclotomicLogKernel_eq (π : Representation ℂ (GL (Fin n) x.K) V) (i : ℕ) :
    SymplecticTransfer.LB.cv (H := GL (Fin n) (AdelicSymplecticBasics.Fv x.F x.v)) π ((ArtinGaloisProofs.JacquetAdmissibility.D x n).U (ArtinGaloisProofs.JacquetAdmissibility.wt n i)) = UnipotentCoinvariantKernel π i := by
  refine le_antisymm (SymplecticTransfer.LB.coinvariantsKer_le₂ fun a ha ξ => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨u, rfl⟩ := ArtinGaloisProofs.JacquetAdmissibility.mem_U.1 ha
    exact Submodule.subset_span ⟨u, ξ, rfl⟩
  · rintro _ ⟨u, a, rfl⟩
    exact SymplecticTransfer.LB.action_sub_mem_coinvariantsKer (ArtinGaloisProofs.JacquetAdmissibility.mem_U.2 ⟨u, rfl⟩) a

theorem unipotentCoinvariantKernel_le_comap {T : V →ₗ[ℂ] V'} (he : Eqv π π' T) (i : ℕ) : UnipotentCoinvariantKernel π i ≤ (UnipotentCoinvariantKernel π' i).comap T := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, a, rfl⟩
  exact Submodule.subset_span ⟨u, T a, by rw [map_sub, he]⟩

def jacquetMap {T : V →ₗ[ℂ] V'} (he : Eqv π π' T) (i : ℕ) : JacquetModuleOfRep π i →ₗ[ℂ] JacquetModuleOfRep π' i :=
  (UnipotentCoinvariantKernel π i).mapQ _ T (unipotentCoinvariantKernel_le_comap he i)

theorem jacquetMap_mk {T : V →ₗ[ℂ] V'} (he : Eqv π π' T) (i : ℕ) (a : V) :
    jacquetMap he i (Submodule.Quotient.mk a) = Submodule.Quotient.mk (T a) := rfl

theorem jacquetMap_injective {T : V →ₗ[ℂ] V'} (he : Eqv π π' T) (hs : IsSmoothRepresentation π) (hs' : IsSmoothRepresentation π') (hi : Function.Injective T) (i : ℕ) :
    Function.Injective (jacquetMap he i) := (injective_iff_map_eq_zero _).2 fun z hz => by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [jacquetMap_mk, Submodule.Quotient.mk_eq_zero, ← cyclotomicLogKernel_eq] at hz
  rw [Submodule.Quotient.mk_eq_zero, ← cyclotomicLogKernel_eq]
  exact LocalHarmonicAnalysis.SquareIntegrableExponents.mem_coinvariantKernel_of_injective ((ArtinGaloisProofs.JacquetAdmissibility.D x n).exh trivial) hs hs' (fun g a _ => he g a) hi hz

theorem jacquetMap_surjective {T : V →ₗ[ℂ] V'} (he : Eqv π π' T) (h : Function.Surjective T) (i : ℕ) :
    Function.Surjective (jacquetMap he i) := fun z => by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨a, rfl⟩ := h b
  exact ⟨_, jacquetMap_mk he i a⟩

theorem jacquetMap_exact {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ (GL (Fin n) x.K) U}
    {T : U →ₗ[ℂ] V} {P : V →ₗ[ℂ] V'} (hT : Eqv ρ π T) (hP : Eqv π π' P) (h : Function.Exact T P)
    (hs : Function.Surjective P) (i : ℕ) : Function.Exact (jacquetMap hT i) (jacquetMap hP i) := by
  intro z
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  constructor
  · intro ha
    rw [jacquetMap_mk, Submodule.Quotient.mk_eq_zero] at ha
    have hle : UnipotentCoinvariantKernel π' i ≤ (UnipotentCoinvariantKernel π i).map P := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, b, rfl⟩
      obtain ⟨b', rfl⟩ := hs b
      exact ⟨π (RamanujanSelberg.uni u) b' - b', Submodule.subset_span ⟨u, b', rfl⟩, by rw [map_sub, hP]⟩
    obtain ⟨c, hc, e⟩ := hle ha
    obtain ⟨d, hd⟩ := (h (a - c)).1 (by rw [map_sub, e, sub_self])
    refine ⟨Submodule.Quotient.mk d, ?_⟩
    rw [jacquetMap_mk, hd, Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero _).2 hc, sub_zero]
  · rintro ⟨w, hw⟩
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [← hw, jacquetMap_mk, jacquetMap_mk, h.apply_apply_eq_zero, Submodule.Quotient.mk_zero]

theorem stableG (π : Representation ℂ (GL (Fin n) x.K) V) {i : ℕ} (g : Lev x n i) :
    UnipotentCoinvariantKernel π i ≤ (UnipotentCoinvariantKernel π i).comap (π g.1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, a, rfl⟩
  obtain ⟨u', e⟩ := conj_uni g u
  refine Submodule.subset_span ⟨u', π g.1 a, ?_⟩
  rw [map_sub, ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply]

def leviActionOnJacquetModule (π : Representation ℂ (GL (Fin n) x.K) V) (i : ℕ) : Lev x n i →* Module.End ℂ (JacquetModuleOfRep π i) where
  toFun g := (UnipotentCoinvariantKernel π i).mapQ (UnipotentCoinvariantKernel π i) (π g.1) (stableG π g)
  map_one' := by refine Submodule.linearMap_qext _ (LinearMap.ext fun a => ?_); simp
  map_mul' g h := by refine Submodule.linearMap_qext _ (LinearMap.ext fun a => ?_); simp

theorem leviActionOnJacquetModule_mk {i : ℕ} (g : Lev x n i) (a : V) :
    leviActionOnJacquetModule π i g (Submodule.Quotient.mk a) = Submodule.Quotient.mk (π g.1 a) := rfl

def twistedLeviActionOnJacquet (π : Representation ℂ (GL (Fin n) x.K) V) (i : ℕ) (χ : x.K →*₀ ℂ) :
    Lev x n i →* Module.End ℂ (JacquetModuleOfRep π i) where
  toFun g := (χ (secondBlockDet i g.1))⁻¹ • leviActionOnJacquetModule π i g
  map_one' := by rw [Subgroup.coe_one, det2_one, map_one, inv_one, one_smul, map_one]
  map_mul' g h := by
    rw [Subgroup.coe_mul, det2_mul g.2, map_mul, mul_inv, map_mul, smul_mul_smul_comm]

theorem twistedLeviActionOnJacquet_apply {i : ℕ} (χ : x.K →*₀ ℂ) (g : Lev x n i) (y : JacquetModuleOfRep π i) :
    twistedLeviActionOnJacquet π i χ g y = (χ (secondBlockDet i g.1))⁻¹ • leviActionOnJacquetModule π i g y := rfl

theorem mem_jacquetEigenspaceOfRep {i : ℕ} {χ : x.K →*₀ ℂ} {y : JacquetModuleOfRep π i} :
    y ∈ JacquetEigenspaceOfRep π i χ ↔ ∀ k ∈ LeviIntegralPoints₃ x n i, twistedLeviActionOnJacquet π i χ k y = y := by
  constructor
  · intro hy k hk
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨a, rfl, ha⟩ := h
      rw [twistedLeviActionOnJacquet_apply, leviActionOnJacquetModule_mk, ha k.1 (by rw [lo_eq]; exact ⟨hk, k.2⟩), inv_smul_smul₀ (chi_ne χ k)]
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | smul c a _ ha => rw [map_smul, ha]
  · intro hy
    refine Submodule.subset_span ⟨Quotient.out y, Quotient.out_eq y, fun l hl => ?_⟩
    rw [lo_eq] at hl
    have h := hy ⟨l, hl.2⟩ hl.1
    have e : (Submodule.Quotient.mk (Quotient.out y) : JacquetModuleOfRep π i) = y := Quotient.out_eq y
    rw [← leviActionOnJacquetModule_mk (π := π) ⟨l, hl.2⟩ (Quotient.out y), e]
    rw [twistedLeviActionOnJacquet_apply, inv_smul_eq_iff₀ (chi_ne χ _)] at h
    exact h

theorem jacquetMap_tauG {T : V →ₗ[ℂ] V'} (he : Eqv π π' T) {i : ℕ} (χ : x.K →*₀ ℂ) (g : Lev x n i) (z : JacquetModuleOfRep π i) :
    jacquetMap he i (twistedLeviActionOnJacquet π i χ g z) = twistedLeviActionOnJacquet π' i χ g (jacquetMap he i z) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [twistedLeviActionOnJacquet_apply, twistedLeviActionOnJacquet_apply, map_smul, leviActionOnJacquetModule_mk, jacquetMap_mk, jacquetMap_mk, leviActionOnJacquetModule_mk, he]

theorem avg_fix {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W] (ρ : G →* Module.End ℂ W) (H : Subgroup G)
    [Finite (G ⧸ H)] (z : W) (hz : ∀ h ∈ H, ρ h z = z) :
    ∃ e, (∀ g, ρ g e = e) ∧ ∀ {W' : Type} [AddCommGroup W'] [Module ℂ W'] (p : W →ₗ[ℂ] W'),
      (∀ g, p (ρ g z) = p z) → p e = p z := by
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  let f : G ⧸ H → W := fun q => ρ q.out z
  have hf : ∀ g : G, f (g : G ⧸ H) = ρ g z := fun g => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    simp only [f]
    rw [hh, map_mul, Module.End.mul_apply, hz _ h.2]
  refine ⟨(Fintype.card (G ⧸ H) : ℂ)⁻¹ • ∑ q, f q, fun g => ?_, fun p hp => ?_⟩
  · rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H a =>
      rw [hf, MulAction.toPerm_apply, MulAction.Quotient.smul_mk, hf, smul_eq_mul, map_mul,
        Module.End.mul_apply]
  · rw [map_smul, map_sum]
    simp only [f, hp, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

theorem isCompact_integralLevi (i : ℕ) : IsCompact (IntegralLeviSubgroup (x := x) (n := n) i : Set (GL (Fin n) x.K)) := by
  rw [lo_eq, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, Subgroup.coe_inf]
  refine SymplecticTransfer.integralGLSubgroup_compact.inter_right ?_
  have : (Lev x n i : Set (GL (Fin n) x.K)) =
      ⋂ (a : Fin n) (b : Fin n) (_ : a.val < i ↔ ¬ b.val < i), {g : GL (Fin n) x.K | g.val a b = 0} := by
    ext g
    simp only [SetLike.mem_coe, mem_lev, IsLev, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem a b) continuous_const

theorem lift_jacquetEigenspaceOfRep {T : V →ₗ[ℂ] V'} (he : Eqv π π' T) (hs : IsSmoothRepresentation π) (hsurj : Function.Surjective T) {i : ℕ}
    {χ : x.K →*₀ ℂ} {y : JacquetModuleOfRep π' i} (hy : y ∈ JacquetEigenspaceOfRep π' i χ) : ∃ z ∈ JacquetEigenspaceOfRep π i χ, jacquetMap he i z = y := by
  by_cases h0 : y = 0
  · exact ⟨0, zero_mem _, by rw [map_zero, h0]⟩
  obtain ⟨z, hz⟩ := jacquetMap_surjective he hsurj i y
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  let L := IntegralLeviSubgroup (x := x) (n := n) i
  have : CompactSpace L := isCompact_iff_compactSpace.1 (isCompact_integralLevi i)
  let ι : L →* Lev x n i :=
    { toFun := fun k => ⟨k.1, by have h := k.2; simp only [L, lo_eq] at h; exact h.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hι : ∀ k : L, ι k ∈ LeviIntegralPoints₃ x n i := fun k => by
    have h := k.2; simp only [L, lo_eq] at h; exact h.1
  let H : Subgroup L :=
    { carrier := {k | π k.1 a = a}
      one_mem' := by simp
      mul_mem' := fun {p q} hp hq => show π (p.1 * q.1) a = a by
        rw [map_mul, Module.End.mul_apply]; rw [show π q.1 a = a from hq]; exact hp
      inv_mem' := fun {p} hp => show π p.1⁻¹ a = a by
        conv_lhs => rw [← (show π p.1 a = a from hp)]
        simp }
  have : Finite (L ⧸ H) := Subgroup.quotient_finite_of_isOpen H ((hs a).preimage continuous_subtype_val)
  have hfix : ∀ k ∈ H, ((twistedLeviActionOnJacquet π i χ).comp ι) k (Submodule.Quotient.mk a) = Submodule.Quotient.mk a := by
    intro k hk
    have e1 : leviActionOnJacquetModule π i (ι k) (Submodule.Quotient.mk a) = Submodule.Quotient.mk a := by
      rw [leviActionOnJacquetModule_mk]; exact congrArg _ hk
    have e2 := mem_jacquetEigenspaceOfRep.1 hy _ (hι k)
    rw [← hz, ← jacquetMap_tauG] at e2
    rw [MonoidHom.comp_apply, twistedLeviActionOnJacquet_apply, e1] at *
    rw [map_smul, hz] at e2
    rw [smul_left_injective ℂ h0 (e2.trans (one_smul ℂ y).symm), one_smul]
  obtain ⟨e, h1, h2⟩ := avg_fix _ H _ hfix
  refine ⟨e, mem_jacquetEigenspaceOfRep.2 fun k hk => ?_, ?_⟩
  · exact h1 ⟨k.1, by simp only [L, lo_eq]; exact ⟨hk, k.2⟩⟩
  · rw [h2 (jacquetMap he i) fun k => ?_, hz]
    rw [MonoidHom.comp_apply, jacquetMap_tauG, hz, mem_jacquetEigenspaceOfRep.1 hy _ (hι k)]

end ArtinGaloisProofs.GenEigenPartAdditive
