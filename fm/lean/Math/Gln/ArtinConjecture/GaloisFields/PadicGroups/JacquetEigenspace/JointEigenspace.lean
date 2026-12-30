import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetEigenspace.JacquetExactness
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetEigenspace.JointEigenspaceExactness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.GenEigenPartAdditive
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet ArtinGaloisProofs.JacquetOperatorsCommute
variable {x : LocalCorrespondence.LF} {n : ℕ}
variable {V V' U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ (GL (Fin n) x.K) V} {π' : Representation ℂ (GL (Fin n) x.K) V'}
  {ρ : Representation ℂ (GL (Fin n) x.K) U}
  {i : ℕ} {χ : x.K →*₀ ℂ}

def LeviHeckeOnJacquetModule (π : Representation ℂ (GL (Fin n) x.K) V) (χ : x.K →*₀ ℂ) (l : Lev x n i) : Module.End ℂ (JacquetModuleOfRep π i) :=
  op (twistedLeviActionOnJacquet π i χ) (hfn l)

theorem jacquetMap_TlG {T : V →ₗ[ℂ] V'} (he : Eqv π π' T) (l : Lev x n i) (z : JacquetModuleOfRep π i) :
    jacquetMap he i (LeviHeckeOnJacquetModule π χ l z) = LeviHeckeOnJacquetModule π' χ l (jacquetMap he i z) := by
  simp only [LeviHeckeOnJacquetModule, op, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_zsmul, jacquetMap_tauG]

theorem leviHeckeOnJacquetModule_mem (l : Lev x n i) {y : JacquetModuleOfRep π i} (hy : y ∈ JacquetEigenspaceOfRep π i χ) : LeviHeckeOnJacquetModule π χ l y ∈ JacquetEigenspaceOfRep π i χ :=
  mem_jacquetEigenspaceOfRep.2 fun _ hk => op_fix (hfn l) (mem_jacquetEigenspaceOfRep.1 hy) hk

theorem leviHeckeOnJacquetModule_eq (l : Lev x n i) {y : JacquetModuleOfRep π i} (hy : y ∈ JacquetEigenspaceOfRep π i χ) : LeviHeckeOnJacquetModule π χ l y = heckeOnJacquetQuotientRep π i χ l.1 y := by
  let ι : Lev x n i ⧸ LeviIntegralPoints₃ x n i → GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i := fun δ => QuotientGroup.mk δ.out.1
  have inj : Function.Injective ι := fun δ ε e => by
    rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' ε, QuotientGroup.eq]
    have h := QuotientGroup.eq.1 e
    rw [lo_eq] at h
    exact h.1
  have im : ι '' {δ | δ.out ∈ LeviDoubleCoset l} =
      MulAction.orbit (IntegralLeviSubgroup (x := x) (n := n) i) (l.1 : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, ⟨a, ha, b, hb, e⟩, rfl⟩
      refine ⟨⟨a.1, by rw [lo_eq]; exact ⟨ha, a.2⟩⟩, ?_⟩
      change QuotientGroup.mk (a.1 * l.1) = QuotientGroup.mk δ.out.1
      rw [e, Subgroup.coe_mul, Subgroup.coe_mul]
      exact (QuotientGroup.mk_mul_of_mem _ (by rw [lo_eq]; exact ⟨hb, b.2⟩)).symm
    · rintro _ ⟨⟨k, hk⟩, rfl⟩
      have hk' : k ∈ RamanujanSelberg.KO x.v n ⊓ Lev x n i := lo_eq (x := x) (n := n) i ▸ hk
      let k' : Lev x n i := ⟨k, hk'.2⟩
      obtain ⟨b, hb, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := LeviIntegralPoints₃ x n i) (k' * l)
      refine ⟨((k' * l : Lev x n i) : Lev x n i ⧸ LeviIntegralPoints₃ x n i), ⟨k', hk'.1, b, hb, e⟩, ?_⟩
      change QuotientGroup.mk (((k' * l : Lev x n i) : Lev x n i ⧸ LeviIntegralPoints₃ x n i)).out.1 = QuotientGroup.mk (k * l.1)
      rw [e, Subgroup.coe_mul, Subgroup.coe_mul]
      exact QuotientGroup.mk_mul_of_mem _ (by rw [lo_eq]; exact ⟨hb, b.2⟩)
  rw [LeviHeckeOnJacquetModule, op_apply, heckeOnJacquetQuotientRep, hkG, ← im, finsum_mem_image inj.injOn, finsum_mem_def]
  refine finsum_congr fun δ => ?_
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq]
  by_cases hd : δ.out ∈ LeviDoubleCoset l
  · rw [if_pos hd, if_pos hd, one_smul]
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (IntegralLeviSubgroup (x := x) (n := n) i) δ.out.1
    have hb' : b.1 ∈ RamanujanSelberg.KO x.v n ⊓ Lev x n i := lo_eq (x := x) (n := n) i ▸ b.2
    conv_lhs => rw [← mem_jacquetEigenspaceOfRep.1 hy ⟨b.1, hb'.2⟩ hb'.1, ← Module.End.mul_apply, ← map_mul, twistedLeviActionOnJacquet_apply]
    rw [hb]
    conv_lhs => rw [← Quotient.out_eq y]
    rfl
  · rw [if_neg hd, if_neg hd, zero_smul]

abbrev BlockOperatorIndex (n i : ℕ) : Type := Fin i ⊕ Fin (n - i)

def lv (ϖ : x.Kˣ) : BlockOperatorIndex n i → Lev x n i :=
  Sum.elim (fun k => ⟨lp (k.val + 1) ϖ, lp_lev i _ ϖ⟩) fun k => ⟨lm i (k.val + 1) ϖ, lm_lev i _ ϖ⟩

def ev' (ϖ : x.Kˣ) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) : BlockOperatorIndex n i → ℂ :=
  Sum.elim (fun k => chP (n := n) ϖ i A (k.val + 1)) fun k => chM ϖ i B (k.val + 1)

def opE (π : Representation ℂ (GL (Fin n) x.K) V) (χ : x.K →*₀ ℂ) (l : Lev x n i) : Module.End ℂ (JacquetEigenspaceOfRep π i χ) :=
  (LeviHeckeOnJacquetModule π χ l).restrict fun _ hy => leviHeckeOnJacquetModule_mem l hy

theorem heckeOnEigenspace_comm (l l' : Lev x n i) (z : JacquetEigenspaceOfRep π i χ) : opE π χ l (opE π χ l' z) = opE π χ l' (opE π χ l z) :=
  Subtype.ext (op_comm (hfn l) (hfn l') (gelfand (hfn l) (hfn l')) (mem_jacquetEigenspaceOfRep.1 z.2))

theorem genEigenvector_heckeOnJacquetQuotientRep_iff (l : Lev x n i) (c : ℂ) (z : JacquetEigenspaceOfRep π i χ) :
    GEv (heckeOnJacquetQuotientRep π i χ l.1) c z.1 ↔ ∃ m : ℕ, ((opE π χ l - c • 1) ^ m) z = 0 := by
  refine exists_congr fun m => ?_
  have key : ∀ (m : ℕ) (z : JacquetEigenspaceOfRep π i χ),
      (fun u => heckeOnJacquetQuotientRep π i χ l.1 u - c • u)^[m] z.1 = (((opE π χ l - c • 1) ^ m) z).1 := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply, pow_succ, Module.End.mul_apply, ← ih]
      congr 1
      show _ = LeviHeckeOnJacquetModule π χ l z.1 - c • z.1
      rw [leviHeckeOnJacquetModule_eq l z.2]
  rw [key m z]
  exact Submodule.coe_eq_zero

theorem jacquetGenEigenspaceOfRep_eq (ϖ : x.Kˣ) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) :
    JacquetGenEigenspaceOfRep π ϖ χ i A B = (gs (fun j => opE π χ (lv ϖ j)) (ev' ϖ A B) Finset.univ).map (JacquetEigenspaceOfRep π i χ).subtype := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro y ⟨hy, h1, h2⟩
    refine ⟨⟨y, hy⟩, mem_jointGenEigenspace_iff.2 fun j _ => (genEigenvector_heckeOnJacquetQuotientRep_iff _ _ ⟨y, hy⟩).1 ?_, rfl⟩
    rcases j with k | k
    · exact h1 (k.val + 1) (by omega) k.isLt
    · exact h2 (k.val + 1) (by omega) k.isLt
  · rintro _ ⟨z, hz, rfl⟩
    refine Submodule.subset_span ⟨z.2, fun j j1 j2 => ?_, fun j j1 j2 => ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact (genEigenvector_heckeOnJacquetQuotientRep_iff (lv ϖ (.inl ⟨j, by omega⟩)) _ z).2 (mem_jointGenEigenspace_iff.1 hz (.inl ⟨j, by omega⟩) (Finset.mem_univ _))
    · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact (genEigenvector_heckeOnJacquetQuotientRep_iff (lv ϖ (.inr ⟨j, by omega⟩)) _ z).2 (mem_jointGenEigenspace_iff.1 hz (.inr ⟨j, by omega⟩) (Finset.mem_univ _))

def emap {T : V →ₗ[ℂ] V'} (he : Eqv π π' T) (i : ℕ) (χ : x.K →*₀ ℂ) : JacquetEigenspaceOfRep π i χ →ₗ[ℂ] JacquetEigenspaceOfRep π' i χ :=
  (jacquetMap he i).restrict fun z hz => mem_jacquetEigenspaceOfRep.2 fun k hk => by rw [← jacquetMap_tauG, mem_jacquetEigenspaceOfRep.1 hz k hk]

theorem emap_opE_comm {T : V →ₗ[ℂ] V'} (he : Eqv π π' T) (l : Lev x n i) (z : JacquetEigenspaceOfRep π i χ) :
    emap he i χ (opE π χ l z) = opE π' χ l (emap he i χ z) :=
  Subtype.ext (jacquetMap_TlG he l z.1)

theorem jacquetGenEigenspaceOfRep_add {T : U →ₗ[ℂ] V} {P : V →ₗ[ℂ] V'} (hT : Eqv ρ π T) (hP : Eqv π π' P) (sρ : IsSmoothRepresentation ρ) (sπ : IsSmoothRepresentation π)
    (hi : Function.Injective T) (hs : Function.Surjective P) (hx : Function.Exact T P)
    [FiniteDimensional ℂ (JacquetEigenspaceOfRep ρ i χ)] [FiniteDimensional ℂ (JacquetEigenspaceOfRep π' i χ)]
    (ϖ : x.Kˣ) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) :
    FiniteDimensional ℂ (JacquetEigenspaceOfRep π i χ) ∧ Module.finrank ℂ (JacquetGenEigenspaceOfRep π ϖ χ i A B) =
      Module.finrank ℂ (JacquetGenEigenspaceOfRep ρ ϖ χ i A B) + Module.finrank ℂ (JacquetGenEigenspaceOfRep π' ϖ χ i A B) := by
  have Ii : Function.Injective (emap hT i χ) := fun a b e =>
    Subtype.ext (jacquetMap_injective hT sρ sπ hi i (congrArg Subtype.val e))
  have Ps : Function.Surjective (emap hP i χ) := fun y => by
    obtain ⟨z, hz, e⟩ := lift_jacquetEigenspaceOfRep hP sπ hs y.2
    exact ⟨⟨z, hz⟩, Subtype.ext e⟩
  have ex := jacquetMap_exact hT hP hx hs i
  have Ix' : Function.Exact (emap hT i χ) (emap hP i χ) := by
    intro z
    constructor
    · intro hz
      obtain ⟨w, hw⟩ := (ex z.1).1 (congrArg Subtype.val hz)
      refine ⟨⟨w, mem_jacquetEigenspaceOfRep.2 fun k hk => jacquetMap_injective hT sρ sπ hi i ?_⟩, Subtype.ext hw⟩
      rw [jacquetMap_tauG, hw, mem_jacquetEigenspaceOfRep.1 z.2 k hk]
    · rintro ⟨w, rfl⟩
      exact Subtype.ext (ex.apply_apply_eq_zero w.1)
  have fd : FiniteDimensional ℂ (JacquetEigenspaceOfRep π i χ) := by
    have : FiniteDimensional ℂ (LinearMap.ker (emap hP i χ)) := by
      rw [LinearMap.exact_iff.1 Ix']; infer_instance
    have : FiniteDimensional ℂ (JacquetEigenspaceOfRep π i χ ⧸ LinearMap.ker (emap hP i χ)) :=
      (LinearMap.quotKerEquivOfSurjective _ Ps).symm.finiteDimensional
    exact Module.Finite.of_submodule_quotient (LinearMap.ker (emap hP i χ))
  refine ⟨fd, ?_⟩
  rw [jacquetGenEigenspaceOfRep_eq, jacquetGenEigenspaceOfRep_eq, jacquetGenEigenspaceOfRep_eq, Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq,
    Submodule.finrank_map_subtype_eq]
  exact finrank_jointGenEigenspace_add Ii Ps Ix' (fun j => emap_opE_comm hT (lv ϖ j)) (fun j => emap_opE_comm hP (lv ϖ j))
    (fun j k => heckeOnEigenspace_comm (lv ϖ j) (lv ϖ k)) _

end ArtinGaloisProofs.GenEigenPartAdditive
