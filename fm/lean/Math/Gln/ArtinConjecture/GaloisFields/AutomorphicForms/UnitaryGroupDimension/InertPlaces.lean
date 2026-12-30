import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.RepresentationKernel
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.HyperspecialSubgroup
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.LocalComponents
import Gln.Functoriality.SmallRank.Assembly.UnitaryBaseChange.ConditionalLift
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent
open UnitaryBaseChange.InertHeckeOperators (IsLocalProductDecomposition)

section inert
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {S : Finset (AutomorphyLiftingStatement.Pl k)}
  {F : Frame (2 * n + 1) B (UnitaryLift.cA k) S} (Z : UnitaryBaseChange.Fr k n B) {w : AutomorphyLiftingStatement.Pl k} (hc : AutomorphyLiftingStatement.conjPlace k w = w)

def iI : UnitaryLift.LocalOddUnitary n (UnitaryLift.orb w) →* FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) :=
  UnitaryBaseChange.finAdelicUnitaryEquiv.toMulEquiv.toMonoidHom.comp (UnitaryBaseChange.InertHeckeOperators.iG Z (UnitaryBaseChange.AdelicMatching.orb_inert hc))

def pI : FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) →* UnitaryLift.LocalOddUnitary n (UnitaryLift.orb w) :=
  (UnitaryBaseChange.InertHeckeOperators.pG Z (UnitaryBaseChange.AdelicMatching.orb_inert hc)).comp UnitaryBaseChange.finAdelicUnitaryEquiv.symm.toMulEquiv.toMonoidHom

include hc in
theorem ne_orb {u : AutomorphyLiftingStatement.Pl k} (hu : u ≠ w) : u ∉ (UnitaryLift.orb w).1 := fun h =>
  hu (UnitaryBaseChange.AdelicMatching.inert_eq (UnitaryBaseChange.AdelicMatching.orb_inert hc) h (UnitaryBaseChange.AdelicMatching.mem_orb w))

theorem prG_iI_eq_one_of_ne (s : UnitaryLift.LocalOddUnitary n (UnitaryLift.orb w)) (u : AutomorphyLiftingStatement.Pl k) (hu : u ≠ w) : prG (UnitaryLift.cA k) u (iI Z hc s) = 1 := by
  show UnitaryBaseChange.prW u (UnitaryBaseChange.InertHeckeOperators.iG Z (UnitaryBaseChange.AdelicMatching.orb_inert hc) s).1 = 1
  rw [UnitaryBaseChange.InertHeckeOperators.coe_iG_eq_iH_inG]
  exact UnitaryBaseChange.InertHeckeOperators.prW_iH_eq_one Z _ _ (ne_orb hc hu)

theorem iI_mem_Gv (s : UnitaryLift.LocalOddUnitary n (UnitaryLift.orb w)) : iI Z hc s ∈ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w :=
  mem_Gv'.2 fun u hu _ => prG_iI_eq_one_of_ne Z hc s u hu

theorem inertProjection_inertInclusion (s : UnitaryLift.LocalOddUnitary n (UnitaryLift.orb w)) : pI Z hc (iI Z hc s) = s := by
  apply UnitaryBaseChange.InertHeckeOperators.inG_injective
  show UnitaryBaseChange.Fr.prI Z _ (UnitaryBaseChange.finAdelicUnitaryEquiv.symm (UnitaryBaseChange.finAdelicUnitaryEquiv (UnitaryBaseChange.InertHeckeOperators.iG Z (UnitaryBaseChange.AdelicMatching.orb_inert hc) s))).1 = _
  rw [ContinuousMulEquiv.symm_apply_apply, UnitaryBaseChange.InertHeckeOperators.coe_iG_eq_iH_inG, UnitaryBaseChange.InertHeckeOperators.prI_iH_eq_self]

theorem sup_in : Sup w (fun g => iI Z hc (pI Z hc g)) := by
  intro g u
  have hv := UnitaryBaseChange.AdelicMatching.orb_inert hc
  split_ifs with hu
  · have e : u = w := hu.elim id fun h => h.trans hc
    subst e
    obtain ⟨g', rfl⟩ := UnitaryBaseChange.finAdelicUnitaryEquiv.surjective g
    show UnitaryBaseChange.prW u (UnitaryBaseChange.InertHeckeOperators.iG Z hv (UnitaryBaseChange.InertHeckeOperators.pG Z hv (UnitaryBaseChange.finAdelicUnitaryEquiv.symm (UnitaryBaseChange.finAdelicUnitaryEquiv g')))).1 = UnitaryBaseChange.prW u g'.1
    rw [ContinuousMulEquiv.symm_apply_apply, UnitaryBaseChange.InertHeckeOperators.coe_iG_eq_iH_inG]
    refine UnitaryBaseChange.AdelicMatching.prW_eq_of_pr_eq Z (Z.nS hv) ?_ (UnitaryBaseChange.AdelicMatching.mem_orb u)
    exact UnitaryBaseChange.InertHeckeOperators.prI_iH_eq_self Z hv _
  · exact prG_iI_eq_one_of_ne Z hc _ u fun e => hu (.inl e)

theorem comm_in (s : UnitaryLift.LocalOddUnitary n (UnitaryLift.orb w)) (c : FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k)) (h : pI Z hc c = 1) :
    Commute (iI Z hc s) c := by
  have hv := UnitaryBaseChange.AdelicMatching.orb_inert hc
  obtain ⟨c', rfl⟩ := UnitaryBaseChange.finAdelicUnitaryEquiv.surjective c
  have hcI : UnitaryBaseChange.Fr.prI Z hv c'.1 = 1 := by
    have := congrArg UnitaryBaseChange.inG h
    change UnitaryBaseChange.Fr.prI Z hv (UnitaryBaseChange.finAdelicUnitaryEquiv.symm (UnitaryBaseChange.finAdelicUnitaryEquiv c')).1 = 1 at this
    rwa [ContinuousMulEquiv.symm_apply_apply] at this
  have : Commute (UnitaryBaseChange.InertHeckeOperators.iH Z hv (UnitaryBaseChange.inG s)) c'.1 :=
    UnitaryBaseChange.InertHeckeOperators.ext_at Z hv (by simp [hcI, UnitaryBaseChange.InertHeckeOperators.prI_iH_eq_self]) fun u hu => by simp [UnitaryBaseChange.InertHeckeOperators.prW_iH_eq_one Z hv _ hu]
  have h2 : Commute (UnitaryBaseChange.InertHeckeOperators.iG Z hv s) c' := Subtype.ext this.eq
  exact h2.map UnitaryBaseChange.finAdelicUnitaryEquiv.toMulEquiv.toMonoidHom

theorem plc_of_inert_place (H : FrameFacts F) (T₁ : Finset (AutomorphyLiftingStatement.Pl k)) (Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ) (hwT : w ∉ T₁) :
    IsLocalProductDecomposition (Jof F T₁ Q) ((F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w).comap (iI Z hc)) (iI Z hc) (pI Z hc) := by
  refine ⟨inertProjection_inertInclusion Z hc, comm_in Z hc, fun s hs => ?_, fun g hg => ?_⟩
  · refine (mem_Jof H).2 ⟨fun u => (H.mem_K _).1 hs.1 u, fun u hu => ?_⟩
    rw [prG_iI_eq_one_of_ne Z hc s u fun e => hwT (e ▸ hu)]
    exact one_mem _
  · refine ⟨(H.mem_K _).2 fun u => ?_, mem_Gv'.2 fun u hu _ => ?_⟩
    · have := sup_in Z hc g u
      simp only at this
      rw [this]
      split_ifs
      · exact ((mem_Jof H).1 hg).1 u
      · exact one_mem _
    · have := sup_in Z hc g u
      simp only at this
      rw [this, if_neg fun c => c.elim hu fun e => hu (e.trans hc)]

theorem iI_pI_of_mem_Gv (H : FrameFacts F) {g : FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k)} (hg : g ∈ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w) : iI Z hc (pI Z hc g) = g := by
  refine H.ext_unitaryComponent fun u => ?_
  have := sup_in Z hc g u
  simp only at this
  rw [this]
  split_ifs with hu
  · rfl
  · exact (mem_Gv'.1 hg u (fun e => hu (.inl e)) fun e => hu (.inl (e.trans hc))).symm

def Lin (H : FrameFacts F) (T₁ : Finset (AutomorphyLiftingStatement.Pl k)) (Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ) (hwT : w ∉ T₁)
    {κ : Type} [Fintype κ] [DecidableEq κ] (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → κ → ℂ))
    (hinv : ∀ g, ∀ f ∈ π, act UnitaryBaseChange.t1 g f ∈ π) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k B)) (Φ : M.Y →ₗ[ℂ] (UnitaryBaseChange.DefiniteUnitaryForms₃.GG k B → κ → ℂ))
    (rz : UnitaryBaseChange.DefiniteUnitaryForms₃.IsFormRealisation M Φ) (σ : Rp (UnitaryLift.LocalOddUnitary n (UnitaryLift.orb w))) (hl : UnitaryBaseChange.IsInertLocalComponent Z M (π.comap Φ) (UnitaryBaseChange.AdelicMatching.orb_inert hc) σ)
    (sch : IsSchurIrreducible σ) (fd : FiniteDimensional ℂ (UnitaryBaseChange.fx σ ((F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w).comap (iI Z hc)))) :
    LocalComponentDatum (RightTranslationRepresentation₃ π hinv) (Jof F T₁ Q) where
  Γ := UnitaryLift.LocalOddUnitary n (UnitaryLift.orb w)
  σ := σ
  i := iI Z hc
  p := pI Z hc
  Jv := (F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w).comap (iI Z hc)
  placeCondition₂ := plc_of_inert_place Z hc H T₁ Q hwT
  sch := sch
  fd := fd
  j := (Φ ∘ₗ hl.2.2.choose).codRestrict π fun y => hl.2.2.choose_spec.2.1 y
  hj := fun s y => Subtype.ext (by
    have hv := UnitaryBaseChange.AdelicMatching.orb_inert hc
    have := hl.2.2.choose_spec.2.2 (UnitaryBaseChange.InertHeckeOperators.iG Z hv s) s
      (fun u hu => by rw [UnitaryBaseChange.InertHeckeOperators.coe_iG_eq_iH_inG]; exact UnitaryBaseChange.InertHeckeOperators.prW_iH_eq_one Z hv _ hu) (by rw [UnitaryBaseChange.InertHeckeOperators.coe_iG_eq_iH_inG, UnitaryBaseChange.InertHeckeOperators.prI_iH_eq_self]) y
    have h2 : Φ (hl.2.2.choose (σ.π s y)) = act UnitaryBaseChange.t1 (iI Z hc s) (Φ (hl.2.2.choose y)) := by
      rw [this]; exact rz.eqv _ _
    exact h2)
  j0 := fun e => hl.2.2.choose_spec.1 (LinearMap.ext fun y => rz.inj (by
    have := congrArg Subtype.val (LinearMap.congr_fun e y)
    simp only [LinearMap.zero_apply, map_zero]
    exact this))

theorem fin_in (H : FrameFacts F) (unr : UnitaryLift.Unr k) (hn : 1 ≤ n)
    (hH : Hyp B (2 * n + 1) (UnitaryLift.cA k) w (F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w))
    (hz : Hyp B (2 * n + 1) (UnitaryLift.cA k) w (UnitaryBaseChange.DefiniteUnitaryForms₃.FrameHyperspecialSubgroup Z (UnitaryBaseChange.AdelicMatching.orb_inert hc)))
    (σ : Rp (UnitaryLift.LocalOddUnitary n (UnitaryLift.orb w))) (sm : SymplecticTransfer.Smooth σ.π) (ir : SymplecticTransfer.Irred σ.π) (ad : SymplecticTransfer.Admis σ.π) :
    FiniteDimensional ℂ (UnitaryBaseChange.fx σ ((F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w).comap (iI Z hc))) ∧
      (UnitaryBaseChange.fx σ ((F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w).comap (iI Z hc)) ≠ ⊥ →
        Module.finrank ℂ (UnitaryBaseChange.fx σ ((F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w).comap (iI Z hc))) = 1) := by
  have hv := UnitaryBaseChange.AdelicMatching.orb_inert hc
  obtain ⟨g₀, hg₀, hrel⟩ := UnitaryBaseChange.DefiniteUnitaryForms₃.hyp_conj (UnitaryLift.cA k) hc ⟨n, rfl⟩ (unr w hc) hH hz
  set x' := pI Z hc g₀
  have ix : iI Z hc x' = g₀ := iI_pI_of_mem_Gv Z hc H hg₀
  set Jv := (F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w).comap (iI Z hc)
  have mp : ∀ y ∈ UnitaryBaseChange.fx σ Jv, σ.π x' y ∈ UnitaryBaseChange.fx σ (UnitaryLift.OddUnitaryIntegralPoints n (UnitaryLift.orb w)) := fun y hy => mem_fx_iff₂.2 fun t ht => by
    have h1 : x'⁻¹ * t * x' ∈ Jv := by
      show iI Z hc (x'⁻¹ * t * x') ∈ F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w
      rw [map_mul, map_mul, map_inv, ix]
      exact (hrel _).1 ⟨t, ht, rfl⟩
    have := mem_fx_iff₂.1 hy _ h1
    have e : t * x' = x' * (x'⁻¹ * t * x') := by group
    calc σ.π t (σ.π x' y) = σ.π (t * x') y := by rw [map_mul]; rfl
      _ = σ.π (x' * (x'⁻¹ * t * x')) y := by rw [e]
      _ = σ.π x' (σ.π (x'⁻¹ * t * x') y) := by rw [map_mul]; rfl
      _ = σ.π x' y := by rw [this]
  let T : UnitaryBaseChange.fx σ Jv →ₗ[ℂ] UnitaryBaseChange.fx σ (UnitaryLift.OddUnitaryIntegralPoints n (UnitaryLift.orb w)) :=
    { toFun := fun y => ⟨σ.π x' y, mp y y.2⟩
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      map_smul' := fun c a => Subtype.ext (map_smul _ _ _) }
  have Ti : Function.Injective T := fun a b e => by
    have h : σ.π x'⁻¹ (σ.π x' a.1) = σ.π x'⁻¹ (σ.π x' b.1) := congrArg (fun z : UnitaryBaseChange.fx σ (UnitaryLift.OddUnitaryIntegralPoints n (UnitaryLift.orb w)) => σ.π x'⁻¹ z.1) e
    have k : ∀ z, σ.π x'⁻¹ (σ.π x' z) = z := fun z => by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [k, k] at h
    exact Subtype.ext h
  have KG := (UnitaryBaseChange.kg k n (UnitaryLift.orb w) unr hv hn σ sm ir ad).1
  by_cases fx : AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n (UnitaryLift.orb w))
  · have e1 := (KG fx).1
    have : FiniteDimensional ℂ (UnitaryBaseChange.fx σ (UnitaryLift.OddUnitaryIntegralPoints n (UnitaryLift.orb w))) := Module.finite_of_finrank_eq_succ e1
    have fd : FiniteDimensional ℂ (UnitaryBaseChange.fx σ Jv) := Module.Finite.of_injective T Ti
    refine ⟨fd, fun ne => le_antisymm ?_ ?_⟩
    · exact e1 ▸ LinearMap.finrank_le_finrank_of_injective Ti
    · exact Nat.one_le_iff_ne_zero.2 fun h => ne (Submodule.finrank_eq_zero.1 h)
  · have bot : UnitaryBaseChange.fx σ Jv = ⊥ := eq_bot_iff.2 fun y hy => by
      by_contra y0
      refine fx ⟨σ.π x' y, fun e => y0 ?_, fun t ht => mem_fx_iff₂.1 (mp y hy) t ht⟩
      have := congrArg (σ.π x'⁻¹) e
      rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at this
    rw [bot]
    exact ⟨inferInstance, fun h => (h rfl).elim⟩

end inert
end ArtinGaloisProofs.UnitaryFormDimension
