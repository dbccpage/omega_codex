import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.Dimension
set_option autoImplicit false
open Matrix CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.cmpin
open ArtinGalois.Fam
open DworkFamily.St (Ql)
section fin
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) {n : ℕ}
  {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ} {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K}
  (o : LevelOperatorChoice W0 f cc πU) (i : ℕ) (g : (Fin (C.rk n i) → Ql B.p) →ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i)

theorem g_pow (hint : ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), ∀ x ∈ baseChangedCycles C n (chS f) i,
      g (((C.opT n (T D c n w (j.val + 1)) i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (g x))
    (w : PlaceOutsideLevel D n) (j : Fin D.N) (k : ℕ) (x : Fin (C.rk n i) → Ql B.p) (hx : x ∈ baseChangedCycles C n (chS f) i) :
    ShiftedHeckePowMatrix C f i (T D c n w (j.val + 1)) k *ᵥ x ∈ baseChangedCycles C n (chS f) i ∧
    g (ShiftedHeckePowMatrix C f i (T D c n w (j.val + 1)) k *ᵥ x) =
      ((cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) - f (T D c n w (j.val + 1)) • 1) ^ k) (g x) := by
  induction k with
  | zero => simp [hx]
  | succ k ih =>
    obtain ⟨hm, he⟩ := ih
    have e1 : ShiftedHeckePowMatrix C f i (T D c n w (j.val + 1)) (k + 1) *ᵥ x =
        (C.opT n (T D c n w (j.val + 1)) i).map (chS f) *ᵥ (ShiftedHeckePowMatrix C f i (T D c n w (j.val + 1)) k *ᵥ x) -
          f (T D c n w (j.val + 1)) • (ShiftedHeckePowMatrix C f i (T D c n w (j.val + 1)) k *ᵥ x) := by
      rw [ShiftedHeckePowMatrix, pow_succ', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    refine ⟨?_, ?_⟩
    · rw [e1]; exact Submodule.sub_mem _ (cyc_inv C f _ hm) (Submodule.smul_mem _ _ hm)
    · rw [e1, map_sub, map_smul, hint w j _ hm, he, pow_succ', Module.End.mul_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, Module.End.one_apply]

theorem map_g_eq (hker : ∀ x ∈ baseChangedCycles C n (chS f) i, g x = 0 ↔ x ∈ baseChangedBoundaries C n (chS f) i)
    (hrange : (baseChangedCycles C n (chS f) i).map g = P3 o i)
    (hint : ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), ∀ x ∈ baseChangedCycles C n (chS f) i,
      g (((C.opT n (T D c n w (j.val + 1)) i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (g x)) :
    (GeneralisedEigenCycles C f i).map g = UnitPartEigenspace o i := by
  rw [fixedPart_eq_inf_maxGenEigenspace]
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_generalisedCycles_iff_generators] at hx
    obtain ⟨hxc, hxe⟩ := hx
    refine Submodule.mem_inf.2 ⟨by rw [← hrange]; exact ⟨x, hxc, rfl⟩, ?_⟩
    simp only [Submodule.mem_iInf]
    intro w j
    obtain ⟨k, hk⟩ := hxe w j
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨k, ?_⟩
    obtain ⟨hm, he⟩ := g_pow C o i g hint w j k x hxc
    rw [← he]; exact (hker _ hm).2 hk
  · intro y hy
    obtain ⟨hy3, hyT⟩ := Submodule.mem_inf.1 hy
    rw [← hrange] at hy3
    obtain ⟨x, hxc, rfl⟩ := hy3
    refine ⟨x, (mem_generalisedCycles_iff_generators C f i).2 ⟨hxc, fun w j => ?_⟩, rfl⟩
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hyT w) j
    rw [Module.End.mem_maxGenEigenspace] at this
    obtain ⟨k, hk⟩ := this
    obtain ⟨hm, he⟩ := g_pow C o i g hint w j k x hxc
    exact ⟨k, (hker _ hm).1 (he.trans hk)⟩

theorem finrank_eq (hker : ∀ x ∈ baseChangedCycles C n (chS f) i, g x = 0 ↔ x ∈ baseChangedBoundaries C n (chS f) i) :
    Module.finrank (Ql B.p) (GeneralisedEigenCycles C f i) - Module.finrank (Ql B.p) (baseChangedBoundaries C n (chS f) i) =
      Module.finrank (Ql B.p) ((GeneralisedEigenCycles C f i).map g) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (g.domRestrict (GeneralisedEigenCycles C f i))
  rw [LinearMap.range_domRestrict] at h1
  have hk : LinearMap.ker (g.domRestrict (GeneralisedEigenCycles C f i)) = (baseChangedBoundaries C n (chS f) i).comap (GeneralisedEigenCycles C f i).subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap, Submodule.subtype_apply]
    obtain ⟨y, _, rfl⟩ := hx
    exact hker _ y.2
  rw [hk, (Submodule.comapSubtypeEquivOfLe (baseChangedBoundaries_le_Gp C f i)).finrank_eq] at h1
  omega
end fin

theorem cmpIn_of_cmpQ : FibreComparisonAtFiniteOrderPoint → CmpIn := by
  intro hQ B D c W0 C hN hS hSp n χ f φ h1 h2 h3 h4 h5 h6
  obtain ⟨πU, hπ, c0, hc⟩ := hQ B D c W0 C hN hS hSp n χ f φ h1 h2 h3 h4 h5 h6
  refine ⟨πU, hπ, c0, fun cc hcc o i hi => ?_⟩
  obtain ⟨g, hker, hrange, hint⟩ := hc cc hcc o i hi
  rw [dimH2_eq_finrank_sub_finrank_boundaries, ← map_g_eq C o i g hker hrange hint, finrank_eq C i g hker]
end ArtinGaloisProofs.cmpin
