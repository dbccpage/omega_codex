import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalTypes.CommonSubrepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.TwistedTensorAction
set_option autoImplicit false
open scoped Matrix Classical
open NumberField

noncomputable section
namespace ArtinGaloisProofs.TypeAtPrimesAbove

theorem slice {τT M : Type} [Fintype τT] [DecidableEq τT] {dd : τT → ℕ} [AddCommGroup M] [Module ℂ M]
    (ψ : ((∀ s, Fin (dd s)) → ℂ) →ₗ[ℂ] M) (hψ : ψ ≠ 0) (t : τT) :
    ∃ j : (Fin (dd t) → ℂ) →ₗ[ℂ] M, j ≠ 0 ∧ (∀ y, j y ∈ LinearMap.range ψ) ∧
      ∀ (A : M →ₗ[ℂ] M) (τ : ∀ s, Matrix (Fin (dd s)) (Fin (dd s)) ℂ), (∀ s, s ≠ t → τ s = 1) →
        (∀ x, A (ψ x) = ψ (Matrix.of (fun a b => ∏ s, τ s (a s) (b s)) *ᵥ x)) →
        ∀ y, j (τ t *ᵥ y) = A (j y) := by
  obtain ⟨i0, hi0⟩ := ex_single ψ hψ
  let u : (∀ s, Fin (dd s)) → M := fun i => ψ (Pi.single i 1)
  refine ⟨TameTaylorWilesSystems.UnitaryDatumConstruction₂.tupleSlice u i0 t, TameTaylorWilesSystems.UnitaryDatumConstruction₂.tupleSlice_ne_zero hi0 t,
    fun y => TameTaylorWilesSystems.UnitaryDatumConstruction₂.tupleSlice_mem (π := LinearMap.range ψ) (fun i => ⟨_, rfl⟩) i0 t y, fun A τ h1 hA y => ?_⟩
  refine TameTaylorWilesSystems.UnitaryDatumConstruction₂.tupleSlice_mulVec (Γ := Unit) (fun _ => A) () t τ h1 u i0 (fun i => ?_) y
  show A (ψ (Pi.single i 1)) = _
  rw [hA, sum_single ψ]
  refine Finset.sum_congr rfl fun i' _ => ?_
  congr 1
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem exQ {E : Type} [Field E] [NumberField E] [IsCMField E] (S : Finset (AutomorphyLiftingStatement.Pl E))
    (hs : ∀ w ∈ S, AutomorphyLiftingStatement.conjPlace E w ≠ w ∧ AutomorphyLiftingStatement.conjPlace E w ∈ S) :
    ∃ Q : Finset (AutomorphyLiftingStatement.Pl E), Q ⊆ S ∧ (∀ w ∈ Q, AutomorphyLiftingStatement.conjPlace E w ∉ Q) ∧ ∀ w ∈ S, w ∉ Q → AutomorphyLiftingStatement.conjPlace E w ∈ Q := by
  have := @WellOrderingRel.isWellOrder (AutomorphyLiftingStatement.Pl E)
  refine ⟨S.filter fun w => WellOrderingRel w (AutomorphyLiftingStatement.conjPlace E w), Finset.filter_subset _ _,
    fun w hw hw' => ?_, fun w hw hn => ?_⟩
  · rw [Finset.mem_filter] at hw hw'
    rw [AutomorphyLiftingStatement.cPl_cPl] at hw'
    exact asymm hw.2 hw'.2
  · rw [Finset.mem_filter] at hn ⊢
    refine ⟨(hs w hw).2, ?_⟩
    rw [AutomorphyLiftingStatement.cPl_cPl]
    rcases trichotomous_of WellOrderingRel w (AutomorphyLiftingStatement.conjPlace E w) with h | h | h
    · exact absurd ⟨hw, h⟩ hn
    · exact absurd h.symm (hs w hw).1
    · exact h

section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)} {F : DefiniteUnitaryGroup.Frame N B C S}

omit [FiniteDimensional E B] in
theorem localGroup_conjugatePlace (w : AutomorphyLiftingStatement.Pl E) : DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C (AutomorphyLiftingStatement.conjPlace E w) = DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w := by
  ext g
  simp only [DefiniteUnitaryGroup.mem_Gv', AutomorphyLiftingStatement.cPl_cPl]
  exact ⟨fun h u h1 h2 => h u h2 h1, fun h u h1 h2 => h u h2 h1⟩

theorem ex_loc (FF : DefiniteUnitaryGroup.FrameFacts F) {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C} (hu : u ∈ F.K) (w : AutomorphyLiftingStatement.Pl E) :
    ∃ a ∈ (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)), DefiniteUnitaryGroup.prG C w a = DefiniteUnitaryGroup.prG C w u := by
  obtain ⟨a, h1, h2⟩ := FF.dec ({w, AutomorphyLiftingStatement.conjPlace E w} : Set (AutomorphyLiftingStatement.Pl E)) (by
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inr rfl
    · rw [Set.mem_singleton_iff] at hx
      subst hx; left; rw [AutomorphyLiftingStatement.cPl_cPl]) u
  refine ⟨a, ⟨(FF.mem_K a).2 fun w' => ?_, DefiniteUnitaryGroup.mem_Gv'.2 fun w' e1 e2 => h2 w' ?_⟩, h1 w (Or.inl rfl)⟩
  · by_cases h : w' ∈ ({w, AutomorphyLiftingStatement.conjPlace E w} : Set (AutomorphyLiftingStatement.Pl E))
    · rw [h1 w' h]; exact (FF.mem_K u).1 hu w'
    · rw [h2 w' h, Units.val_one]; exact (F.O w').one_mem
  · rintro (e | e)
    · exact e1 e
    · exact e2 e

theorem j_inj (FF : DefiniteUnitaryGroup.FrameFacts F) {w : AutomorphyLiftingStatement.Pl E} (hc : AutomorphyLiftingStatement.conjPlace E w ≠ w) {d : ℕ}
    {r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ} (hr : WeilDeligneTheory.Irred r) {M : Type} [AddCommGroup M] [Module ℂ M]
    (A : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → M →ₗ[ℂ] M) (j : (Fin d → ℂ) →ₗ[ℂ] M) (hj : j ≠ 0)
    (he : ∀ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w, ∀ y, j (r (DefiniteUnitaryGroup.prG C w g) *ᵥ y) = A g (j y)) : Function.Injective j := by
  obtain ⟨ι, -, hιr, hι, -⟩ := FF.iota w hc
  have hm : ∀ x, ι x ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w := fun x => by rw [← hιr]; exact ⟨x, rfl⟩
  rcases hr.2 (LinearMap.ker j) (fun x y hy => by
    have := he _ (hm x) y
    rw [hι x] at this
    rw [LinearMap.mem_ker, this, LinearMap.mem_ker.1 hy, map_zero]) with e | e
  · exact LinearMap.ker_eq_bot.1 e
  · exact absurd (LinearMap.ker_eq_top.1 e) hj

theorem fixedVector_of_spherical_split (FF : DefiniteUnitaryGroup.FrameFacts F) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)} {w : AutomorphyLiftingStatement.Pl E} (hw : w ∉ S) (hc : AutomorphyLiftingStatement.conjPlace E w ≠ w)
    {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} (hcomp : DefiniteUnitaryGroup.Comp UnitaryBaseChange.t1 π (F.ψ w hw) σ) (hs : σ.Sph) :
    DefiniteUnitaryGroup.HasNonzeroFixedVector UnitaryBaseChange.t1 π (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)) := by
  obtain ⟨hg, φ, φ0, h1, h2⟩ := hcomp
  have hinj : Function.Injective φ := by
    rcases hg.2.2 (LinearMap.ker φ) (fun k y hy => by
      obtain ⟨b, hb, rfl⟩ := DefiniteUnitaryGroup.exists_mem_Gv_iw_eq FF hc (F.ψ w hw) k
      rw [LinearMap.mem_ker, h2 b hb, LinearMap.mem_ker.1 hy, map_zero]) with e' | e'
    · exact LinearMap.ker_eq_bot.1 e'
    · exact absurd (LinearMap.ker_eq_top.1 e') φ0
  obtain ⟨y, y0, hy⟩ := hs
  have key : ∀ g ∈ F.K, ∀ i j, Valued.v ((DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) g).val i j) ≤ 1 := fun g hg i j => by
    have := (FF.mem_K g).1 hg w
    rw [← SetLike.mem_coe, F.O_spl w hw] at this
    exact this i j
  refine ⟨φ y, h1 y, fun e => y0 (hinj (e.trans (map_zero φ).symm)), fun u hu => ?_⟩
  have hK : DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := by
    refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => by simpa using key u hu.1 i j, fun i j => ?_⟩
    simpa using key _ (F.K.inv_mem hu.1) i j
  rw [← h2 u hu.2, hy _ hK]

theorem hcomm (FF : DefiniteUnitaryGroup.FrameFacts F) {w : AutomorphyLiftingStatement.Pl E} (ι : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)
    (hι : ∀ x, DefiniteUnitaryGroup.prG C w (ι x) = x) (hιr : ι.range = DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w) {κ : Type} [Fintype κ] [DecidableEq κ]
    (g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) {k : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C} (hk : k ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w) (x : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ) :
    DefiniteUnitaryGroup.act (UnitaryBaseChange.t1 (κ := κ)) (TameTaylorWilesSystems.UnitaryFormsExistence.hmH FF ι hι hιr g) (DefiniteUnitaryGroup.act UnitaryBaseChange.t1 k x) =
      DefiniteUnitaryGroup.act UnitaryBaseChange.t1 k (DefiniteUnitaryGroup.act UnitaryBaseChange.t1 (TameTaylorWilesSystems.UnitaryFormsExistence.hmH FF ι hι hιr g) x) := by
  obtain ⟨z, hz⟩ : k ∈ ι.range := hιr ▸ hk
  have c := TameTaylorWilesSystems.UnitaryFormsExistence.awayPart_mul_comm FF ι hι hιr g z
  have a1 : TameTaylorWilesSystems.UnitaryFormsExistence.hmH FF ι hι hιr g = (ι (DefiniteUnitaryGroup.prG C w g))⁻¹ * g := rfl
  rw [← a1] at c
  rw [← hz, ← Module.End.mul_apply, ← map_mul, c, map_mul]
  rfl

end
end ArtinGaloisProofs.TypeAtPrimesAbove
