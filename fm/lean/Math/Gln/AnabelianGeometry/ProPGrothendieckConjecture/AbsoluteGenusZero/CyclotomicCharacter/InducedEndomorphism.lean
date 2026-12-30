import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.TorsionFreeMaps
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.VanishingAtLevelZero
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.TorsionBasis
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.IndependenceTransfer
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.SaturationTransfer
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.MatrixRingMap
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.LiftUniqueness

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis)
theorem q3_tr {l : ℕ} [Fact l.Prime] {U Z E : Type} [AddCommGroup U] [Module ℚ_[l] U] [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup E] [Module ℚ_[l] E]
    (L : AddSubgroup (Z →ₗ[ℚ_[l]] E)) (ι : U →ₗ[ℚ_[l]] Z) (hid : PadicSections.G.LocalCurveModels.PreservesLinearIndependence l L) (h : ∀ j ∈ Submodule.span ℚ_[l] (L : Set (Z →ₗ[ℚ_[l]] E)), j ∘ₗ ι = 0 → j = 0) :
    IndependenceExtendsToPadics (Submodule.span (RationalSubfieldOfPadics l) (AddSubgroup.closure {x | ∃ j ∈ L, x = j ∘ₗ ι} : Set (U →ₗ[ℚ_[l]] E))) :=
  idp_span_of_linearIndependent _ (linearIndependence_image_of_ker_eq_on_span L (LinearMap.lcomp ℚ_[l] E ι) LinearMap.id hid (fun _ hj => hj) fun j hj => ⟨h j hj, fun e => by rw [show j = 0 from e, map_zero]⟩)
theorem exists_unit_of_mul_eq_one_both {R : Type} [Monoid R] {A A' : R} (h : A * A' = 1) (h' : A' * A = 1) : ∃ w : Rˣ, w.1 = A ∧ (w⁻¹).1 = A' := ⟨⟨A, A', h, h'⟩, rfl, rfl⟩
theorem induced_endomorphism_comp_relations {l : ℕ} [Fact l.Prime] {U Z E : Type} [AddCommGroup U] [Module ℚ_[l] U] [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup E] [Module ℚ_[l] E]
    {ι : U →ₗ[ℚ_[l]] Z} {x : U →ₗ[ℚ_[l]] E} {j : Z →ₗ[ℚ_[l]] E} {N : ℤ} (e : N • x = j ∘ₗ ι) (A : End ℚ_[l] E) : N • (A ∘ₗ x) = (A ∘ₗ j) ∘ₗ ι ∧
    ∀ (g : End ℚ_[l] U) (s : End ℚ_[l] Z), ι ∘ₗ g = s ∘ₗ ι → (N ≠ 0 → j ∘ₗ s = A ∘ₗ j → x ∘ₗ g = A ∘ₗ x) ∧ ∀ N' : ℤ, (N' * N) • (A ∘ₗ x ∘ₗ g) = (N' • (A ∘ₗ j ∘ₗ s)) ∘ₗ ι := by
  refine ⟨by rw [LinearMap.comp_assoc, ← e, LinearMap.comp_smul], fun g s h => ⟨fun n h' => linearMap_eq_of_zsmul_eq n ?_, fun N' => ?_⟩⟩
  · rw [← LinearMap.smul_comp, ← LinearMap.comp_smul, e, LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, h', LinearMap.comp_assoc]
  · rw [mul_smul, ← LinearMap.comp_smul, ← LinearMap.smul_comp N x, e, LinearMap.smul_comp, LinearMap.comp_assoc, h]
    rfl
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F}
  {k : FinitePadicSubfield l} {Λ : Lw b a ε k} {M : GaussModel b F} (c : Lc τ T Λ M)
theorem q3_mem (x : c.U →ₗ[ℚ_[l]] Λ.E.toSv.Z) : x ∈ c.lat ↔ ∃ N : ℤ, N ≠ 0 ∧ ∃ j ∈ InducedHomLattice c.X Λ.E, N • x = j ∘ₗ c.ι := by
  have key : ∀ (U Z E : Type) [AddCommGroup U] [Module ℚ_[l] U] [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup E] [Module ℚ_[l] E]
      (L : AddSubgroup (Z →ₗ[ℚ_[l]] E)) (ι : U →ₗ[ℚ_[l]] Z) (x : U →ₗ[ℚ_[l]] E),
      x ∈ Submodule.span (RationalSubfieldOfPadics l) (AddSubgroup.closure {x | ∃ j ∈ L, x = j ∘ₗ ι} : Set (U →ₗ[ℚ_[l]] E)) ↔ ∃ N : ℤ, N ≠ 0 ∧ ∃ j ∈ L, N • x = j ∘ₗ ι := by
    clear x
    intro U Z E _ _ _ _ _ _ L ι x
    refine (q3_sat _ x).trans (exists_congr fun N => and_congr_right fun _ => ⟨fun h => ?_, fun h => AddSubgroup.subset_closure h⟩)
    generalize N • x = y at h
    induction h using AddSubgroup.closure_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, zero_mem _, (LinearMap.zero_comp _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨j, m, rfl⟩ := hx
      obtain ⟨j', m', rfl⟩ := hy
      exact ⟨j + j', add_mem m m', (LinearMap.add_comp _ _ _).symm⟩
    | neg x _ hx =>
      obtain ⟨j, m, rfl⟩ := hx
      exact ⟨-j, neg_mem m, (LinearMap.neg_comp _ _).symm⟩
  exact @key c.U c.S.Z Λ.E.toSv.Z _ _ _ c.S.md _ Λ.E.toSv.md (InducedHomLattice c.X Λ.E) c.ι x
theorem q3_in {u : Fin T.w → ℚ_[l]} {z : c.S.Z} (h : c.X.PicardSequenceMapsTo (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) z) : ∃ m : u ∈ c.U, c.ι ⟨u, m⟩ = z :=
  have m := (c.ok.1 u).2 fun n => (h n).1
  ⟨m, eq_of_sequence_lift c.X (c.ok.2.1 ⟨u, m⟩) h⟩
theorem q3_res (φ : Pic Ω F →+ Pic Ω F) (s : End ℚ_[l] c.S.Z) (h : ∀ y z, c.X.PicardSequenceMapsTo y z → c.X.PicardSequenceMapsTo (φ ∘ y) (s z)) :
    ∃ g : End ℚ_[l] c.U, (∀ v, (g v).1 = mq T φ v) ∧ c.ι ∘ₗ g = s ∘ₗ c.ι := by
  have e : ∀ v : c.U, ∃ m : mq T φ v ∈ c.U, c.ι ⟨_, m⟩ = s (c.ι v) := fun v => q3_in c (by
    have := h _ _ (c.ok.2.1 v)
    have e : (φ ∘ fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1)) = fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • mq T φ v) := funext fun n => by
      rw [Function.comp_apply, PadicSections.G.EquivariantMatrixRingMap.spec, map_smul]
    rwa [e] at this)
  exact ⟨(mq T φ).restrict fun v hv => (e ⟨v, hv⟩).1, fun _ => rfl, LinearMap.ext fun v => (e v).2⟩
theorem q3_inj (j : CoverHom Λ.E c.S) (hj : j ∈ Submodule.span ℚ_[l] (InducedHomLattice c.X Λ.E : Set (CoverHom Λ.E c.S))) (h : j ∘ₗ c.ι = 0) : j = 0 := by
  have key : ∀ (U Z E : Type) [AddCommMonoid U] [Module ℚ_[l] U] [AddCommMonoid Z] [Module ℚ_[l] Z] [AddCommMonoid E] [Module ℚ_[l] E]
      (j : Z →ₗ[ℚ_[l]] E) (ι : U →ₗ[ℚ_[l]] Z) (u : U) (z : Z), j ∘ₗ ι = 0 → ι u = z → j z = 0 :=
    fun _ _ _ _ _ _ _ _ _ j _ u _ h e => (congrArg j e.symm).trans (LinearMap.congr_fun h u)
  have n : FieldPairCondition k k := ⟨le_rfl, fun σ g x => ⟨fun m => by rwa [σ.injective (g.2 _ m)] at m, fun m => by rwa [g.2 _ m]⟩⟩
  refine eq_zero_of_mem_span_of_level_zero Pf.hU4 Pf.hK1 Pf.hY0 Pf.hU0 Λ.E Λ.Y c.X (k₀ := k) ⟨c.X.pl.1.1, n, fun σ g => (c.X.pl.1.2 σ g).1, c.ok.2.2⟩ j hj fun z hz => ?_
  refine Exists.elim (exists_torsionBasis_of_level_zero Pf.hD2 c.X T z hz) fun u hu => Exists.elim (q3_in c hu) fun m e => ?_
  exact @key c.U c.S.Z Λ.E.toSv.Z _ _ _ c.S.md _ Λ.E.toSv.md j c.ι _ z h e
set_option maxHeartbeats 800000 in
theorem q3_u4 : PadicSections.G.LocalCurveModels.PreservesLinearIndependence l (InducedHomLattice c.X Λ.E) ∧ ∀ j ∈ InducedHomLattice c.X Λ.E, (∀ q, Λ.Y.I q ∘ₗ j ∈ InducedHomLattice c.X Λ.E) ∧ ∀ σ, IsIsometryFixingField k σ → j ∘ₗ c.S.V.g σ = Λ.E.V.g σ ∘ₗ j := by
  refine Exists.elim c.ok.2.2.2 fun n h => Exists.elim h fun u h => Exists.elim h fun u' h => Exists.elim h fun N bl => ?_
  refine Exists.elim (Pf.hU4 l Λ.f c.r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ c.S c.X n u u' N bl) fun _ h => Exists.elim h fun _ h =>
    Exists.elim h fun _ h => Exists.elim h fun _ h => Exists.elim h fun _ h => ?_
  exact ⟨h.2.2.1, fun j m => ⟨(h.2.2.2 j m).2.1, (h.2.2.2 j m).2.2.1⟩⟩
theorem q3_p1 : IndependenceExtendsToPadics c.lat := q3_tr (InducedHomLattice c.X Λ.E) c.ι (q3_u4 c).1 (q3_inj c)
theorem q3_p2 : ∀ x ∈ c.lat, ∀ i, Λ.Y.I i ∘ₗ x ∈ c.lat := fun x hx i => by
  refine Exists.elim ((q3_mem c x).1 hx) fun N h => Exists.elim h.2 fun j h' => ?_
  exact (q3_mem c _).2 ⟨N, h.1, _, ((q3_u4 c).2 j h'.1).1 i, (induced_endomorphism_comp_relations h'.2 _).1⟩
theorem q3_p3 (σ : Au l) (gk : IsIsometryFixingField k σ) : ∃ g : End ℚ_[l] c.U, (∀ v, (g v).1 = ms T (τ σ) v) ∧ ∀ j ∈ c.lat, j ∘ₗ g = Λ.E.V.g σ ∘ₗ j := by
  refine Exists.elim (q3_res c _ _ fun y z => (Pf.hK1 l Λ.f c.r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ c.S c.X c.ok.2.2.1).1 σ y z gk) fun g hg => ?_
  refine ⟨g, hg.1, fun x hx => ?_⟩
  refine Exists.elim ((q3_mem c x).1 hx) fun N h => Exists.elim h.2 fun j h' => ?_
  exact ((induced_endomorphism_comp_relations h'.2 _).2 g _ hg.2).1 h.1 (((q3_u4 c).2 j h'.1).2 σ gk)
end
end ProPGrothendieck.AbsoluteGenusZero.N
