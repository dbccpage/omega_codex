import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels Pf
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor Val)
open scoped Classical
theorem q0_lat {l : ℕ} [Fact l.Prime] {U Z E : Type} [AddCommGroup U] [Module ℚ_[l] U] [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup E] [Module ℚ_[l] E]
    (A : AddSubgroup (Z →ₗ[ℚ_[l]] E)) (ι : U →ₗ[ℚ_[l]] Z) (g : Module.End ℚ_[l] U) (h : ∀ j ∈ A, ∃ j' ∈ A, ∃ N ≠ (0 : ℤ), ∀ v, j' (ι v) = N • j (ι (g v)))
    (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)) (e : L = Submodule.span _ (AddSubgroup.closure {j | ∃ j' ∈ A, j = j' ∘ₗ ι} : AddSubgroup (U →ₗ[ℚ_[l]] E))) : ∀ j ∈ L, j ∘ₗ g ∈ L := by
  intro j o
  rw [e] at o
  induction o using Submodule.span_induction with
  | mem j o =>
    induction o using AddSubgroup.closure_induction with
    | mem j o =>
      obtain ⟨j, o, rfl⟩ := o
      obtain ⟨j', o', N, n, r⟩ := h j o
      rw [← L.smul_mem_iff (Int.cast_ne_zero.2 n : (N : RationalSubfieldOfPadics l) ≠ 0), Int.cast_smul_eq_zsmul, show N • (j ∘ₗ ι) ∘ₗ g = j' ∘ₗ ι from LinearMap.ext fun v => (r v).symm, e]
      exact Submodule.subset_span (AddSubgroup.subset_closure ⟨j', o', rfl⟩)
    | zero => exact zero_mem L
    | add x y _ _ a b => exact add_mem a b
    | neg x _ a => exact neg_mem a
  | zero => exact zero_mem L
  | add x y _ _ a b => exact add_mem a b
  | smul c x _ a => exact L.smul_mem c a
theorem q0_pol {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (k : FinitePadicSubfield l) (M : GaussModel b F) {T : Set M.SpecialFibrePlace} (hT : T.Finite) :
    ∃ T₁ : Set M.SpecialFibrePlace, T₁.Finite ∧ ∀ T' : Set M.SpecialFibrePlace, T'.Finite → Disjoint T₁ T' → ∃ m : Polynomial b.O, m.Monic ∧ 0 < m.natDegree ∧ (∀ n, b.j (m.coeff n : Ω) ∈ k.1) ∧
      (∀ w ∈ T, M.red w.1 (m.eval₂ (PadicSections.G.ArtinSchreierPicard.up b.O) M.t)⁻¹ ∈ w.2.1) ∧ ∀ w ∈ T', M.red w.1 (m.eval₂ (PadicSections.G.ArtinSchreierPicard.up b.O) M.t)⁻¹ ∉ w.2.1 := by
  have hE := specialFibreParamValues_holds hM2 l Ω κ F b M
  choose! v hv using fun w : M.SpecialFibrePlace => (hE Polynomial.X Polynomial.monic_X (by simp) w).1
  have := k.2
  have hF := fun A (a : A.Finite) => monicKillingOffResidueConjugates_holds l Ω κ b k A (v '' T) ((hM0 l Ω F).2 κ b).2.1
    (fun c o => (b.ok.2.2.2 c).2 (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨c, o⟩ : k.1)))) a (hT.image v)
  refine ⟨_, finitePlacesWithGivenValues_holds l Ω κ F b M _ (hF ∅ Set.finite_empty).1, fun T' f d => ?_⟩
  have n : ∀ w ∈ T', M.red w.1 M.t ∈ w.2.1 := fun w o => by_contra fun h => Set.disjoint_left.1 d (Or.inl h) o
  obtain ⟨m, h1, h2, h3, h4, h5⟩ := (hF _ (f.image v)).2 (Set.disjoint_left.2 (by
    rintro _ ⟨w, o, rfl⟩ x
    exact Set.disjoint_left.1 d (Or.inr ⟨v w, x, hv w (n w o)⟩) o))
  refine ⟨m, h1, h2, h3, fun w o => ?_, fun w o x => ((hE m h1 h2 w).2.2 _ (hv w (n w o))).1 x (h4 _ ⟨w, o, rfl⟩)⟩
  by_cases p : M.red w.1 M.t ∈ w.2.1
  · exact ((hE m h1 h2 w).2.2 _ (hv w p)).2 (h5 _ ⟨w, o, rfl⟩)
  · exact (hE m h1 h2 w).2.1 p
theorem isCorrespondenceStable_lattice_of_multiples {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F}
    {Λ : Lw b a ε k} {M : GaussModel b F} (c : Lc τ T Λ M) {a' : Pic Ω F →+ Pic Ω F}
    (h : ∀ i u J, IsInducedByPoint c.X Λ.E i u J → ∃ j' ∈ InducedHomLattice c.X Λ.E, ∃ N ≠ (0 : ℤ), ∀ y z z', c.X.PicardSequenceMapsTo y z → c.X.PicardSequenceMapsTo (a' ∘ y) z' → j' z = N • J z') : IsCorrespondenceStable c.lat a' := fun g hg =>
  q0_lat (InducedHomLattice c.X Λ.E) c.ι g (fun j o => (exists_multiple_in_la_of_generators c.X a' h j o).imp fun j' r => r.imp_right fun r => r.imp fun N r => r.imp_right fun q v => q _ _ _ (c.ok.2.1 v) (by
    have := c.ok.2.1 (g v)
    rwa [show (fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • (g v).1)) = a' ∘ fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1) from
      funext fun n => by rw [hg, ← map_smul, ← PadicSections.G.EquivariantMatrixRingMap.spec]; rfl] at this)) _ rfl
theorem q0_holds : Q0 := by
  intro l _ Ω κ F _ _ _ _ b a ε k τ T _ ss ac t x n a' ht hx co k₀
  obtain ⟨M₁, k₁, hk, s₁⟩ := hSR l Ω κ F b k τ ac
  obtain ⟨M₂, rfl, -⟩ := ((hM0 l Ω F).2 κ b).2.2 x ac.ff.2.1 hx
  obtain ⟨t', c', tr, gs⟩ := hM5 l Ω κ F b k₀ t (Set.range M₁.V ∪ Set.range M₂.V) ac.ff.2.1 ht ((Set.finite_range _).union (Set.finite_range _)) (by
    rintro V (o | o)
    exacts [⟨_, (M₁.ff.2.2.2 _).2 o⟩, ⟨_, (M₂.ff.2.2.2 _).2 o⟩])
  obtain ⟨M, rfl, -⟩ := ((hM0 l Ω F).2 κ b).2.2 t' ac.ff.2.1 tr
  have sr : M.ActsWithinComponentClasses k₁ τ := sr_of_range_V_subset hM8 (fun V o => (M.ff.2.2.2 _).1 (gs V (.inl o))) s₁
  choose S sf hS using fun i => everyReadingPreservesModule_holds l Ω κ F b k τ a ε (a' i) M k₁ ac ss (co i) hk sr
  obtain ⟨T₁, f₁, hm⟩ := q0_pol k₀ M ((Set.finite_iUnion sf).union (hM3 l Ω κ F b M).1)
  obtain ⟨T', f', d, hU⟩ := hU3 l Ω κ F b M k τ a ε T₁ ac ss f₁
  obtain ⟨m, h1, h2, h3, h4, h5⟩ := hm T' f' d
  obtain ⟨h, sm⟩ := hM6 l Ω κ F b M m h1 h2
  obtain ⟨r, u, u', N, k₂, bl⟩ := hU _ h h5
  choose ks _ hs using fun i => hS i _ h (fun w o => h4 w (.inl (Set.mem_iUnion.2 ⟨i, o⟩))) sm
  obtain ⟨k₃, nl, l₃⟩ := exists_common_extension_field k₁ ![k₂]
  obtain ⟨k₄, -, l₄⟩ := exists_common_extension_field k₁ ks
  refine ⟨{M with t := _, ff := h}, Subfield.inv_mem _ ?_, fun U o => (M.ff.2.2.2 _).1 (gs U (.inr ((M₂.ff.2.2.2 _).1 o))),
    ⟨fun w o => (sm w).2.2 (by_contra fun g => o (h4 w (.inr g))), k₃, fun k' e => ⟨sr_of_field_le (nl.1.trans e) (sr_model_with_param sm sr), r, u, u', N, bl k' ((l₃ 0).trans e)⟩⟩,
    k₄, fun k' e Λ c i => isCorrespondenceStable_lattice_of_multiples c (hs i k' Λ.ρ Λ.f Λ.R Λ.P Λ.E ((l₄ i).trans e) c.r c.S c.X)⟩
  rw [Polynomial.eval₂_eq_sum_range]
  exact Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (Subfield.subset_closure (.inr ⟨_, h3 i, rfl⟩)) (Subfield.pow_mem _ c' _)
theorem q1_holds : Q1 := by
  intro l _ Ω κ F _ _ _ _ b a ε k τ T l2 ss ac
  refine ⟨fun k₀ k₁ => ?_, fun M ⟨gd, k₁, h₁⟩ => ?_⟩
  · obtain ⟨k₂, h⟩ := hG3 l Ω κ b a ε l2 ss
    obtain ⟨k', nl, e⟩ := exists_common_extension_field k₀ ![k₁, k₂]
    obtain ⟨ϖ, f, u⟩ := exists_Uf_even_power k'
    obtain ⟨R, nR, ⟨P⟩⟩ := hP4 l f k' ϖ u
    obtain ⟨E⟩ := (h k' _ f R P).1 (e 1)
    obtain ⟨B, nB, aB, ⟨Y⟩⟩ := (h k' _ f R P).2 E
    exact ⟨k', nl, e 0, ⟨⟨_, f, R, nR, P, E, B, nB, aB, Y⟩⟩⟩
  · obtain ⟨k₂, -, h₂⟩ := chartHasReading_holds l Ω κ F b k τ M k M.t M.ff ac le_rfl (fun w g => by_contra fun o => g (gd w o)) fun _ => ⟨fun _ => .rfl, .rfl⟩
    obtain ⟨k₃, nl, e₃⟩ := exists_common_extension_field k₁ ![k₂]
    refine ⟨k₃, fun k' e Λ => ?_⟩
    obtain ⟨r, S, ⟨X⟩⟩ := h₂ k' _ _ _ Λ.P ((e₃ 0).trans e)
    let U : Submodule ℚ_[l] (Fin T.w → ℚ_[l]) :=
      { carrier := {v | ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses}
        add_mem' := fun x y n => by rw [smul_add, map_add]; exact add_mem (x n) (y n)
        zero_mem' := fun n => by rw [smul_zero, map_zero]; exact zero_mem _
        smul_mem' := fun c v o n => by rw [smul_smul]; exact torsion_basis_smul_mem_of_levels_mem T M v o _ }
    have o : ∀ v ∈ U, T.b v ∈ M.SameDiscClasses := fun v o => by simpa using o 0
    exact ⟨⟨r, S, X, U, TateLiftLinearMap (M := M) X T U o, fun _ => .rfl, tateLiftLinearMap_coverInclusionCondition (M := M) X T U o, h₁ k' (nl.1.trans e)⟩⟩
end ProPGrothendieck.AbsoluteGenusZero.N
