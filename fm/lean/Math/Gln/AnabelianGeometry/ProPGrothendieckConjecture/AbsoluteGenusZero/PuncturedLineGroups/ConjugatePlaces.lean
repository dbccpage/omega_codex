import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.OuterActionHomomorphism

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {P k F : Type} [Group P] [TopologicalSpace P] [Pf P] {S : CuspidalExtension.ProPSurfaceGroup p 0 (n + 3) P} [Field k] [CharZero k] [Field F] [Algebra k F] [IsAlgClosed F]
  {M : IntermediateField k F} {C : Set (ValuationSubring M)} {h : Ge M →* P}
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_eq_adjoin_simple_of_mc [IsAlgClosed k] (e : k →+* PadicAlgCl p) (m : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h) : ∃ s, M = k⟮s⟯ := by
  have : CharZero (algebraicClosure k F) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : IsAlgClosed (algebraicClosure k F) := (algebraicClosure.isAlgClosure k F).isAlgClosed
  obtain ⟨⟨g, hg⟩, -⟩ := geometricGroup_comparison p k F M C m.1
  obtain ⟨E, _, _, _, ρ, α, β, hc, hs, hE, -, hI⟩ := ProSigmaSurfaceGroups.exists_surface_presentation_geometric {p} m.1 (p := p)
    ⟨e.comp (IsAlgClosed.lift : algebraicClosure k F →ₐ[k] k).toRingHom⟩ hg
  obtain ⟨t, ⟨h1, h2, -⟩, -⟩ := hE.2 (Multiplicative (ZMod p)) (fun _ _ _ => trivial) (fun _ => ofAdd 1) 1 (by simp [ProPGrothendieck.rel])
  have h3 := g0_unr S m AbsoluteGrothendieck.CurveSurfaceGroup.as_zmodp (t.comp ρ) (h1.comp_continuous hc) fun V hV s hs => by
    rw [MonoidHom.comp_apply, hI V hV s hs, map_one]
  obtain rfl : g = 0 := by
    by_contra hne
    obtain ⟨γ, hγ⟩ := hs (α ⟨0, Nat.pos_of_ne_zero hne⟩)
    have h4 : t (ρ γ) = 1 := DFunLike.congr_fun h3 γ
    rw [hγ] at h4
    have h5 : (ofAdd 1 : Multiplicative (ZMod p)) = 1 := (congrFun h2 _).symm.trans h4
    exact one_ne_zero (ofAdd_eq_one.1 h5)
  exact g0_rat M hg
theorem exists_ge_conj_places_of_iv_eq [IsAlgClosed k] (e : k →+* PadicAlgCl p) (mc : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h) {a : Cusp₂ S} {U U' : ValuationSubring F} (t : IsPlaceTrivialOnConstants k U) (t' : IsPlaceTrivialOnConstants k U')
    (r : InertiaImage h U = Set.range a.1) (r' : InertiaImage h U' = Set.range a.1) : ∃ s : Ge M, ∀ z, s.1 z ∈ U' ↔ z ∈ U := by
  obtain ⟨G, L, -⟩ := layersGenusZero_holds p n P S ⊤ .top
  obtain ⟨x₀, m⟩ := exists_eq_adjoin_simple_of_mc e mc
  have cv := mc.1
  have := cv.2.2.2.1
  have g₀ : GeneratesLevelField h ⊤ x₀ := ⟨m.le, fun s => iff_of_true trivial (s.1.commutes ⟨x₀, m.ge (mem_adjoin_simple_self k x₀)⟩)⟩
  obtain ⟨W, w, i⟩ := exists_place_inertiaImage_eq_one mc
  obtain ⟨x, g, j⟩ : ∃ x, GeneratesLevelField h ⊤ x ∧ W.valuation x⁻¹ < 1 := by
    by_cases o : x₀ ∈ W
    · obtain ⟨c, q⟩ := exists_valuation_sub_algebraMap_lt_one₂ cv w o
      exact ⟨_, (g₀.of_eq (adjoin_simple_sub_algebraMap _ c)).of_eq (adjoin_simple_inv_eq₅ _), by rwa [inv_inv]⟩
    · exact ⟨_, g₀, (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (by rwa [inv_inv]))⟩
  choose V v f using exists_place_inertiaImage_eq_range mc
  choose u q using fun a => exists_valuation_sub_algebraMap_lt_one₂ cv (v a) (z := x) (by_contra fun o => ((g.of_eq (adjoin_simple_inv_eq₅ _)).cl cv G L (v a) w ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (by rwa [inv_inv]))) j (f a)).1 i)
  have cl := fun a U (t : IsPlaceTrivialOnConstants _ U) o => (g.of_eq (adjoin_simple_sub_algebraMap _ (u a))).cl cv G L (v a) t (q a) o (f a)
  have key : ∀ U, IsPlaceTrivialOnConstants k U → InertiaImage h U = Set.range a.1 → U.valuation (x - algebraMap _ F (u a)) < 1 := fun U t r => by_contra fun o => by
    obtain ⟨b, d, -⟩ := G.third a a
    have ne : u a ≠ u b := fun z => d ((cl b _ (v a) (z ▸ q a)).2 a (f a))
    have g' := g.of_eq (mobius_adjoin_sub_div_sub_eq_adjoin (transcendental_of_le_adjoin_simple cv g.1) ne)
    obtain ⟨y, ey⟩ := IsAlgClosed.exists_pow_nat_eq ((x - algebraMap _ F (u a)) / (x - algebraMap _ F (u b))) (NeZero.pos (p ^ 1))
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F (p ^ 1)
    obtain ⟨s, s1, s2, s3⟩ := exists_inertia_apply_root_eq cv g'.1 (v a) (valuation_sub_div_sub_lt_one (v a) ne (q a)) ey (z := ζ * y) (by rw [mul_pow, z.1, one_mul, ey])
    obtain ⟨s', s4, s5⟩ := ((f a).trans r.symm).subset (⟨s, s3, rfl⟩ : h s ∈ InertiaImage h (V a))
    have s6 := inertia_fixes_root_of_unit₂ t s4 (NeZero.ne _) (ey ▸ valuation_sub_div_sub_eq_one t o fun c => d ((cl b U t c).2 a r)) (ey ▸ (g'.2 s').1 trivial)
    have s7 : s'.1.symm (s.1 y) = y := ker_fixes_root_of_cuspidal_divisor cv (fun U e => a0_main h S.pro mc.2.1 mc.2.2.2.1 ⊤ U e G.1) ey (fun s => (g'.2 s).1)
      (fun U t c => valuation_sub_div_sub_eq_one t (fun o => (cl a U t o).1 c) fun o => (cl b U t o).1 c) (s'⁻¹ * s) (by simp [s5])
    rw [AlgEquiv.symm_apply_eq, s6, s2, mul_eq_right₀ (by rintro rfl; exact transcendental_of_le_adjoin_simple cv g'.1 (ey ▸ isAlgebraic_zero.pow _))] at s7
    exact z.ne_one (by simpa using (Fact.out : p.Prime).one_lt) s7
  obtain ⟨s, -, -, l⟩ := exists_conj_zeros_and_roots cv (g.of_eq (adjoin_simple_sub_algebraMap _ (u a))).1 t t' (key U t r) (key U' t' r') (pow_one _) (pow_one _)
  exact ⟨s, l⟩
theorem places_conj_of_same_cusp_group {κ : Type} [Field κ] [Algebra k κ] [IsAlgClosure k κ] (θ : κ →ₐ[k] F) (e : κ →+* PadicAlgCl p) (mc : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h) {a : Cusp₂ S} {U U' : ValuationSubring F}
    (t : IsPlaceTrivialOnConstants k U) (t' : IsPlaceTrivialOnConstants k U') (r : InertiaImage h U = Set.range a.1) (r' : InertiaImage h U' = Set.range a.1) : ∃ s : Ge M, ∀ z, s.1 z ∈ U' ↔ z ∈ U := by
  have := IsAlgClosure.isAlgClosed k (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  let _ : Algebra κ F := θ.toRingHom.toAlgebra
  have : IsScalarTower k κ F := IsScalarTower.of_algebraMap_eq fun a => (θ.commutes a).symm
  obtain ⟨T, hT⟩ := mc.1.1
  obtain ⟨C', ρ, mc', hρ⟩ := change_of_constants_adjoin (k' := κ) mc hT
  have := mc.1.2.2.2.1
  have := mc'.1.2.2.2.1
  obtain ⟨-, ι, -, -, -, hι⟩ := geometric_group_eq_of_algebraic_constants (k' := κ) hT
  have i : ∀ V, InertiaImage (h.comp ρ) V = InertiaImage h V := fun V => Set.ext fun q => ⟨fun ⟨s, a, b⟩ => ⟨ρ s, fun z o => by rw [hρ]; exact a z o, b⟩,
    fun ⟨s, a, b⟩ => ⟨ι s, fun z o => by rw [hι]; exact a z o, (congrArg h (Subtype.ext (AlgEquiv.ext fun x => (hρ _ _).trans (hι _ _)))).trans b⟩⟩
  obtain ⟨s, l⟩ := exists_ge_conj_places_of_iv_eq e mc' ((NodalFibres.pl_base_change_iff U).2 t) ((NodalFibres.pl_base_change_iff U').2 t') ((i U).trans r) ((i U').trans r')
  exact ⟨ρ s, fun z => by rw [hρ]; exact l z⟩
end ProPGrothendieck.AbsoluteGenusZero
