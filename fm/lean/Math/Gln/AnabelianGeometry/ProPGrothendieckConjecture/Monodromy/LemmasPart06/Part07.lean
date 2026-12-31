import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Module Matrix Function MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D
open ProPGrothendieck.IR (ContinuousTwistedCocycles mem_Zc_iff_continuous_cocycle)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : GermWeightData p G} (X : Fd p W)
abbrev nA := Fintype.linearCombination ℂ_[p] X.a
abbrev auxObjectOfElement (e : G) := (X.J e).1.map (e0 p X.h)
def nT (e : G) (ξ : Fin X.h → ℂ_[p]) (i : Fin X.h) := ξ ⬝ᵥ zC p ∘ X.g e (Pi.single i 1)
omit [IsTopologicalGroup G] in
theorem cocyclePower_s (e ξ) : (∀ {I K : Type} [Fintype K] (M : Matrix I K _) (v : K → _), e0 p _ ∘ v = 0 → d0 ξ ∘ (M *ᵥ (X.σ e ∘ v)) = M.map (e0 p _) *ᵥ (d0 (nT X e ξ) ∘ v)) ∧ d0 ξ ∘ X.ρ = nA X ξ ∧ e0 p _ ∘ X.ρ = 0 ∧ auxObjectOfElement X e *ᵥ nA X (nT X e ξ) = nA X ξ ∧
    ∃ u : ℂ_[p], nA X ξ ᵥ* J _ _ ᵥ* auxObjectOfElement X e = u • nA X (nT X e ξ) ᵥ* J _ _ := by
  obtain ⟨-, -, -, k, ad, -, r, d, ke, -⟩ := X.ok
  have c := ((ad 0).2.2 e).1
  have s0 : ∀ f, e0 p _ (X.σ e f) = e0 p _ f := continuous_addMonoidHom_ext_groupElement (S := ((e0 p _).comp (X.σ e).toRingHom).toAddMonoidHom) (T := (e0 p _).toAddMonoidHom) (level_zero_origin.1.comp c) level_zero_origin.1 fun a => by simp [((ad a).2.2 e).2, origin_groupLike]
  have s1 : ∀ f, d0 ξ (X.σ e f) = d0 (nT X e ξ) f := continuous_addMonoidHom_ext_groupElement (S := (d0 ξ).comp (X.σ e).toAddMonoidHom) ((continuous_d0 _).comp c) (continuous_d0 _) fun a => by
    simpa [((ad a).2.2 e).2, d0_th_eq_dotProduct] using! continuous_addHom_eq_dotProduct (.mk' (fun a => d0 ξ (th p (X.g e a))) (by simp [groupElement_add, d0_mul₂, origin_groupLike, add_comm])) ((continuous_d0 ξ).comp (continuous_th.comp (X.g e).toLinearMap.continuous_on_pi)) a
  have t : ∀ {I K : Type} [Fintype K] (M : Matrix I K _) (v : K → _), e0 p _ ∘ v = 0 → d0 ξ ∘ (M *ᵥ (X.σ e ∘ v)) = M.map (e0 p _) *ᵥ (d0 (nT X e ξ) ∘ v) := fun M v o => funext fun i => by
    simp [mulVec, dotProduct, d0_mul₂, s0, s1, show ∀ j, e0 p _ (v j) = 0 from congrFun o]
  have d1 : ∀ ξ : Fin X.h → ℂ_[p], d0 ξ 1 = 0 := fun ξ => by simpa using d0_mul₂ ξ 1 1
  have r1 : ∀ ξ, d0 ξ ∘ X.ρ = nA X ξ := fun ξ => funext fun l => by simp [r, (k _).1, d0_th_eq_dotProduct, d1, Fintype.linearCombination_apply, Fd.a, dotProduct]
  have r0 : e0 p _ ∘ X.ρ = 0 := funext fun l => by simp [r, (k _).1, origin_groupLike]
  have q : ∀ f : _ →+ ℂ_[p], f ∘ X.d = f ∘ X.ρ ᵥ* J _ _ := fun f => funext fun l => by cases l <;> simp [d, J, vecMul_fromBlocks, vecMul_neg]
  have q0 : ∀ l, e0 p _ (X.d l) = 0 := congrFun ((q (e0 p _).toAddMonoidHom).trans ((congrArg (· ᵥ* _) r0).trans (zero_vecMul _)))
  refine ⟨t, r1 ξ, r0, by rw [← r1, ← t _ _ r0, (ke e).1.1, one_smul, r1], e0 p _ (X.u e), funext fun l => ?_⟩
  rw [← r1, ← r1, ← q, ← q]
  simpa [vecMul, dotProduct, d0_mul₂, s0, s1, q0] using congrArg (fun v => d0 ξ (v l)) (ke e).1.2
omit [IsTopologicalGroup G] in
theorem exists_restriction_to_line {e ξ} (hξ : ∀ v, ξ ⬝ᵥ X.g e v = ξ ⬝ᵥ v) : ∃ π : padicIntMvPowerSeries p X.h →ₐ[ℤ_[p]] padicIntMvPowerSeries p 1, Continuous π ∧ (∀ a, π (th p a) = th p fun _ => ξ ⬝ᵥ a) ∧ (∀ f, π (X.σ e f) = π f) ∧ (∀ f, d0 1 (π f) = d0 (zC p ∘ ξ) f) ∧ ∀ f, e0 p 1 (π f) = e0 p _ f := by
  have ad := X.ok.2.2.2.2.1
  obtain ⟨π, c, hπ⟩ := exists_continuous_algHom_th (h' := 1) (.pi fun _ => dotProductBilin ℤ_[p] ℤ_[p] ξ)
  replace hπ : ∀ a, π (th p a) = th p fun _ => ξ ⬝ᵥ a := hπ
  have cs := ((ad 0).2.2 e).1
  have p1 : ∀ f, π (X.σ e f) = π f := fun f => sub_eq_zero.1 ((iwasawaAlgebraBasics_holds p 1).2.2.1 _ fun ev ⟨_, l⟩ => by
    rw [map_sub, sub_eq_zero]
    exact continuous_addMonoidHom_ext_groupElement (S := ((ev.comp π.toRingHom).comp (X.σ e).toRingHom).toAddMonoidHom) (T := (ev.comp π.toRingHom).toAddMonoidHom) ((l.1.comp c).comp cs) (l.1.comp c) (fun a => by simp [((ad a).2.2 e).2, hπ, hξ]) f)
  have p2 : ∀ f, d0 1 (π f) = d0 (zC p ∘ ξ) f := continuous_addMonoidHom_ext_groupElement (S := (d0 1).comp π.toRingHom.toAddMonoidHom) ((continuous_d0 _).comp c) (continuous_d0 _) fun a => by simp [hπ, d0_th_eq_dotProduct, dotProduct]
  have p3 : ∀ f, e0 p 1 (π f) = e0 p _ f := continuous_addMonoidHom_ext_groupElement (S := ((e0 p 1).comp π.toRingHom).toAddMonoidHom) (T := (e0 p _).toAddMonoidHom) (level_zero_origin.1.comp c) level_zero_origin.1 fun a => by simp [hπ, origin_groupLike]
  exact ⟨π, c, hπ, p1, p2, p3⟩
theorem funLeft_pow_apply_of_pow_eq_conj {V R : Type} [Group V] [CommRing R] {χ : V →* R} {c : V → R} (q : ∀ u v, c (u * v) = c u + χ u * c v) {k : MulAut V} {n : ℕ} {y} (h : k ^ n = MulAut.conj y⁻¹) :
    ((LinearMap.funLeft R R k : End R _) ^ n) c = χ y⁻¹ • c + (χ y⁻¹ * c y) • fun u => χ u - 1 := by
  have pw : ∀ j : ℕ, ((LinearMap.funLeft R R k : End R _) ^ j) c = c ∘ ⇑(k ^ j) := fun j => by
    induction j with
    | zero => rfl
    | succ j i => rw [pow_succ', End.mul_apply, i, pow_succ]; rfl
  have a := q y⁻¹ y
  rw [inv_mul_cancel, show c 1 = 0 by simpa using q 1 1] at a
  ext u
  simp [pw, h, q]
  linear_combination -a
theorem trace_eq_one_along_fixed_curve (fk : D.ConeFrameCocycles) {r} {δ : (Fin (r + 1) → _) → _} (dm : IsAlternatingDecomposableInKer δ X.ρ X.d) (z : e0 p _ ∘ δ = 0) {F} (sb : K.IsSaturatedBetween X.ρ X.d F) (we : ∀ w, w ∈ F ↔ We δ w) {e} (st : ∀ w ∈ F, (X.J e).1 *ᵥ (X.σ e ∘ w) ∈ F) {ξ n y} (hy : X.α e ^ p ^ n = MulAut.conj y)
    (hξ : ∀ v, ξ ⬝ᵥ X.g e v = ξ ⬝ᵥ v) (nd : ¬ (p : ℤ_[p]) ^ n ∣ ξ ⬝ᵥ (X.τ y).toAdd) {s} (s0 : d0 (zC p ∘ ξ) (δ s) ≠ 0) : ∑ j, (auxObjectOfElement X e *ᵥ fun i => d0 (zC p ∘ ξ) (δ (update s j i))) (s j) = d0 (zC p ∘ ξ) (δ s) := by
  obtain ⟨ca, ct, -, k, ad, -, hr, -, ke, -⟩ := X.ok
  have ex := (fk p G W X).2.2.1
  obtain ⟨π, c, hπ, p1, p2, p3⟩ := exists_restriction_to_line X hξ
  obtain ⟨D, dr, -⟩ := exists_dr_proj_eq_klD (p := p) (h := 1)
  have cs := ((ad 0).2.2 e).1
  have m : ∀ j, (fun i => δ (update s j i)) ∈ F := fun j => (we _).2 (by convert ((dm.2 s).2 j _ rfl).2)
  choose E hE e1 using fun j => ((ex _).1 ((sb.2 _).1 (m j))).exists
  have cr : ∀ c ∈ ContinuousTwistedCocycles X.χ, c ∘ X.x ∈ F → ∀ y, π (δ s) * π (c y) = ∑ j, π (c (X.x (s j))) * π (E j y) := fun c a b y => by
    simpa using congrArg (fun f => π (f y)) (((ex _).1 ((sb.2 _).1 (F.smul_mem (δ s) b))).unique ⟨(ContinuousTwistedCocycles _).smul_mem (δ s) a, rfl⟩ ⟨sum_mem fun j (_ : j ∈ Finset.univ) => (ContinuousTwistedCocycles _).smul_mem (c (X.x (s j))) (hE j), funext fun i => by
      simpa [← show ∀ j, E j (X.x i) = _ from fun j => congrFun (e1 j) i] using (cramer_relation_of_we dm ((we _).1 b) s i).symm⟩)
  have sc : ∀ y, X.σ e (X.χ (X.α e⁻¹ y)) = X.χ y := fun y => by rw [(k _).1, ((ad _).2.2 e).2, ← (k _).2, ← (k _).1]; simp
  have c' : Continuous (X.α e⁻¹) := ca.comp (Continuous.prodMk_right _)
  have mz : ∀ j, X.σ e ∘ E j ∘ X.α e⁻¹ ∈ ContinuousTwistedCocycles X.χ := fun j => mem_Zc_iff_continuous_cocycle.2 ⟨cs.comp ((mem_Zc_iff_continuous_cocycle.1 (hE j)).1.comp c'), fun u v => by simp only [Function.comp_apply, map_mul, map_add, (mem_Zc_iff_continuous_cocycle.1 (hE j)).2, sc]⟩
  have mF : ∀ j, (X.σ e ∘ E j ∘ X.α e⁻¹) ∘ X.x ∈ F := fun j => by
    have := (ke e).2 _ (.id _) continuous_id (X.σ e ∘ E j) (mem_Zc_iff_continuous_cocycle.2 ⟨cs.comp (mem_Zc_iff_continuous_cocycle.1 (hE j)).1, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 (hE j)).2]⟩)
    rw [comp_assoc _ _ X.x, e1] at this
    exact (show _ = (X.J e).1 *ᵥ _ from this).symm ▸ st _ (m j)
  have cχ : Continuous X.χ := funext (fun y => (k y).1) ▸ (continuous_th.comp (continuous_toAdd.comp ct) : Continuous fun y => th p (X.τ y).toAdd)
  obtain ⟨t, ht⟩ := (ValuationRing.dvd_total _ _).resolve_left (mt dvd_neg.1 nd)
  obtain ⟨t, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd t).1 (PadicInt.not_isUnit_iff.1 fun u => nd (dvd_neg.1 (ht ▸ u.mul_right_dvd.2 dvd_rfl)))
  have N := Nat.sub_one_add_one (pow_ne_zero n hp.out.ne_zero)
  have i1 : π (X.χ y⁻¹) * π (X.χ y) = 1 := by rw [← map_mul, ← map_mul]; simp
  have := tr_one (D (.proj 0)) (c := π (X.χ y⁻¹)) (μ := C (-(ξ ⬝ᵥ (X.τ y).toAdd))) (ν := C t) (N := p ^ n - 1) (by rw [(k _).1, hπ, (dr _).2]; simp [smul_eq_C_mul]) (left_ne_zero_of_mul_eq_one i1) prime_and_exists_pow_mul_not_dvd.1 (by simp) prime_and_exists_pow_mul_not_dvd.2
    (fun o => nd (by simp [show ξ ⬝ᵥ _ = 0 by simpa using congrArg constantCoeff o])) (by rw [← Nat.cast_add_one, N, ← map_natCast C, ← map_natCast C, Nat.cast_pow, ht, ← map_mul, ← map_mul, mul_left_comm, mul_assoc])
    (LinearMap.funLeft _ _ (X.α e⁻¹)) (fun i => .proj (X.x (s i))) (fun j => π ∘ E j) (π (X.χ y⁻¹) • .proj y) (ρ := fun y => π (X.χ y) - 1) (β := π (δ s)) (fun o => s0 (by rw [← p2, o, map_zero])) (fun j => funext fun y => by simpa only [Function.comp_apply, p1, Finset.sum_apply] using! cr _ (mz j) (mF j) y)
    (funext fun y => by simpa using cr (X.χ - 1) (mem_Zc_iff_continuous_cocycle.2 ⟨cχ.sub continuous_const, fun u v => by simp; ring⟩) (by have := sb.1; rwa [hr] at this) y)
    (funext fun y => by rw [LinearMap.funLeft_apply, ← p1, sc]) (fun j => funLeft_pow_apply_of_pow_eq_conj (χ := π.toRingHom.toMonoidHom.comp X.χ) (fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 (hE j)).2]) (by rw [N, map_inv, inv_pow, hy, map_inv])) (by simp [mul_sub, i1, -map_inv])
  rw [← p2, ← this, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.proj_apply, LinearMap.funLeft_apply, show (π ∘ E j) (X.α e⁻¹ (X.x (s j))) = _ from congrFun ((ke e).2 _ π.toRingHom c (π ∘ E j) (mem_Zc_iff_continuous_cocycle.2 ⟨c.comp (mem_Zc_iff_continuous_cocycle.1 (hE j)).1, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 (hE j)).2, p1]⟩)) (s j)]
  simp [mulVec, dotProduct, d0_mul₂, p2, p3, show ∀ i, E j (X.x i) = _ from congrFun (e1 j), show ∀ s, e0 p _ (δ s) = 0 from congrFun z]
end ProPGrothendieck.MonodromyTensorLemmas.P
