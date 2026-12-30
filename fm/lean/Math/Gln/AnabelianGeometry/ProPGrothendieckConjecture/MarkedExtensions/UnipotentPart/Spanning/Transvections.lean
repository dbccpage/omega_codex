import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Spanning.ScalarModuloPower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.SurfaceGroupFibre.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A
open scoped MvPowerSeries.WithPiTopology
def bsE {h : ℕ} (s : Fin (h + 1)) : Fin h ⊕ Fin h → Fin (h + 1) ⊕ Fin (h + 1) := Sum.map s.succAbove s.succAbove
section
variable {h : ℕ} (s : Fin (h + 1))
theorem sum_eq_inl_add_inr_add_sum_compl {A : Type} [AddCommMonoid A] (f : _ → A) : ∑ i, f i = f (.inl s) + f (.inr s) + ∑ k, f (bsE s k) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succAbove _ s, bsE, Sum.map_inl, Sum.map_inr]; abel
theorem complIndexEmbedding_injective : Function.Injective (bsE s) := Fin.succAbove_right_injective.sumMap Fin.succAbove_right_injective
theorem complIndexEmbedding_ne (k) : bsE s k ≠ .inl s ∧ bsE s k ≠ .inr s := by rcases k with k | k <;> simp [bsE]
theorem exists_cocycle_basis_powerSeries {O A : Type} [Group O] [TopologicalSpace O] [CommRing A] [IsDomain A] [TopologicalSpace A] [IsTopologicalRing A] (x : _ → O) (θ : O →* MvPowerSeries Unit A) (c : Continuous θ)
    (hθ : ∀ i, θ (x i) = if i = .inl s then 1 + PowerSeries.X else 1) (a : ∀ v, mu (θ ∘ x - 1) v = 0 ↔ ∃ z, IsContinuousCocycle₃ θ z ∧ z ∘ x = v) (J : O → _ → MvPowerSeries Unit A)
    (j : ∀ z, IsContinuousCocycle₃ θ z → ∀ y, z y = ∑ i, J y i * z (x i)) : (∀ k, IsContinuousCocycle₃ θ (J · (bsE s k)) ∧ ∀ i, J (x (bsE s i)) (bsE s k) = (1 : Matrix _ _ _) i k) ∧
    (∀ w, IsContinuousCocycle₃ θ w → ∀ y, w y = J y (.inl s) * w (x (.inl s)) + ∑ k, J y (bsE s k) * w (x (bsE s k))) ∧ ∀ y, θ y - 1 = J y (.inl s) * PowerSeries.X := by
  have m : ∀ v, mu (θ ∘ x - 1) v = PowerSeries.X * v (.inr s) := fun v => (Finset.sum_eq_single s (fun i _ n => by simp [hθ, n]) (by simp)).trans (by simp [hθ])
  have b : ∀ w, IsContinuousCocycle₃ θ w → ∀ y, w y = J y (.inl s) * w (x (.inl s)) + ∑ k, J y (bsE s k) * w (x (bsE s k)) := fun w h y => by
    rw [j w h, sum_eq_inl_add_inr_add_sum_compl s, show w (x (.inr s)) = 0 from (mul_eq_zero.1 ((m _).symm.trans ((a _).2 ⟨w, h, rfl⟩))).resolve_left PowerSeries.X_ne_zero, mul_zero, add_zero]
  refine ⟨fun k => ?_, b, fun y => (b (θ · - 1) ⟨c.sub continuous_const, fun y z => by simp only [map_mul]; ring⟩ y).trans (by simp [hθ, complIndexEmbedding_ne, -Fintype.sum_sum_type])⟩
  obtain ⟨z, z1, z2⟩ := (a (Pi.single (bsE s k) 1)).1 (by rw [m, Pi.single_eq_of_ne (complIndexEmbedding_ne s k).2.symm, mul_zero])
  replace z2 : ∀ i, z (x i) = _ := congrFun z2
  obtain rfl : z = (J · (bsE s k)) := funext fun y => (j z z1 y).trans (by simp [z2, Pi.single_apply, -Fintype.sum_sum_type])
  exact ⟨z1, fun i => (z2 _).trans (by simp [Pi.single_apply, Matrix.one_apply, (complIndexEmbedding_injective s).eq_iff])⟩
end
variable {p : ℕ} [Fact p.Prime]
section
variable {E O O' : Type} [Group E] [TopologicalSpace E] [Group O] [TopologicalSpace O] [Group O'] [TopologicalSpace O']
theorem continuous_hom_ext_generators [Pf O] {g : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g 0 O) {A : Type} [Monoid A] [TopologicalSpace A] [T2Space A] {f f' : O →* A} (c : Continuous f) (c' : Continuous f')
    (h : ∀ i, f (Sum.elim S.a S.b i) = f' (Sum.elim S.a S.b i)) (y : O) : f y = f' y := by
  refine closure_minimal (SetLike.coe_subset_coe.2 ((Subgroup.closure_le (f.eqLocus f')).2 ?_)) (isClosed_eq c c') (S.dense y)
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, -⟩)
  exacts [h (.inl i), h (.inr i), i.elim0]
theorem exists_continuousMonoidHom_lift_of_injective [Pf E] [Pf O'] (j : O →ₜ* E) (j' : O' →ₜ* E) (i : Function.Injective j') (h : ∀ y, ∃ z, j' z = j y) : ∃ φ : O →ₜ* O', ∀ y, j' (φ y) = j y := by
  choose φ e using h
  exact ⟨⟨.mk' φ fun a b => i (by simp [e]), (j'.continuous.isClosedEmbedding i).isInducing.continuous_iff.2 (j.continuous.congr fun y => (e y).symm)⟩, e⟩
theorem un_map_of_equivariant {W : FrobeniusGroupData₂ p E} {κ : E →* MulAut O} {κ' : E →* MulAut O'} (φ : O →ₜ* O') (h : ∀ e y, φ (κ e y) = κ' e (φ y)) {y : O} : IsInUnipotentPart W κ y → IsInUnipotentPart W κ' (φ y) := fun ⟨U, k, a⟩ =>
  ⟨U, k, fun u b c l => (congrArg l (by clear b c; induction u with | nil => rfl | cons e u i => simp [i, h])).trans (a u b c (l.comp φ))⟩
end
section
variable {g : ℕ} {Y : HyperbolicMarkedExtension p g 0} {W : FrobeniusGroupData₂ p Y.E} (hZ : W.Z = Y.M.π.toMonoidHom.ker)
include hZ
theorem exists_equivariant_inverse_homs (L : ProfiniteLayer W) (h : Set.range L.j = W.Z) : ∃ (φ : L.O →ₜ* Y.F) (ψ : Y.F →ₜ* L.O), (∀ y, φ (ψ y) = y) ∧ (∀ y, ψ (φ y) = y) ∧ (∀ e y, φ (L.κ e y) = KernelConj Y.M e (φ y)) ∧
    ∀ e y, ψ (KernelConj Y.M e y) = L.κ e (ψ y) := by
  obtain ⟨φ, a⟩ := exists_continuousMonoidHom_lift_of_injective L.j Y.M.j Y.M.inj fun y => (Y.M.ex _).1 (hZ.le (L.fib.1 y))
  obtain ⟨ψ, b⟩ := exists_continuousMonoidHom_lift_of_injective Y.M.j L.j L.inj fun y => h.ge (hZ.ge (Mx_proj_comp_j Y.M y))
  exact ⟨φ, ψ, fun y => Y.M.inj (by rw [a, b]), fun y => L.inj (by rw [b, a]), fun e y => Y.M.inj (by rw [a, L.act, j_kernelConj, a]), fun e y => L.inj (by rw [b, L.act, j_kernelConj, b])⟩
theorem exists_action_eq_transvection (hp : p ≠ 2) (ax : W.Ax) (hχ : W.χ = Y.χ.comp Y.M.π.toMonoidHom) (dn : Y.IsZariskiDenseInSymplectic W.G) (v : Fin g ⊕ Fin g → ℚ_[p]) : ∃ (e : Y.E) (c : ℚ_[p]), c ≠ 0 ∧
    ∀ (l : Y.F →ₜ* Multiplicative ℤ_[p]) k, (∀ i, (l (Sum.elim Y.M.S.a Y.M.S.b i)).toAdd = if i = k then 1 else 0) →
      ∀ i, ((l (KernelConj Y.M e (Sum.elim Y.M.S.a Y.M.S.b i))).toAdd : ℚ_[p]) = (1 + c • tv v) i k := by
  obtain ⟨a1, -, a3, -, a5, a6, -, ⟨x, a8⟩, a9, -⟩ := ax
  have hI : Y.HasInfiniteOrderExponent := ⟨Y.M.π x.1, fun f => by
    obtain ⟨b, c, -⟩ := a9 x.1 x.2 a8
    rw [hχ] at c
    exact b.ne ((((W.ι.comp ((algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom)).toMonoidHom.comp (Units.coeHom _)).isOfFinOrder f).norm_eq_one.symm.trans c)⟩
  have hG : Y.IsGeometricSubgroup W.G := ⟨a1, a3, fun q => a5 (hZ.ge (Mx_proj_comp_j Y.M q)), fun d m => (hχ ▸ a6) m⟩
  obtain ⟨η, n, h⟩ : ∃ η > 0, ∀ S ∈ Matrix.symplecticGroup (Fin g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∃ e : den_E Y, _ ∧ ∀ f : Y.F → ℂ_[p], SurfaceGroupOuterActions.IsKilledByAugmentationPower (X := den_F Y hp W.G hI hG dn) ⊤ 2 f → f 1 = 0 →
    ∀ i, f (KernelConj Y.M e (Sum.elim Y.M.S.a Y.M.S.b i)) = ∑ k, S i k • f (Sum.elim Y.M.S.a Y.M.S.b k) := (actionBySymplecticSimilitudes_of_characterCoordinates padicCharacterCoordinates_holds p (den_F Y hp W.G hI hG dn)).2
  obtain ⟨c, c1, c2⟩ := (((eventually_all.2 fun i => eventually_all.2 fun k => ((continuous_mul_const (tv v i k)).norm.tendsto' 0 0 (by simp)).eventually_le_const n).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  obtain ⟨e, -, k⟩ := h (1 + c • tv v) (((SurfaceGroupOuterActions.sp_holds₃ _ g fun _ => True).1 v).2.2 c) fun i k => by rw [add_sub_cancel_left]; exact c1 i k
  refine ⟨e.1, c, c2, fun l j b i => (algebraMap ℚ_[p] ℂ_[p]).injective ?_⟩
  have o : SurfaceGroupOuterActions.C.IsZeroExtendedHom ⊤ fun q => algebraMap ℚ_[p] ℂ_[p] (l q).toAdd := ⟨(continuous_algebraMap _ _).comp (continuous_subtype_val.comp l.continuous), fun _ h => (h trivial).elim, by simp⟩
  have := k _ (SurfaceGroupOuterActions.C.polynomial_two_of_isZeroExtendedHom (X := den_F Y hp W.G hI hG dn) _ _ o) (by simp) i
  refine this.trans ((Fintype.sum_eq_single j fun k n => by simp [b, n]).trans ?_)
  rw [b, if_pos rfl, Algebra.algebraMap_eq_smul_one ((1 + c • tv v) i j)]
  simp
end
end ProPGrothendieck.MarkedExtensions₂.B
