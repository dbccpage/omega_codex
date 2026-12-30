import Gln.ArtinConjecture.AllFields.EveryField.Operators.KatzKernel.LocalityPullback
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CubeLemmas
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality
noncomputable section
open scoped Classical Pointwise
open Matrix Function NumberField
namespace ArtinAllFields.EF.Op.KatzKernel
open Ch ArtinAllFields.Cx KernelFaceDefs KernelFaces Bd.Loc
open Kron (IsTest IsDist sumVec kuhn)
open Zeta (homSpaceRep kernel)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈)
variable {K R A I : Type} {p a b : ℕ} [Fact p.Prime] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing A] [Algebra ℤ_[p] A] {X : Side p K} (κ : X.KroneckerData R)

theorem cenKer_mass (r : R) (c : LeviKernel₂ K a b R) : cenKer X (mass r) c = fun s U => r * c s U := by
  have k (F : (Af K)ˣ × (Af K)ˣ → R) : integ (mass r) F = r * F 1 := (finsum_eq_single _ (F 1) fun w n => by simp [mass, n.symm]).trans (by simp [mass])
  have d (N) : dilate (N := N) X 1 = id := funext fun y => by simp [dilate, Prod.mk_one_one]
  ext s U
  simp [cenKer, k, d]

section
variable {T : _ → LeviMatrix₄ K a b → _ → R} (h : IsPreTrace X T)
include h

theorem IsPreTrace.map_inflKer {c₁ c₂} (k₁ : X.IsKernel c₁) (k₂ : X.IsKernel c₂) (φ : R →ₐ[ℤ_[p]] A) (r m : R) (s) {U} (t : IsTest .univ U) :
    inflKer X (fun s y V => φ (r * T s y V)) (cenKer X (mass (φ m)) (prodKer (φ ∘ c₁ ·) (φ ∘ c₂ ·))) s U = φ (r * (m * inflKer X T (prodKer c₁ c₂) s U)) := by
  have sc (s) {W : Set (LeviMatrix₄ K a b)} := isSchwartz_measure_fibre (U := W) (μ := fun _ => c₂ s) (fun _ => (k₂.dist s trivial).empty) fun _ _ => .const _
  have d : ∀ s, IsDist .univ (prodKer c₁ c₂ s) := fibrewiseCupProduct_dist (c := fun s => c₁ (s.map Prod.fst)) (k := fun s W y => c₂ (s.map Prod.snd) {x | (y, x) ∈ W}) _
    (fun _ => k₁.dist _ trivial) (fun _ _ => sc _) fun _ => dist_slice (k₂.dist _ trivial)
  have key {Y : Type} [TopologicalSpace Y] {μ : Set Y → R} {f : Y → R} (d : IsDist .univ μ) (h : Lc.IsSch .univ f) :
    φ (integ μ f) = integ (fun U => φ (μ U)) fun y => φ (f y) := (Lc.integ_mapₛₗ d h φ.toRingHom.toSemilinearMap).symm
  simp only [inflKer, cup, cenKer_mass]
  rw [← smul_eq_mul m, ← Lc.integ_mul_left (d _).empty (h.isSchwartz_alongRad _ t), ← smul_eq_mul r, ← Lc.integ_smul ((d _).const_mul m) (h.isSchwartz_alongRad _ t),
    key ((d _).const_mul m) ((h.isSchwartz_alongRad _ t).const_smul r)]
  refine Lc.integ_congr (((h.isSchwartz_alongRad _ t).const_smul r).comp φ (map_zero φ)) fun W w _ => ?_
  rw [map_mul]; exact congrArg _ (key (k₁.dist _ trivial) (sc _ w)).symm

theorem IsPreTrace.isRadTrace (φ : R →ₐ[ℤ_[p]] A) {r : R} (e : r * cube (T · 1 (intRad K a b)) (fun I : Set (Dir K a b) => (Op.rad (∑ d with d ∈ I, dir d), 1)) = 1) :
    IsRadTrace X fun s y V => φ (r * T s y V) where
  deg s l := by ext; simp [h.deg s l]
  dist s y := ((h.dist s y).const_mul r).map φ.toAddMonoidHom
  smooth s V t := (h.smooth s V t).comp fun x => φ (r * x)
  closed s y V t := by rw [← ArtinSoluble.Z.K.map_cob φ, ArtinSoluble.Z.K.cob_mul, h.closed s y V t, mul_zero, map_zero]
  tame s y V z t e := by rw [h.tame s y V z t e]
  eqv γ m δ n s y U t := by
    have o {N} (x y : GA K N) : X.orientationGenerator A x y = φ (X.orientationGenerator R x y) := (φ.commutes _).symm
    simp only [o, alongRad, ← map_mul φ, mul_left_comm _ r]
    exact congrArg (fun x => φ (r * x)) (h.eqv (γ, δ) ⟨m, n⟩ s y U t)
  period := by rw [← Tm.map_cube φ, ← map_one φ, ← e]; exact congrArg φ (Kron.kuhn_const_mul ..)
end

def edge : (I → K) →+ Kron.Rat K (I ⊕ I) := .mk' (fun m => (Sum.elim 0 m, Sum.elim (-m) 0)) fun _ _ => by ext (i | i) <;> simp [add_comm]

variable (K) in
abbrev Edge (n : ℕ) : Type := Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 K)

def period (n : ℕ) : R := kuhn (κ.c (Fin n ⊕ Fin n) · {x | ∀ i, x i ∈ integralFiniteAdeles₈ K}) fun I =>
  ((1, vanish K K (low _)ᶜ), ∑ i ∈ I, edge (Pi.single ((Fintype.equivFin (Edge K n)).symm i).1 (integralBasis K ((Fintype.equivFin (Edge K n)).symm i).2)))

variable (a b) [NeZero a] [NeZero b] (nil : IsNilpotent (p : R))
include nil

theorem exists_preTrace : IsUnit (period κ (a * b)) ∧ ∃ T, IsPreTrace X T ∧ (parSite a b X ∅ 1).IsExact (kernel κ _ _ - inflKer X T (midKer κ)) ∧
    ∃ u : ℤˣ, cube (T · 1 (intRad K a b)) (fun I : Set (Dir K a b) => (Op.rad (∑ d with d ∈ I, dir d), 1)) = (u : ℤ) * period κ (a * b) := by
  have f : Fin (a * b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  have hg : Fintype.card (Edge K (a * b)) = 2 * (deg K * a * b) := by
    have := X.totallyComplex
    rw [Fintype.card_prod, ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, ← InfinitePlace.sum_mult_eq]
    simp [deg]; ring
  obtain ⟨T, h, ex, u, per⟩ := locality' κ nil (idx f) (low _) (hg.trans (by simp; ring)) (radicalVector X f).toAddMonoidHom (isEmbedding_radicalVector_and_range X f).1 (isEmbedding_radicalVector_and_range X f).2
  have pre := isPreTrace hg h
  have mv (m) : Kron.act X.P (homSpaceRep (Op.rad m, 1)) (sumVec (idx f) (leviVector 1, 0)) = sumVec (idx f) (leviVector 1, radicalVector X f (shift X m)) := by
    rw [← map_zero (radicalVector X f), sumVec_idx, sumVec_idx, ← toVec_mv]
    simpa using mvMat_diag X m 1 0
  let d : Edge K (a * b) ≃ Dir K a b := (f.prodCongr (.refl _)).trans (.prodAssoc ..)
  have pt (x : Edge K (a * b)) : Kron.pt X.P (edge (Pi.single x.1 (integralBasis K x.2))) = radicalVector X f (shift X (dir (d x))) := by
    have k (i) : dir (d x) (f i).1 (f i).2 = (Pi.single x.1 (integralBasis K x.2) : _ → K) i := by
      simp [dir, d, single_apply, Pi.single_apply, ← Prod.ext_iff, eq_comm]
    funext i; cases i <;> simp [Kron.pt, edge, radicalVector, shift_apply, k, ← mul_assoc, mul_sub, Pi.single_apply]
  have box (z) : (∀ i, radicalVector X f z i ∈ integralFiniteAdeles₈ K) ↔ z ∈ intRad K a b :=
    ⟨fun h i j => by simpa [radicalVector, ← add_mul] using add_mem (h (.inr (f.symm (i, j)))) (h (.inl (f.symm (i, j)))),
      fun h i => by cases i <;> exact mul_mem (idem_mem_ints₃ _) (h _ _)⟩
  let e := (Fintype.equivFin (Edge K (a * b))).symm
  have ku (V) {g} (m : Finset (Fin g) → _) : kuhn (radTr T · 1 V) (fun I => (Op.rad (m I), 1)) = kuhn (T · (leviVector 1) V) fun I => homSpaceRep (Op.rad (m I), 1) := by
    simp only [radTr, Kron.kuhn_map _ _ (T · (leviVector 1) V), retr_rad]
  replace per : kuhn (radTr T · 1 (intRad K a b)) (fun I => (Op.rad (∑ i ∈ I, dir (e.trans d i)), 1)) = (u : ℤ) * period κ (a * b) := by
    rw [ku, ← show radicalVector X f ⁻¹' {x | ∀ i, x i ∈ integralFiniteAdeles₈ K} = intRad K a b from Set.ext box]
    refine per _ _ _ _ (test_pi isTest_univ_ints) (fun i => ⟨?_, ?_⟩) fun I => ⟨isUni f _, ?_⟩
    · simp +contextual [Kron.along, edge, low, dotProduct]
    · rw [pt, Set.image_add_left]
      exact Set.ext fun x => forall_congr' fun j => add_mem_cancel_left (neg_mem ((box _).2 (dir_mem X _) j))
    · rw [mv]; simp only [map_sum, Equiv.trans_apply, ← pt]
      exact congrArg (fun x => sumVec _ (_, x)) (map_sum (Kron.ptHom X.P) _ I).symm
  refine ⟨?_, _, pre, exact_radTr κ hg ex, ?_⟩
  · obtain ⟨t, V, l, m, r, hr⟩ := h.monic _ (shift X) (fun m => homSpaceRep (Op.rad m, 1)) _ (dense_shift X) (isUni f) mv 1
    have := pre.dvd (e.trans d) l m
    rw [per, ku, sub_eq_iff_eq_add.1 hr, Int.cast_one] at this
    exact isUnit_of_dvd_unit (dvd_of_mul_left_dvd this) ((Commute.all _ r).isNilpotent_mul_right nil).isUnit_add_one
  · obtain ⟨v, hv⟩ := Tm.cube_fin (e.trans d).symm
    refine ⟨v * u, ?_⟩
    rw [hv, Units.val_mul, Int.cast_mul, mul_assoc, ← per, Units.smul_def, zsmul_eq_mul]
    exact congrArg (_ * kuhn _ ·) (funext fun I => congrArg (Op.rad ·, 1) (Finset.sum_equiv (e.trans d).symm (fun x => (@Finset.mem_filter _ _ (_) _ x).trans (by simp)) (by simp)))

theorem exists_sign : ∃ u : ℤˣ, ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (φ : R →ₐ[ℤ_[p]] A) S,
    IsFace X S 1 (mass ((u : ℤ) * φ (period κ (a * b)))) (φ ∘ kernel κ _ _ ·) (φ ∘ kernel κ a a ·) (φ ∘ kernel κ b b ·) := by
  obtain ⟨un, T, h, ex, u, per⟩ := exists_preTrace a b κ nil
  obtain ⟨v, c, co, e⟩ := h.coh κ ex
  obtain ⟨r, hr⟩ : ∃ r, r * ((u : ℤ) * period κ (a * b)) = 1 := ((u.isUnit.map (Int.castRingHom R)).mul un).exists_left_inv
  have te {O U} (t : IsTest O U) : IsTest (parSite a b X ∅ (1 : Kˣ →* R)).dom U := t.of_sub fun _ _ _ => False.elim
  refine ⟨u * v, fun A _ _ φ S => ?_⟩
  rw [← map_intCast φ, ← map_mul]
  refine ⟨?_, _, h.isRadTrace φ (per ▸ hr), fun s U => φ (c s U), ⟨by ext; simp [co.nil], fun s al U U' t t' j => ?_, fun s U al t j => ?_, ?_⟩, fun s U al t => ?_⟩
  · generalize φ _ = m
    refine ⟨Unit, inferInstance, inferInstance, inferInstance, fun _ => 1, fun U => if () ∈ U then m else 0, continuous_const, by simp, fun U U' _ _ j => ?_, rfl⟩
    have := j.notMem_of_mem_left (a := ())
    by_cases () ∈ U <;> simp [*]
  · exact (congrArg φ (co.dist s al U U' (te t) (te t') j)).trans (map_add ..)
  · rw [co.supp s U al (te t) j, map_zero]
  · rintro _ ⟨γ, m, rfl⟩ s U al t
    rw [← co.sym _ ⟨γ, m, rfl⟩ s U al (te t)]
    simp only [MonoidHom.one_apply, mul_one, map_mul]
    exact congrArg (· * _) (φ.commutes _).symm
  · rw [Pi.sub_apply, Pi.sub_apply, h.map_inflKer (Zeta.RankOneMeasure.kernel_cocycle X κ) (Zeta.RankOneMeasure.kernel_cocycle X κ) φ _ _ s t.univ, Function.comp_apply, ← map_sub,
      ← ArtinSoluble.Z.K.map_cob φ, e s U al (te t)]
    congr 1; push_cast
    linear_combination -((v : ℤ) * inflKer X T (prodKer (kernel κ a a) (kernel κ b b)) s U) * hr

end ArtinAllFields.EF.Op.KatzKernel
