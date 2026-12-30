import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusPoints.Main
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.GeometricLimit
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.StableSubspace
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.Purity
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.DetA
open FrobeniusDegreeDensity FrobeniusElementExistence₄ FibrationGenerators
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
theorem gen (hb : Base ka kb l) {a : A} (hN : Nice ka A a) : ∃ (c : ℕ) (F : FractionFieldGaloisGroup A), 1 ≤ c ∧ Deg ka F c ∧ (∀ g n, Deg ka g n → ∃ k, ∃ w ∈ G0 A, n = c * k ∧ g = F ^ k * w) ∧
    ∀ H : Subgroup (FractionFieldGaloisGroup A), IsClosed (H : Set (FractionFieldGaloisGroup A)) → G0 A ≤ H → F ∈ H → ∀ g, g ∈ H := by
  have := hb.1
  have h := ex_deg pts_holds hb hN
  obtain ⟨c1, F, c2⟩ := Nat.find_spec h
  have c3 := @Nat.find_min _ _ h
  generalize Nat.find h = c at *
  have : ∀ g n, Deg ka g n → ∃ k, ∃ w ∈ G0 A, n = c * k ∧ g = F ^ k * w := fun g n hg => by
    have : Deg ka ((F ^ (n / c))⁻¹ * g) (n % c) := fun x hx => (F ^ (n / c)).injective (by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, map_pow, deg_pow c2 _ x hx, hg x hx, ← pow_mul, ← pow_add, Nat.div_add_mod])
    have e : n % c = 0 := by
      by_contra e
      exact c3 (Nat.mod_lt n c1) ⟨by omega, _, this⟩
    exact ⟨n / c, _, deg_zero.1 (e ▸ this), by have := Nat.div_add_mod n c; omega, by simp⟩
  refine ⟨c, F, c1, c2, this, fun H h1 h2 h3 g => closure_minimal ?_ h1 (dense c1 c2 g)⟩
  rintro g ⟨n, hg⟩
  obtain ⟨k, w, hw, -, rfl⟩ := this g n hg
  exact mul_mem (pow_mem h3 k) (h2 hw)
theorem fd {F : FractionFieldGaloisGroup A} (h : ∀ H : Subgroup (FractionFieldGaloisGroup A), IsClosed (H : Set (FractionFieldGaloisGroup A)) → G0 A ≤ H → F ∈ H → ∀ g, g ∈ H) (T : LadicGaloisSystem l A) {M : ℕ} (hM : 1 ≤ M)
    (h1 : ∀ g, Geo g → (T.ρ g).val.det ^ M = 1) (h2 : (T.ρ F).val.det ^ M = 1) : T.HasFiniteDeterminant :=
  GeometricDeterminant.fd_of hM (h ((powMonoidHom M).comp (Matrix.detMonoidHom.comp (GenericPurity.M T))).ker
    (isClosed_eq ((continuous_matrix T.cont).matrix_det.pow M) continuous_const) h1 h2)
theorem tors (R : LadicGaloisSystem l A) (hs : R.Simple) (hf : R.HasFiniteDeterminant) {z} (hz : R.ρ z ∈ Subgroup.center _) {y} (hy : y ∈ (R.ρ z).val.charpoly.roots) : IsOfFinOrder y := by
  obtain ⟨la, hla⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
  have h2 : IsOfFinOrder (Matrix.GeneralLinearGroup.det (R.ρ z)) := by
    rw [← finite_powers]
    refine Set.Finite.of_finite_image (hf.subset ?_) Units.val_injective.injOn
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨z ^ k, by simp⟩
  have h3 : IsOfFinOrder (R.ρ z).val.det := (Units.coeHom _).isOfFinOrder h2
  rw [← hla] at h3 hy
  obtain ⟨v, v0, e⟩ := GenericPurity.eig.1 hy
  obtain rfl : la = y := smul_left_injective _ v0 (Eq.trans (by ext; simp [Matrix.vecMul_diagonal, mul_comm]) e)
  exact IsOfFinOrder.of_pow (n := R.d) (by simpa using h3) (by have := hs.1; omega)
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.DetA
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open FrobeniusDegreeDensity DetA FibrationGenerators
theorem det_of (h1 : WeightZeroRankOne) : Det := by
  intro ka kb _ _ _ l _ A _ _ _ a N R T hb hN hR hT h
  obtain ⟨c, F, c1, c2, -, c4⟩ := gen hb hN
  obtain ⟨M, m1, m2⟩ := GeometricDeterminant.geo_det h1 hb hN T hT
  choose E e1 e2 using fun i => (R i).fin
  obtain ⟨n, hn, g, hg, hz⟩ := cen_holds l (FractionFieldGaloisGroup A) (G0 A) F N (fun i => (R i).d) (fun i => (R i).ρ) closed_G0
    (eq_top_iff.2 fun g _ => c4 _ (Subgroup.isClosed_topologicalClosure _) (le_sup_left.trans (Subgroup.le_topologicalClosure _))
      (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers F))) g) (fun i => (R i).cont)
    ⟨⨆ i, E i, inferInstance, fun i g a b => le_iSup E i (e2 i g a b)⟩ fun i => (hR i).1.2
  have : (T.ρ (F ^ n * g)).val.det ∈ CommMonoid.torsion (PadicAlgCl l) := by
    rw [Matrix.det_eq_prod_roots_charpoly]
    refine Submonoid.multiset_prod_mem _ _ fun x hx => Submonoid.closure_le.2 ?_ (h _ x hx)
    rintro y ⟨i, hy | hy⟩
    · exact tors _ (hR i).1 (hR i).2 (hz i) hy
    · exact tors _ (hR i).1 (hR i).2 (by rw [map_inv]; exact inv_mem (hz i)) hy
  obtain ⟨K, k1, k2⟩ := isOfFinOrder_iff_pow_eq_one.1 this
  refine fd c4 T (M := M * (n * K)) (Nat.mul_pos m1 (Nat.mul_pos hn k1)) (fun g hg => by rw [pow_mul, m2 g hg, one_pow]) ?_
  have := congrArg (· ^ M) k2
  simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, Matrix.det_mul, Matrix.det_pow] at this
  rw [pow_right_comm, mul_pow, m2 g hg, mul_one, one_pow] at this
  rw [← this]; ring
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
