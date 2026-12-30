import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.KummerPeriod
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Exponential
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Defs
open PadicHodge
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  {A : Ab K 𝒢} {z : P.Roots p} {χ : Char p 𝒢} {s : Γ p} {k : ℤ} {h h' : Γ p → ℂ_[p]}

variable (K) in
theorem emb_surjective : Function.Surjective (emb K) :=
  fun τ => by
  let j := IsScalarTower.toAlgHom ℚ_[p] (Qp p) ℂ_[p]
  have : ∀ a, τ a ∈ j.range := fun a =>
    ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a).map τ).mem_range_algebraMap_of_minpoly_splits (K := Qp p) (IsAlgClosed.splits _)
  let f : K →ₐ[ℚ_[p]] Qp p := (AlgEquiv.ofInjectiveField j).symm.toAlgHom.comp (τ.codRestrict _ this)
  refine ⟨.ofBijective (f.liftNormal (Qp p)) (Algebra.IsAlgebraic.algHom_bijective _), AlgHom.ext fun a => ?_⟩
  exact (congrArg j (f.liftNormal_commutes (Qp p) a)).trans (congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply ⟨_, this a⟩))

theorem Kummer.isChar {μ : Γ p → (Qp p)ˣ} (e : ∀ g, μ g = A.toGal χ g) : P.IsChar K.fixingSubgroup μ := by
  have e : ∀ g : K.fixingSubgroup, μ g = χ (A.gal g) := fun g => Units.ext ((e g).trans (dif_pos g.2))
  refine ⟨fun a ha b hb => (e (⟨a, ha⟩ * ⟨b, hb⟩)).trans (by rw [map_mul, map_mul, ← e, ← e]), continuousOn_iff_continuous_restrict.2 ?_⟩
  exact (Units.continuous_val.comp (χ.continuous.comp A.gal.continuous)).congr fun g => congrArg Units.val (e g).symm

theorem IsExp.isCocycle (H : IsExp K z (A.toGal χ) s k h) : IsCocycle K (A.toGal χ) h := by
  obtain ⟨-, μ, c, Ω, e, -, x, hh⟩ := H
  have m := x.mem z A.odd K.fixingSubgroup_isOpen (Kummer.isChar e)
  refine ⟨fun a ha b hb => ?_, (((continuous_algebraMap (Qp p) ℂ_[p]).comp_continuousOn (m.2 .id)).div_const Ω).congr hh⟩
  rw [hh _ (mul_mem ha hb), hh a ha, hh b hb, show c (a * b) = c a + μ a * c b from m.1 a ha b hb, e]
  simp only [PadicComplex.coe_eq, map_add, map_mul]; ring

theorem IsExp.unique (H : IsExp K z (A.toGal χ) s k h) (H' : IsExp K z (A.toGal χ) s k h') :
    ∃ c : ℂ_[p], ∀ g ∈ K.fixingSubgroup, h' g = h g + c * (A.toGal χ g - 1) := by
  obtain ⟨-, μ, c, Ω, e, -, x, hh⟩ := H
  obtain ⟨-, μ', c', Ω', e', -, x', hh'⟩ := H'
  obtain rfl : μ = μ' := funext fun g => Units.ext ((e g).trans (e' g).symm)
  obtain ⟨a, a0, rfl, u, hu⟩ := (x.iff z A.odd K.fixingSubgroup_isOpen (Kummer.isChar e)).1 x'
  refine ⟨u / (a * Ω), fun g hg => ?_⟩
  rw [hh g hg, hh' g hg, sub_eq_iff_eq_add'.1 (show c' g - a * c g = μ g * u - u from hu g hg), e]
  simp only [PadicComplex.coe_eq, map_add, map_mul, map_sub]
  rw [add_div, mul_div_mul_left _ _ ((map_ne_zero _).2 a0)]; ring

theorem exists_det_exp_eps (U : Unif p K) {n : ℕ} {s : Fin n → Γ p} (hs : Function.Bijective (emb K ∘ s))
    {h : Fin n → Γ p → ℂ_[p]} (H : ∀ i, IsExp K z (A.toGal A.eps) (s i) 1 (h i)) :
    ∃ g : Fin (n + 1) → Γ p, (∀ j, g j ∈ K.fixingSubgroup) ∧ (p : ℝ) ^ U.f / rootDisc p K ≤
      ‖(Matrix.of (Matrix.vecCons (fun j => (A.toGal A.eps (g j) : ℂ_[p]) - 1) fun i => h i ∘ g)).det‖ := by
  obtain ⟨b, hb, disc⟩ : ∃ b : Module.Basis (Fin n) ℚ_[p] K, (∀ a : K, ‖a‖ ≤ 1 ↔ ∀ i, ‖b.repr a i‖ ≤ 1) ∧
      ‖(Matrix.of fun i j => s i (b j)).det‖ = rootDisc p K := by
    obtain ⟨b, h, d⟩ := exists_intBasis p K
    let e := Equiv.ofBijective _ hs
    refine ⟨b.reindex e.symm, fun a => by rw [h, e.surjective.forall]; simp only [b.repr_reindex_apply, e.symm_symm], ?_⟩
    rw [← d, ← Matrix.det_submatrix_equiv_self e, ← P.norm_toCp_eq, RingHom.map_det]
    simp only [b.reindex_apply]; rfl
  obtain ⟨N, hN, k⟩ := ((Filter.eventually_gt_atTop 1).and (Filter.eventually_all.2 fun j =>
    Kummer.eventually_exists_isKummerCocycle z (H := K.fixingSubgroup) (l := b j) fun g hg => hg (b j))).exists
  choose r κ kum lg using k
  obtain ⟨g, le⟩ := Kummer.exists_det z U b hb hN kum lg
  let M := Matrix.of fun i j => s i (P.padicLogarithm (r j 0))
  have dM : ‖M.det‖ = (((p : ℝ) ^ N) ^ n)⁻¹ * rootDisc p K := by
    rw [show M = (p : Qp p) ^ N • Matrix.of fun i j => s i (b j) by ext; simp [M, lg], Matrix.det_smul, norm_mul, disc, norm_pow, norm_pow,
      ← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap']; simp
  have p0 := P.Phase.pR0 (p := p); have r0 := rootDisc_pos (p := p) (K := K)
  have inv : ∀ k i, ∑ j, s k (P.padicLogarithm (r j 0)) * M⁻¹ j i = if k = i then 1 else 0 :=
    congrFun₂ (M.mul_nonsing_inv (norm_pos_iff.1 (by rw [dM]; positivity)).isUnit)
  have ε : ∀ g ∈ K.fixingSubgroup, A.toGal A.eps g = epsL g := fun g hg => (dif_pos hg).trans (congrArg _ (A.eps_gal _))
  let f := P.toPadicComplex₂.comp (algebraMap ℤ_[p] (Qp p))
  have : ∀ i, ∃ u c : ℂ_[p], ‖u‖ = 1 ∧ ∀ g ∈ K.fixingSubgroup,
      h i g = P.toPadicComplex₂ (∑ j, M⁻¹ j i * algebraMap _ _ (κ j g)) / u + c * ((A.toGal A.eps g : ℂ_[p]) - 1) := fun i => by
    obtain ⟨-, μ, -, -, e, w, -⟩ := H i
    obtain ⟨u, u1, x⟩ := Kummer.isExpAt kum (μ := μ) (s := s i) (fun g hg => (e g).trans (ε g hg)) (by simpa using w) (M⁻¹ · i)
      ((inv i i).trans (if_pos rfl)) fun g hg => by
        obtain ⟨k, hk⟩ := hs.2 (emb K (s i * g))
        have hk : ∀ a : K, s k a = s i (g a) := fun a => P.toPadicComplex₂.injective (DFunLike.congr_fun hk a)
        refine Eq.trans (by simp [lg, hk]) ((inv k i).trans (if_neg ?_))
        rintro rfl; exact hg fun a => (s k).injective (hk a).symm
    obtain ⟨c, hc⟩ := IsExp.unique ⟨le_rfl, μ, _, _, e, w, x, fun _ _ => rfl⟩ (H i)
    exact ⟨u, c, u1, hc⟩
  choose u c u1 hc using this
  refine ⟨fun j => g j, fun j => (g j).2, ?_⟩
  have ε' : ∀ j, (A.toGal A.eps (g j) : ℂ_[p]) = f (Kummer.cyc (g j).1) := fun j => congrArg _ (ε _ (g j).2)
  let Y := Matrix.of (Matrix.vecCons (Matrix.vecCons 1 0) fun i => Matrix.vecCons (c i) fun j => (u i)⁻¹ * P.toPadicComplex₂ (M⁻¹ j i))
  have dY : Y.det = (∏ i, (u i)⁻¹) * (P.toPadicComplex₂.mapMatrix M⁻¹.transpose).det := by
    rw [← Matrix.det_mul_column, Matrix.det_succ_row_zero, Fin.sum_univ_succ]; simp [Y]; rfl
  have : Matrix.of (Matrix.vecCons (fun j => (A.toGal A.eps (g j) : ℂ_[p]) - 1) fun i => h i ∘ fun j => g j) =
      Y * f.mapMatrix (Matrix.of fun j => Matrix.vecCons (Kummer.cyc (g j).1 - 1) (κ · (g j))).transpose := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases i using Fin.cases
    · simp [Y, ε']
    simp only [Y, Matrix.of_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Function.comp_apply, hc _ _ (g j).2, ε', RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.transpose_apply, map_sub, map_one, map_sum, map_mul, div_eq_inv_mul, Finset.mul_sum, mul_assoc]
    exact add_comm _ _
  rw [this, Matrix.det_mul, dY]
  simp only [← RingHom.map_det, Matrix.det_transpose, norm_mul, norm_prod, norm_inv, u1, f, RingHom.comp_apply, P.norm_toCp_eq, Kummer.norm_int,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, dM, inv_one, Finset.prod_const_one]
  exact (le_mul_of_one_le_right (by positivity) le).trans_eq (by field_simp)

end ArtinSoluble.C.Rec
