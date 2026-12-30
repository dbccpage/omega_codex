import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.EpsilonFactorTwist
noncomputable section
namespace ArtinSoluble.L.Fix.EulerPolynomialTwist
open Filter Fam Fam.FamilyFunctionalEquation Z.Form Z.Form.FC
open Z (Form IsPadicAvatar₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {k : GQ → ℤ} {π : Form} {v : QPlace} {χ : GQ → ℂ_[p]}
  {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

open Matrix in
theorem det_diag {x : LocalCorrespondence.LF} {n} {U : LocalCorrespondence.WD x n} (N : U.N = 0) (X : GL (Fin n) ℂ) {d : x.W → Fin n → ℂ}
    (h : ∀ u, U.ρ u * X.1 = X.1 * diagonal (d u)) {S : Finset (Fin n)} (hS : ∀ j, j ∈ S ↔ ∀ u, LocalCorrespondence.LF.deg u = 0 → d u j = 1) (Φ) (t : ℂ) :
    LinearMap.det (1 - t • frob U Φ) = ∏ j ∈ S, (1 - t * d Φ j) := by
  obtain ⟨f, hf⟩ : ∃ f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), ∀ u y, f (U.ρ u *ᵥ y) = diagonal (d u) *ᵥ f y := by
    refine ⟨(GeneralLinearGroup.toLin X⁻¹).toLinearEquiv, fun u y => ?_⟩
    change X⁻¹.1 *ᵥ _ = _ *ᵥ X⁻¹.1 *ᵥ y
    rw [mulVec_mulVec, mulVec_mulVec, (Units.eq_mul_inv_iff_mul_eq X).2 (h u), mul_assoc, X.inv_mul_cancel_left]
  have mem (y) : y ∈ U.inertiaInvariantsKerMonodromy ↔ ∀ i ∉ S, f y i = 0 := by
    simp only [mem_inertiaInvariants_ker_monodromy₂, N, zero_mulVec, and_true, ← f.injective.eq_iff (b := y), hf]
    simp only [funext_iff, mulVec_diagonal, hS, mul_left_eq_self₀]
    exact ⟨fun h i => not_imp_comm.1 fun ne u e => (h u e i).resolve_right ne,
      fun h u e i => or_iff_not_imp_left.2 fun ne => h i fun k => ne (k u e)⟩
  let e : U.inertiaInvariantsKerMonodromy ≃ₗ[ℂ] (S → ℂ) := .ofBijective (LinearMap.funLeft ℂ ℂ Subtype.val ∘ₗ f.toLinearMap ∘ₗ U.inertiaInvariantsKerMonodromy.subtype)
    ⟨fun y z h => Subtype.ext (f.injective (funext fun i =>
      if m : i ∈ S then congrFun h ⟨i, m⟩ else ((mem _).1 y.2 i m).trans ((mem _).1 z.2 i m).symm)),
      fun y => ⟨⟨f.symm fun i => if m : i ∈ S then y ⟨i, m⟩ else 0, (mem _).2 fun i m => by simp [m]⟩, funext fun i => by simp⟩⟩
  have he (y i) : e y i = f y.1 i := rfl
  rw [← Finset.prod_coe_sort S, ← det_diagonal, ← LinearMap.det_toLin', ← LinearMap.det_conj _ e]
  refine congrArg _ (LinearMap.ext (e.surjective.forall.2 fun y => funext fun i => ?_))
  simp [he, frob_val, hf, mulVec_diagonal]
  ring

open Classical in
theorem det_twist {x : LocalCorrespondence.LF} {n} {V V' U : LocalCorrespondence.WD x n} (N : V.N = 0) {d : x.W → Fin n → ℂ} (hd : ∀ u, V.ρ u = .diagonal (d u))
    (i : V.Iso V') (X : GL (Fin n) ℂ) {c b : x.W → ℂ} (hN : U.N * X.1 = X.1 * V'.N) (hX : ∀ u, U.ρ u * X.1 = c u • (X.1 * V'.ρ u))
    {s y : ℝ} (e : ∀ u, c u = b u * (x.q : ℂ) ^ (LocalCorrespondence.LF.deg u * -y : ℂ)) {Φ} (hΦ : LocalCorrespondence.LF.deg Φ = -1) (t : ℂ) :
    LinearMap.det (1 - (t * (x.q : ℂ) ^ (-((s + y : ℝ) : ℂ))) • frob U Φ) =
      (∏ j with ∀ u, LocalCorrespondence.LF.deg u = 0 → d u j * b u = 1, (1 - .C ((x.q : ℂ) ^ (-s : ℂ) * (d Φ j * b Φ)) * .X) : Polynomial ℂ).eval t := by
  obtain ⟨Y, kN, kY⟩ := i
  replace kN : V'.N = 0 := by simpa [N] using kN
  replace kY (u) : V'.ρ u * Y.1 = Y.1 * V.ρ u := by simpa using kY u
  rw [Polynomial.eval_prod]
  refine (det_diag (by simpa [kN] using hN) (X * Y) (d := fun u => c u • d u) (fun u => ?_) (fun j => ?_) Φ _).trans
    (Finset.prod_congr rfl fun j _ => ?_)
  · rw [Units.val_mul, ← mul_assoc, hX, smul_mul_assoc, mul_assoc, kY, hd, Matrix.diagonal_smul, mul_smul_comm, mul_assoc]
  · simp +contextual [e, mul_comm]
  · rw [show (-s : ℂ) = -((s + y : ℝ) : ℂ) + y by simp, Complex.cpow_add _ _ (q_ne _)]
    simp [e, hΦ]; ring

theorem exists_img {K : IntermediateField ℚ Qb} [NumberField K] (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (wt : HasWt B (C.Zeta.grp K) χ 0) {η : AutomorphicRepresentationsGL.Hecke K}
    (av : IsPadicAvatar₂ B.ι η χ) (v) {w} (e : w = C.Zeta.pl K v) :
    ∃ i, RegularReciprocity.St.Over w i ∧ ∀ u, ∃ g ∈ C.Zeta.grp K, RegularReciprocity.St.IsWeilGroupImage i u g ∧ χ g = B.ι (η.loc w (a (LocalCorrespondence.lf w) u)) := by
  have key (x : WeilDeligneTheory.Pt) : ∃ i, RegularReciprocity.St.Over x.v i ∧ ∀ u, ∃ g : x.W, RegularReciprocity.St.IsWeilGroupImage i u g ∧ WeilDeligneTheory.weilReciprocityMap x g = a (LocalCorrespondence.lf x.v) u := by
    obtain ⟨⟨_, c, tp, ι, p1, p2, θ, p3, p4, p5, p6⟩, e, e'⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf x.v) x (.refl _) ⟨fun _ => rfl, rfl⟩
    dsimp only at e
    obtain rfl := e.symm
    obtain rfl : c = .refl _ := e'
    obtain ⟨mA, -⟩ := LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r L _ ⟨_, _, tp, ι, p1, p2, θ, p3, p4, p5, p6⟩
    exact ⟨ι, p1, fun u => ⟨θ u, p3 u, Units.ext (mA u).symm⟩⟩
  subst e
  obtain ⟨i, ov, h⟩ := key (Z.PadicHeckeCharacter.pt K v)
  refine ⟨i, ov, fun u => ?_⟩
  obtain ⟨g, m, e⟩ := h u
  exact ⟨g, Z.PadicHeckeCharacter.mem_grp g, m, (recip_eq wt av g).trans (congrArg (fun z => B.ι (η.loc (C.Zeta.pl K v) z)) e)⟩

end ArtinSoluble.L.Fix.EulerPolynomialTwist
