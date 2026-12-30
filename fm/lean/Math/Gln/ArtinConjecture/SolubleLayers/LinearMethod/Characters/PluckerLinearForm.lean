import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.OverconvergentValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Interpolation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.FarTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Hartogs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
noncomputable section
namespace ArtinSoluble.L.CharacterCase.PluckerOverconvergence
open L.Loc Filter Topology IsLocalRing
open C.Rec (CompletedUnramifiedIntegers M Pole)
open scoped C.Rec.Symb
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝔈 : Curve p} {F : Loc.Model 𝔈 K}
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {E : Edge p 𝒢}

section
variable (R : Subring ℂ_[p]) [C.Rec.IsRingOfIntegersOfClosed R]

theorem ev_eq {δ : Chars 𝒢 ℂ_[p]} {χ : C.Rec.Char p 𝒢} (h : ∀ g, (δ g : ℂ_[p]) = χ.toC g) (x : Iwasawa R 𝒢) : ev R.subtype x δ = χ.val x := by
  refine Tendsto.limUnder_eq (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_)
  obtain ⟨U, hU⟩ := C.Rec.IwasawaFamilies.exists_open χ hε
  filter_upwards [eventually_le_atBot U] with V hV
  let _ : Fintype (𝒢 ⧸ V.toSubgroup) := .ofFinite _
  rw [mem_closedBall_iff_norm', Finsupp.sum_fintype _ _ (by simp)]
  simp only [h, smul_eq_mul, mul_comm (χ.toC _)]
  exact C.Rec.IwasawaFamilies.riemann (U := V) (fun g m => (hU g (hV m)).le) x

variable [IsDiscreteValuationRing R]

theorem norm_lt (a : R) (h : a ∈ maximalIdeal R) : ‖a.1‖ < 1 := not_le.1 (mt C.Rec.IwasawaFamilies.isUnit_iff.2 h)
theorem isPoint : IsPoint R.subtype := isPoint_of_norm C.Rec.IwasawaFamilies.norm_coe (norm_lt R)
theorem complete : IsAdicComplete (maximalIdeal R) R := by
  obtain ⟨π, h⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [h.maximalIdeal_eq]; exact C.Rec.LF.isAdicComplete (norm_lt R π h.1)
end

theorem far_fst (S : Vec.Site K E) : Tendsto Prod.fst (S.far 𝔈 ℂ_[p]) (Vec.far 𝔈 K) := tendsto_inf_left tendsto_fst
theorem far_snd (S : Vec.Site K E) : Tendsto Prod.snd (S.far 𝔈 ℂ_[p]) (E.near ℂ_[p]) := tendsto_inf_left tendsto_snd

theorem far_ne (S : Vec.Site K E) (η : C.Rec.Char p 𝒢) :
    ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ χ : C.Rec.Char p 𝒢, (∀ g, (y.2 g : ℂ_[p]) = χ.toC g) → χ ≠ η :=
  (((E.tendsto_norm_t ℂ_[p]).comp (far_snd S)).eventually_ne (η.norm_sub_one E.γ).ne').mono fun y h χ k e => h (by rw [← e, ← k]; rfl)

theorem coef_one (φ : GL (Fin 1) K → ℂ_[p]) : Vec.coef .one (fun k => .of fun _ _ => φ k) = φ := by
  have (g : GL (Fin 1) K) u v : Weight.one.loc (1 : Kˣ →ₜ* ℂ_[p]ˣ) g u v = 1 := by
    have a : Weight.one.shift = 0 := rfl
    have b u v : Weight.one.poly u v = 1 := rfl
    simp [Weight.twist, Weight.tens, Weight.rep, Weight.ρ, a, b]
  have c : Fintype.card Weight.one.d = 1 := rfl
  ext k
  simp [Vec.coef, Matrix.trace, Matrix.mul_apply, this, c]

theorem exists_sum {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]
    {ι : Λ →+* ℂ_[p]} (hι : IsPoint ι) (j : Z2 p →+* Λ) (hj : ∀ z, ι (j z) = (z : PadicAlgCl p)) (V : Vec.Vectors F .one) (S : Vec.Site K E)
    (t : Bool) (r : Pole p (F.Idx 1) → Iwasawa Λ 𝒢) : ∃ x : E.𝔸 Λ, Bdry.IsOver x ∧ ∃ o, ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn t .one y.1.χ →
      HasSum (fun α => ev ι (r α) y.2 * dilate (y.1.n / 2 : ℕ) (F.tM t .one y.1.χ (fun g => if ‖g 0 0‖ = 1 then 1 else 0) o o) α)
        (V.u t 1 y.1.n y.1.χ * E.val ι x y.2) := by
  let _ := j.toAlgebra
  let _ : Unique Weight.one.d := inferInstanceAs (Unique Unit)
  set φ : GL (Fin 1) K → ℂ_[p] := fun g => if ‖g 0 0‖ = 1 then 1 else 0
  have mem (g : GL (Fin 1) K) : g ∈ Vec.cpt K 1 ↔ ‖g 0 0‖ = 1 := by simp +contextual [Vec.cpt, Fin.forall_fin_one]
  have eφ : φ = (Vec.cpt K 1).indicator 1 := by classical ext; simp only [φ, Set.indicator_apply, mem, Pi.one_apply]
  have cc : IsCc φ := eφ ▸ ⟨(LocallyConstant.indicator 1 Vec.RationalInterpolation.isClopen_cpt).2, .intro Vec.RationalInterpolation.isCompact_cpt fun _ h => Set.indicator_of_notMem h _⟩
  replace cc : IsCc fun k => (.of fun _ _ => φ k : Weight.one.End K ℂ_[p]) :=
    ⟨cc.1.comp fun c => Matrix.of fun _ _ => c, cc.2.comp_left (g := fun c => Matrix.of fun _ _ => c) rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Vec.lat K Λ .one, ∀ k, ι (f.1 k) = φ k := by
    have (k : GL (Fin 1) K) : (((if ‖k 0 0‖ = 1 then 1 else 0 : Z2 p) : PadicAlgCl p) : ℂ_[p]) = φ k := by dsimp only [φ]; split_ifs <;> rfl
    refine ⟨⟨_, Submodule.subset_span ⟨fun k => if ‖k 0 0‖ = 1 then 1 else 0, ?_, rfl⟩⟩, fun k => (hj _).trans (this k)⟩
    simp only [Set.mem_setOf_eq, this]
    exact ⟨eφ ▸ Set.support_indicator_subset, _, cc, (coef_one φ).symm⟩
  have val := (V.isVectors S Λ).value t f ℂ_[p] ι hι hj 1 Unit 1 _ (fun _ => cc) (fun _ z k => by
    have : (Vec.cen 1 F z * k) 0 0 = Vec.ofUnramifiedQuadraticIntegers F z * k 0 0 := by simp [Vec.cen, Matrix.mul_apply, Matrix.algebraMap_matrix_apply]
    simp only [φ, this, norm_mul, Vec.FarTwistSite.norm_ofUnramifiedQuadraticIntegers, one_mul, MonoidHom.one_apply, Units.val_one, one_smul]) (by simp [coef_one, hf])
  obtain ⟨c, nl⟩ := (V.isVectors S Λ).null t f
  have nl' := nl.mul_left (m := 0) (y := fun α => algebraMap _ _ (r α)) fun _ => Bdry.over_algebraMap _
  obtain ⟨x, ⟨m, hx⟩, tn⟩ := nl'.exists_sum
  obtain ⟨n, hn⟩ := nl'.bdd
  refine ⟨x, ⟨c, m, hx⟩, default, ?_⟩
  filter_upwards [val, (far_snd S).eventually ((E.eventually_conv hι c).and (Vec.CoefficientExtension₂.val_mul hι ⟨c, nl⟩))] with y val ⟨cv, mul⟩ pos
  have : HasSum (fun α => E.val ι (algebraMap _ _ (r α) * V.a S Λ t f α) y.2) (E.val ι x y.2) :=
    (Bdry.Conv.tendsto cv hx tn).congr fun s => Bdry.Conv.val_sum cv s fun α _ => hn α
  refine (this.mul_left _).congr_fun fun α => ?_
  rw [mul, mul_left_comm]
  refine congrArg _ (Eq.trans ?_ (val pos α))
  simp only [Vec.tf, Fintype.sum_unique, Matrix.of_apply, Pi.one_apply, smul_eq_mul, mul_one]
  try rfl

open C.Rec in
theorem form_act {ι : Type} [Fintype ι] [DecidableEq ι] {G : C.Rec.Cover p K ι} {I v} (h : G.IsBase I v) {χ : K →*₀ ℂ_[p]} {k} (hχ : HasIntegerWeights χ k)
    (hk : ∀ i, 1 ≤ k (I i)) {U : Unif p K} {ν : M p ι →L[ℂ_[p]] ℂ_[p]} (hν : ∀ α ∈ G.cob U (χ U.π), ν α = 0) {b : K} (b0 : b ≠ 0) :
    χ b * ν (G.act b (G.frac I v (onUnits (smooth χ k)) k)) = ν (G.frac I v (onUnits (smooth χ k)) k) := by
  have := hν _ (CoverLemmas.frac_smul_base U h hχ hk (inv_ne_zero b0))
  rw [ν.map_sub, sub_eq_zero, show smooth χ k b⁻¹ = (χ b / algChar k b)⁻¹ from map_inv₀ (LF.smoothHom χ k) b] at this
  rw [(h.fractionHypotheses_smooth hχ hk).act_frac b0, ← CoverLemmas.frac_base (Ψ := fun x => onUnits (smooth χ k) (b * x)) (inv_ne_zero b0)]
  simp only [mul_inv_cancel_left₀ b0, ν.map_smul, this, smul_eq_mul]
  have := LF.algChar_ne k b0
  have := (map_ne_zero χ).2 b0
  field_simp

end ArtinSoluble.L.CharacterCase.PluckerOverconvergence
