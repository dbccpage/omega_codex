import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionTwo.Part09
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.FromDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PairingRank
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PeriodPairing

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis)
open scoped Classical
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {ζ : S.K ≃+* S.K} {s : Module.End ℚ_[l] S.Z}
theorem hSubOneCoordinate_mem_of_rational (hZt : AutomorphismActsOnCover S ζ s) {x : S.K} (hx : S.CoverSeriesCondition x) (p : PolarIndex r) : hSubOneCoordinate S ζ p x ∈ k.1 := by
  have hT : IsClosed (k.1.toSubfield.toSubring : Set ℂ_[l]) := by
    have := k.2
    exact Submodule.closed_of_finiteDimensional k.1.toSubalgebra.toSubmodule
  have hι : ∀ o, S.C.ι o ∈ k.1.toSubfield.toSubring := fun o => by
    rw [S.V.md.1]
    exact (Subring.closure_le (t := k.1.toSubfield.toSubring)).2 (fun c hc => hc.1) o.2
  have h1 : ζ x - x ∈ CoeffSubringSeries S.C k.1.toSubfield.toSubring hT := Subring.sub_mem _ (fun j n => (hZt.2.2.2.1 x hx).2 j n) fun j n => hx.2 j n
  exact h_mem_coeffSubringSeries S.C _ hT hι h1 _ _
theorem exists_linearIndependent_projection_sub {a : κ} {ε : ℤˣ} (E : El P b a ε) (X : ModelInDiscsAtInfinity M τ S.C) (z : ConstantPreservingAut₃ Ω F) (V : Submodule ℚ_[l] S.Z) (n : ℕ) (gV : Au l → V →ₗ[ℚ_[l]] V) (j : Fin (4 * n) → CoverHom E S)
    (h1 : M.ActsWithinComponentClasses k τ) (h2 : OnK z 1) (h3 : z.σ M.t = M.t) (h4 : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ * z.σ = z.σ * (τ σ).σ) (h5 : ∀ y x, X.PicardSequenceMapsTo y x → X.PicardSequenceMapsTo (Pic.push z ∘ y) (s x))
    (h6 : V = Submodule.span ℚ_[l] {x | ∃ u, S.at u 0 = 0 ∧ x = s u - u}) (h7 : FiniteDimensional ℚ_[l] V) (h8 : finrank ℚ_[l] V = 2 * n)
    (h9 : ∀ σ, IsIsometryFixingField k σ → (∀ x, (gV σ x).1 = S.V.g σ x) ∧ algebraMap _ ℂ_[l] (LinearMap.det (gV σ)) = chi σ ^ n)
    (h10 : ∀ i, (∃ T : Tm E S E.toSv, T.ComputesComposite (j i) LinearMap.id) ∧ ∀ σ, IsIsometryFixingField k σ → j i ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j i) (h11 : LinearIndependent ℚ_[l] fun i => j i ∘ₗ V.subtype)
    (hZ : AutomorphismActsOnCover S ζ s) (hex : ∀ x, X.ex (z.σ x) = ζ (X.ex x))
    (hcl : ∀ (T : Tm E S E.toSv) (W : DoubleSeries S E.toSv) (α w : W.K) (K : CoverHom E S) (K' : E.toSv.Z →ₗ[ℚ_[l]] E.toSv.Z), T.ComparesIdealsNearOne W α w → T.ComputesComposite K K' →
      ∃ (T' : Tm E S E.toSv) (α' w' : W.K), T'.ComparesIdealsNearOne W α' w' ∧ T'.ComputesComposite (K ∘ₗ s) K' ∧ ∀ γ, W.la w' γ = ζ.symm (W.la w γ)) :
    ∃ x : Fin n → S.K, LinearIndependent ℂ_[l] fun i => S.C.co (S.C.h (ζ (x i) - x i)) := by
  obtain ⟨ω, hOm, hω⟩ := hO3 l f r r k ρ R Ω κ P b a ε E S S
  obtain ⟨m, x', θw, -, -, -, hpair, hrank⟩ := pairing_rank_of_hypotheses hC3 hG3 hG4 hBd hO1 hO4 hD2 l f r r k ρ R Ω κ P b a ε E S S F M τ X F M τ X z s V n 0 gV j
    (fun i => i.elim0) (fun i => i.elim0) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (fun i => i.elim0) (fun x _ => by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact classLog_zero S.C.toCe hN1 hN3 (bundledCover_splitting_padic_condition hL3 S) _ S.V.md.2.2.1) ζ s hZ hex h5 hcl ω hOm hω
  let vec : S.K → LaurentCoefficientFamily r ℂ_[l] := fun a => S.C.co (S.C.h (ζ.symm a - a))
  let A := Fintype.linearCombination ℂ_[l] (fun i => vec (x' i))
  let B := Fintype.linearCombination ℂ_[l] (fun i => fun v : V => θw i v.1)
  let e : (Fin m → ℂ_[l]) → S.K := fun c => ∑ i, S.C.c (c i) * S.C.h (ζ.symm (x' i) - x' i)
  have hcoe : ∀ c, S.C.co (e c) = A c := by
    intro c; simp only [e, A, Fintype.linearCombination_apply, map_sum, coeff_const_mul_eq_smul, vec]
  have hre : ∀ c u, S.at u 0 = 0 → S.C.re (e c * ω u) = ∑ i, c i * θw i (s u - u) := by
    intro c u hu
    simp only [e, Finset.sum_mul, bundledCover_residue_sum, mul_assoc, re_const_mul, hpair _ u hu]
  have hB0 : ∀ c, (∀ u, S.at u 0 = 0 → ∑ i, c i * θw i (s u - u) = 0) → B c = 0 := by
    intro c hc
    let Φ : S.Z →ₗ[ℚ_[l]] ℂ_[l] := ∑ i, c i • θw i
    have hΦ : ∀ z, Φ z = ∑ i, c i * θw i z := by intro z; simp [Φ, LinearMap.sum_apply]
    have hV : V ≤ LinearMap.ker Φ := by
      rw [h6, Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hΦ]; exact hc u hu
    funext v
    simp only [B, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hΦ]; exact hV v.2
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have h0 : e c = 0 := bundledCover_eq_zero_of_co_eq_zero S (by rw [hcoe]; exact hc)
    apply hB0; intro u hu; rw [← hre c u hu, h0, zero_mul]
    simp [Lr.re]
  have hrA := LinearMap.finrank_range_add_finrank_ker A
  have hrB := LinearMap.finrank_range_add_finrank_ker B
  have hkAB := Submodule.finrank_mono hker
  have hgB : n ≤ finrank ℂ_[l] (LinearMap.range B) := by
    rw [Fintype.range_linearCombination]; exact hrank
  have hn : n ≤ finrank ℂ_[l] (Submodule.span ℂ_[l] (Set.range fun i => vec (x' i))) := by
    rw [← Fintype.range_linearCombination]
    change n ≤ finrank ℂ_[l] (LinearMap.range A)
    omega
  have : FiniteDimensional ℂ_[l] (Submodule.span ℂ_[l] (Set.range fun i => vec (x' i))) := FiniteDimensional.span_of_finite ℂ_[l] (Set.finite_range _)
  obtain ⟨fv, hmem, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ_[l] (Set.range fun i => vec (x' i))
  choose idx hidx using hmem
  refine ⟨fun i => ζ.symm (x' (idx (Fin.castLE hn i))), ?_⟩
  have e2 : (fun i => S.C.co (S.C.h (ζ (ζ.symm (x' (idx (Fin.castLE hn i)))) - ζ.symm (x' (idx (Fin.castLE hn i)))))) = (LinearEquiv.neg ℂ_[l]).toLinearMap ∘ (fv ∘ Fin.castLE hn) := by
    funext i
    simp only [RingEquiv.apply_symm_apply, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.neg_apply, ← hidx, vec]
    rw [← neg_sub, map_neg, map_neg]
  rw [e2]
  exact (hli.comp _ (Fin.castLE_injective hn)).map' _ (LinearEquiv.ker _)
theorem exists_coordinates_independent_and_surjective (X : ModelInDiscsAtInfinity M τ S.C) (V : Submodule ℚ_[l] S.Z) (hSr : M.ActsWithinComponentClasses k τ) (hZt : AutomorphismActsOnCover S ζ s) (hTz : ∀ z, S.at z 0 = 0 → s z - z ∈ V) (n : ℕ) (x : Fin n → S.K)
    (hx : LinearIndependent ℂ_[l] fun i => S.C.co (S.C.h (ζ (x i) - x i))) :
    ∃ p : Fin n → PolarIndex r, (∀ c : Fin n → k.1, (∀ v ∈ V, ∑ i, P.al (c i) * S.V.lg (p i) v = 0) → c = 0) ∧
      ∀ y : Fin n → k.1, ∃ d : S.D.Γ → k.1, ∀ t, ∑ γ, (d γ : ℂ_[l]) * hSubOneCoordinate S ζ (p t) (DiscMonomial₂ S γ.1.1 (-(γ.1.2 + 1 : ℤ))) = y t := by
  let v : Fin n → (Fin (r + 1) × ℤ → ℂ_[l]) := fun j q => S.C.co (S.C.h (ζ (x j) - x j)) q.1 q.2
  have hv : LinearIndependent ℂ_[l] v := by
    let U : (Fin (r + 1) → ℤ → ℂ_[l]) →ₗ[ℂ_[l]] (Fin (r + 1) × ℤ → ℂ_[l]) :=
      { toFun := fun f q => f q.1 q.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hU : LinearMap.ker U = ⊥ := LinearMap.ker_eq_bot.2 fun f f' h => by
      funext j n; exact congrFun h (j, n)
    exact hx.map' U hU
  obtain ⟨q, hq⟩ := exists_linearIndependent_columns n v hv
  have hneg : ∀ i, (q i).2 < 0 := by
    intro i
    by_contra hn'
    have hn := not_lt.1 hn'
    apply hq.ne_zero i
    funext j
    exact ((S.C.ft _).2.2.2.1 (splitting_h_h S.C _)).1 (q i).1 (q i).2 hn
  let p : Fin n → PolarIndex r := fun i => ((q i).1, (-(q i).2 - 1).toNat)
  have hpo : ∀ j i, po (S.C.co (S.C.h (ζ (x j) - x j))) (p i) = v j (q i) := by
    intro j i
    have h1 : -(((-(q i).2 - 1).toNat : ℕ) + 1 : ℤ) = (q i).2 := by
      have := hneg i; rw [Int.toNat_of_nonneg (by omega)]; ring
    show S.C.co _ (q i).1 (-(((-(q i).2 - 1).toNat : ℕ) + 1 : ℤ)) = _
    rw [h1]
  have key : ∀ c : Fin n → k.1, (∀ x, PolarCombination S ζ p c x = 0) → c = 0 := fun c h => by
    have hcol : ∑ i, (c i : ℂ_[l]) • (fun j => v j (q i)) = 0 := funext fun j => by
      have := h (x j)
      unfold PolarCombination at this
      simp only [hpo] at this
      simpa [Finset.sum_apply, smul_eq_mul] using this
    funext i
    exact Subtype.ext (Fintype.linearIndependent_iff.1 hq _ hcol i)
  have hK := periodRelationTransfer_of_inertia hKz hN1 hN2 hN3 hL3 hM9 hW1 picDivisibleCharZeroOrFinite_holds (existsInertiaMovingSecondOrder_holds (inertiaFixedNormMemBase_of hSd_Ax))
  refine ⟨p, fun c hc => key c (hK l f r k ρ R Ω κ P b S F M τ X ζ s V hSr hZt hTz n p c hc), fun y => ?_⟩
  let a : Fin n → S.D.Γ → k.1 := fun t γ => ⟨hSubOneCoordinate S ζ (p t) (DiscMonomial₂ S γ.1.1 (-(γ.1.2 + 1 : ℤ))), hSubOneCoordinate_mem_of_rational hZt (discMonomial_rational S _ _) _⟩
  have hrow : ∀ c : Fin n → k.1, (∀ γ, ∑ t, c t * a t γ = 0) → c = 0 := fun c hc => key c fun x => by
    rw [polarCombination_eq_projection S ζ p c (fun y hy => (hZt.1 y).2.1 hy) (fun y hy => (hZt.1 y).2.2 hy) x, eq_sum_discMonomial_of_projection_eq S (S.C.h x) (splitting_h_h S.C x), ← polarCombinationHom_apply, map_sum]
    refine Finset.sum_eq_zero fun g hg => ?_
    have e0 : PolarCombination S ζ p c (DiscMonomial₂ S g.1 (-(g.2 + 1 : ℤ))) = 0 := by
      have := congrArg Subtype.val (hc ⟨g, hg⟩)
      simpa [a, PolarCombination, hSubOneCoordinate] using this
    rw [polarCombinationHom_apply, psi_const_mul S ζ p c hZt.2.2.1, e0, mul_zero]
  obtain ⟨d, hd⟩ := exists_solution_of_rows_independent n a hrow y
  exact ⟨d, fun t => by simpa [a] using congrArg Subtype.val (hd t)⟩
end ProPGrothendieck.ProPGrothendieckLemmas
