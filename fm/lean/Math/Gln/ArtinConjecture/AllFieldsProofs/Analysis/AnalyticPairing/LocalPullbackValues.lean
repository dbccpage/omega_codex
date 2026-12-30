import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology IsLocalRing
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {F : Model 𝔈 K}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

theorem LocPull.isPoint (K : PField p) [FiniteDimensional ℚ_[p] K] : IsPoint (algebraMap (NormalClosureIntegers K) ℂ_[p]) := by
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible (NormalClosureIntegers K)
  refine ⟨1, ‖ϖ.1‖, norm_nonneg _, not_le.1 fun l => h.not_dvd_one (NormalClosureIntegers.dvd_iff.2 (by simpa using l)), fun k a m => ?_⟩
  rw [h.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, NormalClosureIntegers.dvd_iff] at m
  rw [CritCl.norm_algebraMap_OK]; simpa using m

theorem LocPull.exists_values {Γ : Matrix (Vec.Two N F) (Vec.Two N F) (Q2 p)} (hΓ : IsUnit Γ) {c m : ℕ}
    {X : Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K)} (hX : Bdry.Null c X) (hm : ∀ a, (X a).Over c m) :
    ∃ B : Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K), Bdry.Null (c + 1) B ∧ (∀ b, (B b).Over (c + 1) m) ∧
      ∀ χ : Chars G ℂ_[p], E.Conv (algebraMap (NormalClosureIntegers K) ℂ_[p]) (c + 1) χ → ∃ v : C.Rec.M p (Vec.Two N F),
        (∀ a, v a = E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (X a) χ) ∧
        ∀ b, E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (B b) χ = 𝔈.pull Γ v b := by
  obtain ⟨B, hB, l⟩ := Vec.CoefficientExtension₂.exists_mat hX
    (M := fun a b => algebraMap (NormalClosureIntegers K) (Iwasawa (NormalClosureIntegers K) G) (algebraMap (Z2 p) (NormalClosureIntegers K) (𝔈.mat Γ a b))) fun a k => by
    filter_upwards [NormedAddGroup.tendsto_nhds_zero.1 (𝔈.null_mat hΓ a) _ (pow_pos (Pow.inv_p_pos p) k)] with b hb
    obtain ⟨z, e⟩ := Vec.CoefficientExtension₂.pow_dvd.2 hb.le
    rw [e, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (E.natCast_mem_I _) k)
  have hm' (a) : (X a).Over (c + 1) m := (hm a).mono c.le_succ le_rfl
  have hB' (b) : (B b).Over (c + 1) m := (l b).over (.of_forall fun s => .sum _ fun a _ => (hm' a).smul _)
  refine ⟨B, hB, hB', fun χ o => ?_⟩
  have t0 : Tendsto (fun a => E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (X a) χ) cofinite (𝓝 0) := by
    refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε o.norm_lt
    filter_upwards [(Vec.CoefficientExtension₂.null_mono hX c.le_succ).2 j] with a ha
    have k := o.norm_le ha
    have t0 : 0 < ‖E.t χ‖ := o.pos
    rw [o.val_inv_pow_mul (hm' a), norm_smul, norm_inv, norm_pow, pow_zero, inv_one, inv_mul_le_one₀ (by positivity)] at k
    exact k.trans_lt hj
  let v : C.Rec.M p (Vec.Two N F) :=
    ⟨⟨fun a => E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (X a) χ, continuous_of_discreteTopology⟩,
      t0.mono_left cocompact_le_cofinite⟩
  refine ⟨v, fun a => rfl, fun b => ?_⟩
  rw [← 𝔈.op_eq_pull hΓ v]
  refine (HasSum.tsum_eq (L := .unconditional _) ((o.tendsto (hB' b) (l b)).congr fun s => ?_)).symm
  rw [o.val_sum s fun a _ => (hm' a).smul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (o.val_mul (m := 0) (Bdry.over_algebraMap _) (hm' a)).trans ?_
  rw [o.val_algebraMap, ev_algebraMap, Algebra.smul_def]
  exact congrArg (· * _) rfl

omit [HasQuad K] in
theorem LocPull.eq_of_val {α : Type} {c c' : ℕ} {X Y : α → E.𝔸 (NormalClosureIntegers K)} (hX : Bdry.Null c X) (hY : Bdry.Null c' Y)
    (e : ∀ᶠ χ in E.near ℂ_[p], ∀ a, E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (X a) χ = E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (Y a) χ) :
    X = Y := by
  obtain ⟨⟨m, hm⟩, m', hm'⟩ := And.intro hX.1 hY.1
  refine funext fun a => sub_eq_zero.1 (E.eq_zero (LocPull.isPoint K) (Classical.arbitrary (Roots p ℂ_[p]))
    ((algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective) ?_ 1 fun ξ _ => ?_)
  · exact ⟨c ⊔ c', m ⊔ m', ((hm a).mono le_sup_left le_sup_left).sub ((hm' a).mono le_sup_right le_sup_right)⟩
  refine Filter.Eventually.frequently ?_
  refine (E.tendsto_θ_mul (Classical.arbitrary (Roots p ℂ_[p])) (1 * ξ)).eventually (p := fun χ => E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (X a - Y a) χ = 0) ?_
  filter_upwards [e, Edge.val_sub E (LocPull.isPoint K) ⟨c, m, hm a⟩ ⟨c', m', hm' a⟩] with χ h1 h2
  rw [h2, h1 a, sub_self]

theorem LocPull.familyPullback_eq {Γ : Matrix (Vec.Two N F) (Vec.Two N F) (Q2 p)} {X B : Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K)}
    {c : ℕ} (hB : Bdry.Null c B) (hP : IsPullOf (F := F) Γ X B) : familyPullback Γ X = B := by
  obtain ⟨⟨c', hY⟩, hv⟩ : IsPullOf (F := F) Γ X (familyPullback Γ X) := Classical.epsilon_spec ⟨B, hP⟩
  refine LocPull.eq_of_val hY hB ?_
  filter_upwards [hv, hP.2] with χ ⟨v, h1, h2⟩ ⟨w, h3, h4⟩ a
  rw [h2, h4, show v = w from DFunLike.ext _ _ fun a => (h1 a).trans (h3 a).symm]

end ArtinAllFieldsProofs.AnalyticPairing
