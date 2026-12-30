import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part04

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf Filter
section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {Λ : AbsoluteGenusZero.N.Lw b a ε k} {r : ℕ} (S : Sv Λ.P r)
theorem eq_zero_of_eventually_fixed (e) (o : ∀ᶠ σ in pkF l, S.V.g σ e = e) : e = 0 := (hC2 l Λ.f r k Λ.ρ Λ.R S.K Λ.P S.D S.C S.V e).1 (Exists.imp (fun _ u σ v _ => u σ v) o)
theorem theta_log_eq_zero_of_log_eq_zero {z} (o : lg0 S z = 0) (γ) : pkT Λ (S.V.lg γ z) = 0 := (r_th γ z).trans ((congrArg (fun y => po (S.C.co y) γ) o).trans (congrArg (po · γ) (map_zero S.C.co)))
theorem exists_common_ne_zero_second_difference {A : Type} [Fintype A] {T : A → ℂ_[l] → Prop} (h : ∀ x, HoldsOnOpenSubgroup₂ fun σ => PadicSections.G.LocalCurveModels.IsInertiaElement₄ k σ → ∀ c, IsAlgebraic ℚ_[l] c → T x (2 * c - σ c - σ.symm c)) : ∃ D ≠ 0, ∀ x, T x D := by
  obtain ⟨k₀, h⟩ := ev_and ⟨k, fun _ o => o⟩ (ev_all Finset.univ h)
  obtain ⟨σ, s1, s2, c, s3, -, s4⟩ := existsInertiaMovingSecondOrder_holds (inertiaFixedNormMemBase_of hSd_Ax) l k₀
  refine ⟨_, fun o => s4 ?_, fun x => (h σ s1).2 x (Finset.mem_univ _) ⟨(h σ s1).1, s2⟩ c s3⟩
  have := congrArg σ o
  rw [map_sub, map_sub, map_mul, RingEquiv.apply_symm_apply, map_zero, map_ofNat] at this
  linear_combination -this
end
set_option maxHeartbeats 800000 in
theorem targetLatticeFillsBound_of (nl : ProPGrothendieckLemmas.TorsionRankAndQuaternionAction) (p0 : ProPGrothendieckLemmas.P0) (up : ProPGrothendieckLemmas.PullbacksCommuteWithFrobenius) (ei : SecondAuxCondition₂) : TargetLatticeFillsBound := by
  intro l _ Ω κ _ _ b a ε k Λ F₀ _ _ M τ r₀ S X A _ F V _ _ _ _ _ M' τ' r S' X' ι' g n m ι fy bl ii hι pr
  choose b1 b2 b3 b4 b5 b6 b7 p b8 b9 using fy
  choose T T1 T2 using b5
  obtain ⟨μ, ν, φ, q, Q⟩ := exists_qd_of_nl Λ nl
  obtain ⟨D, D0, h⟩ := exists_common_ne_zero_second_difference (l := l) (k := k) (T := fun x (D : ℂ_[l]) => ∀ y : Fin (n x) → k.1, ∃ z, (HoldsOnOpenSubgroup₂ fun σ' => (S' x).V.g σ' z - z ∈ (ι' x).range ∧ (S' x).V.π ((S' x).V.g σ' z) = (S' x).V.g σ' ((S' x).V.π z)) ∧ ∀ t, Λ.P.θ ((S' x).V.lg (p x t) z) = D * (y t : ℂ_[l])) b9
  exact exists_lattice_count_abstract_modules (P := IsIsometryFixingField k) (χ := chi) (𝓕 := pkF l) (Z := fun x => (S' x).Z) (Γ := fun x => PolarIndex (r x)) (gZ := fun x => (S' x).V.g) (LG := fun x => (S' x).V.lg) (L := fun x => InducedHomLattice (X' x) Λ.E) (π := fun x => (S' x).V.π) (π₀ := S.V.π) (g := g) (ι' := ι')
    (eventually_filter_of_eventually ⟨k, fun _ o => o⟩) Q.1 Q.2.1 Q.2.2.1 Q.2.2.2.1 Q.2.2.2.2.1 Q.2.2.2.2.2.1 (hG4 l Λ.f 0 k Λ.ρ Λ.R Ω κ Ω Λ.B Λ.P b a ε Λ.E Λ.Y).2.2.1 (commute_galois_action Q) (ei l Ω κ b a ε k Λ) (pkT Λ) (eq_zero_of_eventually_fixed Λ.E.toSv) (fun x => eq_zero_of_eventually_fixed (S' x))
    (fun x => fullSpacePeriods_cov (X' x) Q up p0 (b1 x)) (fullSpacePeriods_cov X Q up p0 bl) (fun p0 fr dt _ je ji => periods_dependent_and_equivariant_maps_factor Q (g := fun σ => .pi fun x => g x σ ∘ₗ LinearMap.proj (φ := V) x) p0 fr dt je ji) b2 b3
    (fun x v => ⟨(b4 x v).2, theta_log_eq_zero_of_log_eq_zero (S' x) (b4 x v).1⟩) T T1 T2 b6 b7 p (fun x => li_iff_linearIndependent.1 (b8 x)) ⟨D, D0, fun x y => (h x y).imp fun _ o => ⟨eventually_filter_of_eventually o.1, fun t => (o.2 t).trans (mul_comm _ _)⟩⟩ ii
    (fun v i => ⟨⟨(hι v i).2.1, theta_log_eq_zero_of_log_eq_zero S (hι v i).1⟩, (hι v i).2.2⟩) pr
end ProPGrothendieck.ProPGrothendieckLemmas.L
