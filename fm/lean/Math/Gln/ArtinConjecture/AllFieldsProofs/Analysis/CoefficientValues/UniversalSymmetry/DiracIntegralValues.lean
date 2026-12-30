import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DiracConvergence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K]

theorem coef_smooth_norm (P : Par N) : ∃ c : ℕ, ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N) (e : ℕ) (x : GL (Fin N) K),
    ∀ u ∈ lev K N (e + c), ‖P.coef f ω (x * u) - P.coef f ω x‖ ≤ (p : ℝ)⁻¹ ^ e := by
  refine (Crit.smooth K P.s P.𝒱 Overconvergence.two_lt).imp fun c hc f ω e x u hu => ?_
  have o := Circ.ori_mem_lev P.o hu
  have i := iwahori_le_monoid (lev_le o)
  have iff : idOrInverseTranspose P.o (x * u) ∈ iwahoriSubgroup₈ K N ↔ idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N := by rw [map_mul, mul_mem_cancel_right (lev_le o)]
  unfold Par.coef Par.cut
  by_cases m : idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N
  swap; · rw [if_neg m, if_neg (mt iff.1 m)]; simp
  rw [if_pos m, if_pos (iff.2 m), map_mul (idOrInverseTranspose P.o)]
  rw [show ∀ a b c d : ℂ_[p], a * b - c * d = (a - c) * b + c * (b - d) from fun _ _ _ _ => by ring]
  refine Circ.add_le (Circ.mul_le' ((Overconvergence.alg_cong (Overconvergence.mem_cpt m) hu _).2.trans (Circ.qle (by omega))) ((Crit.exists_iff.1 ⟨f, rfl⟩).1 _))
    (Circ.mul_le (Circ.norm_alg (Overconvergence.mem_cpt m) _).le ?_)
  have := Crit.pow_dvd_iff.1 ((hc e _ o (Crit.act _ _ (idOrInverseTranspose P.o x) f)).imp fun _ => sub_eq_of_eq_add') ω
  rwa [Crit.sub_apply, Crit.act_apply Overconvergence.two_lt i, Crit.act_apply Overconvergence.two_lt (iwahori_le_monoid m), Crit.act_apply Overconvergence.two_lt (iwahori_le_monoid m),
    AffinoidPoint.mul_mul _ (iwahori_le_monoid m) i] at this

theorem coef_eq_zero (P : Par N) (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N) {x : GL (Fin N) K} (m : idOrInverseTranspose P.o x ∉ iwahoriSubgroup₈ K N) :
    P.coef f ω x = 0 := by
  unfold Par.coef Par.cut
  rw [if_neg m, zero_mul]

theorem integers_eq_zero_of_algebraMap_eq_zero {z : NormalClosureIntegers K} (hz : algebraMap (NormalClosureIntegers K) ℂ_[p] z = 0) : z = 0 :=
  Overconvergence.eq_zero (p := p) fun e => Overconvergence.dvd_iff.2 (by rw [hz, norm_zero]; positivity)

theorem isCont_integral_lift_coef (P : Par N) {f : Crit K P.s P.𝒱} {ω : AffinoidPoint K N} {φ : GL (Fin N) K → NormalClosureIntegers K}
    (hφ : algebraMap _ ℂ_[p] ∘ φ = P.coef f ω) : ArtinAllFields.EF.Op.IsCont (IsLocalRing.maximalIdeal (NormalClosureIntegers K)) φ := by
  obtain ⟨c, hc⟩ := coef_smooth_norm (K := K) P
  refine ArtinAllFieldsProofs.AnalyticCoefficientValues.ContAux.cont_of_dvd (ArtinAllFieldsProofs.AnalyticCoefficientValues.ContAux.natCast_mem (NormalClosureIntegers K)) c ?_ fun e x u hu => ?_
  · intro x hx
    by_contra hc'
    apply hx
    refine integers_eq_zero_of_algebraMap_eq_zero ?_
    rw [show algebraMap (NormalClosureIntegers K) ℂ_[p] (φ x) = P.coef f ω x from congrFun hφ x]
    exact coef_eq_zero P f ω fun m => hc' (Overconvergence.mem_cpt m)
  · refine Overconvergence.dvd_iff.2 ?_
    rw [map_sub, show algebraMap (NormalClosureIntegers K) ℂ_[p] (φ (x * u)) = P.coef f ω (x * u) from congrFun hφ _,
      show algebraMap (NormalClosureIntegers K) ℂ_[p] (φ x) = P.coef f ω x from congrFun hφ _]
    exact hc f ω e x u hu

theorem isCont_indicator_nearCen_integral_lift (P : Par N) {𝔈' : Curve p} (F : Model 𝔈' K) (h : ℕ) {ω : AffinoidPoint K N} {ψ : GL (Fin N) K → NormalClosureIntegers K}
    (hψ : algebraMap _ ℂ_[p] ∘ ψ = P.hi ω.w) :
    ArtinAllFields.EF.Op.IsCont (IsLocalRing.maximalIdeal (NormalClosureIntegers K)) ((nearCen N F h).indicator ψ) := by
  obtain ⟨f', ω', he⟩ := hi_mem_coefs P ω
  obtain ⟨c, hc⟩ := coef_smooth_norm (K := K) P
  have nm : ∀ {x u : GL (Fin N) K}, u ∈ lev K N h → (x * u ∈ nearCen N F h ↔ x ∈ nearCen N F h) := fun hu =>
    exists_congr fun z => by rw [← mul_assoc]; exact mul_mem_cancel_right hu
  refine ArtinAllFieldsProofs.AnalyticCoefficientValues.ContAux.cont_of_dvd (ArtinAllFieldsProofs.AnalyticCoefficientValues.ContAux.natCast_mem (NormalClosureIntegers K)) (h + c)
    (fun _ m => Circ.iw_le_cptG (Circ.mem_iwahori_of_mem_nearCen F (Set.mem_of_indicator_ne_zero m))) fun e x u hu => ?_
  have hu' : u ∈ lev K N h := ArtinAllFieldsProofs.AnalyticCoefficientValues.ContAux.lev_anti (by omega) hu
  by_cases m : x ∈ nearCen N F h
  · rw [Set.indicator_of_mem m, Set.indicator_of_mem ((nm hu').2 m)]
    refine Overconvergence.dvd_iff.2 ?_
    rw [map_sub, show algebraMap (NormalClosureIntegers K) ℂ_[p] (ψ (x * u)) = P.coef f' ω' (x * u) from
        (congrFun hψ _).trans (congrFun he _),
      show algebraMap (NormalClosureIntegers K) ℂ_[p] (ψ x) = P.coef f' ω' x from (congrFun hψ _).trans (congrFun he _)]
    exact hc f' ω' e x u (ArtinAllFieldsProofs.AnalyticCoefficientValues.ContAux.lev_anti (by omega) hu)
  · rw [Set.indicator_of_notMem m, Set.indicator_of_notMem (mt (nm hu').1 m), sub_zero]
    exact dvd_zero _

theorem mu_integral_lift_eq_mul {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} {s : Bool}
    (P : Par N) (F : Model 𝔈 K) (h : ℕ) {f : Crit K P.s P.𝒱} {ω : AffinoidPoint K N} {φ ψ : GL (Fin N) K → NormalClosureIntegers K}
    (hφ : algebraMap _ ℂ_[p] ∘ φ = P.coef f ω) (hψ : algebraMap _ ℂ_[p] ∘ ψ = P.hi ω.w) (α β : Pole p (F.Idx N)) :
    mu₂ F S s (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ fun k : GL (Fin N) K × GL (Fin N) K =>
        φ k.1 * (nearCen N F h).indicator ψ k.2) α β =
      mu F (!s) S (NormalClosureIntegers K) (algebraMap _ _ ∘ (nearCen N F h).indicator ψ) β * mu F s S (NormalClosureIntegers K) (algebraMap _ _ ∘ φ) α := by
  have e : (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ fun k : GL (Fin N) K × GL (Fin N) K =>
      φ k.1 * (nearCen N F h).indicator ψ k.2) =
      fun k => (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ φ) k.1 *
        (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ (nearCen N F h).indicator ψ) k.2 :=
    funext fun k => by simp only [Function.comp_apply, map_mul]
  rw [e]
  exact mu₂_mul (MeasureScalarRules.cont_algebraMap (isCont_integral_lift_coef P hφ)) (MeasureScalarRules.cont_algebraMap (isCont_indicator_nearCen_integral_lift P F h hψ)) α β

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
