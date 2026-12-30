import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.LowerBound
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.UpperBound
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.ExtremalMinors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist Rec Loc10
open PadicHodge (Qp Γ epsL chi)
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K) {δ : Γ p → (Qp p)ˣ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_isLoc (hδ : P.IsChar K.fixingSubgroup δ) (pro : ∀ g ∈ K.fixingSubgroup, ‖(δ g).1 - 1‖ < 1) : ∃ χ, IsLoc A χ δ := by
  obtain ⟨ξ, h⟩ := exists_stab (P.DeRhamPeriods₂.continuousOnInFiniteExtension_char K.fixingSubgroup_isOpen hδ).fix
  obtain ⟨E, _, m⟩ : ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ g : K.fixingSubgroup, (δ g).1 ∈ E :=
    ⟨_, PadicHodge.fin_fixed _ (stab_open ξ), fun g k => h k k.2 g g.2⟩
  have := L.Vec.CoefficientExtension₂.zpFinite p E
  obtain ⟨f, e⟩ := A.gal_univ (L.Vec.CoefficientExtension₂.U E) ⟨.mk' (fun g => ⟨.mk0 ⟨_, m g⟩ fun e => (δ g).ne_zero (congrArg Subtype.val e), pro g g.2⟩)
    fun a b => Subtype.ext (Units.ext (Subtype.ext (congrArg Units.val (hδ.1 a a.2 b b.2)))), (L.Vec.CoefficientExtension₂.emb E).continuous_iff.2 (hδ.2.restrict.subtype_mk m)⟩
  exact ⟨.comp ⟨Units.map (algebraMap E (Qp p)).toMonoidHom, Units.continuous_map continuous_subtype_val⟩ ((L.Vec.CoefficientExtension₂.incl E).comp f),
    fun g => Units.ext (congrArg (·.1.1.1) (DFunLike.congr_fun e g).symm)⟩

include A

theorem lower (hδ : P.IsChar K.fixingSubgroup δ) (pro : ∀ g ∈ K.fixingSubgroup, ‖(δ g).1 - 1‖ < 1) {s : ι → Γ p}
    (inj : ∀ i j, (s i)⁻¹ * s j ∈ K.fixingSubgroup → i = j) {j : ι → ℕ} (hw : ∀ i, P.wt δ (s i) = -j i) {c : ℝ} (c1 : c < 1) :
    ∀ᶠ n in atTop, ∀ θ, IsCyc K.fixingSubgroup n θ → (∃ χ, IsLoc A χ (δ * θ)) ∧ ∃ h : ι → _, (∀ k, IsIntegralCocycle K.fixingSubgroup (δ * θ) (h k)) ∧
      c ≤ (∏ i, (bound p n (j i))⁻¹) * ‖(Matrix.of fun i k => expStar z (δ * θ) (s i) (h k)).det‖ := by
  classical
  have o := K.fixingSubgroup_isOpen
  obtain ⟨χ, hχ⟩ := exists_isLoc A hδ pro
  obtain ⟨f, hf⟩ : ∃ f : ι ↪ Emb p K, ∀ i, Rec.emb K (s i) = f i :=
    ⟨⟨fun i => Rec.emb K (s i), fun a b e => inj a b fun x => (s a).symm_apply_eq.2 (P.toPadicComplex₂.injective (DFunLike.congr_fun e x).symm)⟩, fun _ => rfl⟩
  obtain ⟨j, rfl⟩ := f.injective.surjective_comp_right j
  obtain ⟨s, rfl, hs⟩ : ∃ S : Emb p K → Γ p, S ∘ f = s ∧ ∀ τ, Rec.emb K (S τ) = τ :=
    ⟨_, Function.extend_comp f.injective s (Function.surjInv (emb_surjective K)), fun τ => by
      rw [Function.extend]; split_ifs with h; exacts [(hf _).trans h.choose_spec, Function.surjInv_eq _ τ]⟩
  dsimp only [Function.comp] at hw ⊢
  obtain ⟨χ', hk⟩ : ∃ χ, HasIntegerWeights ((A.eps / χ).on A.art) fun τ => j τ + 1 := (A.exists_hasIntegerWeights fun τ => j τ + 1).elim fun ψ h => ⟨A.eps / ψ, by rwa [div_div_cancel]⟩
  obtain ⟨δ', hχ'⟩ : ∃ μ, IsLoc A χ' μ := ⟨_, Subtype.val_injective.extend_apply (fun g => χ' (A.gal g)) 1⟩
  have hδ' := Loc10.isChar hχ'
  have hw' (τ) : P.wt δ' (s τ) = -j τ := by
    have := (A.hasWts_iff (χ := A.eps / χ') (μ := epsL / δ') fun g => by rw [Pi.div_apply, hχ', ← A.eps_gal]; rfl).1 hk (s τ)
    rw [P.DeRhamPeriods₂.wt_epsL_div o hδ', hs] at this
    push_cast at this; linear_combination -this
  obtain ⟨ϖ, ϖ0, ϖ1, near⟩ : ∃ ϖ : Qp p, 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧ ∀ g, ‖χ.toC g - χ'.toC g‖ ≤ ‖ϖ‖ := by
    obtain ⟨η, rfl⟩ := mul_left_surjective χ' χ
    obtain ⟨g, h⟩ := IwasawaFamilies.exists_max η
    obtain ⟨r, a, b⟩ := exists_between (η.norm_sub_one g)
    obtain ⟨r', b, c⟩ := exists_between b
    have r0 := (norm_nonneg _).trans_lt a
    obtain ⟨ϖ, -, l, u⟩ := exists_between_norm (p := p) r0 b
    exact ⟨ϖ, r0.trans l, u.trans_lt c, fun g => by rw [IwasawaFamilies.toC_mul, ← mul_sub_one, norm_mul, Char.norm_toC]; linarith [h g]⟩
  obtain ⟨M, M1, c', c1', minor⟩ := exists_minor_near ℂ_[p] f c1 ϖ0.le ϖ1
  filter_upwards [lower_all A z hs hk c1', eventually_all.2 fun τ => upper z o hδ' (hw' τ) M1, eventually_all.2 fun i => upper z o hδ (hw i) M1,
    eventually_all.2 fun i => upper_sub z o hδ (hw i) hδ' (hw' _) (norm_pos_iff.1 ϖ0) ϖ1.le M1] with n low u' u d θ cy
  obtain ⟨η, hη⟩ := exists_isLoc A cy.char fun g m => (cy.root m).elim fun k e => P.Log.near_of_pow (k := k) (by simp [e])
  have mul {χ δ} (h : IsLoc A χ δ) : IsLoc A (χ * η) (δ * θ) := fun g => congrArg₂ (· * ·) (h g) (hη g)
  obtain ⟨e, he, low⟩ := low ⟨θ, cy, hη⟩ (mul hχ')
  have Z {χ δ} (h : IsLoc A χ δ) (k) : IsIntegralCocycle K.fixingSubgroup (δ * θ) (e k (χ * η)) :=
    ⟨(he k).memCocyclesOfIsLoc (mul h), fun g _ => (P.norm_toCp_eq _).ge.trans (iwasawaFunctionRing₂.norm_le ((he k).mem g) _)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ_[p], ∀ j, ‖b j‖ = (bound p n j)⁻¹ := by
    obtain ⟨x, e⟩ := IsAlgClosed.exists_eq_mul_self (p : ℂ_[p])⁻¹
    have : ‖x‖ = √p := by rw [← Real.sqrt_mul_self (norm_nonneg x), ← norm_mul, ← e, norm_inv, norm_p_padicComplex₄, inv_inv]
    exact ⟨fun j => (x ^ (n * (1 - 2 * -j) : ℤ) / j.factorial)⁻¹, fun j => by rw [norm_inv, norm_div, norm_zpow, this, bound_eq, size]⟩
  have sc {j r} {x : ℂ_[p]} (h : ‖x‖ ≤ r * bound p n j) : ‖b j * x‖ ≤ r := by rwa [norm_mul, hb, inv_mul_le_iff₀' (bound_pos n j)]
  have dt {κ : Type} [Fintype κ] [DecidableEq κ] (j : κ → ℕ) (N : κ → κ → ℂ_[p]) :
      (∏ i, (bound p n (j i))⁻¹) * ‖(Matrix.of N).det‖ = ‖(Matrix.of fun i k => b (j i) * N i k).det‖ := by
    simp only [← hb, ← norm_prod, ← norm_mul, ← Matrix.det_mul_column, Matrix.of_apply]
  rw [dt] at low
  obtain ⟨k, hk⟩ := minor _ (fun i k => b (j (f i)) * expStar z (δ * θ) (s (f i)) (e k (χ * η))) low (fun τ k => sc (u' τ cy (Z hχ' k)))
    (fun i k => sc (u i cy (Z hχ k))) fun i k => by
      rw [Matrix.of_apply, ← mul_sub]
      refine sc ((d i cy (Z hχ k) (Z hχ' k) fun g _ => ?_).trans (mul_assoc ..).ge)
      rw [← P.norm_toCp_eq, map_sub]
      exact iwasawaFunctionRing₂.norm_sub_le ((he k).mem g) (χ := χ * η) (η := χ' * η) fun g => by simpa [← sub_mul, Char.norm_toC] using near g
  exact ⟨⟨_, mul hχ⟩, _, fun i => Z hχ (k i), by rwa [dt]⟩

theorem exists_chain {χ} (hχ : IsLoc A χ δ) (L : Module.Dual (Qp p) (Γ p → Qp p)) (le : ∀ h, IsIntegralCocycle K.fixingSubgroup δ h → ‖L h‖ ≤ 1) :
    ∃ c : Γ p →₀ Qp p, (∀ g, ‖c g‖ ≤ 1) ∧ (∀ g ∈ c.support, g ∈ K.fixingSubgroup) ∧
      ∀ h ∈ P.Z1 K.fixingSubgroup (P.ofChar δ), (c.sum fun g a => a * h g) = L h := by
  classical
  obtain ⟨R⟩ := A.exists_pres rfl
  obtain ⟨a, ha, e⟩ := hahn_banach (L ∘ₗ (P.Z1 K.fixingSubgroup (P.ofChar δ)).subtype) (fun i => .proj (R.x i) ∘ₗ Submodule.subtype _)
    fun h l => le _ ⟨h.2, fun g m => by
      obtain ⟨a, b⟩ := P.DeRhamPeriods₂.mem_cocycles_ofChar_iff.1 h.2
      have := ((R.iff χ fun g => P.toPadicComplex₂ (h.1 g)).1 ⟨fun x hx y hy => by
        simp only [a x hx y hy, map_add, map_mul, UnitDeterminants.toGal_eq hx, hχ ⟨x, hx⟩]; rfl, (UniformSpace.Completion.continuous_coe _).comp_continuousOn b⟩).2 g m
      rw [← P.norm_toCp_eq, Submodule.subtype_apply, this]
      exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
        (norm_mul_le_of_le (iwasawaFunctionRing₂.norm_le (R.foxDerivative_mem g i) χ) ((P.norm_toCp_eq _).trans_le (l i))).trans_eq (one_mul _)⟩
  refine ⟨∑ i, .single (R.x i) (a i), fun g => ?_, fun g m => ?_, fun h m => Eq.trans ?_ (e ⟨h, m⟩).symm⟩
  · rw [Finsupp.finset_sum_apply]
    exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> simp [ha]
  · obtain ⟨i, -, h⟩ := Finsupp.mem_support_finset_sum g m
    exact ((Finsupp.mem_support_single ..).1 h).1 ▸ R.x_mem i
  · change Finsupp.linearCombination (Qp p) h _ = _; simp

end ArtinSoluble.C.Deep
