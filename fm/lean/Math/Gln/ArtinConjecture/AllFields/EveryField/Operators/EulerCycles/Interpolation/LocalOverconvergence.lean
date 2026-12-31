import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.BoundaryRingPoints
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.LocalClassicalVectors
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MeasureTwist
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
noncomputable section
open scoped Classical
open Filter Topology IsLocalRing Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc
open ArtinSoluble.L.Vec hiding far
open MC (Ints)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {O G : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [PComplete p O] [Ints p O]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {D : GroupOverPadicInt p G} {𝔈 : Curve p} {L : PField p} [FiniteDimensional ℚ_[p] L] {F : Model 𝔈 L} {s : Bool}
  {S : Vec.Site L D.E} {𝒱 : Weight N} {w : Emb p L → ℤ} {ω : (Z2 p)ˣ →* Oˣ} {f f' : GL (Fin N) L → O}
  {t : (GL (Fin N) L → ℂ_[p]) →ₗ[ℂ_[p]] ArtinSoluble.C.Rec.M p (F.Idx N)} {l : D.E.𝔸 O} {C : RootOfUnityPoint p → ℂ_[p]}

variable (F 𝒱 w ω) in
def typ : Submodule ℂ_[p] (GL (Fin N) L → ℂ_[p]) where
  carrier := {f | f ∈ LA 𝒱 w ∧ ∀ z g, f (cen N F z * g) = ee p O (ω z) * f g}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, by simp [a.2, b.2, mul_add]⟩
  smul_mem' c _ a := ⟨Submodule.smul_mem _ c a.1, by simp [a.2, mul_left_comm]⟩

variable (D) in
theorem isCont (m : ee p O ∘ f ∈ LA 𝒱 w) : IsCont (D.E.𝕀 O) fun g => algebraMap O (D.E.𝔸 O) (f g) :=
  (IsCont.of_near ((hasCompactSupport_comp_left (map_eq_zero_iff (ee p O) Ints.inj)).1 (LA.compact m)) (near_of_cont (LA.continuous m))).map _ (by apply Weak.max_le)

theorem θ_smooth (ξ : RootOfUnityPoint p) : IsLocallyConstant ((D.θ ξ).comp S.π) := by
  have := isAlg_of_wt (χ := (D.θ ξ).comp S.π) (k := 0) fun σ => (wt_θ_comp ..).trans Int.cast_zero.symm
  have e : sm ((D.θ ξ).comp S.π) = (D.θ ξ).comp S.π := by rw [sm, this.2]; simp [algHom]
  exact e ▸ this.1.smooth

variable [Algebra (Z2 p) O]

variable (F s S f) in
def vec := mu F s S O fun g => algebraMap O _ (f g)

variable (s S t l C f) in
def Good : Prop := IsBoundedNullFamily (fun α => l * vec F s S f α) ∧
  (ptsOf O D.near_one).Has (fun α => l * vec F s S f α) fun ξ α => C ξ * t (tw ((D.θ ξ).comp S.π) ξ.1 (ee p O ∘ f)) α

theorem Good.zero : Good s S 0 t l C := by
  have (α : _) : vec (N := N) (O := O) F s S 0 α = 0 := by simpa only [vec, mu, Pi.zero_apply, map_zero] using adic_zero (I := D.E.𝕀 O) ((LocalMeasure.spec N F s S O).dist α)
  simp only [Good, this, mul_zero, show ee p O ∘ (0 : GL (Fin N) L → O) = 0 from funext fun _ => map_zero _, map_zero]
  exact ⟨(CoefficientExtension₂.nulls _ O D.E).zero_mem, ⟨0, 0, fun _ => Bdry.over_zero⟩, ((ptsOf O D.near_one).conv 0).mono fun _ h _ => h.val_zero.trans (mul_zero _).symm⟩

theorem Good.add (h : Good s S f t l C) (k : Good s S f' t l C) (m : ee p O ∘ f ∈ LA 𝒱 w) (m' : ee p O ∘ f' ∈ LA 𝒱 w) : Good s S (f + f') t l C := by
  have (α : _) : vec F s S (f + f') α = vec F s S f α + vec F s S f' α := by
    simpa only [vec, mu, Pi.add_apply, map_add] using adic_add ((LocalMeasure.spec N F s S O).dist α) (isCont D m) (isCont D m')
  simp only [Good, this, mul_add, show ee p O ∘ (f + f') = ee p O ∘ f + ee p O ∘ f' from funext fun _ => map_add _ _ _, map_add]
  exact ⟨(CoefficientExtension₂.nulls _ O D.E).add_mem h.1 k.1, (h.2.add k.2).congr (fun _ => rfl) fun _ _ => (mul_add _ _ _).symm⟩

variable (hz : ∀ z : Z2 p, ee p O (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p]))
include hz

theorem Good.move (ht : IsTestFunctionVector s 𝒱 w t) (k : Good s S f t l C) (m : ee p O ∘ f ∈ LA 𝒱 w) (h : GL (Fin N) L) : Good s S (fun g => f (g * h)) t l C := by
  obtain ⟨c, n⟩ := k.1
  obtain ⟨y, n', sum⟩ : ∃ y : _ → D.E.𝔸 O, Bdry.Null (c + 1) y ∧ ∀ β, Sums (c + 1)
    (fun α => algebraMap (Z2 p) O (𝔈.mat (F.mulMat (1 : GL (Fin N) L).1 h.1) α β) • (l * vec F s S f α)) (y β) := ⟨_, LocalMeasure.act_over F n 1 h⟩
  have e (β) : l * vec F s S (fun g => f (g * h)) β = D.E.univ O (S.π h.det) * y β := by
    have := (mu_act F s S O (isCont D m) 1 h β).mul_left l
    simp only [mul_smul_comm, one_mul] at this
    rw [(HasAdicSumModPowers.of_sums (sum β)).unique this, mul_left_comm, map_inv, Units.mul_inv_cancel_left, vec]
  simp only [CoefficientExtension₂.smul_eq] at sum
  simp only [Good, e, Edge.coe_univ]
  have := ((Pts.Has.alg (ptsOf O D.near_one) fun x : _ × _ =>
    algebraMap O _ (algebraMap (Z2 p) O (𝔈.mat (F.mulMat (1 : GL (Fin N) L).1 h.1) x.2 x.1))).mul (k.2.comp Prod.snd)).sums sum
  refine ⟨IsBoundedNullFamily.smul ⟨_, n'⟩ _, ((Pts.Has.alg _ fun _ => ArtinSoluble.Iwasawa.of O (S.π h.det)).mul this).congr (fun _ => rfl) fun ξ β => ?_⟩
  simp only [ptsOf, ev_of (p := p), ev_algebraMap (p := p), hz, mul_left_comm _ (C ξ), tsum_mul_left]
  exact congrArg (C ξ * ·) (ht.move m (θ_smooth (S := S) ξ) ξ.1 h β)

variable (ht : IsTestFunctionVector s 𝒱 w t) (hℓ : ∀ u : Lˣ, ‖(u : L)‖ = 1 → (D.E.ℓ (S.π u)).toAdd = logNorm (u : L)) {η : G →* Oˣ}
  (one : ∀ g, (η g).val - 1 ∈ maximalIdeal O) (wt : ∀ᶠ u in 𝓝 1, ee p O (η (S.π u)).val = (algHom w u).val)

omit hz in
include hℓ one wt in
variable (𝔈) in
theorem exists_far : ∃ (δ : Chars G ℂ_[p]) (u : RootOfUnityPoint p → ℤ_[p]ˣ), (∀ g, ee p O (η g) = δ g) ∧ LocalWeightCondition w (δ.comp S.π) ∧ (∀ ξ, LocalWeightCondition w ((D.θ ξ * δ).comp S.π)) ∧
    Tendsto (fun ξ : RootOfUnityPoint p => ((⟨2 * ξ.1, u ξ, (D.θ ξ * δ).comp S.π⟩ : Vec.Pt L), D.θ ξ * δ)) (far p) (S.far 𝔈 ℂ_[p]) := by
  obtain ⟨δ, e⟩ := exists_chars (isPoint_ee p O) η one
  have a (σ) : ArtinSoluble.L.wt (δ.comp S.π) σ = (w σ : ℂ_[p]) := by
    rw [wt_congr (δ := δ.comp S.π) (δ' := algHom w) (wt.mono fun u h => Units.ext ((e _).symm.trans h)), (isAlg_algHom w).1, (isAlg_algHom w).2]
  have b (ξ) : LocalWeightCondition w ((D.θ ξ * δ).comp S.π) := isAlg_of_wt fun σ => by
    rw [show (D.θ ξ * δ).comp S.π = (D.θ ξ).comp S.π * δ.comp S.π from ContinuousMonoidHom.ext fun _ => rfl, wt_mul, a, wt_θ_comp, zero_add]
  choose u hu using exists_unit_roots (C := ℂ_[p]) 𝔈
  obtain ⟨r, -, l, m⟩ := Chars.exists_ball (p := p) δ
  exact ⟨δ, fun ξ => u ξ.2 * 1, e, isAlg_of_wt a, b, tendsto_iff_eventually.2 fun P h => (tendsto_two.eventually (S.far_of 1 (fun u h => by simp [hℓ u h]) h r l)).mono
    fun ξ k => k (even_two_mul _) δ m ξ.2 _ (hu _) _ (b ξ).1 fun _ _ => rfl⟩

include ht hℓ one wt

set_option maxHeartbeats 800000 in
variable (ω) in
theorem exists_cpt : ∃ l C, IsUnit l ∧ ∀ f, ee p O ∘ f ∈ typ F 𝒱 w ω → support f ⊆ cpt L N → Good s S f t l C := by
  by_cases! z : ∀ f, ee p O ∘ f ∈ typ F 𝒱 w ω → support f ⊆ cpt L N → f = 0
  · exact ⟨1, 0, isUnit_one, fun f a b => z f a b ▸ .zero⟩
  have inj : Injective (ee p O) := Ints.inj
  obtain ⟨f₀, g₀, m₀, s₀, o⟩ : ∃ f g, ee p O ∘ f ∈ typ F 𝒱 w ω ∧ support f ⊆ cpt L N ∧ f g = 1 := by
    obtain ⟨f, m, s, ne⟩ := z
    obtain ⟨g, y, c, o, e⟩ := exists_prim p ne
    exact ⟨g, y, e ▸ Submodule.smul_mem _ c m, fun x n => s fun z => n (inj (by simpa [z] using congrFun e x)), o⟩
  have := isDomain p O
  have := (ee p O).charZero
  obtain ⟨δ, u, eδ, w₀, w₁, lim⟩ := exists_far 𝔈 hℓ one wt
  obtain ⟨V⟩ := nonempty_vectors (Fact.out : 7 ≤ p) F 𝒱
  obtain ⟨χ, hχ⟩ : ∃ χ : GL (Fin N) L →* Oˣ, ∀ g, χ g = η (S.π g.det) := ⟨η.comp (S.π.toMonoidHom.comp Matrix.GeneralLinearGroup.det), fun _ => rfl⟩
  have ce {f : GL (Fin N) L → O} (m : ee p O ∘ f ∈ typ F 𝒱 w ω) (z g) : f (cen N F z * g) = ω z * f g := inj ((m.2 z g).trans (map_mul _ _ _).symm)
  obtain ⟨ω', lift⟩ : ∃ ω' : (Z2 p)ˣ →* Oˣ, ∀ f, ee p O ∘ f ∈ typ F 𝒱 w ω → support f ⊆ cpt L N → ∃ (a : lat L O 𝒱) (Φ : _), (∀ g, a.1 g = χ g * f g) ∧ IsCc Φ ∧
      (∀ g, coef 𝒱 Φ g = ee p O (a.1 g)) ∧ ∀ z g, a.1 (cen N F z * g) = ω' z * a.1 g := by
    refine ⟨χ.comp (cen N F) * ω, fun f m su => ?_⟩
    obtain ⟨Φ, cc, e⟩ := LA.exists_coef m.1 w₀
    have e (g) : coef 𝒱 Φ g = ee p O (χ g * f g) := by rw [e, map_mul, hχ, eδ]; rfl
    exact ⟨⟨fun g => χ g * f g, mem_lat (𝒱 := 𝒱) (ee p O) inj hz ((support_mul_subset_right _ _).trans su) (fun _ : Unit => 1) (fun _ => cc.1) (by simp [e])⟩,
      Φ, fun _ => rfl, cc, e, fun z g => by simp [ce m, mul_mul_mul_comm]⟩
  obtain ⟨a₀, Φ₀, e₀, cc₀, co₀, n₀⟩ := lift f₀ m₀ s₀
  have un : IsUnit (a₀.1 g₀) := by simp [e₀, o]
  obtain ⟨ϰ, fin, neb⟩ := exists_nebentypus F (fun z => ee p O (ω' z)) cc₀ (by simp [co₀, n₀]) (g := g₀) (by rw [co₀]; exact (un.map _).ne_zero)
  obtain ⟨cy, hcy⟩ := exists_cyc F (∑ i, (𝒱.wt i + i))
  obtain ⟨l, -, hl⟩ := An.exists_unit (Λ := O) s S V ((Units.map (algebraMap _ O).toMonoidHom).comp cy * ω')⁻¹
  obtain ⟨v, d, hv⟩ := exists_twist F s N S O η one
  have cω : IsCont (D.E.𝕀 O) fun z => algebraMap O (D.E.𝔸 O) (ω z) := (IsCont.of_near (.of_compactSpace _) (near_of_cont (p := p)
    (((LA.continuous m₀.1).comp ((CoefficientExtension₂.continuous_cen F).mul_const g₀)).congr fun z => by simp [ce m₀, o]))).map _ (by apply Weak.max_le)
  obtain ⟨l, key⟩ : ∃ l, ∀ f (a : lat L O 𝒱) Φ, ee p O ∘ f ∈ typ F 𝒱 w ω → (∀ g, a.1 g = χ g * f g) → IsCc Φ → (∀ g, coef 𝒱 Φ g = ee p O (a.1 g)) →
      (∀ z g, a.1 (cen N F z * g) = ω' z * a.1 g) → ∀ α, l * vec F s S f α = D.E.twist η one (V.a S O s a α) := by
    refine ⟨D.E.twist η one l * adic (D.E.𝕀 O) v fun z => algebraMap O _ (ω z), fun f a Φ m e cc co n α => ?_⟩
    have fix (x : O) : D.E.twist η one (algebraMap O _ x) = algebraMap O _ x := by
      rw [IsScalarTower.algebraMap_apply O (ArtinSoluble.Iwasawa O G), Edge.twist_algebraMap]; simp
    rw [← hl a fun z g => by rw [n, ← hcy, mul_assoc, MonoidHom.inv_apply, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc]; rfl, map_mul, comp_def,
      hv _ (isCont D (f := a.1) (𝒱 := 𝒱) (w := 0) ⟨Φ, cc, by simp [co, algHom_apply]⟩), mul_assoc, ← adic_mul_const d.dist cω]
    simp only [fix, Algebra.smul_def, ← RingHom.map_mul, e, ← hχ, Units.inv_mul_cancel_left, ce m, vec, mu,
      ← adic_const_mul ((LocalMeasure.spec N F s S O).dist α) (isCont D m.1)]
  have W := V.isVectors S O
  refine ⟨l, fun ξ => (V.u s ϰ (2 * ξ.1) ((D.θ ξ * δ).comp S.π))⁻¹, (W.unit s a₀ g₀ un).elim fun α h =>
    isUnit_of_dvd_unit (Dvd.intro _ (key _ _ _ m₀ e₀ cc₀ co₀ n₀ α)) (h.map _), fun f m su => ?_⟩
  obtain ⟨a, Φ, e, cc, co, n⟩ := lift f m su
  simp only [Good, key _ _ _ m e cc co n]
  refine ⟨IsBoundedNullFamily.map (W.null s a) (D.E.extends_twist η one) (by apply Edge.twist₀_sub_mem), Pts.Has.map (P := ptsOf O (D.near δ))
    ⟨(W.null s a).imp fun _ h => h.1, ?_⟩ _ (D.E.extends_twist η one) fun ξ x => ?_⟩
  · have val := W.value s a ℂ_[p] (ee p O) (isPoint_ee p O) hz ϰ Unit (fun _ => 1) (fun _ => Φ) (fun _ => cc) (fun _ => neb Φ cc (by simp [co, n])) (by simp [co])
    filter_upwards [lim.eventually val, lim.eventually (S.of_far (V.isScalars.ne_zero s ϰ fin))] with ξ val ne α
    rw [eq_inv_mul_iff_mul_eq₀ (ne (ht.posOn (w₁ ξ)))]
    refine (val (ht.posOn (w₁ ξ)) α).symm.trans ?_
    rw [Fintype.sum_unique, smul_eq_mul, mul_one, Nat.mul_div_cancel_left _ two_pos, ht.dilate (w₁ ξ) cc]
    refine congrArg (t · α) (funext fun g => ?_)
    rw [co, e, RingHom.map_mul, hχ, eδ, mul_comm]
    exact mul_div_mul_right _ _ (Units.ne_zero _)
  · simp only [ptsOf]
    rw [mul_comm (D.θ ξ)]
    exact (isPoint_ee p O).ev_twist _ _ η _ δ eδ x _

variable (ω) in
theorem exists_good : ∃ l C, IsUnit l ∧ ∀ f, ee p O ∘ f ∈ typ F 𝒱 w ω → Good s S f t l C := by
  obtain ⟨l, C, u, h⟩ := exists_cpt ω hz ht hℓ one wt
  refine ⟨l, C, u, fun f m => ?_⟩
  have cl : IsClopen (cpt L N) := RationalInterpolation.isClopen_cpt
  obtain ⟨T, le⟩ := (LA.compact m.1).elim_finite_subcover (fun h => (· * h) ⁻¹' cpt L N) (fun _ => cl.2.preimage (continuous_mul_const _))
    fun g _ => Set.mem_iUnion.2 ⟨g⁻¹, by simpa using RationalInterpolation.one_mem_cpt⟩
  replace le (g) (n : f g ≠ 0) : ∃ h ∈ T, g * h ∈ cpt L N := by simpa using le (subset_tsupport (ee p O ∘ f) ((map_ne_zero_iff (ee p O) Ints.inj).2 n))
  have mv {f} (m : f ∈ typ F 𝒱 w ω) (h) : (fun g => f (g * h)) ∈ typ F 𝒱 w ω := ⟨by simpa using LA.move m.1 1 h, by simp [mul_assoc, m.2]⟩
  induction T using Finset.induction generalizing f with
  | empty => exact (funext (by simpa using le) : f = 0) ▸ .zero
  | insert x T _ ih =>
    let f₁ (g) := if g ∈ cpt L N then f (g * x⁻¹) else 0
    have m₁ : ee p O ∘ f₁ ∈ typ F 𝒱 w ω := by
      refine ⟨Set.mem_of_eq_of_mem (funext fun g => ?_) (LA.mul (mv m x⁻¹).1 (LocallyConstant.charFn ℂ_[p] cl).2), fun z g => ?_⟩
      · by_cases i : g ∈ cpt L N <;> simp [f₁, i, LocallyConstant.coe_charFn]
      · by_cases i : g ∈ cpt L N <;> simp [f₁, i, cen_mul_mem]
        exact (mv m x⁻¹).2 z g
    have m₂ : ee p O ∘ (f - fun g => f₁ (g * x)) ∈ typ F 𝒱 w ω := by rw [map_comp_sub]; exact sub_mem m (mv m₁ x)
    have := ((h f₁ m₁ fun g n => (ite_ne_right_iff.1 n).1).move hz ht m₁.1 x).add (ih _ m₂ fun g => by
      have := le g
      by_cases i : g * x ∈ cpt L N
      · simp [f₁, i]
      · simpa [f₁, i] using this) (mv m₁ x).1 m₂.1
    rwa [add_sub_cancel] at this

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
