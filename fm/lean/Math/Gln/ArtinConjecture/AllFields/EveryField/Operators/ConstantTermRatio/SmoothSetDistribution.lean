import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.PowerSeriesUnits
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function
namespace ArtinAllFields.EF.Op.ConstantTermRatio.W
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Cx.Lc ArtinSoluble.L.Loc
open ArtinAllFields.Kron (IsDist IsTest)
variable {p : ℕ} [hp : Fact p.Prime] {Z Q B : Type} [CommGroup Z] [TopologicalSpace Z] [CommGroup Q] [CommRing B] {T : Type*} [MulAction Z T]

variable (Z Q) in
structure DiscreteQuotientSection where
  π : Z →* Q
  σ : Q → Z
  sec : ∀ q, π (σ q) = q
  sm : IsLocallyConstant π

def DiscreteQuotientSection.sq (L : DiscreteQuotientSection Z Q) : DiscreteQuotientSection (Z × Z) (Q × Q) := ⟨L.π.prodMap L.π, fun q => (L.σ q.1, L.σ q.2), fun _ => Prod.ext (L.sec _) (L.sec _),
  (L.sm.comp_continuous continuous_fst).prodMk (L.sm.comp_continuous continuous_snd)⟩

def DiscreteQuotientSection.Fix (L : DiscreteQuotientSection Z Q) (d : T) : Prop := ∀ z, L.π z = 1 → z • d = d

theorem DiscreteQuotientSection.Fix.eq {L : DiscreteQuotientSection Z Q} {d : T} (h : L.Fix d) {z w} (e : L.π z = L.π w) : z • d = w • d := by
  rw [← inv_smul_eq_iff, ← mul_smul]; exact h _ (by simp [e])

theorem torsion_of_chars {Λ A : Type} [Fintype Q] [CommRing Λ] [IsDomain Λ] [HasEnoughRootsOfUnity Λ (Monoid.exponent Q)] [AddCommGroup A] [Module Λ A] (r : Q → A)
    (h : ∀ χ : Q →* Λˣ, ∑ q, (χ q).1 • r q = 0) : ∃ n : ℕ, n ≠ 0 ∧ n • r 1 = 0 := by
  let _ : Fintype (Q →* Λˣ) := .ofEquiv _ (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Q Λ).some.symm.toEquiv
  refine ⟨Fintype.card (Q →* Λˣ), Fintype.card_ne_zero, ?_⟩
  rw [← Finset.sum_eq_zero (s := .univ) fun χ _ => h χ, Finset.sum_comm, Fintype.sum_eq_single 1]
  · simp
  intro q n
  obtain ⟨χ, k⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q Λ n
  rw [← Finset.sum_smul]
  exact smul_eq_zero_of_left (sum_hom_units_eq_zero ((Units.coeHom Λ).comp (MonoidHom.eval q)) fun e => k (Units.ext (DFunLike.congr_fun e χ))) _

variable [IsTopologicalGroup Z] [CompactSpace Z] [T2Space Z] [ce : IsCentre p Z] {I : Ideal B} [IsAdicComplete I B] (hI : (p : B) ∈ I) (j : Z2 p →+* B) (M R : T → B)
include hI

theorem mem_span [Fintype Q] (L : DiscreteQuotientSection Z Q) (unit : ∀ θ : Q →* (Z2 p)ˣ, ∃ d, L.Fix d ∧ IsUnit (∑ q, j (θ q) * M (L.σ q • d))) (φ : Q → B) :
    (fun z => φ (L.π z)) ∈ Submodule.span B (.range fun (d : T) (z : Z) => M (z • d)) := by
  set N := Submodule.span B (.range fun (d : T) (z : Z) => M (z • d))
  let el (φ : Q → B) : MonoidAlgebra B Q := ∑ q, .single q (φ q)
  have co (φ q) : (el φ).coeff q = φ q := by simp [el, Finsupp.single_apply]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : MonoidAlgebra B Q →+ Z → B, ∀ y, Ψ y = fun z => y.coeff (L.π z) := ⟨.mk' (fun y z => y.coeff (L.π z)) fun _ _ => rfl, fun _ => rfl⟩
  let J : Ideal (MonoidAlgebra B Q) := ⟨⟨⟨{y | ∀ x, Ψ (x * y) ∈ N}, fun a b x => by rw [mul_add, map_add]; exact add_mem (a x) (b x)⟩, fun x => by simp⟩,
    fun c y h x => by simpa [mul_assoc] using h (x * c)⟩
  suffices J = ⊤ by simpa [hΨ, co] using (J.eq_top_iff_one.1 this) (el φ)
  by_contra n
  obtain ⟨𝔪, _, le⟩ := J.exists_le_maximal n
  let _ := Ideal.Quotient.field 𝔪
  have : CharP (MonoidAlgebra B Q ⧸ 𝔪) p := (CharP.charP_iff_prime_eq_zero hp.1).2 <| by
    simpa using Ideal.mem_sInf.1 (IsAdicComplete.le_jacobson_bot I hI) ⟨bot_le, Algebra.ker_algebraMap_isMaximal_of_isIntegral B (MonoidAlgebra B Q ⧸ 𝔪)⟩
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have : IsCentre p Q := ⟨fun q => by simpa only [comp_def, map_pow, L.sec, map_one] using (L.sm.continuous.tendsto 1).comp (ce.1 (L.σ q))⟩
  obtain ⟨θ, -, -, e⟩ := LocalMeasure.exists_tame ((algebraMap B (MonoidAlgebra B Q ⧸ 𝔪)).comp j) (χ := (Ideal.Quotient.mk 𝔪).toMonoidHom.comp (MonoidAlgebra.of B Q)) (.of_discrete _)
  obtain ⟨d, fx, u⟩ := unit θ
  have : (el fun q => M (L.σ q • d)) ∈ J := fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y a b => rw [add_mul, map_add]; exact add_mem a b
    | single q b =>
      convert N.smul_mem b (Submodule.subset_span ⟨L.σ q⁻¹ • d, rfl⟩) using 1
      ext z
      simp only [hΨ, MonoidAlgebra.coeff_single_mul_apply, co, Pi.smul_apply, smul_eq_mul, ← mul_smul]
      rw [fx.eq (w := z * L.σ q⁻¹) (by simp [L.sec, mul_comm])]
  refine (u.map (algebraMap B (MonoidAlgebra B Q ⧸ 𝔪))).ne_zero (.trans ?_ (Ideal.Quotient.eq_zero_iff_mem.2 (le this)))
  simp only [el, map_sum, map_mul]
  refine Finset.sum_congr rfl fun q _ => (congrArg (· * _) (e q)).trans ((map_mul (Ideal.Quotient.mk 𝔪) _ (algebraMap B _ _)).symm.trans (congrArg _ ?_))
  simp

theorem exists_dist (sm : ∀ d : T, ∀ᶠ z in 𝓝 (1 : Z), z • d = d)
    (graph : ∀ (t : Finset T) (c : T → B), (∀ z : Z, ∑ d ∈ t, c d * M (z • d) = 0) → ∑ d ∈ t, c d * R d = 0)
    (unit : ∀ V ∈ 𝓝 (1 : Z), ∃ (Q : Type) (_ : CommGroup Q) (_ : Fintype Q) (L : DiscreteQuotientSection Z Q), (∀ z, L.π z = 1 → z ∈ V) ∧
      ∀ θ : Q →* (Z2 p)ˣ, ∃ d, L.Fix d ∧ IsUnit (∑ q, j (θ q) * M (L.σ q • d)) ∧ IsUnit (∑ q, j (θ q) * R (L.σ q • d))) :
    ∃ κ : Set Z → B, IsUnitDist κ ∧ ∀ d, integ κ (fun z => M (z • d)) = R d := by
  let A := Finsupp.linearCombination B fun (d : T) (z : Z) => M (z • d)
  let C := Finsupp.linearCombination B R
  have gr {x y} (e : A x = A y) : C x = C y := by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    generalize x - y = x at e
    exact graph x.support x fun z => by simpa [A, Finsupp.linearCombination_apply, Finsupp.sum] using congrFun e z
  have tot (S : Set Z) (t : IsTest .univ S) : ∃ x, A x = fun z => if z ∈ S then 1 else 0 := by
    obtain ⟨U, k⟩ := LocalMeasure.exists_period (IsSch.ite t (1 : B)).1
    obtain ⟨Q, _, _, L, le, u⟩ := unit U U.mem_nhds_one
    rw [← LinearMap.mem_range, Finsupp.range_linearCombination]
    convert mem_span hI j M L (fun θ => (u θ).imp fun _ h => ⟨h.1, h.2.1⟩) fun q => if L.σ q ∈ S then 1 else 0 using 2 with z
    simpa using (k (L.σ (L.π z) * z⁻¹) (le _ (by simp [L.sec])) z).symm
  choose! x hx using tot
  have di : IsDist .univ fun S => C (x S) := fun S S' t t' dj => (gr <| by
    rw [map_add, hx _ t, hx _ t', hx _ ⟨t.1.union t'.1, t.2.union t'.2, by simp⟩]
    ext z
    by_cases h : z ∈ S
    · simp [h, dj.notMem_of_mem_left h]
    · simp [h]).trans (map_add ..)
  have sch (d : T) : IsSch .univ fun z : Z => M (z • d) := LocalMeasure.isSch_of_isLocallyConstant <| (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
    (((continuous_mul_const z⁻¹).tendsto' z 1 (mul_inv_cancel z)).eventually (sm (z • d))).mono fun w e => by rw [← e, ← mul_smul, inv_mul_cancel_right]
  have eq (d : T) : integ (fun S => C (x S)) (fun z : Z => M (z • d)) = R d := by
    obtain ⟨y, a, b⟩ := LocalMeasure.isSchwartz_induction₂ (sch d) (P := fun φ => ∃ y, A y = φ ∧ integ (fun S => C (x S)) φ = C y)
      (fun f g s t ⟨y, a, b⟩ ⟨y', a', b'⟩ => ⟨y + y', by rw [map_add, a, a']; rfl, by rw [integ_add di s t, b, b', map_add]⟩)
      fun S w t => ⟨w • x S, by ext; simp [hx S t], by rw [integ_ite di.empty, map_smul]; exact mul_comm ..⟩
    rw [b, gr (y := .single d 1) (a.trans (by simp [A]))]; simp [C]
  generalize (fun S => C (x S)) = κ at di eq
  refine ⟨κ, isUnitDist_of_tame hI j di fun χ s _ => ?_, eq⟩
  obtain ⟨Q, _, _, L, le, u⟩ := unit _ (s.eventually_eq 1)
  obtain ⟨θ, e⟩ : ∃ θ : Q →* (Z2 p)ˣ, ∀ z, θ (L.π z) = χ z :=
    ⟨L.π.liftOfRightInverse L.σ L.sec ⟨χ, fun z h => Eq.trans (le z h) χ.map_one⟩, L.π.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨d, fx, -, u⟩ := u θ⁻¹
  refine isUnit_of_mul_isUnit_right (x := ∑ q, j (θ⁻¹ q) * M (L.σ q • d)) ?_
  convert u using 1
  simp only [← eq, ← smul_eq_mul (α := B)]
  simp only [← integ_smul di (sch _)]
  rw [← integ_sum di fun q _ => (sch _).const_smul _, ← integ_smul di (f := fun z => j (χ z)) (LocalMeasure.isSch_of_isLocallyConstant (s.comp fun x => j x.1))]
  refine congrArg _ (funext fun z => ?_)
  rw [Finset.sum_smul, ← Equiv.sum_comp (.mulLeft (L.π z))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Equiv.coe_mulLeft, fx.eq (w := z * L.σ q) (by simp [L.sec]), mul_smul]
  simp only [smul_eq_mul]
  rw [mul_right_comm, ← map_mul, ← Units.val_mul, ← e]; simp

end ArtinAllFields.EF.Op.ConstantTermRatio.W
