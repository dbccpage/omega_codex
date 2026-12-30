import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Components

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Filter Topology Multiplicative MvPowerSeries TensorProduct Matrix
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {n : ℕ} {x : Fin n → V} {χ : V →* krL p n} (u : IsUniversalCharacterBasis x χ) {S : Set (Pt p V)}
include u
theorem exists_prime_below_divisor {e : krL p n →+* Br p V} (c : Continuous e) (h : e.toMonoidHom.comp χ = uc p V) {f : Br p V} (q : Prime f) : ∃ g, Prime g ∧ e g ≠ 0 ∧ ∀ a, f ∣ e a ↔ g ∣ a := by
  have hv : ∀ (Ψ : ContinuousCharacterPoint p V) y, vl Ψ (e (χ y)) = Ψ.1 y := fun Ψ y => congrArg (vl Ψ) (DFunLike.congr_fun h y)
  have i : ∀ a, e a = 0 → a = 0 := fun a o => by
    obtain ⟨w, d, i⟩ := exists_continuous_injective_ringHom (p := p) (I := Fin n)
    refine i ?_
    rw [ringHom_ext_of_character u d (e' := (vl ⟨w.toMonoidHom.comp χ, d.comp u.2.2.2.1⟩).comp e) ((continuous_boundedFunctionRing_value _).comp c) fun y => (hv ⟨w.toMonoidHom.comp χ, d.comp u.2.2.2.1⟩ y).symm]
    simp [o]
  choose φ hφ using fun Ψ : ContinuousCharacterPoint p V => exists_ringHom_tmul_extension (e := (vl Ψ).comp e) ((continuous_boundedFunctionRing_value Ψ).comp c)
  have t : ∀ a b, RingHom.pi φ (a ⊗ₜ b) = (e a * algebraMap (PadicAlgCl p) _ b).1 := fun a b => funext fun Ψ => hφ Ψ a b
  obtain ⟨T, hT⟩ : ∃ T : krB p n →+* Br p V, ∀ a b, T (a ⊗ₜ b) = e a * algebraMap _ _ b := ⟨(RingHom.pi φ).codRestrict (Br p V) fun b => by
    induction b using TensorProduct.induction_on with
    | zero => exact map_zero (RingHom.pi φ) ▸ zero_mem _
    | add a b s t => exact map_add (RingHom.pi φ) a b ▸ add_mem s t
    | tmul a b => exact t a b ▸ Subtype.prop _, fun a b => Subtype.ext (t a b)⟩
  have T1 : ∀ a, T (algebraMap _ _ a) = e a := fun a => by simpa using hT a 1
  let E := RingEquiv.ofBijective T ⟨(RingHom.injective_iff_ker_eq_bot _).2 (by_contra fun o => by
    obtain ⟨a, k, m⟩ := exists_tmul_mem_ideal_residue_ne_zero o
    exact k (by rw [i a ((T1 a).symm.trans m), map_zero])), fun g => by
    obtain ⟨w, m, k⟩ := exists_boundedFunction_eq_value g
    obtain ⟨b, l⟩ := (mem_bf_iff_exists_finsupp u w).1 m
    refine ⟨b.sum fun a r => a ⊗ₜ r, boundedFunctionRing_ext fun Ψ => ?_⟩
    rw [← k, ← show ((vl Ψ).comp e).toMonoidHom.comp χ = Ψ.1 from MonoidHom.ext (hv Ψ), l _ ((continuous_boundedFunctionRing_value Ψ).comp c)]
    simp only [Finsupp.sum, map_sum, hT, map_mul, Algebra.smul_def, mul_comm]
    rfl⟩
  obtain ⟨b, rfl⟩ := E.surjective f
  replace q := (MulEquiv.prime_iff E).1 q
  have := (Ideal.span_singleton_prime q.ne_zero).2 q
  obtain ⟨-, uf, -⟩ := isNoetherianRing_ufm_prime_eq_ker_isTensorPoint (exists_point_ker_eq_bot (p := p)) n
  have := completeDVRSeries_holds ℤ_[p] (Fin n)
  obtain ⟨a, k, m⟩ := exists_tmul_mem_ideal_residue_ne_zero (I := Ideal.span {b}) (by simpa using q.ne_zero)
  obtain ⟨g, g1, g2⟩ := UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.1 this ((Ideal.span {b}).under (krL p n)) (fun o => k (by rw [show a = 0 from o.le m, map_zero])) inferInstance
  have := (Ideal.span_singleton_prime g2.ne_zero).2 g2
  have : Module.Flat ℤ_[p] (PadicAlgCl p) := inferInstance
  have : Module.Flat (krL p n) (krB p n) := Module.Flat.baseChange ..
  have : Algebra.HasGoingDown (krL p n) (krB p n) := .of_flat
  have : ((Ideal.span {b}).under (krL p n)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨P, le, pp, lo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {g}) (q := (Ideal.span {b}).under (krL p n)) (Ideal.span {b}) ((Ideal.span_singleton_le_iff_mem _).2 g1)
  have g0 := mt (i g) g2.ne_zero
  obtain ⟨r, r1, r2⟩ := UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.1 uf P (fun o => g0 (by
    rw [← T1, show algebraMap _ (krB p n) g = 0 from o.le (lo.over.le (Ideal.mem_span_singleton_self g)), map_zero])) pp
  obtain rfl := le.antisymm ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_of_dvd _ (q.associated_of_dvd r2 (Ideal.mem_span_singleton.1 (le r1))).symm.dvd r1))
  exact ⟨g, g2, g0, fun a => by rw [← T1, ← Ideal.mem_span_singleton (x := a), lo.over]; exact (map_dvd_iff E).trans Ideal.mem_span_singleton.symm⟩
theorem additive_invariant_on_stabiliserTranslationKernel (dv : StableDivisorDichotomy) (a : IsPrimeDivisorOfDisc S) (w : ¬ ∃ y, HoldsOffThinSet (fun χ : Pt p V => χ y ≠ 1) ∧ ∀ χ ∈ S, χ y = 1) {Γ : Type} [Group Γ] (r : Γ →* MulAut V) (cr : ∀ k, Continuous (r k)) :
    ∃ D : Subgroup Γ, D.Normal ∧ D.FiniteIndex ∧ ∀ k ∈ D, (∀ ψ ∈ S, ψ.comp (r k).toMonoidHom ∈ S) → ∀ c : V → ℂ_[p], Continuous c → (∀ u v, c (u * v) = c u + c v) → ∀ y ∈ stabiliserTranslationKernel S, c (r k y) = c y := by
  have := u.1
  have a4 := u.2.2.2
  let _ : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have c0 : ∀ y, constantCoeff (χ y) = 1 := mem_closed_subgroup_of_generators_mem₄ u (constantCoeff.toMonoidHom.comp χ).ker (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp a4.1) continuous_const)
    fun i => show constantCoeff (χ (x i)) = 1 by simp [a4.2.1]
  obtain ⟨π, hc⟩ : ∃ π : V →* Multiplicative (Fin n → ℤ_[p]), ∀ y i, (π y).toAdd i = coeff (Finsupp.single i 1) (χ y) := ⟨.mk' (fun y => ofAdd fun i => coeff (Finsupp.single i 1) (χ y)) fun y z => by
    rw [← ofAdd_add]; congr 1; ext i; simp [coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ, c0, add_comm], fun _ _ => rfl⟩
  have c2 : ∀ k, π (x k) = ofAdd (Pi.single k 1) := fun k => funext fun i => (hc _ i).trans (by
    simp [a4.2.1, coeff_one, coeff_X, Finsupp.single_left_inj]; exact (Pi.single_apply k 1 i).symm)
  have c3 : Continuous π := continuous_pi fun i => ((WithPiTopology.continuous_coeff _ _).comp a4.1).congr fun y => (hc y i).symm
  have sj : ∀ t, ∃ y, π y = t := mem_closed_subgroup_of_single_mem π.range (isCompact_range c3).isClosed fun i => ⟨_, c2 i⟩
  obtain ⟨θ, cθ, hθ⟩ := exists_character_single_eq_one_add_X (p := p) (I := Fin n)
  have θπ : ∀ y, θ (π y) = χ y := mem_closed_subgroup_of_generators_mem₄ u ((θ.comp π).eqLocus χ) (isClosed_eq (cθ.comp c3) a4.1) fun i => show θ (π _) = _ by rw [c2, hθ, a4.2.1]
  have cm : ∀ A : Matrix (Fin n) (Fin n) ℤ_[p], Continuous fun t : Multiplicative (Fin n → ℤ_[p]) => ofAdd (A *ᵥ t.toAdd) := fun A => continuous_ofAdd.comp (continuous_const.matrix_mulVec continuous_toAdd)
  have m0 : ∀ k y, (of fun i j => (π (r k (x j))).toAdd i) *ᵥ (π y).toAdd = (π (r k y)).toAdd := fun k => mem_closed_subgroup_of_generators_mem₄ u (((mulVecLin (of fun i j => (π (r k (x j))).toAdd i)).toAddMonoidHom.toMultiplicative.comp π).eqLocus (π.comp (r k).toMonoidHom))
    (isClosed_eq ((cm _).comp c3) (c3.comp (cr k))) fun i => show _ *ᵥ (π _).toAdd = _ by rw [c2]; exact mulVec_single_one _ _
  obtain ⟨A, hA⟩ : ∃ A : Γ →* Matrix (Fin n) (Fin n) ℤ_[p], ∀ k y, A k *ᵥ (π y).toAdd = (π (r k y)).toAdd :=
    ⟨⟨⟨fun k => of fun i j => (π (r k (x j))).toAdd i, by ext i j; simp [c2, one_apply, Pi.single_apply]⟩, fun k k' => Matrix.ext fun i j => (congrArg (fun s : MulAut V => (π (s (x j))).toAdd i) (map_mul r k k')).trans (congrFun (m0 k (r k' (x j))) i).symm⟩, m0⟩
  obtain ⟨e, ce, he⟩ := exists_continuous_ringHom_comp_eq u (fv_holds₂ u) (θ := uc p V) (ζ := 1) continuous_id (.const 1) fun _ _ => (mul_one _).symm
  have hv : ∀ (Ψ : ContinuousCharacterPoint p V) y, vl Ψ (e (χ y)) = Ψ.1 y := fun Ψ y => congrArg (vl Ψ) (DFunLike.congr_fun he y)
  obtain ⟨f, Ψ, q, gp, e1, ct, m⟩ := exists_prime_generic_point_of_pd (fv_holds₂ u) a
  obtain ⟨g, g1, g0, g2⟩ := exists_prime_below_divisor u ce he q
  let b (Φ : ContinuousCharacterPoint p V) := ((vl Φ).comp e).toMonoidHom.comp θ
  have cb : ∀ Φ, Continuous (b Φ) := fun Φ => ((continuous_boundedFunctionRing_value Φ).comp ce).comp cθ
  have bπ : ∀ Φ y, b Φ (π y) = Φ.1 y := fun Φ y => (congrArg (fun a => vl Φ (e a)) (θπ y)).trans (hv Φ y)
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (Multiplicative (Fin n → ℤ_[p]) →* ℂ_[p]), ∀ ψ, ψ ∈ Z ↔ Continuous ψ ∧ ∃ ev : krL p n →+* ℂ_[p], Continuous ev ∧ (∀ i, 1 + ev (X i) = ψ (.ofAdd (Pi.single i 1))) ∧ ev g = 0 := ⟨{ψ | _}, fun _ => .rfl⟩
  have bZ : ∀ Φ, b Φ ∈ Z ↔ vl Φ (e g) = 0 := fun Φ => (hZ _).trans ⟨fun ⟨_, v, s, t, o⟩ => by
    rwa [continuous_eval_mvPowerSeries_ext s (e' := (vl Φ).comp e) ((continuous_boundedFunctionRing_value Φ).comp ce) fun i => by simpa [b, hθ] using t i] at o, fun o => ⟨cb Φ, (vl Φ).comp e, (continuous_boundedFunctionRing_value Φ).comp ce, by simp [b, hθ], o⟩⟩
  have bq : ∀ (ψ : _ →* ℂ_[p]) (Φ : ContinuousCharacterPoint p V), (∀ y, ψ (π y) = Φ.1 y) → ψ = b Φ := fun ψ Φ o => MonoidHom.ext fun t => (sj t).elim fun y z => z ▸ (o y).trans (bπ Φ y).symm
  have sZ : ∀ Φ : ContinuousCharacterPoint p V, Φ.1 ∈ S → b Φ ∈ Z := fun Φ o => (bZ Φ).2 (Ideal.mem_of_dvd (RingHom.ker _) ((g2 g).2 dvd_rfl) ((m Φ).1 o))
  let F := ((PadicInt.toZModPow 2).mapMatrix.toMonoidHom.comp A).toHomUnits
  refine ⟨F.ker, inferInstance, inferInstance, fun k o st c cc ad => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : Multiplicative (Fin n → ℤ_[p]) ≃* Multiplicative (Fin n → ℤ_[p]), ∀ t, G t = ofAdd (A k *ᵥ t.toAdd) :=
    ⟨AddEquiv.toMultiplicative (toLin'OfInv (M := A k⁻¹) (M' := A k) (by simp [← map_mul]) (by simp [← map_mul])).toAddEquiv, fun _ => rfl⟩
  have Gπ : ∀ y, G (π y) = π (r k y) := fun y => (hG _).trans (hA k y)
  let P (Φ : ContinuousCharacterPoint p V) : ContinuousCharacterPoint p V := ⟨Φ.1.comp (r k).toMonoidHom, Φ.2.comp (cr k)⟩
  obtain ⟨γ, cγ, hγ⟩ := exists_continuous_eval_mvPowerSeries (fun i => χ (r k (x i)) - 1) (by simp [c0])
  have vγ : ∀ Φ a, vl Φ (e (γ a)) = vl (P Φ) (e a) := fun Φ => DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := ((vl Φ).comp e).comp γ) (e' := (vl (P Φ)).comp e) (((continuous_boundedFunctionRing_value _).comp ce).comp cγ) ((continuous_boundedFunctionRing_value _).comp ce) fun i => by
    simpa [hγ, hv, a4.2.1, sub_eq_iff_eq_add', P] using (hv (P Φ) (x i)).symm)
  rcases dv p (Fin n) g G Z g1 ((cm _).congr fun t => (hG t).symm) hZ (fun ψ l => by
    let Φ : ContinuousCharacterPoint p V := ⟨ψ.comp π, ((hZ _).1 l).1.comp c3⟩
    rw [bq (ψ.comp G.toMonoidHom) (P Φ) fun y => congrArg ψ (Gπ y), bZ, ← vγ]
    exact Ideal.mem_of_dvd (RingHom.ker _) (_root_.map_dvd e ((g2 _).1 ((e1 _).1 ((vγ _ _).trans ((bZ _).1 (sZ _ (st _ gp.1))))))) ((bZ Φ).1 (bq ψ Φ (fun _ => rfl) ▸ l))) with ⟨t, t1, t2⟩ | h
  · obtain ⟨y, rfl⟩ := sj t
    refine absurd ⟨y, Th_iff_exists_ne_zero_function.2 ⟨uc p V y - 1, fun z => t1 (funext fun i => ?_), fun Φ z o => z (by rw [map_sub, map_one]; exact sub_eq_zero.2 o)⟩, fun χ l => (bπ ⟨χ, ct χ l⟩ y).symm.trans (t2 _ (sZ _ l))⟩ w
    exact killedByPadicCharacters_of_finiteOrderCharacters (fun s l => congrArg (vl ⟨s, l.continuous⟩) (sub_eq_zero.1 z)) ((Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i).toMultiplicative.comp π) ((continuous_apply i).comp c3)
  refine fun y l => sub_eq_zero.1 (additive_eq_zero_on_stabiliserTranslationKernel (fv_holds₂ u) a (R := fun ψ => ∀ o, vl ⟨ψ, o⟩ (e g) ≠ 0) (Th_iff_exists_ne_zero_function.2 ⟨e g, g0, fun Φ z _ => z⟩) (c := fun y => c (r k y) - c y) ((cc.comp (cr k)).sub cc)
    (fun s t => by simp only [map_mul, ad]; ring) (fun s s1 s2 ω v z => z (v.2.1.mul s1.continuous) ?_) y l)
  rw [← bZ, ← bq (b ⟨ω, v.2.1⟩ * b ⟨s, s1.continuous⟩) _ fun y => by simp [bπ]]
  refine h _ (cb _) (fun t j j0 l => ?_) _ (sZ _ v.1)
  obtain ⟨y, rfl⟩ := sj t
  have it : ∀ j t, G^[j] t = ofAdd (A k ^ j *ᵥ t.toAdd) := fun j => by
    induction j with
    | zero => simp
    | succ j i => intro t; rw [Function.iterate_succ_apply, i, hG, toAdd_ofAdd, mulVec_mulVec, pow_succ]
  have fx : π (r k y * y⁻¹) = 1 := by rw [map_mul, map_inv, mul_inv_eq_one]; exact (hA k y).symm.trans (mulVec_eq_of_pow_mulVec_eq_of_toZModPow_two j j0 _ (congrArg Units.val o) ((it j _).symm.trans l))
  refine (bπ _ y).trans (s2 y (by_contra fun z => ?_))
  obtain ⟨s', a1, a2, -⟩ := exists_mem_ch_ne_one_of_additive cc ad (t := r k y * y⁻¹) fun o => z (by simpa [o, sub_eq_zero] using ad (r k y * y⁻¹) y)
  exact a2 (by rw [← show _ = s' _ from bπ ⟨s', a1.continuous⟩ _, fx, map_one])
end ProPGrothendieck.VirtuallySolubleAction
