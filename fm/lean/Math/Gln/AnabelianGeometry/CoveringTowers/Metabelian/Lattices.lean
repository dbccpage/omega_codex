import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.Algebra.Reflexive
import Gln.AnabelianGeometry.CoveringTowers.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Lattices

open Matrix Module TensorProduct

variable {ι O R M : Type} [Fintype ι] [DecidableEq ι] [Monoid O] [CommRing R] [AddCommGroup M]
  [Module R M]

def discriminant (τ : O → R) (z : ι × ι → O) : R := (Matrix.of fun i j => τ (z i * z j)).det

theorem discriminant_comp {S : Type} [CommRing S] (f : R →+* S) (τ : O → R) (z : ι × ι → O) :
    discriminant (fun z => f (τ z)) z = f (discriminant τ z) :=
  (f.map_det (Matrix.of fun i j => τ (z i * z j))).symm

variable (ι) in
def HasCoprimeDiscriminants (τ : O → R) : Prop :=
  ∀ a : R, (∀ z : ι × ι → O, a ∣ discriminant τ z) → IsUnit a

variable [IsDomain R] {τ : O → R}

theorem HasCoprimeDiscriminants.exists_ne_zero (h : HasCoprimeDiscriminants ι τ) :
    ∃ z : ι × ι → O, discriminant τ z ≠ 0 := by
  by_contra! h0
  exact not_isUnit_zero (h 0 fun z => by rw [h0])

theorem span_eq_top (r : O →* Matrix ι ι (FractionRing R)) (hr : ∀ z, (r z).trace = algebraMap R _ (τ z))
    {z : ι × ι → O} (hz : discriminant τ z ≠ 0) :
    Submodule.span (FractionRing R) (Set.range fun i => r (z i)) = ⊤ := by
  refine (Burnside.span_eq_top_iff_discriminant_ne_zero _).2 ⟨id, ?_⟩
  have := (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 hz
  rw [← discriminant_comp] at this
  simpa only [Burnside.discriminant, discriminant, id, ← map_mul, hr] using this

variable (ι R M) in
structure GenericFibre where
  vector : M →ₗ[R] ι → FractionRing R
  matrix : End R M →ₐ[R] Matrix ι ι (FractionRing R)
  injective : Function.Injective vector
  mulVec_vector : ∀ f v, matrix f *ᵥ vector v = vector (f v)
  trace_matrix : ∀ {f t}, HasTrace f t → (matrix f).trace = algebraMap R _ t
  exists_smul : ∀ x, ∃ s : R, s ≠ 0 ∧ s • x ∈ LinearMap.range vector

variable [Module.Finite R M]

theorem nonempty_genericFibre [CharZero R] [IsTorsionFree R M]
    (h : HasTrace (1 : End R M) (Fintype.card ι)) : Nonempty (GenericFibre ι R M) := by
  have hd : finrank (FractionRing R) (FractionRing R ⊗[R] M) = Fintype.card ι := by
    rw [HasTrace, LinearMap.baseChange_one, LinearMap.trace_one, map_natCast] at h
    exact_mod_cast h
  let b := (finBasisOfFinrankEq _ _ hd).reindex (Fintype.equivFin ι).symm
  let j := TensorProduct.mk R (FractionRing R) M 1
  refine ⟨⟨b.equivFun.toLinearMap.restrictScalars R ∘ₗ j,
    ((LinearMap.toMatrixAlgEquiv b).toAlgHom.restrictScalars R).comp (End.baseChangeHom R _ M),
    b.equivFun.injective.comp fun v w hvw => ?_, fun f v => LinearMap.toMatrix_mulVec_repr b b _ _,
    fun hf => (LinearMap.trace_eq_matrix_trace _ b _).symm.trans hf, fun x => ?_⟩⟩
  · obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors R) (f := j) hvw
    exact smul_right_injective M (nonZeroDivisors.coe_ne_zero s) hs
  · obtain ⟨x, rfl⟩ := b.equivFun.surjective x
    obtain ⟨⟨v, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors R) j x
    refine ⟨s, nonZeroDivisors.coe_ne_zero s, v, ?_⟩
    rw [LinearMap.comp_apply, ← hs]
    exact (b.equivFun.toLinearMap.restrictScalars R).map_smul s.1 x

theorem hasTrace_smulRight (l : Dual R M) (v : M) : HasTrace (l.smulRight v) (l v) := by
  have : (l.smulRight v).baseChange (FractionRing R) =
      (Dual.baseChange (FractionRing R) l).smulRight (1 ⊗ₜ v) := by
    ext w
    simp
  rw [HasTrace, this, LinearMap.trace_smulRight]
  simp [Algebra.algebraMap_eq_smul_one]

theorem smul_mem_of_stable (F : GenericFibre ι R M) {r : O →* End R M} (hr : ∀ z, HasTrace (r z) (τ z))
    {N : Submodule R M} (hN : ∀ z, ∀ w ∈ N, r z w ∈ N) (z : ι × ι → O) (l : Dual R M) {w : M}
    (hw : w ∈ N) (v : M) : (discriminant τ z * l w) • v ∈ N := by
  by_cases hz : discriminant τ z = 0
  · simp [hz]
  let A := Matrix.of fun i j => τ (z i * z j)
  let c := (fun j => l (r (z j) v)) ᵥ* A.adjugate
  have hc : c ᵥ* A = discriminant τ z • fun j => l (r (z j) v) := by
    rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
    rfl
  have key : F.matrix (discriminant τ z • l.smulRight v) = F.matrix (∑ i, c i • r (z i)) := by
    refine Burnside.eq_of_trace_mul_eq (span_eq_top ((F.matrix : End R M →* _).comp r)
      (fun z => F.trace_matrix (hr z)) hz) fun j => ?_
    have h₁ : (F.matrix (l.smulRight v * r (z j))).trace = algebraMap R _ (l (r (z j) v)) :=
      F.trace_matrix (hasTrace_smulRight (l ∘ₗ r (z j)) v)
    have h₂ : ∑ i, c i * τ (z i * z j) = discriminant τ z * l (r (z j) v) := congrFun hc j
    simp only [MonoidHom.comp_apply, MonoidHom.coe_coe, map_smul, map_sum, Finset.sum_mul,
      smul_mul_assoc, trace_smul, trace_sum, ← map_mul, h₁, F.trace_matrix (hr _)]
    simp only [Algebra.smul_def, ← map_mul, ← map_sum, h₂]
  have := congrArg (· *ᵥ F.vector w) key
  simp only [F.mulVec_vector, F.injective.eq_iff, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.sum_apply] at this
  rw [mul_smul, this]
  exact sum_mem fun i _ => N.smul_mem _ (hN _ _ hw)

variable (α : R ≃+* R) {r r' : O →* End R M}

theorem exists_injective (F : GenericFibre ι R M) (hr : ∀ z, HasTrace (r z) (τ z))
    (hr' : ∀ z, HasTrace (r' z) (α (τ z))) {z : ι × ι → O} (hz : discriminant τ z ≠ 0) :
    ∃ φ : M →ₛₗ[(α : R →+* R)] M, Function.Injective φ ∧ ∀ z v, φ (r z v) = r' z (φ v) := by
  let β : FractionRing R →+* FractionRing R :=
    (IsFractionRing.ringEquivOfRingEquiv α : FractionRing R ≃+* FractionRing R)
  have hβ (a : R) : β (algebraMap R _ a) = algebraMap R _ (α a) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap α a
  let r₁ : O →* Matrix ι ι (FractionRing R) :=
    β.mapMatrix.toMonoidHom.comp ((F.matrix : End R M →* _).comp r)
  have h₁ (z) : (r₁ z).trace = algebraMap R _ (α (τ z)) := by
    rw [← hβ, ← F.trace_matrix (hr z), AddMonoidHom.map_trace]
    rfl
  have hs := span_eq_top r₁ h₁ (z := z)
    ((discriminant_comp (α : R →+* R) τ z).trans_ne (by simpa using hz))
  obtain ⟨u, hu⟩ := Burnside.exists_conj_of_trace_eq r₁ ((F.matrix : End R M →* _).comp r')
    (eq_top_mono (Submodule.span_mono (Set.range_comp_subset_range z r₁)) hs)
    fun z => (F.trace_matrix (hr' z)).trans (h₁ z).symm
  let Φ : M →ₛₗ[(α : R →+* R)] ι → FractionRing R :=
    { toFun v := u.1 *ᵥ (β ∘ F.vector v)
      map_add' v w := by rw [← mulVec_add]; congr 1; ext; simp
      map_smul' a v := by rw [← mulVec_smul]; congr 1; ext; simp [Algebra.smul_def, hβ] }
  have hi : Function.Injective Φ :=
    (mulVec_injective_of_isUnit u.isUnit).comp (β.injective.comp_left.comp F.injective)
  have hΦ (z v) : Φ (r z v) = F.matrix (r' z) *ᵥ Φ v := by
    have h : F.matrix (r' z) * u.1 = u.1 * r₁ z := (Units.eq_mul_inv_iff_mul_eq u).1 (hu z)
    change u.1 *ᵥ _ = _ *ᵥ u.1 *ᵥ _
    rw [mulVec_mulVec, h, ← mulVec_mulVec, ← F.mulVec_vector]
    congr 1
    exact funext (β.map_mulVec _ _)
  obtain ⟨s, hs0, hs⟩ : ∃ s : R, s ≠ 0 ∧ ∀ v, (s • Φ) v ∈ LinearMap.range F.vector := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M)
    choose s hs0 hs using fun v => F.exists_smul (Φ v)
    refine ⟨∏ v ∈ S, s v, Finset.prod_ne_zero_iff.2 fun v _ => hs0 v, fun v => ?_⟩
    refine (Submodule.span_le (p := (LinearMap.range F.vector).comap _)).2 (fun w hw => ?_)
      (hS.ge (Submodule.mem_top (x := v)))
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem s hw
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.smul_apply, ht, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (hs w)
  choose φ hφ using hs
  refine ⟨⟨⟨φ, fun v w => F.injective ?_⟩, fun a v => F.injective ?_⟩, fun v w h => ?_,
    fun z v => F.injective ?_⟩
  · simp only [map_add, hφ]
  · simp only [map_smulₛₗ, hφ, RingHom.id_apply]
  · exact hi (smul_right_injective _ hs0 ((hφ v).symm.trans ((congrArg F.vector h).trans (hφ w))))
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, ← F.mulVec_vector, hφ, LinearMap.smul_apply, hΦ,
      mulVec_smul]

variable [UniqueFactorizationMonoid R] [IsNoetherianRing R] [CharZero R]

theorem exists_bijective [IsReflexive R M] (hd : HasCoprimeDiscriminants ι τ) (h₁ : τ 1 = Fintype.card ι)
    (hr : ∀ z, HasTrace (r z) (τ z)) (hr' : ∀ z, HasTrace (r' z) (α (τ z))) :
    ∃ φ : M →ₛₗ[(α : R →+* R)] M, Function.Bijective φ ∧ ∀ z v, φ (r z v) = r' z (φ v) := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact ⟨0, Function.bijective_of_subsingleton _, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨F⟩ := nonempty_genericFibre (ι := ι) (R := R) (M := M) (by simpa only [map_one, h₁] using hr 1)
  obtain ⟨z₀, hz₀⟩ := hd.exists_ne_zero
  obtain ⟨φ₀, hi₀, hφ₀⟩ := exists_injective α F hr hr' hz₀
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : M)
  obtain ⟨l₀, hl₀⟩ : ∃ l : Dual R M, l (φ₀ v₀) ≠ 0 := by
    by_contra! h
    obtain ⟨k, hk⟩ := ReflexiveModule.exists_eq_smul_of_forall_dvd (a := (0 : R)) (m := φ₀ v₀)
      fun l => by rw [h]
    exact hv₀ (hi₀ (by simpa using hk))
  obtain ⟨φ, ⟨hl, hi, hφ⟩, hmin⟩ := (InvImage.wf (fun φ : M →ₛₗ[(α : R →+* R)] M => l₀ (φ v₀))
    wellFounded_dvdNotUnit).has_min
      {φ | l₀ (φ v₀) ≠ 0 ∧ Function.Injective φ ∧ ∀ z v, φ (r z v) = r' z (φ v)} ⟨φ₀, hl₀, hi₀, hφ₀⟩
  have hprim (π : R) (hπ : Prime π) : ∃ (v : M) (l : Dual R M), ¬ π ∣ l (φ v) := by
    by_contra! h
    choose ψ hψ using fun v => ReflexiveModule.exists_eq_smul_of_forall_dvd (h v)
    have hc {v w : M} (h : π • v = π • w) : v = w := smul_right_injective M hπ.ne_zero h
    have h0 : l₀ (ψ v₀) ≠ 0 := fun h => hl (by simp [hψ, h])
    refine hmin ⟨⟨ψ, fun v w => hc ?_⟩, fun a v => hc ?_⟩ ⟨h0, fun v w h => hi ?_, fun z v => hc ?_⟩
      ⟨h0, π, hπ.not_isUnit, ?_⟩
    · simp only [smul_add, ← hψ, map_add]
    · simp only [smul_comm π, ← hψ, map_smulₛₗ]
    · exact (hψ v).trans ((congrArg (π • ·) h).trans (hψ w).symm)
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, ← map_smul (r' z), ← hψ, hφ]
    · simp [hψ, mul_comm]
  have hmem (z : ι × ι → O) (l : Dual R M) (w v : M) :
      (α (discriminant τ z) * l (φ w)) • v ∈ LinearMap.range φ := by
    have := smul_mem_of_stable F hr' (N := LinearMap.range φ)
      (by rintro z _ ⟨w, rfl⟩; exact ⟨_, hφ z w⟩) z l ⟨w, rfl⟩ v
    rwa [show discriminant (fun z => α (τ z)) z = _ from discriminant_comp (α : R →+* R) τ z] at this
  have hhull := ReflexiveModule.hull_range_of_forall_prime (LinearMap.range φ).injective_subtype (by
    rintro π a hπ ha ⟨_, m, rfl⟩ ⟨_, m', rfl⟩ h
    obtain ⟨k, rfl⟩ := ReflexiveModule.exists_eq_smul_of_prime ((MulEquiv.prime_iff α.symm).2 hπ)
      (a := α.symm a) (by rwa [map_dvd_iff]) (m := m) (n := m') (hi (by
        simpa using show a • φ m = π • φ m' from congrArg Subtype.val h))
    exact ⟨⟨_, k, rfl⟩, Subtype.ext (show φ _ = π • φ k by simp)⟩)
  rw [Submodule.range_subtype] at hhull
  refine ⟨φ, ⟨hi, fun v => hhull.le (ReflexiveModule.mem_hull_iff_prime.2
    ⟨⟨_, mul_ne_zero (by simpa using hz₀) hl, hmem z₀ l₀ v₀ v⟩, fun π hπ => ?_⟩)⟩, hφ⟩
  obtain ⟨w, l, hw⟩ := hprim π hπ
  obtain ⟨z, hz⟩ := not_forall.1 (mt (hd (α.symm π)) ((MulEquiv.prime_iff α.symm).2 hπ).not_isUnit)
  exact ⟨_, hπ.not_dvd_mul (fun h => hz (by simpa using map_dvd α.symm h)) hw, hmem z l w v⟩

theorem exists_matrix {r r' : O →* Matrix ι ι R} (hd : HasCoprimeDiscriminants ι τ)
    (hr : ∀ z, (r z).trace = τ z) (hr' : ∀ z, (r' z).trace = α (τ z)) :
    ∃ u : (Matrix ι ι R)ˣ, ∀ z, r' z * u.1 = u.1 * (r z).map α := by
  have ht (A : Matrix ι ι R) : HasTrace (toLin' A) A.trace := by
    rw [HasTrace, LinearMap.trace_baseChange, trace_toLin'_eq]
  let j : Matrix ι ι R →* End R (ι → R) := (toLinAlgEquiv' : Matrix ι ι R ≃ₐ[R] _)
  obtain ⟨φ, hb, hφ⟩ := exists_bijective α (r := j.comp r) (r' := j.comp r') hd (by simp [← hr])
    (fun z => hr z ▸ ht _) fun z => hr' z ▸ ht _
  let u : Matrix ι ι R := .of fun i k => φ (Pi.single k 1) i
  have hu (v) : φ v = u *ᵥ (α ∘ v) := by
    conv_lhs => rw [← (Pi.basisFun R ι).sum_repr v]
    ext i
    simp [u, mulVec, dotProduct, mul_comm]
  have hunit : IsUnit u := mulVec_surjective_iff_isUnit.1 fun w =>
    let ⟨v, hv⟩ := hb.2 w
    ⟨_, (hu v).symm.trans hv⟩
  refine ⟨hunit.unit, fun z => mulVec_injective (funext fun w => ?_)⟩
  obtain ⟨v, rfl⟩ := α.surjective.comp_left w
  have h : φ (r z *ᵥ v) = r' z *ᵥ φ v := hφ z v
  rw [IsUnit.unit_spec, ← mulVec_mulVec, ← mulVec_mulVec, ← hu, ← h, hu]
  congr 1
  exact funext ((α : R →+* R).map_mulVec _ _)

omit [UniqueFactorizationMonoid R] [IsNoetherianRing R] [CharZero R] in
theorem exists_eq_smul {r : O →* Matrix ι ι R} (hd : HasCoprimeDiscriminants ι τ)
    (hr : ∀ z, (r z).trace = τ z) {u v : Matrix ι ι R} (hu : IsUnit u)
    (h : ∀ z, ∃ y, r z * u = u * y ∧ r z * v = v * y) : ∃ c : R, v = c • u := by
  obtain ⟨z, hz⟩ := hd.exists_ne_zero
  obtain ⟨u, rfl⟩ := hu
  have hspan : Submodule.span R (Set.range fun i => r (z i)) ≤
      (Subalgebra.centralizer R {v * u⁻¹.1}).toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩ _ rfl
    obtain ⟨y, h₁, h₂⟩ := h (z i)
    exact SemiconjBy.mul_left h₂.symm (SemiconjBy.units_inv_symm_left h₁.symm)
  obtain ⟨c, hc⟩ := Burnside.exists_eq_smul_one (R := R) (a := v * u⁻¹.1) Submodule.span_univ fun x _ => by
    have := hspan (Burnside.discriminant_smul_mem_span (by simp [sq]) (fun i => r (z i)) x) _ rfl
    simp only [Burnside.discriminant, ← map_mul, hr, mul_smul_comm, smul_mul_assoc] at this
    ext i k
    exact mul_left_cancel₀ hz (congrFun₂ this i k).symm
  exact ⟨c, by rw [(Units.mul_inv_eq_iff_eq_mul u).1 hc, smul_one_mul]⟩

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Lattices
