import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Criterion
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
noncomputable section
namespace ArtinSoluble.Main.CrystallineBoundaryPoints
open PadicHodge (Γ Qp LRep Crys)
open P (IsCrys ofMatrix)
open Module Matrix TensorProduct
variable {p : ℕ} [Fact p.Prime] {H H' : Subgroup (Γ p)}

section
variable {U V : Type} [AddCommGroup U] [Module (Qp p) U] [AddCommGroup V] [Module (Qp p) V]
  {ρ : Γ p → End (Qp p) U} {ρ' : Γ p → End (Qp p) V}

theorem crys_basis (h : IsCrys H ρ) (f : V →ₗ[Qp p] U) (hf : Function.Injective f) (e : ∀ g ∈ H, ∀ v, ρ g (f v) = f (ρ' g v))
    {m : ℕ} (b' : Basis (Fin m) (Qp p) V) : ∃ τ : LRep p m, (∀ g ∈ H, (τ g).val = LinearMap.toMatrix b' b' (ρ' g)) ∧ Crys H τ := by
  obtain ⟨n, σ, ⟨b, hb⟩, hc⟩ := h
  have := Module.Finite.of_basis b'
  have u : ∀ g ∈ H, IsUnit (LinearMap.toMatrix b' b' (ρ' g)) := fun g hg => by
    have i := ((End.isUnit_iff _).1 ((LinearMap.isUnit_toMatrix_iff b).1 (hb g hg ▸ (σ g).isUnit))).1
    rw [LinearMap.isUnit_toMatrix_iff, LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
    exact fun x y k => hf (i (by rw [e g hg, e g hg, k]))
  choose! τ hτ using u
  obtain ⟨l, hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  refine ⟨τ, hτ, (PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (S := Set.univ) (show LinearMap.toMatrix b b' l * LinearMap.toMatrix b' b f = 1 from ?_)
    (fun g hg => ?_) ⟨hc, fun _ _ _ => trivial⟩).1⟩
  · rw [← LinearMap.toMatrix_comp, hl, LinearMap.toMatrix_id]
  · rw [hb g hg, hτ g hg, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    exact congrArg _ (LinearMap.ext (e g hg))

theorem crys_sub [Module.Finite (Qp p) V] (h : IsCrys H ρ) (f : V →ₗ[Qp p] U) (hf : Function.Injective f)
    (e : ∀ g ∈ H, ∀ v, ρ g (f v) = f (ρ' g v)) : IsCrys H ρ' :=
  let ⟨τ, a, b⟩ := crys_basis h f hf e (finBasis _ V); ⟨_, τ, ⟨_, a⟩, b⟩
end

section
variable {A n : Type} [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A] [Fintype n] [DecidableEq n] {r r' : Γ p → Matrix n n A}

theorem crys_conj (h : IsCrys H (ofMatrix r)) {X : Matrix n n A} (u : IsUnit X) (e : ∀ g ∈ H, r g * X = X * r' g) : IsCrys H (ofMatrix r') :=
  crys_sub h (X.mulVecLin.restrictScalars _) (mulVec_injective_of_isUnit u) fun g hg v => by simp [ofMatrix, e g hg]

theorem crys_dual (h : IsCrys H (ofMatrix r)) (e : ∀ g ∈ H, r g * r' g = 1) : IsCrys H (ofMatrix fun g => (r' g)ᵀ) := by
  obtain ⟨N, σ, ⟨b, hb⟩, hc⟩ := h
  obtain ⟨m, ⟨a⟩⟩ : ∃ m, Nonempty (Basis (Fin m) (Qp p) A) := ⟨_, ⟨finBasis _ A⟩⟩
  choose δ hδ using fun g => (isUnit_transpose _).2 (σ g)⁻¹.isUnit
  choose τ hτ using fun g => show IsUnit (reindex finProdFinEquiv finProdFinEquiv (kroneckerMap (· * ·) (δ g).val (1 : Matrix (Fin m) (Fin m) (Qp p)))) by
    rw [isUnit_iff_isUnit_det, det_reindex_self, det_kronecker, det_one, one_pow, mul_one]
    exact ((isUnit_iff_isUnit_det _).1 (δ g).isUnit).pow _
  have c := ((PadicHodge.local_admissibility_laws p).tens N m H δ 1 τ fun g _ => hτ g).1 (((PadicHodge.local_admissibility_laws p).dual N H σ δ fun g _ => hδ g).1 hc) ((PadicHodge.local_admissibility_laws p).triv m H hc.1.1).1
  generalize (finProdFinEquiv : Fin N × Fin m ≃ _) = E at hτ
  obtain ⟨f, hf⟩ : ∃ f : (n → A) →ₗ[Qp p] Fin (N * m) → Qp p, ∀ v i k, f v (E (i, k)) = a.repr (v ⬝ᵥ b i) k :=
    ⟨⟨⟨fun v x => a.repr (v ⬝ᵥ b (E.symm x).1) (E.symm x).2, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩, by simp⟩
  refine crys_sub (ρ := fun g => toLin' (τ g).val) ⟨_, τ, ⟨Pi.basisFun _ _, by simp⟩, c⟩ f ((injective_iff_map_eq_zero f).2 fun v hv => ?_) fun g hg v => ?_
  · have k : ∀ i, v ⬝ᵥ b i = 0 := fun i => a.ext_elem fun k => by simp [← hf, hv]
    exact dotProduct_eq_zero v fun w => by rw [← b.sum_repr w, dotProduct_sum]; simp [k]
  have inv : (σ g)⁻¹.val = LinearMap.toMatrix b b (ofMatrix r' g) := Units.inv_eq_of_mul_eq_one_right (by
    rw [hb g hg, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_one b]
    exact congrArg _ (LinearMap.ext fun v => by simp [ofMatrix, e g hg]))
  refine funext (E.surjective.forall.2 fun ⟨i, k⟩ => ?_)
  have : ofMatrix (fun g => (r' g)ᵀ) g v ⬝ᵥ b i = v ⬝ᵥ ofMatrix r' g (b i) := by simp [ofMatrix, dotProduct_mulVec, mulVec_transpose]
  rw [hf, this, ← b.sum_repr (ofMatrix r' g (b i)), dotProduct_sum, toLin'_apply, hτ, hδ, inv, mulVec, dotProduct, ← E.sum_comp]
  simp [Fintype.sum_prod_type, hf, one_apply, LinearMap.toMatrix_apply]
end

theorem crystalline_of_reindex {E : LocalLiftingRing.Cf p} {A n : Type} [CommRing A] [Algebra E A] [Module.Finite E A] [Fintype n] [DecidableEq n] {r : Γ p → Matrix n n A}
    (h : IsCrys H (ofMatrix fun g => (r g).map fun x => (1 : Qp p) ⊗ₜ[E] x)) {N : ℕ} (e : Fin N ≃ n) {r' : Γ p → GL (Fin N) A}
    (k : ∀ g ∈ H, ∀ i j, (r' g).val i j = r g (e i) (e j)) : ArtinGalois.Loc.IsCrystallineOverFiniteAlgebra E A H r' := by
  obtain ⟨m, ⟨a⟩⟩ : ∃ m, Nonempty (Basis (Fin m) E A) := ⟨_, ⟨finBasis _ A⟩⟩
  obtain ⟨τ, h1, h2⟩ := crys_basis (ρ' := ofMatrix fun g => (r g).map fun x => (1 : Qp p) ⊗ₜ[E] x) h .id Function.injective_id (fun _ _ _ => rfl)
    (((Algebra.TensorProduct.basis (Qp p) a).smulTower' ((Pi.basisFun (Qp p ⊗[E] A) n).reindex e.symm)).reindex finProdFinEquiv)
  refine ⟨m, a, τ, h2, fun g hg i j x y => ?_⟩
  rw [h1 g hg, LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Basis.smulTower'_repr, Basis.smulTower'_apply, Basis.repr_reindex_apply, k g hg]
  simp [ofMatrix, Algebra.leftMulMatrix_eq_repr_mul, mul_comm]

variable {E A : Type} [Field E] [CommRing A] [Algebra E A] [Module.Finite E A] [IsLocalRing A]

theorem nilpotent_sub (a : A →ₐ[E] E) (x : A) : IsNilpotent (x - algebraMap E A (a x)) := by
  have := IsArtinianRing.of_finite E A
  exact Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.2 fun u => by simpa using u.map a

theorem exists_aug (K : Type) [Field K] [Algebra E K] {σ : Type} (π : MvPowerSeries σ E →ₐ[E] A) (hπ : Function.Surjective π) :
    IsLocalRing (K ⊗[E] A) ∧ ∃ a : K ⊗[E] A →ₐ[K] K, ∀ x, a (1 ⊗ₜ π x) = algebraMap E K x.constantCoeff := by
  obtain ⟨a, ha⟩ : ∃ a : A →ₐ[E] E, ∀ x, a (π x) = x.constantCoeff :=
    ⟨_, π.liftOfSurjective_apply hπ ⟨MvPowerSeries.constantCoeff, fun _ => by simp [MvPowerSeries.algebraMap_apply]⟩ fun x h =>
      by_contra fun n => ((MvPowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit n)).map π).ne_zero h⟩
  let b : K ⊗[E] A →ₐ[K] K := Algebra.TensorProduct.lift (.id K K) ((Algebra.ofId E K).comp a) fun _ _ => .all _ _
  have nil : ∀ x, IsNilpotent (x - algebraMap K _ (b x)) := fun x => by
    induction x with
    | zero => simp
    | add x y h k => rw [_root_.map_add, _root_.map_add, add_sub_add_comm]; exact (Commute.all _ _).isNilpotent_add h k
    | tmul k x =>
      have := ((nilpotent_sub a x).map (Algebra.TensorProduct.includeRight (R := E) (A := K))).smul k
      rw [_root_.map_sub, AlgHom.commutes] at this
      simpa [b, smul_sub, smul_tmul'] using this
  have u : ∀ x, IsUnit (b x) → IsUnit x := fun x h => by
    simpa only [sub_add_cancel] using (nil x).isUnit_add_right_of_commute (h.map (algebraMap K (K ⊗[E] A))) (.all _ _)
  have : IsLocalHom b.toRingHom := ⟨u⟩
  exact ⟨b.toRingHom.domain_isLocalRing, b, fun x => by simp [b, ha]⟩

end ArtinSoluble.Main.CrystallineBoundaryPoints
