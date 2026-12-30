import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.DominantRestriction
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusPoints.Main
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity.ChebotarevClassSumScalar
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
theorem exists_ne_zero_inertia_fixes (x : FractionFieldClosure A) : ∃ a : A, a ≠ 0 ∧ ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z 0 g → g x = x := by
  have := isAlgebraic_fractionField_closure (A := A)
  choose c c0 hc using fun y : FractionFieldClosure A => (Algebra.IsAlgebraic.isAlgebraic (R := A) y).exists_integral_multiple
  refine ⟨∏ y ∈ (FrobeniusDegreeDensity.lc (c x • x)).range_finite.toFinset, c (y - c x • x)⁻¹, Finset.prod_ne_zero_iff.2 fun _ _ => c0 _, fun z hz g ⟨ph, h1, h2⟩ => ?_⟩
  suffices g (c x • x) = c x • x by
    rw [Algebra.smul_def, map_mul, galois_apply_algebraMap] at this
    exact mul_left_cancel₀ ((map_ne_zero_iff _ inj).2 (c0 x)) this
  by_contra hn
  obtain ⟨y, hy⟩ := ab g ⟨_, hc x⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hz
  refine hz (g (c x • x)) (by simp) ?_
  have e : algebraMap A (Ab A) (c (g (c x • x) - c x • x)⁻¹) = ⟨_, hc (g (c x • x) - c x • x)⁻¹⟩ * (y - ⟨_, hc x⟩) := Subtype.ext (by
    change algebraMap A (FractionFieldClosure A) _ = _ • _ * (y.1 - _)
    rw [← hy, smul_mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hn), Algebra.algebraMap_eq_smul_one])
  rw [← h1, e, map_mul, map_sub, h2 _ y hy]; simp
theorem ram (N : Subgroup (FractionFieldGaloisGroup A)) (hN : IsOpen (N : Set (FractionFieldGaloisGroup A))) : ∃ a : A, a ≠ 0 ∧ ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z 0 g → g ∈ N := by
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (hN.mem_nhds N.one_mem)
  let b := Module.finBasis (FractionRing A) E
  choose c c0 hc using exists_ne_zero_inertia_fixes (ka := ka) (kb := kb) (A := A)
  refine ⟨∏ i, c (b i), Finset.prod_ne_zero_iff.2 fun _ _ => c0 _, fun z hz g hg => hE ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hz
  exact LinearMap.congr_fun (b.ext (f₁ := g.toLinearMap ∘ₗ E.val.toLinearMap) (f₂ := E.val.toLinearMap) fun i => hc _ z (hz i (by simp)) g hg) ⟨x, hx⟩
theorem frb_conj₂ {z : A →ₐ[ka] kb} {n : ℕ} {g : FractionFieldGaloisGroup A} (h : Frb z n g) (γ : FractionFieldGaloisGroup A) : Frb z n (γ⁻¹ * g * γ) := by
  obtain ⟨ph, h1, h2⟩ := PtsA.Frb_iff_exists_ringHom.1 h
  refine PtsA.Frb_iff_exists_ringHom.2 ⟨ph.comp (RigD.ab γ).toRingHom, fun a => (congrArg ph (PtsA.ab_alg γ a)).trans (h1 a), fun x => (congrArg ph ?_).trans (h2 _)⟩
  change RigD.ab γ _ = RigD.ab g (RigD.ab γ x)
  rw [← PtsA.ab_mul, ← PtsA.ab_mul]; simp [mul_assoc]
variable (N : Subgroup (FractionFieldGaloisGroup A)) [N.Normal] [Fintype (FractionFieldGaloisGroup A ⧸ N)]
def IsTrivialOnNormalSubgroup (X : LadicGaloisSystem l A) : Prop := ∀ g ∈ N, M X g = 1
abbrev GeometricImageInQuotient := (GeS A).map (QuotientGroup.mk' N)
variable {N} {X : LadicGaloisSystem l A}
omit [N.Normal] [Fintype (FractionFieldGaloisGroup A ⧸ N)] in
theorem IsTrivialOnNormalSubgroup.eq (h : IsTrivialOnNormalSubgroup N X) {x y : FractionFieldGaloisGroup A} (e : (x : FractionFieldGaloisGroup A ⧸ N) = y) : M X x = M X y := by
  have := congrArg (M X x * ·) (h _ (QuotientGroup.eq.1 e))
  simpa [← map_mul] using this.symm
theorem IsTrivialOnNormalSubgroup.ct (h : IsTrivialOnNormalSubgroup N X) (g) : ct (GeometricElements A) X g = (Fintype.card (GeometricImageInQuotient N) : PadicAlgCl l)⁻¹ * ∑ s : GeometricImageInQuotient N, (M X (s.1.out * g)).trace := by
  let P := (Fintype.card (GeometricImageInQuotient N) : PadicAlgCl l)⁻¹ • ∑ s : GeometricImageInQuotient N, M X s.1.out
  have h1 : ∀ v ∈ X.cofix (GeometricElements A), v ᵥ* P = v := fun v hv => by
    rw [vecMul_smul, vecMul_sum, Finset.sum_congr rfl (g := fun _ => v) fun s _ => by
      obtain ⟨_, w, hw, rfl⟩ := s
      rw [h.eq (y := w) (by simp)]; exact mem_cofix_iff.1 hv w hw]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (PadicAlgCl l), inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  have h2 : ∀ v, v ᵥ* P ∈ X.cofix (GeometricElements A) := fun v => mem_cofix_iff.2 fun w hw => by
    rw [vecMul_vecMul, smul_mul_assoc, Finset.sum_mul]
    congr 2
    exact Fintype.sum_equiv (Equiv.mulRight (⟨_, w, hw, rfl⟩ : GeometricImageInQuotient N)) _ _ fun s => by rw [← map_mul]; exact h.eq (by simp)
  rw [GenericPurity.ct, traceOnSubmodule_congr _ (Y := 1 * (P * M X g)) fun v hv => by rw [one_mul, ← vecMul_vecMul, h1 v hv],
    traceOnSubmodule_mul_comm _ ⊤ _ _ (fun _ _ => trivial) fun v _ => by rw [← vecMul_vecMul]; exact st_cofix_of_nl nl_ge g trivial _ (h2 v), traceOnSubmodule_top]
  simp [P, Finset.sum_mul]
theorem IsTrivialOnNormalSubgroup.pu (h : IsTrivialOnNormalSubgroup N X) (a : A) (io) : X.Pure kb ka a io 0 := fun n hn z hz x hx => by
  have : IsPureOfModulus ka kb X a io 1 := fun n _ z _ g _ x hx => by
    have h1 := Multiset.mem_map_of_mem (· ^ Fintype.card (FractionFieldGaloisGroup A ⧸ N)) hx
    rw [← system_eigenvalues_pow, rt, h.eq (y := 1) (by simp), map_one] at h1
    obtain ⟨v, v0, hv⟩ := eig.1 h1
    have := congrArg (fun x => ‖io x‖) (smul_left_injective (PadicAlgCl l) v0 (hv.symm.trans ((vecMul_one v).trans (one_smul _ v).symm)))
    simpa [pow_eq_one_iff_of_nonneg] using this
  simp [this.ev hn hz x hx]
variable (N l) in
theorem reg (hN : IsOpen (N : Set (FractionFieldGaloisGroup A))) : ∃ X : LadicGaloisSystem l A, IsTrivialOnNormalSubgroup N X ∧ ∀ g, (M X g).trace = if g ∈ N then (Fintype.card (FractionFieldGaloisGroup A ⧸ N) : PadicAlgCl l) else 0 := by
  let e := (Fintype.equivFin (FractionFieldGaloisGroup A ⧸ N)).symm
  have := QuotientGroup.discreteTopology hN
  let σ : FractionFieldGaloisGroup A → Matrix (FractionFieldGaloisGroup A ⧸ N) (FractionFieldGaloisGroup A ⧸ N) (PadicAlgCl l) := fun g => of fun x y => if x * g = y then 1 else 0
  have h1 : ∀ g ∈ N, σ g = 1 := fun g hg => by ext; simp [σ, (QuotientGroup.eq_one_iff g).2 hg, one_apply]
  have h2 : ∀ a b, σ (a * b) = σ a * σ b := fun a b => by ext; simp only [σ, mul_apply, of_apply, ite_mul, Finset.sum_ite_eq, zero_mul]; simp [mul_assoc]; congr
  refine ⟨mk ⟨⟨fun g => (σ g).submatrix e e, by simp [h1]⟩, fun a b => by simp [h2, submatrix_mul_equiv]⟩ fun i j => ⟨?_, ⊥, inferInstance, fun g => ?_⟩, fun g h => ?_, fun g => ?_⟩
  · exact (continuous_of_discreteTopology (f := fun g : FractionFieldGaloisGroup A ⧸ N => if e i * g = e j then (1 : PadicAlgCl l) else 0)).comp QuotientGroup.continuous_mk
  · change ite _ _ _ ∈ _; split_ifs; exacts [one_mem _, zero_mem _]
  · change (σ g).submatrix e e = 1; simp [h1 g h]
  · exact (e.sum_comp fun i => σ g i i).trans (by simp [σ])
theorem IsTrivialOnNormalSubgroup.sc (h : IsTrivialOnNormalSubgroup N X) (hs : X.Simple) (g) : ∃ c, ∀ x, ∑ γ : FractionFieldGaloisGroup A ⧸ N, (M X (x * (γ.out * g * γ.out⁻¹))).trace = c * (M X x).trace := by
  obtain ⟨c, hc⟩ := scal hs.2 (∑ γ : FractionFieldGaloisGroup A ⧸ N, M X (γ.out * g * γ.out⁻¹)) (by
    rintro _ ⟨w, rfl⟩
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft (w : FractionFieldGaloisGroup A ⧸ N)) _ _ fun s => by simp only [M_eq, ← map_mul]; exact h.eq (by simp [mul_assoc]))
  exact ⟨c, fun x => by simp only [map_mul _ x, ← trace_sum, ← Finset.mul_sum, hc]; simp⟩
end PadicSections.G.FunctionFieldLanglands.GenericPurity.ChebotarevClassSumScalar
