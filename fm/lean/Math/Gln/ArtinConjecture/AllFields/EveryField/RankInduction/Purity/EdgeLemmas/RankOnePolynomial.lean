import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Value.Line
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.FibreAnnihilator
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.RieszProjector
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.RankOnePolynomial
open CategoryTheory IsLocalRing
open MC.GeneralisedEigenspace₂ (hm)
variable {R B L 𝓔 H : Type} {P : Type*} [Monoid P] [CommRing R] [CommRing B] [Field L] [Ring 𝓔] [Algebra R 𝓔] [AddCommGroup H] [Module R H] {j : ℤ}

def pol (a : P →* 𝓔) : FreeAlgebra R P →ₐ[R] 𝓔 := FreeAlgebra.lift R a
@[simp] theorem pol_ι (a : P →* 𝓔) (T) : pol a (.ι R T) = a T := FreeAlgebra.lift_ι_apply ..

theorem exists_sum (w : FreeAlgebra R P) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → R) (T : ι → P),
    ∀ {𝓔 : Type} [Ring 𝓔] [Algebra R 𝓔] (a : P →* 𝓔), pol a w = ∑ l, c l • a (T l) := by
  induction w using FreeAlgebra.induction with
  | grade0 r => exact ⟨Unit, inferInstance, fun _ => r, 1, fun a => by simp [Algebra.algebraMap_eq_smul_one]⟩
  | grade1 T => exact ⟨Unit, inferInstance, 1, fun _ => T, fun a => by simp⟩
  | mul x y h k =>
    obtain ⟨⟨ι, _, c, T, h⟩, ι', _, c', T', k⟩ := And.intro h k
    refine ⟨ι × ι', inferInstance, fun l => c l.1 * c' l.2, fun l => T l.1 * T' l.2, fun a => ?_⟩
    simp only [map_mul, h a, k a, Finset.sum_mul_sum, Fintype.sum_prod_type, smul_mul_smul_comm]
  | add x y h k =>
    obtain ⟨⟨ι, _, c, T, h⟩, ι', _, c', T', k⟩ := And.intro h k
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim T T', fun a => by simp [h a, k a]⟩

section
variable [Algebra R L] (h : 𝓔 →ₐ[R] Module.End R H) (a : P →* 𝓔) (θ : P →* L) (I : Set R) (t : P → R)
def Top : Prop := ∃ e m : FreeAlgebra R P, pol θ e ≠ 0 ∧ pol θ m ≠ 0 ∧ ∃ c : H, (∀ r ∈ I, r • c = 0) ∧
  (∀ x, ∃ r : R, h (pol a e) (h (pol a m) x) = r • c) ∧ ∀ T, h (pol a e) (h (a T) c) = t T • c
variable {h a θ I t} [IsLocalHom (algebraMap R L)] {χ : P →* R}

theorem Top.kill (k : Top h a θ I t) : ∃ m : FreeAlgebra R P, pol θ m ≠ 0 ∧ ∀ r ∈ I, h (r • pol a m) = 0 := by
  obtain ⟨e, m, u, v, c, z, s, -⟩ := k
  refine ⟨e * m, by simp [u, v], fun r i => LinearMap.ext fun x => ?_⟩
  obtain ⟨d, s⟩ := s x
  rw [map_smul, map_mul, map_mul, LinearMap.smul_apply, Module.End.mul_apply, s, smul_comm, z r i, smul_zero]; rfl

theorem unit (V : 𝓔 →ₗ[R] R) (res : ∀ T, algebraMap R L (V (a T)) = θ T) {m : FreeAlgebra R P} (ne : pol θ m ≠ 0) : IsUnit (V (pol a m)) := by
  obtain ⟨ι, _, c, T, e⟩ := exists_sum m
  refine .of_map (algebraMap R L) _ (Ne.isUnit ?_)
  simp only [e a, map_sum, map_smul, smul_eq_mul, map_mul, res]
  simpa only [e θ, Algebra.smul_def] using ne

theorem Top.proj (k : Top h a θ I χ) (res : ∀ T, algebraMap R L (χ T) = θ T) : ∃ m : FreeAlgebra R P, pol θ m ≠ 0 ∧ ∃ c : H,
    (∀ x, ∃ r : R, h (pol a m) x = r • c) ∧ ∀ x : FreeAlgebra R P, h (pol a m) (h (pol a x) c) = pol χ x • c := by
  obtain ⟨e, m, u, v, c, -, s, z⟩ := k
  obtain ⟨d, hd : d * pol χ m = 1⟩ := (unit (a := χ) .id res v).exists_left_inv
  have K (x : FreeAlgebra R P) : h (pol a e) (h (pol a x) c) = pol χ x • c := by
    obtain ⟨ι, _, c, T, e⟩ := exists_sum x
    simp [e a, e χ, z, Finset.sum_smul, mul_smul]
  refine ⟨d • (e * m), ?_, c, fun x => (s x).elim fun r s => ⟨d * r, by simp [s, mul_smul]⟩, fun x => ?_⟩
  · rw [map_smul, Ne, (IsUnit.of_mul_eq_one _ hd).smul_eq_zero]; simp [u, v]
  · simpa [smul_smul, ← mul_assoc, hd] using congrArg (d • ·) (K (m * x))

theorem Top.sandwich (k : Top h a θ I χ) (res : ∀ T, algebraMap R L (χ T) = θ T) (V : 𝓔 →ₗ[R] R) (z : ∀ f, h f = 0 → V f = 0) (rv : ∀ T, algebraMap R L (V (a T)) = θ T) :
    (∀ T τ, (∀ U, Commute (h (a U)) (h (a T))) → (∀ U, V (a (U * T)) = τ * V (a U)) → χ T = τ) ∧
      ∀ e : FreeAlgebra R P, (∀ f g, V (g * pol a e * f) = V g * V f) → ∀ T, χ T = 0 → V (a T) = 0 := by
  obtain ⟨m, ne, c, s, v⟩ := k.proj res
  have u := unit V rv ne
  replace z (f g) (e : h f = h g) : V f = V g := by simpa [e, sub_eq_zero] using z (f - g)
  have K (x : FreeAlgebra R P) : h (pol a m * pol a x * pol a m) = h (pol χ x • pol a m) := LinearMap.ext fun y => by
    obtain ⟨r, s⟩ := s y
    simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, s, v, smul_comm r]
  refine ⟨fun T τ cm ei => u.mul_right_cancel ?_, fun e pr T zT => ?_⟩
  · obtain ⟨ι, _, d, U, e⟩ := exists_sum m
    have cm : Commute (h (pol a m)) (h (a T)) := by simp only [e a, map_sum, map_smul]; exact .sum_left _ _ _ fun _ _ => (cm _).smul_left _
    have one : h (pol a m) * h (pol a m) = h (pol a m) := by simpa using K 1
    have := K (.ι R T)
    rw [pol_ι, pol_ι, map_mul, map_mul, mul_assoc, ← cm.eq, ← mul_assoc, one, ← map_mul] at this
    rw [← smul_eq_mul, ← map_smul, ← z _ _ this]
    simp only [e a, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, ← a.map_mul, ei, Finset.mul_sum, mul_smul_comm]
  · simpa [zT, ← mul_assoc, pr, u.mul_left_eq_zero, u.mul_right_eq_zero] using z _ _ (K (e * .ι R T * e))

variable {Y : ArtinAllFields.OperatorCalculus.Cx R} {a : P →* End Y} (c : Vec Y j)
def matrixCoeffEndLinearMap : End Y →ₗ[R] R := ThetaCoefficients.matrixCoeffLinearMap c
theorem val_zero (f : End Y) (z : hm j f = 0) : matrixCoeffEndLinearMap c f = 0 := by
  obtain ⟨y, e⟩ := (ModuleAnnihilators.kills_iff (f := f) (j := j)).1 (ModuleCat.hom_ext z) _ c.cyc
  exact (congrArg c.ℓ e).symm.trans (LinearMap.congr_fun c.cocyc y)

variable (rv : ∀ T, algebraMap R L (c.val (a T)) = θ T)
include rv
theorem Top.zero (k : Top (hm j) a θ I t) {r} (i : r ∈ I) : r = 0 := by
  obtain ⟨m, ne, z⟩ := k.kill
  have := val_zero c _ (z r i)
  rwa [map_smul, smul_eq_mul, (unit (matrixCoeffEndLinearMap c) rv ne).mul_left_eq_zero] at this

theorem Top.values (k : Top (hm j) a θ I χ) (res : ∀ T, algebraMap R L (χ T) = θ T) :
    (∀ T τ, (∀ U, Commute (hm j (a U)) (hm j (a T))) → (∀ U, c.val (a (U * T)) = τ * c.val (a U)) → χ T = τ) ∧
      ∀ e ∈ Submodule.span R (Set.range a), c.IsProj e → ∀ T, χ T = 0 → c.val (a T) = 0 :=
  (k.sandwich res (matrixCoeffEndLinearMap c) (val_zero c) rv).imp_right fun H e m pr => by
    obtain ⟨e, rfl⟩ := (Submodule.span_le (p := (pol (R := R) a).toLinearMap.range)).2 (Set.range_subset_iff.2 fun T => ⟨_, pol_ι a T⟩) m
    exact H e (ThetaCoefficients.val_inner pr)
end

variable {Y : ArtinAllFields.OperatorCalculus.Cx L} {a : P →* End Y} {θ : P →* L}
theorem Top.line {I : Set L} (k : Top (hm j) a θ I θ) (up : ∀ i > j, ∃ m : FreeAlgebra L P, pol θ m ≠ 0 ∧ hm i (pol a m) = 0) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i))
    (occ : ∀ m : FreeAlgebra L P, hm j (pol a m) = 0 → pol θ m = 0) : ∃ (m : FreeAlgebra L P) (c : Vec Y j), c.IsProj (pol a m) ∧ ∀ T, c.val (a T) = θ T := by
  obtain ⟨b, bd⟩ := bd
  obtain ⟨w, one, z⟩ : ∃ m : FreeAlgebra L P, pol θ m = 1 ∧ ∀ i ∈ Finset.Ioc j b, i > j → hm i (pol a m) = 0 := by
    induction Finset.Ioc j b using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert i s _ ih =>
      obtain ⟨w, one, z⟩ := ih
      by_cases lt : i > j
      · obtain ⟨m, ne, e⟩ := up i lt
        exact ⟨(pol θ m)⁻¹ • (m * w), by simp [one, ne], (Finset.forall_mem_insert ..).2 ⟨fun _ => by simp only [map_smul, map_mul, e, zero_mul, smul_zero],
          fun i a b => by simp only [map_smul, map_mul, z i a b, mul_zero, smul_zero]⟩⟩
      · exact ⟨w, one, (Finset.forall_mem_insert ..).2 ⟨fun h => (lt h).elim, z⟩⟩
  obtain ⟨m, ne, c, s, v⟩ := k.proj fun _ => rfl
  obtain ⟨l, hl⟩ : ∃ l : Y.homology j →ₗ[L] L, l c = 1 :=
    have : Module.Projective L (Y.homology j) := MC.GeneralisedEigenspace₂.proj
    Module.Projective.exists_dual_eq_one L fun e => ne (occ m (LinearMap.ext fun x => by simpa [e] using s x))
  have K (T) : (l ∘ₗ hm j (pol a (m * w))) (hm j (a T) c) = θ T := by
    simpa only [map_mul, pol_ι, one, one_mul, map_smul, hl, smul_eq_mul, mul_one, Module.End.mul_apply, LinearMap.comp_apply] using congrArg l (v (w * .ι L T))
  refine ⟨m * w, (MC.GeneralisedEigenspace₂.to_vec (v := c) (l := l ∘ₗ hm j (pol a (m * w))) (e := pol a (m * w)) (by simpa only [map_one, Module.End.one_apply] using K 1) (fun x => ?_) fun i lt x => ?_).imp
    fun c h => ⟨h.1, fun T => (h.2 _).trans (K T)⟩⟩
  · obtain ⟨r, s⟩ := s (hm j (pol a w) x)
    simp only [map_mul, Module.End.mul_apply, LinearMap.comp_apply, s, map_smul, hl, smul_eq_mul, mul_one]
  obtain le | gt := le_or_gt i b
  · rw [map_mul, map_mul, z i (Finset.mem_Ioc.2 ⟨lt, le⟩) lt, mul_zero]; rfl
  · exact congrArg (·.hom x) ((ModuleAnnihilators.kills_iff (Y := Y) (f := pol a (m * w)) (j := i)).2 fun _ _ => ⟨0, (bd i gt).1 _ _⟩)

theorem of_proj {c : Vec Y j} {e} (pr : c.IsProj e) : ∃ v : Y.homology j, v ≠ 0 ∧ (∀ x, ∃ r : L, hm j e x = r • v) ∧
    ∀ f : End Y, Commute (hm j f) (hm j e) → hm j f v = c.val f • v := by
  obtain ⟨i, π, s, z, k⟩ := MC.GeneralisedEigenspace₂.exists_class Y j
  obtain ⟨a, b, eq⟩ := pr.eq
  have K (x) (h : (Y.d j (j + 1)).hom x = 0) : hm j e (π x) = c.ℓ x • π c.v := by
    rw [← (k x h).2, eq]
    change π (c.ℓ x • c.v + (Y.d _ _).hom (a.hom x) + b.hom ((Y.d _ _).hom x)) = _
    rw [h, map_zero, add_zero, map_add, z, add_zero, map_smul]
  refine ⟨π c.v, fun e => ?_, fun x => ⟨_, (congrArg _ (s x).2.symm).trans (K _ (s x).1)⟩, fun f cm => ?_⟩
  · obtain ⟨y, e⟩ := (k _ c.cyc).1 e
    exact one_ne_zero (c.one.symm.trans ((congrArg c.ℓ e).symm.trans (LinearMap.congr_fun c.cocyc y)))
  · have := LinearMap.congr_fun cm.eq (π c.v)
    rw [Module.End.mul_apply, K _ c.cyc, c.one, one_smul] at this
    exact this.trans ((congrArg (hm j e) ((k _ c.cyc).2 f)).symm.trans (K _ (InductionComplexes.cyc c f)))

open Polynomial Sh.OperatorProjectors in
theorem cut_eq {κ ι : Type*} [Module L H] {g : B →+* L} {a : κ → Module.End L H} {z Q I I' v v' c c'} (k : Sh.OperatorProjectors.Cut g a z Q I v c) (k' : Sh.OperatorProjectors.Cut g a z Q I' v' c')
    (le : I ≤ RingHom.ker g) (h : ι → κ) (cm : ∀ i, Commute (a z) (a (h i))) : (∀ i, a (h i) c = g (v (.ι B (h i))) • c) ∧
      (∀ ζ : L, a z c = ζ • c → (Q.map g).eval ζ = 1) ∧ ∀ T (τ : L), act g a T c = τ • c → g (v' T) = τ := by
  obtain ⟨ζ, u, e⟩ := k.eigen
  have fix := k.fix ζ c u e
  have ne : c ≠ 0 := fun e => one_ne_zero (((Ideal.map_eq_bot_iff_le_ker g).2 le).le ((k.ann 1).1 (by rw [e, smul_zero])))
  refine ⟨fun i => ?_, fun ζ e => smul_left_injective L ne ?_, fun T τ e => smul_left_injective L ne ?_⟩
  · rw [← k.val, act_ι, ← Module.End.mul_apply, ← (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton L _) (cm i).symm).eq, Module.End.mul_apply, fix]
  · beta_reduce; rw [one_smul, ← Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, ne⟩, fix]
  · obtain ⟨r, s⟩ := k'.span c
    have := congrArg (r • ·) (k'.val T)
    beta_reduce at this ⊢
    rwa [← map_smul, ← map_smul, smul_comm, ← s, fix, e, map_smul, fix, eq_comm] at this

theorem extend {κ ι : Type*} {H' : Type} [AddCommGroup H'] [Module R H'] {a : κ → Module.End R H} (τ : ι → κ) {b : ι → Module.End R H'} :
    Sh.OperatorProjectors.Eqv (fun k => a (τ k)) b → ∃ a' : κ → Module.End R H', Sh.OperatorProjectors.Eqv a a' ∧ b = fun k => a' (τ k) := fun ⟨e, c⟩ =>
  ⟨fun k => e.conj (a k), ⟨e, by simp⟩, funext fun k => LinearMap.ext fun x => by simpa using (c k (e.symm x)).symm⟩

theorem exists_loc {𝔭 : Ideal B} [𝔭.IsPrime] (k : B →+* L) (e : RingHom.ker k = 𝔭) : ∃ κ : Localization.AtPrime 𝔭 →+* L, IsLocalHom κ ∧ κ.comp (algebraMap B _) = k := by
  obtain ⟨κ, hκ⟩ : ∃ κ : Localization.AtPrime 𝔭 →+* L, ∀ t, κ (algebraMap B _ t) = k t :=
    ⟨IsLocalization.lift (M := 𝔭.primeCompl) (g := k) fun y => Ne.isUnit fun z => y.2 (e.le z), IsLocalization.lift_eq _⟩
  refine ⟨κ, ((local_hom_TFAE κ).out 4 1).1 ?_, RingHom.ext hκ⟩
  exact Localization.AtPrime.map_eq_maximalIdeal.ge.trans (Ideal.map_le_of_le_comap fun t m => show κ _ ∈ maximalIdeal L from ((hκ t).trans (e.ge m)).symm ▸ zero_mem _)

open TensorProduct in
theorem exists_over {A : Type} [CommRing A] [IsLocalRing R] (α : A →+* R) {β : A →+* B} (fl : β.Flat) (i : ResidueField R →+* L) (q : B →+* L) (e : ∀ a, i (residue R (α a)) = q (β a)) :
    ∃ (R' : Type) (_ : CommRing R') (_ : IsLocalRing R') (_ : Algebra R' L) (ι : R →+* R') (g : B →+* R'), IsLocalHom (algebraMap R' L) ∧ Function.Injective ι ∧
      (∀ a, g (β a) = ι (α a)) ∧ (∀ r, algebraMap R' L (ι r) = i (residue R r)) ∧ ∀ b, algebraMap R' L (g b) = q b := by
  obtain ⟨T, _, _, g, k, _, cm, a, b⟩ : ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (g : B →+* T) (k : T →+* L), Module.Flat R T ∧ (∀ a, g (β a) = algebraMap R T (α a)) ∧
      (∀ r, k (algebraMap R T r) = i (residue R r)) ∧ ∀ b, k (g b) = q b := by
    let _ := α.toAlgebra; let _ := β.toAlgebra; let _ := (q.comp β).toAlgebra
    have : Module.Flat A B := fl
    exact ⟨R ⊗[A] B, inferInstance, inferInstance, Algebra.TensorProduct.includeRight.toRingHom,
      (Algebra.TensorProduct.productMap (⟨i.comp (residue R), e⟩ : R →ₐ[A] L) (⟨q, fun _ => rfl⟩ : B →ₐ[A] L)).toRingHom, inferInstance,
      (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := B)).commutes, fun _ => Algebra.TensorProduct.productMap_left_apply .., fun _ => Algebra.TensorProduct.productMap_right_apply ..⟩
  have := RingHom.ker_isPrime k
  let R' := Localization.AtPrime (RingHom.ker k)
  obtain ⟨κ, hκ⟩ : ∃ κ : R' →+* L, ∀ t, κ (algebraMap T R' t) = k t := ⟨IsLocalization.lift (M := (RingHom.ker k).primeCompl) (g := k) fun y => Ne.isUnit y.2, IsLocalization.lift_eq _⟩
  replace a (r) : κ (algebraMap R R' r) = i (residue R r) := (hκ _).trans (a r)
  have : IsLocalHom (algebraMap R R') := ⟨fun r u => .of_map (residue R) _ (.of_map i _ (a r ▸ u.map κ))⟩
  have : Module.FaithfullyFlat R R' := .of_flat_of_isLocalHom
  refine ⟨R', _, inferInstance, κ.toAlgebra, algebraMap R R', (algebraMap T R').comp g, ((local_hom_TFAE κ).out 4 1).1 ?_, FaithfulSMul.algebraMap_injective R R',
    fun x => congrArg (algebraMap T R') (cm x), a, fun x => (hκ _).trans (b x)⟩
  exact Localization.AtPrime.map_eq_maximalIdeal.ge.trans (Ideal.map_le_of_le_comap fun t m => show κ _ ∈ maximalIdeal L from ((hκ t).trans m).symm ▸ zero_mem _)

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.RankOnePolynomial
