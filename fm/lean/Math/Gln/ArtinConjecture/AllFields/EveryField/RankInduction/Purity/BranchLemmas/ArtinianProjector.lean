import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.BranchLemmas.UniversalDeformation
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.TriangleLines
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
open CategoryTheory Polynomial IsLocalRing HomologicalComplex
open ArtinAllFields.OperatorCalculus (tens RankAt)
open _root_.ArtinAllFields.OperatorCalculus.OperatorSummand
open ParallelLoci.RegularCompressions
variable {T A k : Type} {Ω : Type*} [Ring Ω] [CommRing T] [CommRing A] [Field k] {Y : ArtinAllFields.OperatorCalculus.Cx A} {Y₁ : ArtinAllFields.OperatorCalculus.Cx k} {j : ℤ} {u : A} {P : Subring Ω} {val : Ω → A}

theorem cuts_thru {x : A →+* k} {c : Vec Y₁ j} {e} (pr : c.IsProj e) (pf : Sh.Perf u Y) (hu : IsUnit u) {w : End Y} (g f) (hw : (tens x).cx.map w = g ≫ e ≫ f) :
    ArtinAllFields.OperatorCalculus.Cuts x w j := by
  obtain ⟨r, fin⟩ := of_perf pf hu
  have rz : ArtinAllFields.OperatorCalculus.Riesz x w := ArtinAllFields.OperatorCalculus.riesz_of_rank fun i => ⟨0, _, (fin _ i).of_ker (by simp) fun _ u => u.map x⟩
  have le (i h) (m : ∀ y, H e i y ∈ k ∙ h) : ∃ n : ℕ, RankAt x (w ^ n : End Y) i (Module.finrank k (k ∙ h)) := by
    obtain ⟨r, ⟨n, rk⟩, c, inj⟩ := exists_classes rz (tens x) i
    have := LinearMap.finrank_range_of_inj (f := CoefficientHomologyMap (tens x) i w ∘ₗ c) ((injective_iff_map_eq_zero _).2 fun y h => inj 1 y (by rwa [pow_one]))
    rw [Module.finrank_fin_fun] at this
    refine ⟨n, rk.mono (this.ge.trans ((Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le (H f i) _)))⟩
    rintro _ ⟨y, rfl⟩
    exact ⟨_, m (H g i (c y)), by rw [← H_comp, ← H_comp, ← hw]; rfl⟩
  obtain ⟨h, v⟩ := cls_of_d c.cyc
  exact ⟨rz, fun i l => (le i 0 fun y => by simp [H, ArtinAllFields.OperatorCalculus.Mod.homologyMap_null (pr.above i l)]).imp fun _ h => h.mono (by simp),
    (le j h fun y => (exists_cls y).elim fun _ m => Submodule.mem_span_singleton.2 ⟨_, (proj_H pr v m).symm⟩).imp fun _ r =>
      r.mono (by simpa using finrank_span_le_card (R := k) {h})⟩

theorem sandwich {E : Type*} [Ring E] [Algebra A E] (ρ : Ω →+* E) (L : E →ₗ[A] A) (one : L 1 = 1) (va : ∀ U, L (ρ U) = val U) {f} (hf : f ∈ P) {s : Finset ℕ} {q : ℕ → A}
    (h : ∀ U V, ∑ i ∈ s, q i * val (U * f ^ i * V) = val U * val V) {e} (m : e ∈ Submodule.span A (ρ '' P)) : ∃ ε, ∀ Q : A[X], letI z := aeval (ε * e * ε) Q
    z ∈ Submodule.span A (ρ '' P) ∧ L z = Q.eval (L e) ∧ ∀ U, L (z * ρ U * z) = Q.eval (L e) ^ 2 * val U := by
  obtain ⟨B, hB⟩ : ∃ B : Subring Ω → Subalgebra A E, ∀ P x, x ∈ B P ↔ x ∈ Submodule.span A (ρ '' P) := ⟨fun P => Algebra.adjoin A ((P.map ρ).toSubmonoid : Set E),
    fun P x => by rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq]; rfl⟩
  have le {x} (m : x ∈ B P) : x ∈ B ⊤ := (hB _ _).2 (Submodule.span_mono (Set.image_mono fun _ _ => trivial) ((hB _ _).1 m))
  have ad {P U} (m : U ∈ P) : ρ U ∈ B P := (hB _ _).2 (Submodule.subset_span ⟨U, m, rfl⟩)
  obtain ⟨ε, mε, k⟩ : ∃ ε ∈ B P, ∀ U V, L (ρ U * ε * ρ V) = L (ρ U) * L (ρ V) := ⟨∑ i ∈ s, q i • ρ (f ^ i), sum_mem fun i _ => (B P).smul_mem (ad (pow_mem hf i)) _,
    fun U V => by simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul ρ, map_sum, map_smul, va, smul_eq_mul, h]⟩
  have ml {x y} (a : x ∈ B ⊤) (b : y ∈ B ⊤) : L (x * ε * y) = L x * L y := by
    refine Submodule.span_induction₂ (p := fun x y _ _ => L (x * ε * y) = L x * L y) (by rintro _ _ ⟨x, -, rfl⟩ ⟨y, -, rfl⟩; exact k x y)
      ?_ ?_ ?_ ?_ ?_ ?_ ((hB _ _).1 a) ((hB _ _).1 b) <;>
      simp +contextual only [zero_mul, mul_zero, map_zero, add_mul, mul_add, map_add, smul_mul_assoc, mul_smul_comm, map_smul, implies_true]
  rw [← hB] at m
  have mz := mul_mem (mul_mem mε m) mε
  have ei {x} (a : x ∈ B ⊤) : L (x * (ε * e * ε)) = L x * L e ∧ L (ε * e * ε * x) = L e * L x := by
    have h := ml (mul_mem (mul_mem a (le mε)) (le m)) (one_mem _)
    have h' := ml (one_mem _) (mul_mem (mul_mem (le m) (le mε)) a)
    rw [ml a (le m)] at h
    rw [ml (le m) a] at h'
    simpa only [one, one_mul, mul_one, mul_assoc] using And.intro h h'
  refine ⟨ε, fun Q => ?_⟩
  generalize ε * e * ε = z at mz ei
  have mQ (Q : A[X]) : aeval z Q ∈ B P := Algebra.adjoin_le (Set.singleton_subset_iff.2 mz) (aeval_mem_adjoin_singleton A z)
  have pw : ∀ x ∈ B ⊤, L (x * aeval z Q) = Q.eval (L e) * L x ∧ L (aeval z Q * x) = Q.eval (L e) * L x := by
    induction Q using Polynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add _ _ a b => exact fun x m => by simp only [map_add, eval_add, mul_add, add_mul, a x m, b x m, and_self]
    | monomial n a i =>
      intro x m
      rw [pow_succ, ← mul_assoc, map_mul (aeval z) _ Polynomial.X, aeval_X, eval_mul_X, ← mul_assoc, (ei (mul_mem m (le (mQ _)))).1, (i x m).1, mul_assoc _ z,
        (i _ (mul_mem (le mz) m)).2, (ei m).2]
      constructor <;> ring
  refine ⟨(hB _ _).1 (mQ Q), by simpa [one] using pw 1 (one_mem _), fun U => ?_⟩
  have m := ad (Subring.mem_top U)
  rw [(pw _ (mul_mem (le (mQ Q)) m)).1, (pw _ m).2, va]; ring

theorem Sys.Has.cut {p : ℕ} {O : Sys T Ω p} [IsLocalRing A] [IsArtinianRing A] {g : T →+* A} (h : O.Has g j val) (pf : Sh.Perf u (O.X g)) (hu : IsUnit u)
    {f} (hf : f ∈ P) {s : Finset ℕ} {q : ℕ → A} (sw : ∀ U V, ∑ i ∈ s, q i * val (U * f ^ i * V) = val U * val V) {g₀} (ov : (residue A).comp g = g₀) {e} {θ : Ω → _}
    (line : ∃ c : Vec (O.X g₀) j, c.IsProj (Finsupp.linearCombination (ResidueField A) (O.op g₀) e) ∧ ∀ U, c.val (O.op g₀ U) = θ U) (me : ∀ U ∈ e.support, U ∈ P)
    (res : ∀ U ∈ P, residue A (val U) = θ U) :
    ∃ e : Ω →₀ A, (∃ c : Vec (O.X g) j, c.IsProj (Finsupp.linearCombination A (O.op g) e) ∧ ∀ U, c.val (O.op g U) = val U) ∧ ∀ U ∈ e.support, U ∈ P := by
  subst ov
  obtain ⟨⟨c, va⟩, c₀, pr₀, v₀⟩ := And.intro h line
  choose σ hσ using residue_surjective (R := A)
  obtain ⟨w, m, un, a, b, hw⟩ : ∃ w ∈ Submodule.span A (O.op g '' P), IsUnit (ThetaCoefficients.matrixCoeffLinearMap c w) ∧
      ∃ a b, (tens (residue A)).cx.map w = a ≫ Finsupp.linearCombination _ (O.op ((residue A).comp g)) e ≫ b := by
    obtain ⟨i, k⟩ := O.iso g (residue A)
    obtain ⟨F, hF⟩ : ∃ F : (O.X g ⟶ O.X g) →ₛₗ[residue A] ((tens (residue A)).cx.obj (O.X g) ⟶ (tens (residue A)).cx.obj (O.X g)),
      ∀ f, (tens (residue A)).cx.map f = F f := exists_lin (O.X g) (residue A)
    replace k (U) : F (O.op g U) = i.hom ≫ O.op _ U ≫ i.inv := by rw [← hF, ← Category.assoc, Iso.eq_comp_inv]; exact k U
    refine ⟨∑ U ∈ e.support, σ (e U) • O.op g U, sum_mem fun U m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨U, me U m, rfl⟩), ?_, i.hom, i.inv, ?_⟩
    · have := InductionComplexes.proj_pair pr₀ c₀.cyc c₀.cocyc
      rw [pair_comb, c₀.one, mul_one] at this
      rw [← residue_ne_zero_iff_isUnit, map_sum, map_sum]
      exact ne_zero_of_eq_one (.trans (Finset.sum_congr rfl fun U m => by rw [map_smul, smul_eq_mul, map_mul, hσ, ThetaCoefficients.matrixCoeffLinearMap_apply, va, res U (me U m), ← v₀]; rfl) this)
    · simp only [hF, map_sum, map_smulₛₗ, hσ, k, Finsupp.linearCombination_apply, Finsupp.sum, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  have cu (ε : O.X g ⟶ O.X g) : ArtinAllFields.OperatorCalculus.Cuts (residue A) (ε ≫ w ≫ ε) j :=
    cuts_thru pr₀ pf hu ((tens _).cx.map ε ≫ a) (b ≫ (tens _).cx.map ε) (by simp only [Functor.map_comp, hw, Category.assoc])
  obtain ⟨ρ, hρ⟩ := O.hom g
  rw [← hρ] at va m ⊢
  obtain ⟨ε, k⟩ := sandwich (E := End (O.X g)) ρ (ThetaCoefficients.matrixCoeffLinearMap c) c.one va hf sw m
  obtain ⟨z, t, cu, un, k⟩ : ∃ (z : End (O.X g)) (t : A), ArtinAllFields.OperatorCalculus.Cuts (residue A) z j ∧ IsUnit t ∧ ∀ Q : A[X], aeval z Q ∈ Submodule.span A (ρ '' P) ∧
    c.val (aeval z Q : End _) = Q.eval t ∧ ∀ U, c.val (aeval z Q * ρ U * aeval z Q : End _) = Q.eval t ^ 2 * val U := ⟨_, _, cu ε, un, k⟩
  obtain ⟨c₁, h₁⟩ := InductionComplexes.vec_tens (c := c) (φ := RingHom.id A)
  obtain ⟨Q, c', un, pr⟩ := exists_vec c₁ Function.injective_id (fun a z => ((isArtinianRing_iff_isNilpotent_maximalIdeal A).1 ‹_›).imp fun n k =>
    k.le (Ideal.pow_mem_pow ((residue_eq_zero_iff a).1 z) n)) pf hu cu un fun Q => congrArg _ ((h₁ _).1.trans (k Q).2.1)
  obtain ⟨m, -, k⟩ := k Q
  generalize aeval z Q = E at m k pr
  have key (U) : Q.eval t ^ 2 * val U = c'.ℓ c.v * c'.val (ρ U) * c.ℓ c'.v := (k U).symm.trans <|
    (InductionComplexes.proj_pair pr ((Cyc.map c.cyc E).map (ρ U)) c.cocyc).trans (congrArg (· * c.ℓ c'.v) (InductionComplexes.proj_pair pr c.cyc (Coc.map c'.cocyc (ρ U))))
  have k₁ := key 1
  rw [h.one, show c'.val (ρ 1) = 1 by rw [map_one]; exact c'.one] at k₁
  obtain ⟨e, su, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination A).1 m
  exact ⟨e, ⟨c', pr, fun U => (un.pow 2).mul_left_cancel (by linear_combination c'.val (ρ U) * k₁ - key U)⟩, su⟩
end ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
