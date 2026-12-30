import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Support
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Pat.RankOne₂
open ArtinSoluble IsLocalRing
variable {p q r : ℕ} {A B G U : Type} [CommRing A] [CommRing B] [CommGroup G] [CommGroup U]

theorem flat_of_dense [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing B] (f : A →+* B)
    (H : ∀ n : ℕ, ∃ (C : Type) (_ : CommRing C) (q : B →+* C), Function.Surjective (q.comp f) ∧ RingHom.ker q ≤ maximalIdeal B ^ n ∧
      RingHom.ker (q.comp f) ≤ (maximalIdeal B).comap f ^ n) : f.Flat := AdicCompletionLimits.flat_of_colon f fun J J' a y col m => by
  obtain ⟨k, ar⟩ := Ideal.exists_pow_inf_eq_pow_smul ((maximalIdeal B).comap f) (Submodule.span A {J.mkQ a})
  refine (Submodule.Quotient.mk_eq_zero (J'.map f)).1 (IsHausdorff.haus' (I := maximalIdeal B) _ fun n => SModEq.zero.2 ?_)
  have sm {R : Type} [CommRing R] {I J : Ideal R} {z} (h : z ∈ J ⊔ I) : J.mkQ z ∈ I • (⊤ : Submodule R _) := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 h
    rw [map_add, show J.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero J).2 hu, zero_add, ← mul_one v, ← smul_eq_mul, map_smul]
    exact Submodule.smul_mem_smul hv trivial
  obtain ⟨C, _, q, su, l, l'⟩ := H (n + k)
  obtain ⟨z, e : q (f z) = _⟩ := su (q y)
  have : z * a ∈ J ⊔ RingHom.ker (q.comp f) := by
    rw [← Ideal.comap_map_of_surjective' _ su, ← Ideal.map_map]
    simpa [e, mul_comm] using Ideal.mem_map_of_mem q m
  have := Submodule.smul_mono le_rfl inf_le_right ((ar (n + k) (by omega)).le ⟨sm (sup_le_sup_left l' J this), Submodule.mem_span_singleton.2 ⟨z, rfl⟩⟩)
  obtain ⟨w, hw, t⟩ := Submodule.mem_smul_span_singleton.1 this
  rw [Nat.add_sub_cancel] at hw
  exact sm (Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem f (col (z - w) (by rw [mul_comm, sub_mul]; exact (Submodule.Quotient.eq J).1 t.symm)),
    y - f z + f w, add_mem (Ideal.pow_le_pow_right (by omega) (l ((RingHom.sub_mem_ker_iff q).2 e.symm))) (Ideal.le_comap_pow f n hw),
    by rw [map_sub]; ring⟩)

variable [Fact p.Prime] [TopologicalSpace U] [IsFiniteZpModule p U]

attribute [local instance] MonoidAlgebra.algebraMonoidAlgebra in
open Iwasawa in
theorem flat_lattice (O : Type) [CommRing O] [IsCoef p O] [Monoid.FG G] (j : G →* U) (dense : DenseRange j)
    (pure : ∀ (n : ℕ) g y, y ^ p ^ n = j g → ∃ h, h ^ p ^ n = g) : ∃ f : MonoidAlgebra ℤ G →+* Iwasawa O U, f.Flat ∧ ∀ g, f (.of ℤ G g) = of O (j g) := by
  have := Algebra.FiniteType.isNoetherianRing O (MonoidAlgebra O G)
  obtain ⟨f, hf⟩ : ∃ f : MonoidAlgebra O G →+* Iwasawa O U, ∀ g a, f (.single g a) = a • of O (j g) :=
    ⟨(MonoidAlgebra.lift O _ G ((of O).comp j)).toRingHom, by simp⟩
  refine ⟨f.comp (algebraMap _ _), .comp ?_ (flat_of_dense f fun n => ?_), by simp [hf]⟩
  · exact RingHom.flat_algebraMap_iff.2 (.of_linearEquiv (Algebra.IsPushout.equiv ℤ (MonoidAlgebra ℤ G) O (MonoidAlgebra O G)).symm.toLinearEquiv)
  obtain ⟨V₀, h₀⟩ := CyclicPatchedModules.isLetter_of (Λ := O) (G := U) n
  obtain ⟨V, l, l'⟩ := exists_le_le V₀ ⟨_, IsFiniteZpModule.isOpen_range_pow U n⟩
  obtain ⟨s, hs⟩ : ∃ s : U ⧸ V.toSubgroup → G, ∀ c, (j (s c) : U ⧸ V.toSubgroup) = c :=
    have := QuotientGroup.discreteTopology V.isOpen
    (denseRange_discrete.1 ((QuotientGroup.mk_surjective (s := V.toSubgroup)).denseRange.comp dense continuous_quot_mk)).hasRightInverse
  refine ⟨_, inferInstance, (proj (A := O) V).toRingHom, fun y => ⟨MonoidAlgebra.mapDomain s y, ?_⟩,
    (ker_proj V).le.trans (augIdeal_le.2 fun g m => by simpa using h₀ 1 g (l m)), fun a (z : proj V (f a) = 0) => ?_⟩
  · induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => rw [MonoidAlgebra.mapDomain_add, map_add, a, b]
    | single g a => simp [hf, hs]
  suffices MonoidAlgebra.mapDomain s (proj V (f a)) - a ∈ (maximalIdeal _).comap f ^ (n + 1) from Ideal.pow_le_pow_right n.le_succ (by simpa [z] using this)
  clear z
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => rw [map_add, map_add, MonoidAlgebra.mapDomain_add, add_sub_add_comm]; exact add_mem a b
  | single g a =>
    obtain ⟨y, e⟩ := l' (QuotientGroup.eq.1 (hs (j g)).symm)
    obtain ⟨h, e⟩ := pure n (g⁻¹ * s (j g)) y (by simpa using e)
    have := SModEq.sub_mem.1 (SModEq.pow_pow_add_one (p := p) (I := (maximalIdeal _).comap f) (x := MonoidAlgebra.single h 1) (y := 1)
      (by rw [Ideal.mem_comap, map_natCast]; exact PComplete.mem_maximalIdeal p _) (SModEq.sub_mem.2 (by simp [hf, Iwasawa.isUnit_iff])) n)
    simpa [hf, mul_sub, e] using Ideal.mul_mem_left _ (.single g a) this

omit [TopologicalSpace U] [IsFiniteZpModule p U]

abbrev CyclicTimesLatticeGroup (q r : ℕ) : Type := Multiplicative (ZMod q × (Fin r → ℤ))

def wd (u : Fin (r + 1) → G) (g : CyclicTimesLatticeGroup q r) : G := u 0 ^ g.toAdd.1.val * ∏ a : Fin r, u a.succ ^ g.toAdd.2 a

theorem map_wd (f : G →* U) (u) (g : CyclicTimesLatticeGroup q r) : f (wd u g) = wd (fun a => f (u a)) g := by simp [wd]

theorem exists_wd [NeZero q] (u : Fin (r + 1) → G) (h : u 0 ^ q = 1) : ∃ j : CyclicTimesLatticeGroup q r →* G, ∀ g, j g = wd u g :=
  ⟨.mk' (wd u) fun a b => by simp [wd, ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add, zpow_add, Finset.prod_mul_distrib, mul_mul_mul_comm], fun _ => rfl⟩

theorem exists_dense {E : ImagQuad p} {F : Fld E} {S : F.Lev} [NeZero F.q] {b : Fin (r + 1) → S.H} (h : S.IsUBasis b) :
    ∃ j : CyclicTimesLatticeGroup F.q r →* S.U, DenseRange j ∧ (∀ (n : ℕ) g y, y ^ p ^ n = j g → ∃ h, h ^ p ^ n = g) ∧ ∀ g, (j g).1 = wd b g := by
  obtain ⟨e, b0, bs⟩ := h
  let c : CyclicTimesLatticeGroup F.q r →* Multiplicative (ZMod F.q × (Fin r → ℤ_[p])) := ((AddMonoidHom.id _).prodMap ((Int.castAddHom _).compLeft _)).toMultiplicative
  have d : DenseRange c := (denseRange_id (X := ZMod F.q)).prodMap (.piMap fun _ : Fin r => PadicInt.denseRange_intCast (p := p))
  refine ⟨e.toMonoidHom.comp c, e.surjective.denseRange.comp d e.continuous, fun n g => e.surjective.forall.2 fun y h => ?_, fun g => ?_⟩
  · replace h : p ^ n • y.toAdd = (c g).toAdd := congrArg Multiplicative.toAdd (e.injective ((map_pow e y _).trans h))
    have this (a) : (p : ℤ) ^ n ∣ g.toAdd.2 a := (PadicInt.pow_p_dvd_int_iff _ _).1 ⟨y.toAdd.2 a, by simpa [c] using congr(($h).2 a).symm⟩
    choose z hz using this
    exact ⟨.ofAdd (y.toAdd.1, z), Multiplicative.toAdd.injective (Prod.ext (congrArg Prod.fst h :) (funext fun a => by simp [hz]))⟩
  have : c g = .ofAdd (1, 0) ^ g.toAdd.1.val * ∏ a, Multiplicative.ofAdd (0, Pi.single a 1) ^ g.toAdd.2 a := by
    refine Multiplicative.toAdd.injective (Prod.ext ?_ (funext fun a => ?_)) <;> simp [c, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  change S.U.subtype (e (c g)) = _
  simp only [this, wd, map_mul, map_pow, map_prod, map_zpow, b0, bs]; rfl

end ArtinAllFields.Pat.RankOne₂
