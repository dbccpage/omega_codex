import Mathlib
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.AnnihilatorsIdempotents
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.RestrictionLemmas
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.PointsSeparate
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.FreeSubmodulesOverPid
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

theorem proj_finsupp {ι : Type} (N : Submodule R (ι →₀ R)) : Module.Projective R N := by
  classical
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have : WellFoundedLT ι := WellOrderingRel.isWellOrder.wf
  let I : ι → Ideal R := fun i => (N ⊓ Finsupp.supported R R (Set.Iic i)).map (Finsupp.lapply i)
  let a : ι → R := fun i => Submodule.IsPrincipal.generator (I i)
  have hb : ∀ i, ∃ b : ι →₀ R, b ∈ N ∧ b ∈ Finsupp.supported R R (Set.Iic i) ∧ b i = a i ∧ (a i = 0 → b = 0) := by
    intro i
    by_cases h0 : a i = 0
    · exact ⟨0, N.zero_mem, Submodule.zero_mem _, by simp [h0], fun _ => rfl⟩
    · obtain ⟨b, ⟨hbN, hbS⟩, hb⟩ := Submodule.mem_map.1 (Submodule.IsPrincipal.generator_mem (I i))
      exact ⟨b, hbN, hbS, hb, fun h => absurd h h0⟩
  choose b hbN hbS hba hb0 using hb
  have hsupp : ∀ i j, i < j → b i j = 0 := fun i j hij =>
    Finsupp.notMem_support_iff.1 fun h => absurd ((Finsupp.mem_supported _ _).1 (hbS i) h) (not_le.2 hij)
  have hspan : ∀ i, ∀ x ∈ N, x ∈ Finsupp.supported R R (Set.Iic i) → x ∈ Submodule.span R (Set.range b) := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i IH =>
      intro x hxN hxS
      have hxI : x i ∈ I i := Submodule.mem_map.2 ⟨x, ⟨hxN, hxS⟩, rfl⟩
      obtain ⟨r, hr⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator (I i)).1 hxI
      set y := x - r • b i with hy
      have hyN : y ∈ N := N.sub_mem hxN (N.smul_mem r (hbN i))
      have hyi : y i = 0 := by simp [hy, hr, hba, a]
      have hyS : ∀ j ∈ y.support, j < i := by
        intro j hj
        have h1 : j ≤ i := by
          have := (Finsupp.supported R R (Set.Iic i)).sub_mem hxS
            ((Finsupp.supported R R (Set.Iic i)).smul_mem r (hbS i))
          exact (Finsupp.mem_supported _ _).1 this hj
        exact lt_of_le_of_ne h1 fun e => (Finsupp.mem_support_iff.1 hj) (e ▸ hyi)
      have hyspan : y ∈ Submodule.span R (Set.range b) := by
        by_cases hy0 : y = 0
        · rw [hy0]; exact Submodule.zero_mem _
        · have hne : y.support.Nonempty := Finsupp.support_nonempty_iff.2 hy0
          exact IH (y.support.max' hne) (hyS _ (y.support.max'_mem hne)) y hyN
            ((Finsupp.mem_supported _ _).2 fun j hj => y.support.le_max' j hj)
      have : x = y + r • b i := by simp [hy]
      rw [this]
      exact Submodule.add_mem _ hyspan (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let J := {i // a i ≠ 0}
  have hli : LinearIndependent R (fun j : J => b j) := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    by_contra hne
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (s.filter fun j => g j ≠ 0) (fun j : J => (j : ι))
      ⟨j, Finset.mem_filter.2 ⟨hj, hne⟩⟩
    have hm' := Finset.mem_filter.1 hm
    have h := congrArg (fun f : ι →₀ R => f m) hg
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply] at h
    rw [Finset.sum_eq_single m] at h
    · rw [hba] at h; exact hm'.2 ((mul_eq_zero.1 h).resolve_right m.2)
    · intro k hk hkm
      by_cases hgk : g k = 0
      · simp [hgk]
      · have hle := hmax k (Finset.mem_filter.2 ⟨hk, hgk⟩)
        have hlt : (k : ι) < m := lt_of_le_of_ne hle fun e => hkm (Subtype.ext e)
        simp [hsupp _ _ hlt]
    · intro h'; exact absurd hm'.1 h'
  have hli' : LinearIndependent R (fun j : J => (⟨b j, hbN j⟩ : N)) :=
    LinearIndependent.of_comp N.subtype hli
  have hsp : ⊤ ≤ Submodule.span R (Set.range fun j : J => (⟨b j, hbN j⟩ : N)) := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Submodule.span R (Set.range fun j : J => b j) := by
      have h1 : Submodule.span R (Set.range b) ≤ Submodule.span R (Set.range fun j : J => b j) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases h0 : a i = 0
        · rw [hb0 i h0]; exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨⟨i, h0⟩, rfl⟩
      by_cases hx0 : x = 0
      · rw [hx0]; exact Submodule.zero_mem _
      · exact h1 (hspan (x.support.max' (Finsupp.support_nonempty_iff.2 hx0)) x hx
          ((Finsupp.mem_supported _ _).2 fun j hj => x.support.le_max' j hj))
    have h2 : x ∈ (Submodule.span R (Set.range fun j : J => (⟨b j, hbN j⟩ : N))).map N.subtype := by
      rw [← Submodule.span_image, ← Set.range_comp]; exact hx'
    obtain ⟨y, hy, hyx⟩ := h2
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [this] at hy
  exact Module.Projective.of_basis (Module.Basis.mk hli' hsp)

theorem proj_free {P : Type} [AddCommGroup P] [Module R P] [Module.Free R P] (N : Submodule R P) :
    Module.Projective R N := by
  let b := Module.Free.chooseBasis R P
  haveI := proj_finsupp (N.map b.repr.toLinearMap)
  exact Module.Projective.of_equiv (N.equivMapOfInjective _ b.repr.injective).symm

theorem exists_sec {M P : Type} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [Module.Free R P]
    (d : M →ₗ[R] P) : ∃ s : LinearMap.range d →ₗ[R] M, ∀ y, d (s y) = y := by
  haveI := proj_free (LinearMap.range d)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id d.surjective_rangeRestrict
  exact ⟨s, fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)⟩

theorem exists_ext {M P N : Type} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [Module.Free R P]
    [AddCommGroup N] [Module R N] (d : M →ₗ[R] P) (h : LinearMap.ker d →ₗ[R] N) :
    ∃ h' : M →ₗ[R] N, ∀ z : LinearMap.ker d, h' z = h z := by
  obtain ⟨s, hs⟩ := exists_sec d
  let p : M →ₗ[R] LinearMap.ker d := LinearMap.codRestrict (LinearMap.ker d)
    (LinearMap.id - s ∘ₗ d.rangeRestrict) fun m => by simp [hs]
  refine ⟨h ∘ₗ p, fun z => congrArg h (Subtype.ext ?_)⟩
  have hz : d.rangeRestrict z = 0 := Subtype.ext (LinearMap.mem_ker.1 z.2)
  simp [p, hz]
end ModularityOverCMFields.FreeSubmodulesOverPid
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.FreeSubmodulesOverPid
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

theorem tors_split {Z : Type} [AddCommGroup Z] [Module R Z] (B : Submodule R Z) [Module.Finite R (Z ⧸ B)] :
    ∃ (t : R) (m : ℕ) (φ : Fin m → (Z →ₗ[R] R)) (w : Fin m → Z), t ≠ 0 ∧ (∀ j, ∀ b ∈ B, φ j b = 0) ∧
      ∀ z, t • (z - ∑ j, φ j z • w j) ∈ B := by
  classical
  let T := Submodule.torsion R (Z ⧸ B)
  obtain ⟨t, ht, ht0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (R := R) (M := T)
    (Submodule.torsion_isTorsion)
  let bQ := Module.finBasis R ((Z ⧸ B) ⧸ T)
  have hsurj : Function.Surjective (T.mkQ ∘ₗ B.mkQ) := T.mkQ_surjective.comp B.mkQ_surjective
  choose w hw using fun j => hsurj (bQ j)
  refine ⟨t, _, fun j => bQ.coord j ∘ₗ T.mkQ ∘ₗ B.mkQ, w, nonZeroDivisors.ne_zero ht0, ?_, ?_⟩
  · intro j b hb
    simp [(Submodule.Quotient.mk_eq_zero B).2 hb]
  · intro z
    have h1 : (T.mkQ ∘ₗ B.mkQ) (z - ∑ j, (bQ.coord j ∘ₗ T.mkQ ∘ₗ B.mkQ) z • w j) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hw]
      rw [sub_eq_zero]
      exact (bQ.sum_repr _).symm
    have h2 : B.mkQ (z - ∑ j, (bQ.coord j ∘ₗ T.mkQ ∘ₗ B.mkQ) z • w j) ∈ T :=
      (Submodule.Quotient.mk_eq_zero T).1 h1
    have h3 := (Submodule.mem_annihilator.1 ht) ⟨_, h2⟩ Submodule.mem_top
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact congrArg Subtype.val h3

variable {C0 C1 C2 Cm : Type} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup C2] [Module R C2] [AddCommGroup Cm] [Module R Cm]

theorem decomp [Module.Free R C0] (d1 : C1 →ₗ[R] C0) (d2 : C2 →ₗ[R] C1) (h12 : ∀ y, d1 (d2 y) = 0)
    (B1 : Submodule R (LinearMap.ker d1))
    (hB1 : ∀ z : LinearMap.ker d1, z ∈ B1 ↔ (z : C1) ∈ LinearMap.range d2) [Module.Finite R (LinearMap.ker d1 ⧸ B1)] :
    ∃ (m : ℕ) (w : Fin m → C1) (f : Fin m → (C1 →ₗ[R] R)), (∀ j y, f j (d2 y) = 0) ∧
      ∀ (N : Type) [AddCommGroup N] [Module R N], (∀ (r : R) (x : N), r ≠ 0 → r • x = 0 → x = 0) →
        ∀ F : C1 →ₗ[R] N, (∀ y, F (d2 y) = 0) → ∀ z ∈ LinearMap.ker d1, F z = ∑ j, f j z • F (w j) := by
  obtain ⟨t, m, φ, wZ, ht, hφ, hsp⟩ := tors_split B1
  choose f hf using fun j => exists_ext d1 (φ j)
  refine ⟨m, fun j => (wZ j : C1), f, fun j y => ?_, fun N _ _ hN F hF z hz => ?_⟩
  · have hm : d2 y ∈ LinearMap.ker d1 := h12 y
    rw [show d2 y = ((⟨d2 y, hm⟩ : LinearMap.ker d1) : C1) from rfl, hf]
    exact hφ j _ ((hB1 _).2 ⟨y, rfl⟩)
  · let zz : LinearMap.ker d1 := ⟨z, hz⟩
    obtain ⟨y, hy⟩ := (hB1 _).1 (hsp zz)
    have e : ((t • (zz - ∑ j, φ j zz • wZ j) : LinearMap.ker d1) : C1) =
        t • (z - ∑ j, φ j zz • (wZ j : C1)) := by simp [zz]
    have h0 : t • F (z - ∑ j, φ j zz • (wZ j : C1)) = 0 := by rw [← map_smul, ← e, ← hy, hF]
    have h1 := hN t _ ht h0
    rw [map_sub, sub_eq_zero, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    exact congrArg (· • F (wZ j : C1)) (hf j zz).symm

theorem exists_torsion_multiplier [Module.Free R C0] (d0 : C0 →ₗ[R] Cm) (d1 : C1 →ₗ[R] C0) (h01 : ∀ x, d0 (d1 x) = 0)
    (B0 : Submodule R (LinearMap.ker d0))
    (hB0 : ∀ z : LinearMap.ker d0, z ∈ B0 ↔ (z : C0) ∈ LinearMap.range d1) [Module.Finite R (LinearMap.ker d0 ⧸ B0)] :
    ∃ t : R, t ≠ 0 ∧ ∃ u : LinearMap.ker d0 →ₗ[R] LinearMap.range d1,
      ∀ x, u ⟨d1 x, h01 x⟩ = d1.rangeRestrict (t • x) := by
  obtain ⟨t, m, φ, wZ, ht, hφ, hsp⟩ := tors_split B0
  let v : LinearMap.ker d0 →ₗ[R] LinearMap.ker d0 := t • (LinearMap.id - ∑ j, (φ j).smulRight (wZ j))
  have hv : ∀ z, v z = t • (z - ∑ j, φ j z • wZ j) := fun z => by simp [v]
  refine ⟨t, ht, LinearMap.codRestrict (LinearMap.range d1) ((LinearMap.ker d0).subtype ∘ₗ v)
    (fun z => by simpa [hv] using (hB0 _).1 (hsp z)), fun x => Subtype.ext ?_⟩
  have h0 : ∀ j, φ j ⟨d1 x, h01 x⟩ = 0 := fun j => hφ j _ ((hB0 _).2 ⟨x, rfl⟩)
  simp [hv, h0]

theorem sec_eq [Module.Free R C0] (d1 : C1 →ₗ[R] C0) (s1 : LinearMap.range d1 →ₗ[R] C1) (hs : ∀ y, d1 (s1 y) = y)
    {N : Type} [AddCommGroup N] [Module R N] (f : C1 →ₗ[R] N) (hf : ∀ z ∈ LinearMap.ker d1, f z = 0) (x : C1) :
    f (s1 (d1.rangeRestrict x)) = f x := by
  have : s1 (d1.rangeRestrict x) - x ∈ LinearMap.ker d1 := by
    rw [LinearMap.mem_ker, map_sub, hs, sub_eq_zero]; rfl
  rw [← sub_eq_zero, ← map_sub]; exact hf _ this

theorem exists_ne_zero_annihilating_ext_one [Module.Free R C0] [Module.Free R Cm] (d0 : C0 →ₗ[R] Cm) (d1 : C1 →ₗ[R] C0) (h01 : ∀ x, d0 (d1 x) = 0)
    (B0 : Submodule R (LinearMap.ker d0))
    (hB0 : ∀ z : LinearMap.ker d0, z ∈ B0 ↔ (z : C0) ∈ LinearMap.range d1) [Module.Finite R (LinearMap.ker d0 ⧸ B0)] :
    ∃ o : R, o ≠ 0 ∧ ∀ f : C1 →ₗ[R] R, (∀ z ∈ LinearMap.ker d1, f z = 0) →
      ∃ h : C0 →ₗ[R] R, ∀ x, o * f x = h (d1 x) := by
  obtain ⟨t, ht, u, hu⟩ := exists_torsion_multiplier d0 d1 h01 B0 hB0
  obtain ⟨s1, hs⟩ := exists_sec d1
  refine ⟨t, ht, fun f hf => ?_⟩
  obtain ⟨h, hh⟩ := exists_ext d0 (f ∘ₗ s1 ∘ₗ u)
  refine ⟨h, fun x => ?_⟩
  rw [show d1 x = ((⟨d1 x, h01 x⟩ : LinearMap.ker d0) : C0) from rfl, hh]
  simp only [LinearMap.coe_comp, Function.comp_apply, hu]
  rw [sec_eq d1 s1 hs f hf, map_smul, smul_eq_mul]

theorem factor_inj [Module.Free R C0] (d1 : C1 →ₗ[R] C0) {N : Type} [AddCommGroup N] [Module R N]
    (hN : Module.Baer R N) (F : C1 →ₗ[R] N) (hF : ∀ z ∈ LinearMap.ker d1, F z = 0) :
    ∃ g : C0 →ₗ[R] N, ∀ x, F x = g (d1 x) := by
  obtain ⟨s1, hs⟩ := exists_sec d1
  obtain ⟨g, hg⟩ := hN.extension_property (LinearMap.range d1).subtype (Submodule.injective_subtype _) (F ∘ₗ s1)
  refine ⟨g, fun x => ?_⟩
  have := LinearMap.congr_fun hg (d1.rangeRestrict x)
  simp only [LinearMap.coe_comp, Function.comp_apply] at this
  rw [← sec_eq d1 s1 hs F hF x, ← this]; rfl
end ModularityOverCMFields.FreeSubmodulesOverPid
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.FreeSubmodulesOverPid
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

theorem fin_hom (H X : Type) [AddCommGroup H] [Module R H] [AddCommGroup X] [Module R X]
    [Module.Finite R H] [Module.Finite R X] : Module.Finite R (H →ₗ[R] X) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R H
  let c : (H →ₗ[R] X) →ₗ[R] ((Fin n → R) →ₗ[R] X) :=
    { toFun := fun ψ => ψ ∘ₗ g, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective c fun a b hab => (LinearMap.cancel_right hg).1 hab

variable {C0 C1 C2 Cm : Type} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup C2] [Module R C2] [AddCommGroup Cm] [Module R Cm]

set_option maxHeartbeats 1000000 in
theorem cocycles_fg_modulo_coboundaries [Module.Free R C0] [Module.Free R Cm] (d0 : C0 →ₗ[R] Cm) (d1 : C1 →ₗ[R] C0) (d2 : C2 →ₗ[R] C1)
    (h01 : ∀ x, d0 (d1 x) = 0) (h12 : ∀ y, d1 (d2 y) = 0)
    (B1 : Submodule R (LinearMap.ker d1))
    (hB1 : ∀ z : LinearMap.ker d1, z ∈ B1 ↔ (z : C1) ∈ LinearMap.range d2) [Module.Finite R (LinearMap.ker d1 ⧸ B1)]
    (B0 : Submodule R (LinearMap.ker d0))
    (hB0 : ∀ z : LinearMap.ker d0, z ∈ B0 ↔ (z : C0) ∈ LinearMap.range d1) [Module.Finite R (LinearMap.ker d0 ⧸ B0)] :
    ∃ (m k : ℕ) (s : Fin m → (C1 →ₗ[R] R)) (v : Fin k → (C1 →ₗ[R] R)), (∀ i y, s i (d2 y) = 0) ∧
      (∀ i y, v i (d2 y) = 0) ∧ ∀ f : C1 →ₗ[R] R, (∀ y, f (d2 y) = 0) →
        ∃ (r : Fin m → R) (c : Fin k → R) (h : C0 →ₗ[R] R), ∀ x, f x = ∑ i, r i * s i x + ∑ i, c i * v i x + h (d1 x) := by
  obtain ⟨m, w, fj, hfj, hdec⟩ := decomp d1 d2 h12 B1 hB1
  obtain ⟨t, ht, u, hu⟩ := exists_torsion_multiplier d0 d1 h01 B0 hB0
  obtain ⟨s1, hs⟩ := exists_sec d1
  have hR : ∀ (r : R) (x : R), r ≠ 0 → r • x = 0 → x = 0 := fun r x hr h =>
    (mul_eq_zero.1 h).resolve_left hr
  obtain ⟨V, hV⟩ : ∃ V : Submodule R (C1 →ₗ[R] R), ∀ f, f ∈ V ↔ ∀ z ∈ LinearMap.ker d1, f z = 0 :=
    ⟨{ carrier := {f | ∀ z ∈ LinearMap.ker d1, f z = 0}
       add_mem' := fun ha hb z hz => by simp [ha z hz, hb z hz]
       zero_mem' := fun z _ => rfl
       smul_mem' := fun c f hf z hz => by simp [hf z hz] }, fun _ => Iff.rfl⟩
  let I : Submodule R R := Submodule.span R {t}
  have hwd : ∀ f : C1 →ₗ[R] R, B0 ≤ LinearMap.ker (I.mkQ ∘ₗ f ∘ₗ s1 ∘ₗ u) := by
    intro f b hb
    obtain ⟨x, hx⟩ := (hB0 b).1 hb
    have hb' : b = ⟨d1 x, h01 x⟩ := Subtype.ext hx.symm
    rw [LinearMap.mem_ker, hb']
    simp only [LinearMap.coe_comp, Function.comp_apply, hu, map_smul, smul_eq_mul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self t)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : V →ₗ[R] (LinearMap.ker d0 ⧸ B0 →ₗ[R] R ⧸ I), ∀ f, Θ f = B0.liftQ _ (hwd f) :=
    ⟨{ toFun := fun f => B0.liftQ _ (hwd f)
       map_add' := fun f g => by ext z; simp
       map_smul' := fun c f => by ext z; simp; try rfl }, fun _ => rfl⟩
  haveI := fin_hom (R := R) (LinearMap.ker d0 ⧸ B0) (R ⧸ I)
  obtain ⟨k, gs, hgs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (LinearMap.range Θ))
  have hgsm : ∀ i, gs i ∈ LinearMap.range Θ := fun i => hgs ▸ Submodule.subset_span ⟨i, rfl⟩
  choose v hv using hgsm
  have hker : ∀ g1 g2 : V, Θ g1 = Θ g2 → ∃ h : C0 →ₗ[R] R, ∀ x,
      (g1 : C1 →ₗ[R] R) x - (g2 : C1 →ₗ[R] R) x = h (d1 x) := by
    intro g1 g2 hg
    let gg : C1 →ₗ[R] R := (g1 : C1 →ₗ[R] R) - g2
    have hgg : ∀ z ∈ LinearMap.ker d1, gg z = 0 := fun z hz => by
      simp [gg, (hV _).1 g1.2 z hz, (hV _).1 g2.2 z hz]
    let vm : LinearMap.ker d0 →ₗ[R] R := gg ∘ₗ s1 ∘ₗ u
    let μ : R →ₗ[R] R := LinearMap.toSpanSingleton R R t
    have hinj : Function.Injective μ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro r hr; exact (mul_eq_zero.1 hr).resolve_right ht
    have hvm : ∀ z, vm z ∈ LinearMap.range μ := by
      intro z
      have h1 := LinearMap.congr_fun hg (B0.mkQ z)
      rw [hΘ, hΘ] at h1
      simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.coe_comp, Function.comp_apply] at h1
      rw [Submodule.Quotient.eq] at h1
      rw [← LinearMap.span_singleton_eq_range]; exact h1
    let e : LinearMap.ker d0 →ₗ[R] R := (LinearEquiv.ofInjective μ hinj).symm.toLinearMap ∘ₗ
      vm.codRestrict (LinearMap.range μ) hvm
    have he : ∀ z, e z * t = vm z := fun z => by
      have := LinearEquiv.ofInjective_symm_apply (f := μ) (h := hinj) ⟨vm z, hvm z⟩
      exact this
    obtain ⟨h, hh⟩ := exists_ext d0 e
    refine ⟨h, fun x => ?_⟩
    rw [show d1 x = ((⟨d1 x, h01 x⟩ : LinearMap.ker d0) : C0) from rfl, hh]
    have h2 := he ⟨d1 x, h01 x⟩
    simp only [vm, LinearMap.coe_comp, Function.comp_apply, hu, map_smul, smul_eq_mul,
      sec_eq d1 s1 hs gg hgg] at h2
    rw [mul_comm] at h2
    exact (mul_left_cancel₀ ht h2).symm
  refine ⟨m, k, fj, fun i => (v i : C1 →ₗ[R] R), hfj, fun i y => (hV _).1 (v i).2 _ (h12 y), fun f hf => ?_⟩
  let f1 : C1 →ₗ[R] R := f - ∑ j, f (w j) • fj j
  have hf1 : f1 ∈ V := by
    rw [hV]; intro z hz
    have := hdec R hR f hf z hz
    simp only [f1, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [this, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hmem : Θ ⟨f1, hf1⟩ ∈ Submodule.span R (Set.range gs) := by rw [hgs]; exact LinearMap.mem_range_self Θ _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
  have e1 : Θ (∑ i, c i • v i) = Θ ⟨f1, hf1⟩ := by
    rw [← hc, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hv]
  obtain ⟨h, hh⟩ := hker _ _ e1.symm
  refine ⟨fun j => f (w j), c, h, fun x => ?_⟩
  have := hh x
  simp only [f1, Submodule.coe_sum, Submodule.coe_smul, LinearMap.sub_apply,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul] at this
  rw [← this]; ring
end ModularityOverCMFields.FreeSubmodulesOverPid
end
end
section
open CategoryTheory ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification.UniversalCoefficientTorsion

section gen
variable {J : Type} {c : ComplexShape J} {S : Type} [CommRing S] (L : HomologicalComplex (ModuleCat S) c)

theorem d_iCycles_eq_zero (i j : J) (z : L.cycles i) : (L.d i j).hom ((L.iCycles i).hom z) = 0 := by
  have h := L.iCycles_d i j
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z

theorem exists_cyc (i j : J) (hj : c.next i = j) (x : L.X i) (h : (L.d i j).hom x = 0) :
    ∃ z : L.cycles i, (L.iCycles i).hom z = x :=
  ⟨L.cyclesMk x j hj h, L.i_cyclesMk x _ hj h⟩

theorem iCycles_injective (i : J) : Function.Injective (L.iCycles i).hom :=
  (ModuleCat.mono_iff_injective (L.iCycles i)).1 inferInstance

theorem pi_surj (i : J) : Function.Surjective (L.homologyπ i).hom :=
  (ModuleCat.epi_iff_surjective (L.homologyπ i)).1 inferInstance

theorem pi_zero_iff (i k : J) (hk : c.prev i = k) (z : L.cycles i) :
    (L.homologyπ i).hom z = 0 ↔ ∃ y : L.X k, (L.d k i).hom y = (L.iCycles i).hom z := by
  subst hk
  constructor
  · intro h
    have ex : (ShortComplex.mk (L.toCycles (c.prev i) i) (L.homologyπ i) (L.toCycles_comp_homologyπ _ i)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (L.homologyIsCokernel _ i rfl)
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex z h
    refine ⟨y, ?_⟩
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (L.toCycles_i (c.prev i) i)) y
    rw [← hy]
    exact h2.symm
  · rintro ⟨y, hy⟩
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (L.toCycles_i (c.prev i) i)) y
    have h3 : (L.toCycles (c.prev i) i).hom y = z := iCycles_injective L i (h2.trans hy)
    rw [← h3]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (L.toCycles_comp_homologyπ (c.prev i) i)) y
end gen
end UniformisedCompactification.UniversalCoefficientTorsion
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification.UniversalCoefficientTorsion
open ModularityOverCMFields.FreeSubmodulesOverPid

section pid
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

theorem baer_field_of_injective_algebraMap {Q : Type} [Field Q] [Algebra R Q] (hτ : Function.Injective (algebraMap R Q)) : Module.Baer R Q := by
  intro I g
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  have ha' : I = Ideal.span {a} := ha
  subst ha'
  by_cases h0 : a = 0
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by simpa [h0] using hx
    subst hx0
    have : (⟨0, hx⟩ : (Ideal.span {a} : Ideal R)) = 0 := rfl
    rw [this, map_zero, map_zero]
  · have hτa : algebraMap R Q a ≠ 0 := fun h => h0 (hτ (by rw [h, map_zero]))
    have hmem : a ∈ Ideal.span {a} := Ideal.mem_span_singleton_self a
    refine ⟨LinearMap.toSpanSingleton R Q (g ⟨a, hmem⟩ / algebraMap R Q a), fun x hx => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    have e : (⟨b * a, hx⟩ : (Ideal.span {a} : Ideal R)) = b • ⟨a, hmem⟩ := rfl
    rw [e, map_smul, LinearMap.toSpanSingleton_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
    field_simp

variable {C0 C1 C2 : Type} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup C2] [Module R C2]

theorem decompK [Module.Free R C0] (d1 : C1 →ₗ[R] C0) (d2 : C2 →ₗ[R] C1) (h12 : ∀ y, d1 (d2 y) = 0)
    (B1 : Submodule R (LinearMap.ker d1))
    (hB1 : ∀ z : LinearMap.ker d1, z ∈ B1 ↔ (z : C1) ∈ LinearMap.range d2) [Module.Finite R (LinearMap.ker d1 ⧸ B1)] :
    ∃ (m : ℕ) (w : Fin m → C1) (f : Fin m → (C1 →ₗ[R] R)), (∀ j, d1 (w j) = 0) ∧ (∀ j y, f j (d2 y) = 0) ∧
      ∀ (N : Type) [AddCommGroup N] [Module R N], (∀ (r : R) (x : N), r ≠ 0 → r • x = 0 → x = 0) →
        ∀ F : C1 →ₗ[R] N, (∀ y, F (d2 y) = 0) → ∀ z ∈ LinearMap.ker d1, F z = ∑ j, f j z • F (w j) := by
  obtain ⟨t, m, φ, wZ, ht, hφ, hsp⟩ := tors_split B1
  choose f hf using fun j => exists_ext d1 (φ j)
  refine ⟨m, fun j => (wZ j : C1), f, fun j => (wZ j).2, fun j y => ?_, fun N _ _ hN F hF z hz => ?_⟩
  · have hm : d2 y ∈ LinearMap.ker d1 := h12 y
    rw [show d2 y = ((⟨d2 y, hm⟩ : LinearMap.ker d1) : C1) from rfl, hf]
    exact hφ j _ ((hB1 _).2 ⟨y, rfl⟩)
  · let zz : LinearMap.ker d1 := ⟨z, hz⟩
    obtain ⟨y, hy⟩ := (hB1 _).1 (hsp zz)
    have e : ((t • (zz - ∑ j, φ j zz • wZ j) : LinearMap.ker d1) : C1) =
        t • (z - ∑ j, φ j zz • (wZ j : C1)) := by simp [zz]
    have h0 : t • F (z - ∑ j, φ j zz • (wZ j : C1)) = 0 := by rw [← map_smul, ← e, ← hy, hF]
    have h1 := hN t _ ht h0
    rw [map_sub, sub_eq_zero, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    exact congrArg (· • F (wZ j : C1)) (hf j zz).symm
end pid

structure Frame (R Q C0 C1 C2 Zr Hr Zc Hc : Type) [CommRing R] [Field Q] [Algebra R Q]
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1] [AddCommGroup C2] [Module R C2]
    [AddCommGroup Zr] [Module R Zr] [AddCommGroup Hr] [Module R Hr]
    [AddCommGroup Zc] [Module Q Zc] [AddCommGroup Hc] [Module Q Hc] where
  d1 : C1 →ₗ[R] C0
  d2 : C2 →ₗ[R] C1
  pr : Zr →ₗ[R] Hr
  pc : Zc →ₗ[Q] Hc
  xr : Zr →ₗ[R] (C1 →ₗ[R] R)
  xc : Zc →ₗ[Q] (C1 →ₗ[R] Q)
  tt : Zr →+ Zc
  inj : Function.Injective (algebraMap R Q)
  projSurjective₂ : Function.Surjective pr
  pc_surjective₂ : Function.Surjective pc
  tt_s : ∀ (o : R) z, tt (o • z) = algebraMap R Q o • tt z
  tt_x : ∀ z x, xc (tt z) x = algebraMap R Q (xr z x)
  exists_xr_eq_of_vanishing : ∀ F : C1 →ₗ[R] R, (∀ y, F (d2 y) = 0) → ∃ z, xr z = F
  xr_d2_eq_zero : ∀ z y, xr z (d2 y) = 0
  xc_d2_eq_zero : ∀ z y, xc z (d2 y) = 0
  pr0 : ∀ z, pr z = 0 ↔ ∃ h : C0 →ₗ[R] R, ∀ x, xr z x = h (d1 x)
  pc0 : ∀ z, pc z = 0 ↔ ∃ h : C0 →ₗ[R] Q, ∀ x, xc z x = h (d1 x)
  cA : ∃ (m k : ℕ) (s : Fin m → (C1 →ₗ[R] R)) (v : Fin k → (C1 →ₗ[R] R)), (∀ i y, s i (d2 y) = 0) ∧
      (∀ i y, v i (d2 y) = 0) ∧ ∀ f : C1 →ₗ[R] R, (∀ y, f (d2 y) = 0) →
        ∃ (r : Fin m → R) (c : Fin k → R) (h : C0 →ₗ[R] R), ∀ x, f x = ∑ i, r i * s i x + ∑ i, c i * v i x + h (d1 x)
  cB : ∃ o : R, o ≠ 0 ∧ ∀ f : C1 →ₗ[R] R, (∀ z ∈ LinearMap.ker d1, f z = 0) →
      ∃ h : C0 →ₗ[R] R, ∀ x, o * f x = h (d1 x)
  cD : ∃ (m : ℕ) (w : Fin m → C1) (f : Fin m → (C1 →ₗ[R] R)), (∀ j, d1 (w j) = 0) ∧ (∀ j y, f j (d2 y) = 0) ∧
      ∀ (N : Type) [AddCommGroup N] [Module R N], (∀ (r : R) (x : N), r ≠ 0 → r • x = 0 → x = 0) →
        ∀ F : C1 →ₗ[R] N, (∀ y, F (d2 y) = 0) → ∀ z ∈ LinearMap.ker d1, F z = ∑ j, f j z • F (w j)
  cF : ∀ F : C1 →ₗ[R] Q, (∀ z ∈ LinearMap.ker d1, F z = 0) → ∃ g : C0 →ₗ[R] Q, ∀ x, F x = g (d1 x)

namespace Frame
variable {R Q C0 C1 C2 Zr Hr Zc Hc : Type} [CommRing R] [IsDomain R] [Field Q] [Algebra R Q]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1] [AddCommGroup C2] [Module R C2]
  [AddCommGroup Zr] [Module R Zr] [AddCommGroup Hr] [Module R Hr]
  [AddCommGroup Zc] [Module Q Zc] [AddCommGroup Hc] [Module Q Hc]
  (P : Frame R Q C0 C1 C2 Zr Hr Zc Hc)

include P

theorem fin : Module.Finite R Hr := by
  obtain ⟨m, k, s, v, hs, hv, hA⟩ := P.cA
  choose zs hzs using fun i => P.exists_xr_eq_of_vanishing (s i) (hs i)
  choose zv hzv using fun i => P.exists_xr_eq_of_vanishing (v i) (hv i)
  refine ⟨⟨(Set.finite_range (Sum.elim (fun i => P.pr (zs i)) (fun i => P.pr (zv i)))).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  rintro x -
  obtain ⟨z, rfl⟩ := P.projSurjective₂ x
  obtain ⟨r, c, h, hh⟩ := hA (P.xr z) (P.xr_d2_eq_zero z)
  have e0 : P.pr (z - ∑ i, r i • zs i - ∑ i, c i • zv i) = 0 := by
    rw [P.pr0]
    refine ⟨h, fun x => ?_⟩
    have := hh x
    simp only [map_sub, map_sum, map_smul, hzs, hzv, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [this]; ring
  have e1 : P.pr z = ∑ i, r i • P.pr (zs i) + ∑ i, c i • P.pr (zv i) := by
    simp only [map_sub, map_sum, map_smul] at e0
    rw [sub_sub, sub_eq_zero] at e0
    exact e0
  rw [e1]
  refine add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
    (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩))

theorem exists_phi : ∃ Φ : Hr →+ Hc, ∀ z, Φ (P.pr z) = P.pc (P.tt z) := by
  have hk : (P.pr.toAddMonoidHom).ker ≤ ((P.pc.toAddMonoidHom).comp P.tt).ker := by
    intro z hz
    obtain ⟨h, hh⟩ := (P.pr0 z).1 hz
    refine (P.pc0 _).2 ⟨(Algebra.linearMap R Q) ∘ₗ h, fun x => ?_⟩
    rw [P.tt_x, hh]; rfl
  refine ⟨(P.pr.toAddMonoidHom).liftOfRightInverse (Function.surjInv P.projSurjective₂) (Function.rightInverse_surjInv P.projSurjective₂)
    ⟨_, hk⟩, fun z => ?_⟩
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z

theorem span_all (Φ : Hr →+ Hc) (hΦ : ∀ z, Φ (P.pr z) = P.pc (P.tt z)) (y : Hc) :
    y ∈ Submodule.span Q (Set.range Φ) := by
  obtain ⟨u, rfl⟩ := P.pc_surjective₂ y
  obtain ⟨m, w, f, hw, hf, hD⟩ := P.cD
  choose ζ hζ using fun j => P.exists_xr_eq_of_vanishing (f j) (hf j)
  have hQ : ∀ (r : R) (x : Q), r ≠ 0 → r • x = 0 → x = 0 := fun r x hr h => by
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.1 h).resolve_left fun e => hr (P.inj (by rw [e, map_zero]))
  have hker : ∀ z ∈ LinearMap.ker P.d1, P.xc (u - ∑ j, P.xc u (w j) • P.tt (ζ j)) z = 0 := by
    intro z hz
    have := hD Q hQ (P.xc u) (P.xc_d2_eq_zero u) z hz
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, P.tt_x, hζ, smul_eq_mul]
    rw [sub_eq_zero, this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
  obtain ⟨g, hg⟩ := P.cF _ hker
  have e0 := (P.pc0 _).2 ⟨g, hg⟩
  have e1 : P.pc u = ∑ j, P.xc u (w j) • Φ (P.pr (ζ j)) := by
    simp only [map_sub, map_sum, map_smul, sub_eq_zero, ← hΦ] at e0
    exact e0
  rw [e1]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem ker_tors (Φ : Hr →+ Hc) (hΦ : ∀ z, Φ (P.pr z) = P.pc (P.tt z)) (x : Hr) (h : Φ x = 0) :
    ∃ o : R, o ≠ 0 ∧ o • x = 0 := by
  obtain ⟨z, rfl⟩ := P.projSurjective₂ x
  obtain ⟨o, ho, hB⟩ := P.cB
  rw [hΦ] at h
  obtain ⟨h1, hh⟩ := (P.pc0 _).1 h
  have hv : ∀ u ∈ LinearMap.ker P.d1, P.xr z u = 0 := fun u hu => by
    have := hh u
    rw [P.tt_x, LinearMap.mem_ker.1 hu, map_zero] at this
    exact P.inj (by rw [this, map_zero])
  obtain ⟨h2, hh2⟩ := hB _ hv
  refine ⟨o, ho, ?_⟩
  rw [← map_smul, P.pr0]
  exact ⟨h2, fun x => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hh2]⟩

theorem dual_formula : ∃ (m : ℕ) (w : Fin m → C1) (ζ : Fin m → Zr), (∀ j, P.d1 (w j) = 0) ∧
    ∀ (lam : Hr →ₗ[R] R) z, lam (P.pr z) = ∑ j, P.xr z (w j) * lam (P.pr (ζ j)) := by
  obtain ⟨m, w, f, hw, hf, hD⟩ := P.cD
  obtain ⟨o, ho, hB⟩ := P.cB
  choose ζ hζ using fun j => P.exists_xr_eq_of_vanishing (f j) (hf j)
  refine ⟨m, w, ζ, hw, fun lam z => ?_⟩
  have hR : ∀ (r x : R), r ≠ 0 → r • x = 0 → x = 0 := fun r x hr h => (mul_eq_zero.1 h).resolve_left hr
  have hker : ∀ v ∈ LinearMap.ker P.d1, P.xr (z - ∑ j, P.xr z (w j) • ζ j) v = 0 := by
    intro v hv
    have := hD R hR (P.xr z) (P.xr_d2_eq_zero z) v hv
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, hζ, smul_eq_mul]
    rw [sub_eq_zero, this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨h, hh⟩ := hB _ hker
  have e0 : P.pr (o • (z - ∑ j, P.xr z (w j) • ζ j)) = 0 :=
    (P.pr0 _).2 ⟨h, fun x => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hh]⟩
  have e1 : o * lam (P.pr (z - ∑ j, P.xr z (w j) • ζ j)) = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, e0, map_zero]
  have e2 := (mul_eq_zero.1 e1).resolve_left ho
  simp only [map_sub, map_sum, map_smul, smul_eq_mul] at e2
  rwa [sub_eq_zero] at e2

theorem pair_zero (Φ : Hr →+ Hc) (hΦ : ∀ z, Φ (P.pr z) = P.pc (P.tt z)) (r : ℕ) (x : Fin r → Hr) (c : Fin r → Q)
    (hs : ∑ i, c i • Φ (x i) = 0) (lam : Hr →ₗ[R] R) : ∑ i, c i * algebraMap R Q (lam (x i)) = 0 := by
  obtain ⟨m, w, ζ, hw, hl⟩ := P.dual_formula
  choose z hz using fun i => P.projSurjective₂ (x i)
  have e0 : P.pc (∑ i, c i • P.tt (z i)) = 0 := by
    simp only [map_sum, map_smul, ← hΦ, hz]
    exact hs
  obtain ⟨h, hh⟩ := (P.pc0 _).1 e0
  have e1 : ∀ j, ∑ i, c i * algebraMap R Q (P.xr (z i) (w j)) = 0 := fun j => by
    have := hh (w j)
    rw [hw j, map_zero] at this
    simpa only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, P.tt_x,
      smul_eq_mul] using this
  have e2 : ∀ i, algebraMap R Q (lam (x i)) =
      ∑ j, algebraMap R Q (P.xr (z i) (w j)) * algebraMap R Q (lam (P.pr (ζ j))) := fun i => by
    rw [← hz i, hl, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_mul _ _ _
  calc ∑ i, c i * algebraMap R Q (lam (x i))
      = ∑ j, (∑ i, c i * algebraMap R Q (P.xr (z i) (w j))) * algebraMap R Q (lam (P.pr (ζ j))) := by
        simp only [e2, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    _ = 0 := by simp [e1]

theorem main : Module.Finite R Hr ∧ ∃ Φ : Hr →+ Hc, (∀ z, Φ (P.pr z) = P.pc (P.tt z)) ∧
    (∀ (o : R) x, Φ (o • x) = algebraMap R Q o • Φ x) ∧ (∀ y : Hc, y ∈ Submodule.span Q (Set.range Φ)) ∧
    (∀ x, Φ x = 0 → ∃ o : R, o ≠ 0 ∧ o • x = 0) ∧
    ∀ (r : ℕ) (x : Fin r → Hr) (c : Fin r → Q), ∑ i, c i • Φ (x i) = 0 →
      ∀ lam : Hr →ₗ[R] R, ∑ i, c i * algebraMap R Q (lam (x i)) = 0 := by
  obtain ⟨Φ, hΦ⟩ := P.exists_phi
  refine ⟨P.fin, Φ, hΦ, fun o x => ?_, P.span_all Φ hΦ, P.ker_tors Φ hΦ, fun r x c hs lam => P.pair_zero Φ hΦ r x c hs lam⟩
  obtain ⟨z, rfl⟩ := P.projSurjective₂ x
  rw [← map_smul, hΦ, hΦ, P.tt_s, map_smul]

end Frame
end UniformisedCompactification.UniversalCoefficientTorsion
end
end
section
open CategoryTheory ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification.UniversalCoefficientTorsion
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢)

abbrev Ach (R : Type) [CommRing R] : Rep R Γ :=
  @Rep.ofMulAction R Γ _ _ (𝒢 ⧸ K) (MulAction.compHom (𝒢 ⧸ K) ι)
abbrev InhomogeneousChainComplex (R : Type) [CommRing R] : ChainComplex (ModuleCat R) ℕ := groupHomology.inhomogeneousChains (Ach ι K R)
abbrev InhomogeneousCochainComplex₃ (S : Type) [CommRing S] : CochainComplex (ModuleCat S) ℕ :=
  groupCohomology.inhomogeneousCochains (coef (Level.triv S K).scalarHeckeAction S ι)

variable {K} in
theorem inv_mk {S : Type} [CommRing S] (f : Fn (Level.triv S K).scalarHeckeAction S) (h : 𝒢) :
    Fn.val f (QuotientGroup.mk h : 𝒢 ⧸ K).out = Fn.val f h := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K h
  rw [hk]
  exact (f.2 k h).trans (one_mul _)

variable {K} in
theorem val_smul {S : Type} [CommRing S] (t : S) (f : Fn (Level.triv S K).scalarHeckeAction S) (g : 𝒢) :
    Fn.val (t • f) g = t * Fn.val f g := by
  rw [Fn.smul_val]; simp [Level.scalarHeckeAction, transl_single]

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem finsupp_monoidAlgebra_hom_ext {X Y N : Type} [AddCommGroup N] [Module R N] {ψ1 ψ2 : (Y →₀ MonoidAlgebra R X) →ₗ[R] N}
    (h : ∀ (γ : Y) (x : X) (c : R), ψ1 (Finsupp.single γ (MonoidAlgebra.single x c)) =
      ψ2 (Finsupp.single γ (MonoidAlgebra.single x c))) : ψ1 = ψ2 := by
  refine Finsupp.lhom_ext' fun γ => ?_
  have h1 : (ψ1 ∘ₗ Finsupp.lsingle γ) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap =
      (ψ2 ∘ₗ Finsupp.lsingle γ) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap :=
    Finsupp.lhom_ext fun x c => by simpa using h γ x c
  refine LinearMap.ext fun a => ?_
  simpa using LinearMap.congr_fun h1 (MonoidAlgebra.coeffLinearEquiv R a)

theorem chains_hom_ext {m : ℕ} {N : Type} [AddCommGroup N] [Module R N] {ψ1 ψ2 : (InhomogeneousChainComplex ι K R).X m →ₗ[R] N}
    (h : ∀ (γ : Fin m → Γ) (x : 𝒢 ⧸ K) (c : R), ψ1 (Finsupp.single γ (MonoidAlgebra.single x c)) =
      ψ2 (Finsupp.single γ (MonoidAlgebra.single x c))) : ψ1 = ψ2 :=
  finsupp_monoidAlgebra_hom_ext (X := 𝒢 ⧸ K) (Y := Fin m → Γ) h

variable {ι K} in
def CochainAsLinearMap {m : ℕ} (φ : (Fin m → Γ) → Fn (Level.triv S K).scalarHeckeAction S) : (InhomogeneousChainComplex ι K R).X m →ₗ[R] S :=
  Finsupp.lsum R fun γ => Finsupp.linearCombination R (fun x : 𝒢 ⧸ K => Fn.val (φ γ) x.out) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

variable {ι K} in
theorem Xi_single {m : ℕ} (φ : (Fin m → Γ) → Fn (Level.triv S K).scalarHeckeAction S) (γ : Fin m → Γ) (x : 𝒢 ⧸ K) (c : R) :
    CochainAsLinearMap (ι := ι) φ (Finsupp.single γ (MonoidAlgebra.single x c)) = c • Fn.val (φ γ) x.out := by
  simp [CochainAsLinearMap]

variable {ι K} in
def XiL (m : ℕ) : (InhomogeneousCochainComplex₃ ι K S).X m →ₗ[S] ((InhomogeneousChainComplex ι K R).X m →ₗ[R] S) where
  toFun φ := CochainAsLinearMap φ
  map_add' f g := chains_hom_ext ι K fun γ x c => by
    rw [LinearMap.add_apply, Xi_single, Xi_single, Xi_single, ← smul_add]; rfl
  map_smul' t f := chains_hom_ext ι K fun γ x c => by
    rw [RingHom.id_apply, LinearMap.smul_apply, Xi_single, Xi_single, smul_eq_mul,
      show Fn.val ((t • f) γ) x.out = t * Fn.val (f γ) x.out from val_smul t (f γ) x.out, mul_smul_comm]

theorem Xi_inj {m : ℕ} {φ : (InhomogeneousCochainComplex₃ ι K S).X m} (h : XiL (R := R) m φ = 0) : φ = 0 := by
  funext γ
  refine Fn.ext (a := (Level.triv S K).scalarHeckeAction) (N := S) (f := φ γ) (f' := 0) fun g => ?_
  have h1 := LinearMap.congr_fun h (Finsupp.single γ (MonoidAlgebra.single (QuotientGroup.mk g : 𝒢 ⧸ K) 1))
  have h2 : CochainAsLinearMap (ι := ι) φ (Finsupp.single γ (MonoidAlgebra.single (QuotientGroup.mk g : 𝒢 ⧸ K) (1 : R))) = 0 := h1
  rw [Xi_single, one_smul, inv_mk] at h2
  exact h2

theorem Xi_surj {m : ℕ} (F : (InhomogeneousChainComplex ι K R).X m →ₗ[R] S) : ∃ φ : (InhomogeneousCochainComplex₃ ι K S).X m, XiL m φ = F := by
  let φ : (InhomogeneousCochainComplex₃ ι K S).X m := fun γ => ⟨fun g => F (Finsupp.single γ (MonoidAlgebra.single (QuotientGroup.mk g : 𝒢 ⧸ K) 1)), fun k g => by
    have : (QuotientGroup.mk (g * k) : 𝒢 ⧸ K) = QuotientGroup.mk g := QuotientGroup.mk_mul_of_mem g k.2
    show F (Finsupp.single γ (MonoidAlgebra.single (QuotientGroup.mk (g * k) : 𝒢 ⧸ K) 1)) = ((1 : K →* Sˣ) k).val • _
    rw [this]
    exact (one_smul _ _).symm⟩
  refine ⟨φ, chains_hom_ext ι K fun γ x c => (Xi_single (ι := ι) (R := R) φ γ x c).trans ?_⟩
  show c • F (Finsupp.single γ (MonoidAlgebra.single (QuotientGroup.mk x.out : 𝒢 ⧸ K) 1)) = _
  rw [QuotientGroup.out_eq', ← map_smul]
  simp [Finsupp.smul_single, MonoidAlgebra.smul_single]

theorem val_d {m : ℕ} (φ : (InhomogeneousCochainComplex₃ ι K S).X m) (γ : Fin (m + 1) → Γ) (h : 𝒢) :
    Fn.val (a := (Level.triv S K).scalarHeckeAction) (N := S) (((InhomogeneousCochainComplex₃ ι K S).d m (m + 1)).hom φ γ) h =
      Fn.val (a := (Level.triv S K).scalarHeckeAction) (N := S) (φ fun i => γ i.succ) ((ι (γ 0))⁻¹ * h) +
      ∑ j : Fin (m + 1), (-1 : S) ^ ((j : ℕ) + 1) *
        Fn.val (a := (Level.triv S K).scalarHeckeAction) (N := S) (φ (Fin.contractNth j (· * ·) γ)) h := by
  have e2 : (InhomogeneousCochainComplex₃ ι K S).d m (m + 1) = inhomogeneousCochains.d (coef (Level.triv S K).scalarHeckeAction S ι) m :=
    groupCohomology.inhomogeneousCochains.d_def _ _
  rw [e2]
  let ev : Fn (Level.triv S K).scalarHeckeAction S →+ S :=
    { toFun := fun f => Fn.val f h, map_zero' := rfl, map_add' := fun _ _ => rfl }
  show ev (inhomogeneousCochains.d (coef (Level.triv S K).scalarHeckeAction S ι) m |>.hom φ γ) = _
  rw [inhomogeneousCochains.d_hom_apply, map_add, map_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · rfl
  · exact val_smul _ _ _

theorem Xi_d {m : ℕ} (φ : (InhomogeneousCochainComplex₃ ι K S).X m) (x : (InhomogeneousChainComplex ι K R).X (m + 1)) :
    XiL (R := R) (m + 1) (((InhomogeneousCochainComplex₃ ι K S).d m (m + 1)).hom φ) x = XiL m φ (((InhomogeneousChainComplex ι K R).d (m + 1) m).hom x) := by
  have e1 : (InhomogeneousChainComplex ι K R).d (m + 1) m = groupHomology.inhomogeneousChains.d (Ach ι K R) m :=
    groupHomology.inhomogeneousChains.d_def _ _
  rw [e1]
  have key : XiL (R := R) (m + 1) (((InhomogeneousCochainComplex₃ ι K S).d m (m + 1)).hom φ) =
      (XiL (R := R) m φ) ∘ₗ (groupHomology.inhomogeneousChains.d (Ach ι K R) m).hom := by
    refine chains_hom_ext ι K fun γ y c => ?_
    rw [LinearMap.comp_apply]
    have e3 : XiL (R := R) (m + 1) (((InhomogeneousCochainComplex₃ ι K S).d m (m + 1)).hom φ) (Finsupp.single γ (MonoidAlgebra.single y c)) =
        c • Fn.val (a := (Level.triv S K).scalarHeckeAction) (N := S) (((InhomogeneousCochainComplex₃ ι K S).d m (m + 1)).hom φ γ) y.out :=
      Xi_single _ γ y c
    rw [e3, val_d]
    have e4 := groupHomology.inhomogeneousChains.d_single (A := Ach ι K R) m γ (MonoidAlgebra.single y c)
    have e5 : (Ach ι K R).ρ (γ 0)⁻¹ (MonoidAlgebra.single y c) =
        MonoidAlgebra.single (QuotientGroup.mk ((ι (γ 0))⁻¹ * y.out) : 𝒢 ⧸ K) c := by
      let _ : MulAction Γ (𝒢 ⧸ K) := MulAction.compHom _ ι
      have h5 : (γ 0)⁻¹ • y = (QuotientGroup.mk ((ι (γ 0))⁻¹ * y.out) : 𝒢 ⧸ K) := by
        show ι (γ 0)⁻¹ • y = _
        conv_lhs => rw [← QuotientGroup.out_eq' y]
        rw [map_inv]; rfl
      exact (Representation.ofMulAction_single _ _ _).trans (by rw [h5])
    have e4' : (groupHomology.inhomogeneousChains.d (Ach ι K R) m).hom (Finsupp.single γ (MonoidAlgebra.single y c)) =
        _ := e4
    rw [e4', map_add, map_sum, e5, smul_add, Finset.smul_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
    · refine Eq.trans ?_ (Xi_single (ι := ι) (R := R) φ _ _ c).symm
      rw [inv_mk]
    · refine Eq.trans ?_ ((map_smul _ _ _).trans (congrArg _ (Xi_single (ι := ι) (R := R) φ _ y c))).symm
      rw [smul_comm, Algebra.smul_def ((-1 : R) ^ ((j : ℕ) + 1)), map_pow, map_neg, map_one]
  exact LinearMap.congr_fun key x

variable {ι K} in
theorem val_mul {S : Type} [CommRing S] (f : Fn (Level.triv S K).scalarHeckeAction S) (g : 𝒢) (k : K) :
    Fn.val f (g * k) = Fn.val f g :=
  (f.2 k g).trans (one_mul _)

variable (S) in
def tau {m : ℕ} (φ : (InhomogeneousCochainComplex₃ ι K R).X m) : (InhomogeneousCochainComplex₃ ι K S).X m := fun γ =>
  ⟨fun g => algebraMap R S (Fn.val (a := (Level.triv R K).scalarHeckeAction) (N := R) (φ γ) g), fun k g => by
    show algebraMap R S (Fn.val (a := (Level.triv R K).scalarHeckeAction) (N := R) (φ γ) (g * k)) = ((1 : K →* Sˣ) k).val • _
    rw [val_mul (K := K) (φ γ) g k]
    exact (one_smul _ _).symm⟩

theorem Xi_tau {m : ℕ} (φ : (InhomogeneousCochainComplex₃ ι K R).X m) (x : (InhomogeneousChainComplex ι K R).X m) :
    XiL (R := R) m (tau ι K S φ) x = algebraMap R S (XiL (R := R) m φ x) := by
  have key : XiL (R := R) m (tau ι K S φ) = Algebra.linearMap R S ∘ₗ XiL (R := R) m φ := by
    refine chains_hom_ext ι K fun γ y c => ?_
    refine (Xi_single (ι := ι) (R := R) _ γ y c).trans ?_
    rw [LinearMap.comp_apply]
    refine Eq.trans ?_ (congrArg _ (Xi_single (ι := ι) (R := R) φ γ y c).symm)
    rw [Algebra.linearMap_apply, Algebra.smul_def, smul_eq_mul, map_mul]
    rfl
  exact LinearMap.congr_fun key x

theorem d_zero_iff {m : ℕ} (φ : (InhomogeneousCochainComplex₃ ι K S).X m) :
    ((InhomogeneousCochainComplex₃ ι K S).d m (m + 1)).hom φ = 0 ↔ ∀ y, XiL (R := R) m φ (((InhomogeneousChainComplex ι K R).d (m + 1) m).hom y) = 0 := by
  constructor
  · intro h y
    rw [← Xi_d, h, map_zero]; rfl
  · intro h
    refine Xi_inj ι K (R := R) (LinearMap.ext fun y => ?_)
    rw [Xi_d, h]; rfl

theorem d_tau {m : ℕ} {φ : (InhomogeneousCochainComplex₃ ι K R).X m} (h : ((InhomogeneousCochainComplex₃ ι K R).d m (m + 1)).hom φ = 0) :
    ((InhomogeneousCochainComplex₃ ι K S).d m (m + 1)).hom (tau ι K S φ) = 0 := by
  rw [d_zero_iff (R := R)]
  intro y
  rw [Xi_tau, (d_zero_iff (R := R) ι K φ).1 h y, map_zero]

theorem tau_add {m : ℕ} (a b : (InhomogeneousCochainComplex₃ ι K R).X m) : tau ι K S (a + b) = tau ι K S a + tau ι K S b := by
  funext γ
  refine Fn.ext (a := (Level.triv S K).scalarHeckeAction) (N := S) (f := tau ι K S (a + b) γ) (f' := (tau ι K S a + tau ι K S b) γ) fun g => ?_
  exact map_add (algebraMap R S) _ _

theorem tau_smul {m : ℕ} (o : R) (a : (InhomogeneousCochainComplex₃ ι K R).X m) : tau ι K S (o • a) = algebraMap R S o • tau ι K S a := by
  funext γ
  refine Fn.ext (a := (Level.triv S K).scalarHeckeAction) (N := S) (f := tau ι K S (o • a) γ)
    (f' := (algebraMap R S o • tau ι K S a) γ) fun g => ?_
  refine Eq.trans ?_ (val_smul (algebraMap R S o) (tau ι K S a γ) g).symm
  exact (congrArg (algebraMap R S) (val_smul o (a γ) g)).trans (map_mul _ _ _)

end UniformisedCompactification.UniversalCoefficientTorsion
end
end
section
open CategoryTheory ArithmeticGroupCohomology ModularityOverCMFields.FreeSubmodulesOverPid
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification.UniversalCoefficientTorsion

theorem fin_cyc {J : Type} {c : ComplexShape J} {R : Type} [CommRing R] (L : HomologicalComplex (ModuleCat R) c)
    (i j k : J) (hj : c.next i = j) (hk : c.prev i = k) [Module.Finite R (L.homology i)] :
    ∃ B : Submodule R (LinearMap.ker (L.d i j).hom),
      (∀ z : LinearMap.ker (L.d i j).hom, z ∈ B ↔ (z : L.X i) ∈ LinearMap.range (L.d k i).hom) ∧
      Module.Finite R (LinearMap.ker (L.d i j).hom ⧸ B) := by
  let e : L.cycles i →ₗ[R] LinearMap.ker (L.d i j).hom :=
    (L.iCycles i).hom.codRestrict _ fun z => d_iCycles_eq_zero L i j z
  have eb : Function.Bijective e := by
    refine ⟨fun a b h => iCycles_injective L i (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨z, hz⟩ := exists_cyc L i j hj x.1 x.2
    exact ⟨z, Subtype.ext hz⟩
  let E := LinearEquiv.ofBijective e eb
  let Lm := (L.homologyπ i).hom ∘ₗ E.symm.toLinearMap
  refine ⟨LinearMap.ker Lm, fun z => ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    show (L.homologyπ i).hom (E.symm z) = 0 ↔ _
    rw [pi_zero_iff L i k hk]
    have h1 : (L.iCycles i).hom (E.symm z) = z := congrArg Subtype.val (E.apply_symm_apply z)
    rw [h1]
    rfl
  · have hs : Function.Surjective Lm := (pi_surj L i).comp E.symm.surjective
    exact Module.Finite.equiv (Lm.quotKerEquivOfSurjective hs).symm

variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

variable (R) in
theorem inhomogeneousChains_free (m : ℕ) : Module.Free R ((InhomogeneousChainComplex ι K R).X m) := by
  have : Module.Free R (MonoidAlgebra R (𝒢 ⧸ K)) := Module.Free.of_equiv (MonoidAlgebra.coeffLinearEquiv R).symm
  show Module.Free R ((Fin m → Γ) →₀ MonoidAlgebra R (𝒢 ⧸ K))
  infer_instance

theorem exists_e (n : ℕ) (F : (InhomogeneousChainComplex ι K R).X n →ₗ[R] S) (hF : ∀ y, F (((InhomogeneousChainComplex ι K R).d (n + 1) n).hom y) = 0) :
    ∃ z : (InhomogeneousCochainComplex₃ ι K S).cycles n, XiL n (((InhomogeneousCochainComplex₃ ι K S).iCycles n).hom z) = F := by
  obtain ⟨φ, rfl⟩ := Xi_surj ι K F
  obtain ⟨z, hz⟩ := exists_cyc (InhomogeneousCochainComplex₃ ι K S) n (n + 1) (by simp) φ ((d_zero_iff ι K φ).2 hF)
  exact ⟨z, by rw [hz]⟩

theorem xi_d (n : ℕ) (z : (InhomogeneousCochainComplex₃ ι K S).cycles n) (y : (InhomogeneousChainComplex ι K R).X (n + 1)) :
    XiL (R := R) n (((InhomogeneousCochainComplex₃ ι K S).iCycles n).hom z) (((InhomogeneousChainComplex ι K R).d (n + 1) n).hom y) = 0 :=
  (d_zero_iff ι K _).1 (d_iCycles_eq_zero _ n (n + 1) z) y

theorem pi0 (n j : ℕ) (hj : (ComplexShape.down ℕ).next n = j) (z : (InhomogeneousCochainComplex₃ ι K S).cycles n) :
    ((InhomogeneousCochainComplex₃ ι K S).homologyπ n).hom z = 0 ↔ ∃ h : (InhomogeneousChainComplex ι K R).X j →ₗ[R] S,
      ∀ x, XiL (R := R) n (((InhomogeneousCochainComplex₃ ι K S).iCycles n).hom z) x = h (((InhomogeneousChainComplex ι K R).d n j).hom x) := by
  cases n with
  | zero =>
    have hj0 : j = 0 := by simpa using hj.symm
    subst hj0
    rw [pi_zero_iff (InhomogeneousCochainComplex₃ ι K S) 0 0 (by simp) z]
    have e1 : (InhomogeneousCochainComplex₃ ι K S).d 0 0 = 0 := (InhomogeneousCochainComplex₃ ι K S).shape _ _ (by simp)
    have e2 : (InhomogeneousChainComplex ι K R).d 0 0 = 0 := (InhomogeneousChainComplex ι K R).shape _ _ (by simp)
    rw [e1, e2]
    constructor
    · rintro ⟨y, hy⟩
      have h0 : ((InhomogeneousCochainComplex₃ ι K S).iCycles 0).hom z = 0 := hy.symm
      exact ⟨0, fun x => by rw [h0, map_zero]; rfl⟩
    · rintro ⟨h, hh⟩
      refine ⟨0, (Xi_inj ι K (R := R) (LinearMap.ext fun x => ?_)).symm⟩
      rw [hh]
      exact map_zero h
  | succ k =>
    have hjk : j = k := by simpa using hj.symm
    subst hjk
    rw [pi_zero_iff (InhomogeneousCochainComplex₃ ι K S) (j + 1) j (by simp) z]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨XiL j y, fun x => by rw [← hy, Xi_d]⟩
    · rintro ⟨h, hh⟩
      obtain ⟨y, rfl⟩ := Xi_surj ι K h
      refine ⟨y, sub_eq_zero.1 (Xi_inj ι K (R := R) (LinearMap.ext fun x => ?_))⟩
      rw [map_sub, LinearMap.sub_apply, Xi_d, hh, sub_self]
      rfl

theorem hom0 [IsDomain R] [IsPrincipalIdealRing R] (n j : ℕ) (hj : (ComplexShape.down ℕ).next n = j)
    (hfin : ∀ r ≤ n, Module.Finite R ((InhomogeneousChainComplex ι K R).homology r)) :
    ∃ (Cm : Type) (_ : AddCommGroup Cm) (_ : Module R Cm) (_ : Module.Free R Cm) (d0 : (InhomogeneousChainComplex ι K R).X j →ₗ[R] Cm)
      (B0 : Submodule R (LinearMap.ker d0)), (∀ x, d0 (((InhomogeneousChainComplex ι K R).d n j).hom x) = 0) ∧
      (∀ z : LinearMap.ker d0, z ∈ B0 ↔ (z : (InhomogeneousChainComplex ι K R).X j) ∈ LinearMap.range ((InhomogeneousChainComplex ι K R).d n j).hom) ∧
      Module.Finite R (LinearMap.ker d0 ⧸ B0) := by
  cases n with
  | zero =>
    have hj0 : j = 0 := by simpa using hj.symm
    subst hj0
    have e2 : (InhomogeneousChainComplex ι K R).d 0 0 = 0 := (InhomogeneousChainComplex ι K R).shape _ _ (by simp)
    have : Subsingleton (LinearMap.ker (LinearMap.id : (InhomogeneousChainComplex ι K R).X 0 →ₗ[R] (InhomogeneousChainComplex ι K R).X 0)) :=
      ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    refine ⟨(InhomogeneousChainComplex ι K R).X 0, inferInstance, inferInstance, inhomogeneousChains_free ι K R 0, LinearMap.id, ⊥, fun x => ?_, fun z => ?_, ?_⟩
    · rw [e2]; rfl
    · rw [Subsingleton.elim z 0]
      exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
    · exact Module.Finite.of_surjective (M := LinearMap.ker (LinearMap.id : (InhomogeneousChainComplex ι K R).X 0 →ₗ[R] (InhomogeneousChainComplex ι K R).X 0))
        (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  | succ k =>
    have hjk : j = k := by simpa using hj.symm
    subst hjk
    have := hfin j (by omega)
    obtain ⟨B, hB, fB⟩ := fin_cyc (InhomogeneousChainComplex ι K R) j _ (j + 1) rfl (by simp)
    exact ⟨_, inferInstance, inferInstance, inhomogeneousChains_free ι K R _, _, B,
      fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((InhomogeneousChainComplex ι K R).d_comp_d (j + 1) j _)) x, hB, fB⟩

end UniformisedCompactification.UniversalCoefficientTorsion
end
end
section
open CategoryTheory ArithmeticGroupCohomology ModularityOverCMFields.FreeSubmodulesOverPid
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification.UniversalCoefficientTorsion
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢)
variable {R : Type} [CommRing R]

variable (S : Type) [CommRing S] [Algebra R S]

def cocyclesCoefficientChange (n : ℕ) (z : (InhomogeneousCochainComplex₃ ι K R).cycles n) : (InhomogeneousCochainComplex₃ ι K S).cycles n :=
  (InhomogeneousCochainComplex₃ ι K S).cyclesMk (tau ι K S (((InhomogeneousCochainComplex₃ ι K R).iCycles n).hom z)) (n + 1) (by simp)
    (d_tau ι K (d_iCycles_eq_zero _ n (n + 1) z))

theorem iCycles_cocyclesCoefficientChange (n : ℕ) (z : (InhomogeneousCochainComplex₃ ι K R).cycles n) :
    ((InhomogeneousCochainComplex₃ ι K S).iCycles n).hom (cocyclesCoefficientChange ι K S n z) = tau ι K S (((InhomogeneousCochainComplex₃ ι K R).iCycles n).hom z) :=
  (InhomogeneousCochainComplex₃ ι K S).i_cyclesMk _ _ _ _

def ttM (n : ℕ) : (InhomogeneousCochainComplex₃ ι K R).cycles n →+ (InhomogeneousCochainComplex₃ ι K S).cycles n :=
  AddMonoidHom.mk' (cocyclesCoefficientChange ι K S n) fun a b => iCycles_injective _ n (by
    rw [map_add, iCycles_cocyclesCoefficientChange, iCycles_cocyclesCoefficientChange, iCycles_cocyclesCoefficientChange, map_add, tau_add])

variable {S}

def frame [IsDomain R] [IsPrincipalIdealRing R] {Q : Type} [Field Q] [Algebra R Q]
    (hinj : Function.Injective (algebraMap R Q)) (n j : ℕ) (hj : (ComplexShape.down ℕ).next n = j)
    (hfin : ∀ r ≤ n, Module.Finite R ((InhomogeneousChainComplex ι K R).homology r)) :
    Frame R Q ((InhomogeneousChainComplex ι K R).X j) ((InhomogeneousChainComplex ι K R).X n) ((InhomogeneousChainComplex ι K R).X (n + 1)) ((InhomogeneousCochainComplex₃ ι K R).cycles n) ((InhomogeneousCochainComplex₃ ι K R).homology n)
      ((InhomogeneousCochainComplex₃ ι K Q).cycles n) ((InhomogeneousCochainComplex₃ ι K Q).homology n) where
  d1 := ((InhomogeneousChainComplex ι K R).d n j).hom
  d2 := ((InhomogeneousChainComplex ι K R).d (n + 1) n).hom
  pr := ((InhomogeneousCochainComplex₃ ι K R).homologyπ n).hom
  pc := ((InhomogeneousCochainComplex₃ ι K Q).homologyπ n).hom
  xr := XiL n ∘ₗ ((InhomogeneousCochainComplex₃ ι K R).iCycles n).hom
  xc := XiL n ∘ₗ ((InhomogeneousCochainComplex₃ ι K Q).iCycles n).hom
  tt := ttM ι K Q n
  inj := hinj
  projSurjective₂ := pi_surj _ n
  pc_surjective₂ := pi_surj _ n
  tt_s o z := iCycles_injective _ n (by
    show ((InhomogeneousCochainComplex₃ ι K Q).iCycles n).hom (cocyclesCoefficientChange ι K Q n (o • z)) = ((InhomogeneousCochainComplex₃ ι K Q).iCycles n).hom (algebraMap R Q o • cocyclesCoefficientChange ι K Q n z)
    rw [map_smul, iCycles_cocyclesCoefficientChange, iCycles_cocyclesCoefficientChange, map_smul, tau_smul])
  tt_x z x := by
    show XiL n (((InhomogeneousCochainComplex₃ ι K Q).iCycles n).hom (cocyclesCoefficientChange ι K Q n z)) x = _
    rw [iCycles_cocyclesCoefficientChange]
    exact Xi_tau ι K _ x
  exists_xr_eq_of_vanishing F hF := exists_e ι K n F hF
  xr_d2_eq_zero z y := xi_d ι K n z y
  xc_d2_eq_zero z y := xi_d ι K n z y
  pr0 z := pi0 ι K n j hj z
  pc0 z := pi0 ι K n j hj z
  cA := by
    obtain ⟨Cm, _, _, _, d0, B0, h01, hB0, f0⟩ := hom0 ι K n j hj hfin
    have := hfin n le_rfl
    obtain ⟨B1, hB1, f1⟩ := fin_cyc (InhomogeneousChainComplex ι K R) n j (n + 1) hj (by simp)
    have := inhomogeneousChains_free ι K R j
    exact cocycles_fg_modulo_coboundaries _ _ _ h01 (fun y => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((InhomogeneousChainComplex ι K R).d_comp_d (n + 1) n j)) y)
      B1 hB1 B0 hB0
  cB := by
    obtain ⟨Cm, _, _, _, d0, B0, h01, hB0, f0⟩ := hom0 ι K n j hj hfin
    have := inhomogeneousChains_free ι K R j
    exact exists_ne_zero_annihilating_ext_one _ _ h01 B0 hB0
  cD := by
    have := hfin n le_rfl
    obtain ⟨B1, hB1, f1⟩ := fin_cyc (InhomogeneousChainComplex ι K R) n j (n + 1) hj (by simp)
    have := inhomogeneousChains_free ι K R j
    exact decompK _ _ (fun y => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((InhomogeneousChainComplex ι K R).d_comp_d (n + 1) n j)) y) B1 hB1
  cF F hF := by
    have := inhomogeneousChains_free ι K R j
    exact factor_inj _ (baer_field_of_injective_algebraMap hinj) F hF

theorem universalCoefficientsDvr_holds : ArithmeticGroupCohomology.UniversalCoefficientsDvr := by
  intro l _ E Γ 𝒢 _ _ ι K n τ fd hτ hfin
  have := TameTaylorWilesSystems.UnitaryDatumConstruction₂.isPrincipalIdealRing_integers₂ E fd
  letI : Algebra (LocalLiftingRing.OE E) ℂ := τ.toAlgebra
  obtain ⟨hF, Φ, h1, h2, h3, h4, h5⟩ := (frame ι K (Q := ℂ) hτ n _ rfl fun r hr => hfin r (by omega)).main
  refine ⟨hF, Φ, h2, h3, h4, h5, fun z => ⟨ttM ι K ℂ n z, h1 z, fun γ g => ?_⟩⟩
  have e := congrFun (iCycles_cocyclesCoefficientChange ι K ℂ n z) γ
  exact congrArg (fun f : Fn (Level.triv ℂ K).scalarHeckeAction ℂ => Fn.val f g) e

end UniformisedCompactification.UniversalCoefficientTorsion
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification.GroupCohomologyBaseChange
open ArithmeticGroupCohomology ArithmeticGroupCohomology.CupProductInjectivity₂
variable {k k' k'' G : Type} [CommRing k] [CommRing k'] [CommRing k''] [Group G]
variable {M : Rep k G} {M' : Rep k' G} {M'' : Rep k'' G}

def Eqv (M : Rep k G) (M' : Rep k' G) (c : M.V →+ M'.V) : Prop := ∀ g v, c (M.ρ g v) = M'.ρ g (c v)

theorem neg_one_pow_smul_eq_int_smul (M : Rep k G) (m : ℕ) (v : M.V) : (-1 : k) ^ m • v = (-1 : ℤ) ^ m • v := by
  rcases Nat.even_or_odd m with h | h
  · simp [h.neg_one_pow]
  · simp [h.neg_one_pow]

theorem d_comp {c : M.V →+ M'.V} (hc : Eqv M M' c) (n : ℕ) (z : (Fin n → G) → M.V) :
    (inhomogeneousCochains.d M' n).hom (fun γ => c (z γ)) =
      fun γ => c ((inhomogeneousCochains.d M n).hom z γ) := by
  funext γ
  have hc' : ∀ g v, c (M.ρ g v) = M'.ρ g (c v) := hc
  simp only [inhomogeneousCochains.d_hom_apply, map_add, map_sum, hc', neg_one_pow_smul_eq_int_smul, map_zsmul]

theorem i_inj (M : Rep k G) (n : ℕ) : Function.Injective (iCocycles M n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem d_comp_iCocycles_eq_zero {c : M.V →+ M'.V} (hc : Eqv M M' c) (n : ℕ) (z : cocycles M n) :
    inhomogeneousCochains.d M' n (fun γ => c ((iCocycles M n z : (Fin n → G) → M.V) γ)) = 0 := by
  have h := d_comp hc n (iCocycles M n z : (Fin n → G) → M.V)
  have h2 : (inhomogeneousCochains.d M n).hom (iCocycles M n z : (Fin n → G) → M.V) = 0 := d_cocycle M n z
  refine h.trans ?_
  rw [h2]
  funext γ
  exact map_zero c

def inducedOnCocycles {c : M.V →+ M'.V} (hc : Eqv M M' c) (n : ℕ) (z : cocycles M n) : cocycles M' n :=
  cocyclesMk (A := M') (fun γ => c ((iCocycles M n z : (Fin n → G) → M.V) γ)) (d_comp_iCocycles_eq_zero hc n z)

theorem iCocycles_cocF {c : M.V →+ M'.V} (hc : Eqv M M' c) (n : ℕ) (z : cocycles M n) :
    (iCocycles M' n (inducedOnCocycles hc n z) : (Fin n → G) → M'.V) = fun γ => c ((iCocycles M n z : (Fin n → G) → M.V) γ) :=
  iCocycles_mk _ (d_comp_iCocycles_eq_zero hc n z)

def cocycleAddHom {c : M.V →+ M'.V} (hc : Eqv M M' c) (n : ℕ) : cocycles M n →+ cocycles M' n :=
  AddMonoidHom.mk' (inducedOnCocycles hc n) fun a b => i_inj M' n (by
    rw [map_add, iCocycles_cocF, iCocycles_cocF, iCocycles_cocF, map_add]
    funext γ
    exact map_add c _ _)

theorem i_cocycleAddHom {c : M.V →+ M'.V} (hc : Eqv M M' c) (n : ℕ) (z : cocycles M n) :
    (iCocycles M' n (cocycleAddHom hc n z) : (Fin n → G) → M'.V) = fun γ => c ((iCocycles M n z : (Fin n → G) → M.V) γ) :=
  iCocycles_cocF hc n z

theorem cob_comp {c : M.V →+ M'.V} (hc : Eqv M M' c) (n : ℕ) (f : (Fin n → G) → M.V) (h : IsCob M n f) :
    IsCob M' n (fun γ => c (f γ)) := by
  cases n with
  | zero =>
    have : f = 0 := h
    subst this
    show _ = _
    funext γ
    simp
  | succ n =>
    obtain ⟨y, rfl⟩ := h
    exact ⟨fun γ => c (y γ), d_comp hc _ y⟩

def cm {c : M.V →+ M'.V} (hc : Eqv M M' c) (n : ℕ) : groupCohomology M n →+ groupCohomology M' n :=
  (AddMonoidHom.liftOfSurjective (π M n).hom.toAddMonoidHom (pi_surj M n))
    ⟨(π M' n).hom.toAddMonoidHom.comp (cocycleAddHom hc n), fun z hz => by
      have h0 : π M n z = 0 := hz
      have h1 := (pi_zero_iff M n z).1 h0
      have h2 := cob_comp hc n _ h1
      rw [← i_cocycleAddHom hc n z] at h2
      exact (pi_zero_iff M' n _).2 h2⟩

theorem cm_pi {c : M.V →+ M'.V} (hc : Eqv M M' c) (n : ℕ) (z : cocycles M n) :
    cm hc n (π M n z) = π M' n (cocycleAddHom hc n z) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z

theorem cm_eq {c : M.V →+ M'.V} (hc : Eqv M M' c) (n : ℕ) (z : cocycles M n) (z' : cocycles M' n)
    (h : ∀ γ, (iCocycles M' n z' : (Fin n → G) → M'.V) γ = c ((iCocycles M n z : (Fin n → G) → M.V) γ)) :
    cm hc n (π M n z) = π M' n z' := by
  rw [cm_pi]
  congr 1
  apply i_inj
  rw [i_cocycleAddHom]
  exact (funext h).symm

theorem cm_comp {c : M.V →+ M'.V} {c' : M'.V →+ M''.V} (hc : Eqv M M' c) (hc' : Eqv M' M'' c') (n : ℕ)
    (h : Eqv M M'' (c'.comp c)) (x : groupCohomology M n) : cm hc' n (cm hc n x) = cm h n x := by
  obtain ⟨z, rfl⟩ := pi_surj M n x
  rw [cm_pi, cm_pi, cm_pi]
  congr 1
  apply i_inj
  rw [i_cocycleAddHom, i_cocycleAddHom, i_cocycleAddHom]
  rfl

theorem cm_id {c : M.V →+ M.V} (hc : Eqv M M c) (h : ∀ v, c v = v) (n : ℕ) (x : groupCohomology M n) :
    cm hc n x = x := by
  obtain ⟨z, rfl⟩ := pi_surj M n x
  rw [cm_pi]
  congr 1
  apply i_inj
  rw [i_cocycleAddHom]
  funext γ
  exact h _

theorem cm_sum {J : Type} (s : Finset J) {c : J → (M.V →+ M'.V)} (hc : ∀ j, Eqv M M' (c j))
    {c' : M.V →+ M'.V} (hc' : Eqv M M' c') (h : ∀ v, c' v = ∑ j ∈ s, c j v) (n : ℕ) (x : groupCohomology M n) :
    cm hc' n x = ∑ j ∈ s, cm (hc j) n x := by
  obtain ⟨z, rfl⟩ := pi_surj M n x
  simp only [cm_pi]
  rw [← map_sum]
  congr 1
  apply i_inj
  rw [map_sum, i_cocycleAddHom]
  funext γ
  rw [h, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [i_cocycleAddHom]

theorem cm_smul {c : M.V →+ M'.V} (hc : Eqv M M' c) (n : ℕ) (t : k) (t' : k') (h : ∀ v, c (t • v) = t' • c v)
    (x : groupCohomology M n) : cm hc n (t • x) = t' • cm hc n x := by
  obtain ⟨z, rfl⟩ := pi_surj M n x
  rw [← map_smul, cm_pi, cm_pi, ← map_smul]
  congr 1
  apply i_inj
  rw [map_smul (ConcreteCategory.hom (iCocycles M' n)), i_cocycleAddHom, i_cocycleAddHom, map_smul (ConcreteCategory.hom (iCocycles M n))]
  funext γ
  exact h _

theorem cm_congr {c c' : M.V →+ M'.V} (hc : Eqv M M' c) (hc' : Eqv M M' c') (h : ∀ v, c v = c' v) (n : ℕ)
    (x : groupCohomology M n) : cm hc n x = cm hc' n x := by
  obtain ⟨z, rfl⟩ := pi_surj M n x
  rw [cm_pi, cm_pi]
  congr 1
  apply i_inj
  rw [i_cocycleAddHom, i_cocycleAddHom]
  funext γ
  exact h _

theorem cm_lin {c c' : M.V →+ M'.V} (hc : Eqv M M' c) (hc' : Eqv M M' c') (t : k') (h : ∀ v, c' v = t • c v)
    (n : ℕ) (x : groupCohomology M n) : cm hc' n x = t • cm hc n x := by
  obtain ⟨z, rfl⟩ := pi_surj M n x
  rw [cm_pi, cm_pi, ← map_smul]
  congr 1
  apply i_inj
  rw [map_smul (ConcreteCategory.hom (iCocycles M' n)), i_cocycleAddHom, i_cocycleAddHom]
  funext γ
  exact h _

theorem cm_nsmul {c : M.V →+ M.V} (hc : Eqv M M c) (m : ℕ) (h : ∀ v, c v = m • v) (n : ℕ)
    (x : groupCohomology M n) : cm hc n x = m • x := by
  obtain ⟨z, rfl⟩ := pi_surj M n x
  rw [cm_pi, ← map_nsmul]
  congr 1
  apply i_inj
  rw [map_nsmul (ConcreteCategory.hom (iCocycles M n)), i_cocycleAddHom]
  funext γ
  exact h _

theorem eqv_comp {c : M.V →+ M'.V} {c' : M'.V →+ M''.V} (hc : Eqv M M' c) (hc' : Eqv M' M'' c') :
    Eqv M M'' (c'.comp c) := fun g v => by
  show c' (c _) = _
  rw [hc, hc']
  rfl

end UniformisedCompactification.GroupCohomologyBaseChange
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification.GroupCohomologyBaseChange
open ArithmeticGroupCohomology ArithmeticGroupCohomology.CupProductInjectivity₂
variable {S T R Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing R] [Group Γ] [Group 𝒢]
variable {L : Level S 𝒢} (a : L.Act T) {K' : Subgroup 𝒢}
variable {N M : Type} [AddCommGroup N] [Module S N] [AddCommGroup M] [Module R M]

def Triv (L : Level S 𝒢) (K' : Subgroup 𝒢) : Prop := ∀ k ∈ K', ∃ hk : k ∈ L.K, L.χ ⟨k, hk⟩ = 1

theorem triv_self (R : Type) [CommRing R] (K' : Subgroup 𝒢) : Triv (Level.triv R K') K' := fun _ hk => ⟨hk, rfl⟩

theorem triv_val (f : Fn (Level.triv R K').scalarHeckeAction M) (g : 𝒢) {k : 𝒢} (hk : k ∈ K') : f.val (g * k) = f.val g := by
  have h : f.val (g * k) = ((Level.triv R K').χ ⟨k, hk⟩).val • f.val g := f.2 ⟨k, hk⟩ g
  rw [h]
  show ((1 : Rˣ) : R) • f.val g = f.val g
  simp

def restrictFunctions (hT : Triv L K') (c : N →+ M) : Fn a N →+ Fn (Level.triv R K').scalarHeckeAction M :=
  AddMonoidHom.mk' (fun f => ⟨fun g => c (f.val g), fun k g => by
    obtain ⟨hk, e⟩ := hT k.1 k.2
    have h1 : f.val (g * k.1) = (L.χ ⟨k.1, hk⟩).val • f.val g := f.2 ⟨k.1, hk⟩ g
    show c (f.val (g * k.1)) = ((1 : Rˣ) : R) • c (f.val g)
    rw [h1, e]
    simp⟩) fun f f' => Fn.ext fun g => map_add c (f.val g) (f'.val g)

theorem restrictFunctions_val (hT : Triv L K') (c : N →+ M) (f : Fn a N) (g : 𝒢) :
    (restrictFunctions (R := R) a hT c f).val g = c (f.val g) := rfl

variable (hle : K' ≤ L.K) [Fintype (L.K ⧸ K'.subgroupOf L.K)]

def averageSummand (f : Fn (Level.triv R K').scalarHeckeAction M) (e : M →+ N) (g : 𝒢) (x : L.K) : N :=
  (L.χ x)⁻¹.val • e (f.val (g * x.1))

omit [Fintype (L.K ⧸ K'.subgroupOf L.K)] in
theorem averageSummand_out (hT : Triv L K') (f : Fn (Level.triv R K').scalarHeckeAction M) (e : M →+ N) (g : 𝒢) (x : L.K) :
    averageSummand f e g (QuotientGroup.mk (s := K'.subgroupOf L.K) x).out = averageSummand f e g x := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (K'.subgroupOf L.K) x
  rw [hh]
  have hmem : (h : L.K).1 ∈ K' := h.2
  obtain ⟨hk, e1⟩ := hT _ hmem
  have e2 : L.χ (h : L.K) = 1 := e1
  unfold averageSummand
  rw [map_mul, e2, mul_one]
  congr 2
  show f.val (g * (x.1 * (h : L.K).1)) = f.val (g * x.1)
  rw [← mul_assoc, triv_val _ _ hmem]

omit [Fintype (L.K ⧸ K'.subgroupOf L.K)] in
theorem averageSummand_mul (hT : Triv L K') (f : Fn (Level.triv R K').scalarHeckeAction M) (e : M →+ N) (g : 𝒢) (k : L.K)
    (q : L.K ⧸ K'.subgroupOf L.K) :
    averageSummand f e (g * k.1) q.out = (L.χ k).val • averageSummand f e g (k • q).out := by
  have hq : (k • q : L.K ⧸ K'.subgroupOf L.K) = QuotientGroup.mk (k * q.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [hq, averageSummand_out hT]
  unfold averageSummand
  rw [map_mul, mul_inv, Units.val_mul, smul_smul, ← mul_assoc, Units.mul_inv, one_mul]
  congr 2
  show f.val (g * k.1 * q.out.1) = f.val (g * (k.1 * q.out.1))
  rw [mul_assoc]

def averageFunctions (hT : Triv L K') (e : M →+ N) : Fn (Level.triv R K').scalarHeckeAction M →+ Fn a N :=
  AddMonoidHom.mk' (fun f => ⟨fun g => ∑ q : L.K ⧸ K'.subgroupOf L.K, averageSummand f e g q.out, fun k g => by
    show ∑ q : L.K ⧸ K'.subgroupOf L.K, averageSummand f e (g * k.1) q.out =
      (L.χ k).val • ∑ q : L.K ⧸ K'.subgroupOf L.K, averageSummand f e g q.out
    calc ∑ q : L.K ⧸ K'.subgroupOf L.K, averageSummand f e (g * k.1) q.out
        = ∑ q : L.K ⧸ K'.subgroupOf L.K, (L.χ k).val • averageSummand f e g (k • q).out :=
          Finset.sum_congr rfl fun q _ => averageSummand_mul hT f e g k q
      _ = (L.χ k).val • ∑ q : L.K ⧸ K'.subgroupOf L.K, averageSummand f e g (k • q).out := Finset.smul_sum.symm
      _ = _ := by
          congr 1
          exact Equiv.sum_comp (MulAction.toPerm k) (fun q : L.K ⧸ K'.subgroupOf L.K => averageSummand f e g q.out)⟩)
    fun f f' => Fn.ext fun g => by
      show ∑ q : L.K ⧸ K'.subgroupOf L.K, averageSummand (f + f') e g q.out =
        ∑ q : L.K ⧸ K'.subgroupOf L.K, averageSummand f e g q.out + ∑ q : L.K ⧸ K'.subgroupOf L.K, averageSummand f' e g q.out
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold averageSummand
      rw [← smul_add, ← map_add]
      rfl

theorem averageFunctions_val (hT : Triv L K') (e : M →+ N) (f : Fn (Level.triv R K').scalarHeckeAction M) (g : 𝒢) :
    (averageFunctions a hT e f).val g = ∑ q : L.K ⧸ K'.subgroupOf L.K, (L.χ q.out)⁻¹.val • e (f.val (g * q.out.1)) := rfl

variable (ι : Γ →* 𝒢)

omit [Fintype (L.K ⧸ K'.subgroupOf L.K)] in
theorem eqv_res (hT : Triv L K') (c : N →+ M) :
    Eqv (coef a N ι) (coef (Level.triv R K').scalarHeckeAction M ι) (restrictFunctions a hT c) := fun _ _ => Fn.ext (a := (Level.triv R K').scalarHeckeAction) (N := M) fun _ => rfl

theorem eqv_avg (hT : Triv L K') (e : M →+ N) :
    Eqv (coef (Level.triv R K').scalarHeckeAction M ι) (coef a N ι) (averageFunctions a hT e) := fun γ (f : Fn (Level.triv R K').scalarHeckeAction M) => Fn.ext (a := a) (N := N) fun g => by
  show ∑ q : L.K ⧸ K'.subgroupOf L.K, (L.χ q.out)⁻¹.val • e (f.val ((ι γ)⁻¹ * (g * q.out.1))) =
    ∑ q : L.K ⧸ K'.subgroupOf L.K, (L.χ q.out)⁻¹.val • e (f.val ((ι γ)⁻¹ * g * q.out.1))
  simp only [mul_assoc]

def restrictCohomology (hT : Triv L K') (c : N →+ M) (n : ℕ) : coh a N ι n →+ coh (Level.triv R K').scalarHeckeAction M ι n :=
  cm (eqv_res a ι hT c) n

def averageCohomology (hT : Triv L K') (e : M →+ N) (n : ℕ) : coh (Level.triv R K').scalarHeckeAction M ι n →+ coh a N ι n :=
  cm (eqv_avg a ι hT e) n

theorem alg_val (s : S) (f : Fn a N) (g : 𝒢) : (algebraMap S T s • f).val g = s • f.val g := by
  rw [algebraMap_smul]
  rfl

theorem restrictCohomology_smul (hT : Triv L K') (c : N →+ M) (s : S) (r : R) (h : ∀ v, c (s • v) = r • c v) (n : ℕ)
    (x : coh a N ι n) : restrictCohomology (R := R) a ι hT c n (algebraMap S T s • x) = r • restrictCohomology a ι hT c n x :=
  cm_smul _ n _ _ (fun f => Fn.ext fun g => by
    refine ((congrArg c (alg_val a s f g))).trans ((h _).trans ?_)
    exact (alg_val (Level.triv R K').scalarHeckeAction r (restrictFunctions a hT c f) g).symm) x

theorem averageCohomology_smul (hT : Triv L K') (e : M →+ N) (s : S) (r : R) (h : ∀ v, e (r • v) = s • e v) (n : ℕ)
    (x : coh (Level.triv R K').scalarHeckeAction M ι n) :
    averageCohomology a ι hT e n (r • x) = algebraMap S T s • averageCohomology a ι hT e n x :=
  cm_smul _ n _ _ (fun f => Fn.ext fun g => by
    refine Eq.trans ?_ (alg_val a s (averageFunctions a hT e f) g).symm
    show ∑ q : L.K ⧸ K'.subgroupOf L.K, (L.χ q.out)⁻¹.val • e ((r • f).val (g * q.out.1)) =
      s • ∑ q : L.K ⧸ K'.subgroupOf L.K, (L.χ q.out)⁻¹.val • e (f.val (g * q.out.1))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_comm, ← h]
    congr 2
    exact alg_val (Level.triv R K').scalarHeckeAction r f _) x

theorem sum_avg_val {J : Type} (s : Finset J) (hT : Triv L K') (e : J → (M →+ N)) (c : J → (N →+ M))
    (h : ∀ v, ∑ j ∈ s, e j (c j v) = v) (f : Fn a N) (g : 𝒢) :
    ∑ j ∈ s, (averageFunctions a hT (e j) (restrictFunctions (R := R) a hT (c j) f)).val g =
      Fintype.card (L.K ⧸ K'.subgroupOf L.K) • f.val g := by
  have h1 : ∀ j, (averageFunctions a hT (e j) (restrictFunctions (R := R) a hT (c j) f)).val g =
      ∑ q : L.K ⧸ K'.subgroupOf L.K, (L.χ q.out)⁻¹.val • e j (c j (f.val (g * q.out.1))) := fun j => rfl
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ q : L.K ⧸ K'.subgroupOf L.K,
      ∑ j ∈ s, (L.χ q.out)⁻¹.val • e j (c j (f.val (g * q.out.1))) = f.val g := fun q => by
    rw [← Finset.smul_sum, h]
    have h3 : f.val (g * q.out.1) = (L.χ q.out).val • f.val g := f.2 q.out g
    rw [h3, smul_smul, Units.inv_mul, one_smul]
  simp only [h2]
  simp

theorem sum_avg_res {J : Type} (s : Finset J) (hT : Triv L K') (e : J → (M →+ N)) (c : J → (N →+ M))
    (h : ∀ v, ∑ j ∈ s, e j (c j v) = v) (n : ℕ) (x : coh a N ι n) :
    ∑ j ∈ s, averageCohomology a ι hT (e j) n (restrictCohomology (R := R) a ι hT (c j) n x) =
      Fintype.card (L.K ⧸ K'.subgroupOf L.K) • x := by
  have hE := fun j => eqv_comp (eqv_res (R := R) a ι hT (c j)) (eqv_avg a ι hT (e j))
  have h1 : ∀ j, averageCohomology a ι hT (e j) n (restrictCohomology (R := R) a ι hT (c j) n x) = cm (hE j) n x := fun j =>
    cm_comp _ _ n _ x
  simp only [h1]
  have hc : Eqv (coef a N ι) (coef a N ι)
      (Fintype.card (L.K ⧸ K'.subgroupOf L.K) • AddMonoidHom.id (Fn a N)) := fun γ v =>
    (map_nsmul ((coef a N ι).ρ γ) _ v).symm
  rw [← cm_sum s hE hc (fun (v : Fn a N) => ?_) n x]
  · exact cm_nsmul hc _ (fun v => rfl) n x
  · refine Fn.ext (a := a) (N := N) fun g => ?_
    have h3 := sum_avg_val (R := R) a s hT e c h v g
    refine Eq.trans ?_ (Eq.trans h3.symm ?_)
    · rfl
    · exact (map_sum (StratumEmbeddingCup.evalAt a N g) (fun j => averageFunctions a hT (e j) (restrictFunctions (R := R) a hT (c j) v)) s).symm

end UniformisedCompactification.GroupCohomologyBaseChange
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification.GroupCohomologyBaseChange
open ArithmeticGroupCohomology ArithmeticGroupCohomology.CupProductInjectivity₂ ArithmeticGroupCohomology.StratumEmbeddingCup ArithmeticGroupCohomology.FiniteLengthDevissage ArithmeticGroupCohomology.HochschildSerrePairMaps
section abstract
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem fin_mid (μ : ℕ) (q : A →+ B) (δ : B →+ C) (h0 : ∀ a, q (μ • a) = 0)
    (h2 : ∀ b, δ b = 0 → ∃ a, q a = b) (h3 : ∀ b, μ • δ b = 0) (s : Set A) (hs : s.Finite)
    (hA : ∀ a, ∃ a' ∈ s, ∃ a'', a = a' + μ • a'') (hC : Set.Finite {c : C | μ • c = 0}) : Finite B := by
  have hk : Set.Finite {b : B | δ b = 0} := (hs.image q).subset fun b hb => by
    obtain ⟨a, rfl⟩ := h2 b hb
    obtain ⟨a', ha', a'', rfl⟩ := hA a
    exact ⟨a', ha', by rw [map_add, h0, add_zero]⟩
  have hr : (Set.range δ).Finite := hC.subset (by rintro _ ⟨b, rfl⟩; exact h3 b)
  have hu := hr.preimage' (f := δ) (fun c hc => by
    obtain ⟨b, rfl⟩ := hc
    refine (hk.image (b + ·)).subset fun x hx => ?_
    refine ⟨x - b, ?_, by simp⟩
    have : δ x = δ b := hx
    show δ (x - b) = 0
    rw [map_sub, this, sub_self])
  rw [Set.preimage_range] at hu
  exact Set.finite_univ_iff.1 hu

variable {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]

theorem fin_killed [Module.Finite R X] (m : R) (hR : Finite (R ⧸ Ideal.span {m})) (h : ∀ x : X, m • x = 0) :
    Finite X := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R X
  let g : (Fin r → R ⧸ Ideal.span {m}) → X := fun u => f fun i => Quotient.out (u i)
  refine Finite.of_surjective g fun x => ?_
  obtain ⟨v, rfl⟩ := hf x
  refine ⟨fun i => Ideal.Quotient.mk _ (v i), ?_⟩
  have hw : ∀ i, Quotient.out (Ideal.Quotient.mk (Ideal.span {m}) (v i)) - v i ∈ Ideal.span {m} := fun i =>
    Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _)
  have h0 : f (fun i => Quotient.out (Ideal.Quotient.mk (Ideal.span {m}) (v i)) - v i) = 0 := by
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hw i)
    rw [hc, mul_comm, mul_smul, h, smul_zero]
  have h1 : (fun i => Quotient.out (Ideal.Quotient.mk (Ideal.span {m}) (v i)) - v i) =
      (fun i => Quotient.out (Ideal.Quotient.mk (Ideal.span {m}) (v i))) - v := rfl
  rw [h1, map_sub, sub_eq_zero] at h0
  exact h0

theorem fin_reps [Module.Finite R X] (μ : ℕ) (hR : Finite (R ⧸ Ideal.span {(μ : R)})) :
    ∃ s : Set X, s.Finite ∧ ∀ a, ∃ a' ∈ s, ∃ a'', a = a' + μ • a'' := by
  let P : Submodule R X := LinearMap.range (μ • LinearMap.id : X →ₗ[R] X)
  have hF : Finite (X ⧸ P) := fin_killed (μ : R) hR fun x => by
    obtain ⟨x, rfl⟩ := P.mkQ_surjective x
    rw [← map_smul]
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨x, ?_⟩
    simp [Nat.cast_smul_eq_nsmul]
  refine ⟨Set.range fun y : X ⧸ P => Quotient.out y, Set.finite_range _, fun a => ?_⟩
  refine ⟨_, ⟨Submodule.Quotient.mk a, rfl⟩, ?_⟩
  have h : Quotient.out (Submodule.Quotient.mk a : X ⧸ P) - a ∈ P :=
    (Submodule.Quotient.eq P).1 (Quotient.out_eq _)
  obtain ⟨w, hw⟩ := h
  refine ⟨-w, ?_⟩
  have hw' : μ • w = Quotient.out (Submodule.Quotient.mk a : X ⧸ P) - a := hw
  rw [smul_neg, hw']
  abel

theorem fin_torsion [IsNoetherianRing R] [Module.Finite R X] (μ : ℕ) (hR : Finite (R ⧸ Ideal.span {(μ : R)})) :
    Set.Finite {x : X | μ • x = 0} := by
  let P : Submodule R X := LinearMap.ker (μ • LinearMap.id : X →ₗ[R] X)
  have hF : Finite P := fin_killed (μ : R) hR fun x => Subtype.ext (by
    have : μ • x.1 = 0 := x.2
    show (μ : R) • x.1 = 0
    rw [Nat.cast_smul_eq_nsmul, this])
  exact Set.toFinite (P : Set X)

end abstract
section fn
variable {S 𝒢 T Γ : Type} [CommRing S] [Group 𝒢] [CommRing T] [Algebra S T] [Group Γ] {L : Level S 𝒢}
variable {N : Type} [AddCommGroup N] [Module S N] (a : L.Act T) (ι : Γ →* 𝒢) (μ : ℕ)

variable (S N) in
abbrev QuotientBySmul : Type := N ⧸ LinearMap.range (μ • LinearMap.id : N →ₗ[S] N)

def mulR : EquivariantRepMap (MonoidHom.id Γ) (coef a N ι) (coef a N ι) := ⟨fnMap a (μ • LinearMap.id), fun _ _ => rfl⟩

def prR : EquivariantRepMap (MonoidHom.id Γ) (coef a N ι) (coef a (QuotientBySmul S N μ) ι) :=
  ⟨fnMap a (LinearMap.range (μ • LinearMap.id : N →ₗ[S] N)).mkQ, fun _ _ => rfl⟩

variable {μ}

def coefficientQuotientShortExact (hμ : Function.Injective (μ • LinearMap.id : N →ₗ[S] N)) :
    RepShortExact (coef a N ι) (coef a N ι) (coef a (QuotientBySmul S N μ) ι) where
  i := mulR a ι μ
  p := prR a ι μ
  inj := fun x y h => Fn.ext (a := a) (N := N) fun g => hμ (congrArg (fun w : Fn a N => w.val g) h)
  ex := fun x => by
    constructor
    · intro hx
      have h0 : ∀ g, ∃ y, (μ • LinearMap.id : N →ₗ[S] N) y = Fn.val (a := a) (N := N) x g := fun g =>
        (Submodule.Quotient.mk_eq_zero _).1 (congrArg (fun w : Fn a (QuotientBySmul S N μ) => w.val g) hx)
      choose y hy using h0
      refine ⟨(⟨y, fun k g => hμ ?_⟩ : Fn a N), Fn.ext (a := a) (N := N) hy⟩
      rw [map_smul, hy, hy]
      exact x.2 k g
    · rintro ⟨y, rfl⟩
      refine Fn.ext (a := a) (N := QuotientBySmul S N μ) fun g => ?_
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
  surj := fun x => by
    obtain ⟨y, hy⟩ := fn_lift a _ (Submodule.mkQ_surjective _) x
    exact ⟨y, hy⟩

theorem mul_coh (n : ℕ) (x : coh a N ι n) : (mulR (N := N) a ι μ).coh n x = μ • x := by
  obtain ⟨z, rfl⟩ := pi_surj _ n x
  rw [← map_nsmul]
  refine coh_pi _ n z (μ • z) fun γ => ?_
  rw [map_nsmul]
  rfl

theorem tors_finite (hμ : Function.Injective (μ • LinearMap.id : N →ₗ[S] N)) (n : ℕ)
    (hF : ∀ j, Finite (coh a (QuotientBySmul S N μ) ι j)) : Set.Finite {x : coh a N ι n | μ • x = 0} := by
  cases n with
  | zero =>
    refine (Set.finite_singleton (0 : coh a N ι 0)).subset fun x hx => ?_
    obtain ⟨z, rfl⟩ := pi_surj _ 0 x
    have h1 : π (coef a N ι) 0 (μ • z) = 0 := by rw [map_nsmul]; exact hx
    have h2 : (iCocycles (coef a N ι) 0 (μ • z) : (Fin 0 → Γ) → Fn a N) = 0 := (pi_zero_iff _ 0 _).1 h1
    have h3 : z = 0 := by
      apply i_inj
      rw [map_zero]
      funext γ
      refine Fn.ext (a := a) (N := N) fun g => hμ ?_
      have h4 := congrArg (fun w : (Fin 0 → Γ) → Fn a N => (w γ).val g) h2
      have h5 := map_nsmul (ConcreteCategory.hom (iCocycles (coef a N ι) 0)) μ z
      rw [h5] at h4
      have h6 : (μ • LinearMap.id : N →ₗ[S] N) (Fn.val (a := a) (N := N)
          ((iCocycles (coef a N ι) 0 z : (Fin 0 → Γ) → Fn a N) γ) g) = 0 := h4
      exact h6.trans (map_zero _).symm
    rw [h3, map_zero]
    rfl
  | succ j =>
    refine (Set.finite_range ((coefficientQuotientShortExact a ι hμ).dl j)).subset fun x hx => ?_
    refine ((coefficientQuotientShortExact a ι hμ).ex1 j x).1 ?_
    refine (mul_coh a ι (j + 1) x).trans hx

theorem finite_cohomology_quotientBySmul (hμ : Function.Injective (μ • LinearMap.id : N →ₗ[S] N)) (j : ℕ) (s : Set (coh a N ι j))
    (hs : s.Finite) (hA : ∀ x, ∃ x' ∈ s, ∃ x'', x = x' + μ • x'')
    (hC : Set.Finite {x : coh a N ι (j + 1) | μ • x = 0}) : Finite (coh a (QuotientBySmul S N μ) ι j) := by
  have E := coefficientQuotientShortExact a ι hμ
  refine fin_mid μ ((coefficientQuotientShortExact a ι hμ).p.coh j).toAddMonoidHom ((coefficientQuotientShortExact a ι hμ).dl j).toAddMonoidHom ?_ ?_ ?_ s hs hA hC
  · intro x
    rw [← mul_coh]
    exact ((coefficientQuotientShortExact a ι hμ).ex2 j _).2 ⟨x, rfl⟩
  · intro b hb
    exact ((coefficientQuotientShortExact a ι hμ).ex3 j b).1 hb
  · intro b
    refine (mul_coh a ι (j + 1) _).symm.trans ?_
    exact ((coefficientQuotientShortExact a ι hμ).ex1 j _).2 ⟨b, rfl⟩

end fn
section OEfin
open LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem finite_integers_quotient_span (fd : FiniteDimensional ℚ_[l] E) (μ : ℕ) (hμ : μ ≠ 0) : Finite (OE E ⧸ Ideal.span {(μ : OE E)}) := by
  have hn : ((μ : OE E) : Ql l) ≠ 0 := by simpa using hμ
  obtain ⟨T, hT⟩ := net fd (norm_pos_iff.2 hn)
  refine Finite.of_surjective (fun t : T => Ideal.Quotient.mk (Ideal.span {(μ : OE E)}) t.1) fun x => ?_
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t, ht, h⟩ := hT o
  refine ⟨⟨t, ht⟩, (Ideal.Quotient.eq.2 ?_).symm⟩
  exact Ideal.mem_span_singleton.2 (dvd_of_norm hn h.le)

end OEfin
end UniformisedCompactification.GroupCohomologyBaseChange
end
end
section
open scoped TensorProduct
open LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UniformisedCompactification.GroupCohomologyBaseChange
section sep
variable {O A V : Type} [CommRing O] [IsDomain O] [CharZero O] [IsPrincipalIdealRing O] [CommRing A] [Algebra O A]
  [Module.Finite O A] [IsReduced A] [AddCommGroup V] [Module ℂ V]

theorem rows_span (τ : O →+* ℂ) (hτ : Function.Injective τ) {d : ℕ} (e : Fin d → A) (he : LinearIndependent O e) :
    Submodule.span ℂ {r : Fin d → ℂ | ∃ σ : A →+* ℂ, σ.comp (algebraMap O A) = τ ∧ r = fun j => σ (e j)} = ⊤ := by
  letI : Algebra O ℂ := τ.toAlgebra
  haveI : FaithfulSMul O ℂ := (faithfulSMul_iff_algebraMap_injective O ℂ).2 hτ
  haveI : Module.IsTorsionFree O ℂ := Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  haveI : Module.Flat O ℂ := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  haveI : IsReduced (ℂ ⊗[O] A) := ModularityOverCMFields.ValuationRingReducedAlgebra.red_base
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have hli : LinearIndependent ℂ (fun j => (1 : ℂ) ⊗ₜ[O] e j) := Module.Flat.linearIndependent_one_tmul he
  have key : ∑ j, f (Pi.single j 1) • ((1 : ℂ) ⊗ₜ[O] e j) = 0 := by
    refine ModularityOverCMFields.ValuationRingReducedAlgebra.pts_sep (Ω := ℂ) _ fun φ => ?_
    let σ : A →+* ℂ := (φ : ℂ ⊗[O] A →+* ℂ).comp (Algebra.TensorProduct.includeRight : A →ₐ[O] ℂ ⊗[O] A).toRingHom
    have hσ : σ.comp (algebraMap O A) = τ := by
      ext o
      show φ ((1 : ℂ) ⊗ₜ[O] algebraMap O A o) = τ o
      have h1 : (1 : ℂ) ⊗ₜ[O] algebraMap O A o = algebraMap ℂ (ℂ ⊗[O] A) (τ o) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one o, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
        rfl
      rw [h1, φ.commutes]
      rfl
    have hr : f (fun j => σ (e j)) = 0 := hf (Submodule.subset_span ⟨σ, hσ, rfl⟩)
    have h2 : (fun j => σ (e j)) = ∑ j, σ (e j) • (Pi.single j (1 : ℂ) : Fin d → ℂ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h2, map_sum] at hr
    simp only [map_smul, smul_eq_mul] at hr
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hr
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  have hw := (Fintype.linearIndependent_iff.1 hli) _ key
  apply hf0
  refine LinearMap.pi_ext' fun j => ?_
  ext
  simpa using hw j

theorem sep_vec (τ : O →+* ℂ) (hτ : Function.Injective τ) {d : ℕ} (e : Fin d → A) (he : LinearIndependent O e)
    (v : Fin d → V) (h : ∀ σ : A →+* ℂ, σ.comp (algebraMap O A) = τ → ∑ j, σ (e j) • v j = 0) (j : Fin d) :
    v j = 0 := by
  have h1 : (⊤ : Submodule ℂ (Fin d → ℂ)) ≤ LinearMap.ker (Fintype.linearCombination ℂ v) := by
    rw [← rows_span τ hτ e he, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    simpa [Fintype.linearCombination_apply] using h σ hσ
  have h2 := h1 (Submodule.mem_top (x := Pi.single j (1 : ℂ)))
  simpa [Fintype.linearCombination_apply, Pi.single_apply] using h2

end sep
section oe
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem isPrincipalIdealRing_padic_integers_ext (fd : FiniteDimensional ℚ_[l] E) : IsPrincipalIdealRing (OE E) := by
  obtain ⟨-, ⟨ϖ, h1, h2⟩, hn, -, hl, -, hm⟩ := LocalLiftingRing.oEx l E fd
  have nf : ¬ IsField (OE E) := fun h => by
    have e := IsLocalRing.isField_iff_maximalIdeal_eq.1 h
    have a : (l : OE E) ∈ IsLocalRing.maximalIdeal (OE E) := (hm _).2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    rw [e, Ideal.mem_bot] at a
    exact LocalLiftingRing.l_ne (l := l) (by simpa using congrArg Subtype.val a)
  have mp : (IsLocalRing.maximalIdeal (OE E)).IsPrincipal := ⟨ϖ, le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o ((hm o).1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 ((hm _).2 h1))⟩
  have d : IsDiscreteValuationRing (OE E) := ((IsDiscreteValuationRing.TFAE (OE E) nf).out 1 5).2 mp
  exact d.toIsPrincipalIdealRing

instance : CharZero (OE E) :=
  ⟨fun a b h => Nat.cast_injective (R := Ql l) (by simpa using congrArg Subtype.val h)⟩

theorem exists_tau : ∃ τ : OE E →+* ℂ, Function.Injective τ := by
  obtain ⟨i⟩ := CellEstimates.HeckeCongruences.exists_iota l
  exact ⟨(i : Ql l →+* ℂ).comp (OE E).subtype, i.injective.comp Subtype.val_injective⟩

theorem tau_inj (τ : OE E →+* ℂ) : Function.Injective τ := by
  rw [injective_iff_map_eq_zero]
  intro o ho
  by_contra h0
  have hn : (o : Ql l) ≠ 0 := fun h => h0 (Subtype.ext h)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hn) (norm_l (l := l))
  have hd : o ∣ (l : OE E) ^ k := dvd_of_norm hn (by simpa using hk.le)
  obtain ⟨c, hc⟩ := hd
  have h1 := congrArg τ hc
  rw [map_pow, map_natCast, map_mul, ho, zero_mul] at h1
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) h1

end oe
section basis
variable {O A : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CommRing A] [Algebra O A]
  [Module.Finite O A] [Module.Free O A]

theorem ideal_basis (𝔫 : Ideal A) : ∃ d : ℕ, Nonempty (Module.Basis (Fin d) O 𝔫) := by
  obtain ⟨d, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Module.finBasis O A) (𝔫.restrictScalars O)
  exact ⟨d, ⟨b.map ((Submodule.restrictScalarsEquiv O A A 𝔫).restrictScalars O)⟩⟩

theorem linearIndependent_ideal_basis {d : ℕ} (𝔫 : Ideal A) (b : Module.Basis (Fin d) O 𝔫) :
    LinearIndependent O (fun j => ((b j : 𝔫) : A)) :=
  b.linearIndependent.map' ((𝔫.restrictScalars O).subtype) (Submodule.ker_subtype _)

end basis
end UniformisedCompactification.GroupCohomologyBaseChange
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UniformisedCompactification.GroupCohomologyBaseChange
open ArithmeticGroupCohomology ArithmeticGroupCohomology.CupProductInjectivity₂

theorem cm_decomp {k k' G : Type} [CommRing k] [CommRing k'] [Group G] {M : Rep k G} {M' : Rep k' G} {J : Type}
    (s : Finset J) {c : J → (M.V →+ M'.V)} {e : J → (M'.V →+ M.V)} (hc : ∀ j, Eqv M M' (c j))
    (he : ∀ j, Eqv M' M (e j)) (h : ∀ v, ∑ j ∈ s, e j (c j v) = v) (n : ℕ) (x : groupCohomology M n) :
    ∑ j ∈ s, cm (he j) n (cm (hc j) n x) = x := by
  have h1 : ∀ j, cm (he j) n (cm (hc j) n x) = cm (eqv_comp (hc j) (he j)) n x := fun j => cm_comp _ _ n _ x
  simp only [h1]
  have hid : Eqv M M (AddMonoidHom.id _) := fun _ _ => rfl
  exact (cm_sum s _ hid (fun v => (h v).symm) n x).symm.trans (cm_id hid (fun _ => rfl) n x)

section q
variable {S R N N' : Type} [CommRing S] [CommRing R] [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module R N']

def quotientBySmulMap (μ : ℕ) (c : N →+ N') (hc : ∀ v, c (μ • v) = μ • c v) : QuotientBySmul S N μ →+ QuotientBySmul R N' μ :=
  QuotientAddGroup.lift (LinearMap.range (μ • LinearMap.id : N →ₗ[S] N)).toAddSubgroup
    ((LinearMap.range (μ • LinearMap.id : N' →ₗ[R] N')).mkQ.toAddMonoidHom.comp c) (by
      rintro _ ⟨w, rfl⟩
      show (LinearMap.range (μ • LinearMap.id : N' →ₗ[R] N')).mkQ (c (μ • w)) = 0
      rw [hc]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨c w, rfl⟩)

theorem quotientBySmulMap_mk (μ : ℕ) (c : N →+ N') (hc : ∀ v, c (μ • v) = μ • c v) (v : N) :
    quotientBySmulMap (S := S) (R := R) μ c hc ((LinearMap.range (μ • LinearMap.id : N →ₗ[S] N)).mkQ v) =
      (LinearMap.range (μ • LinearMap.id : N' →ₗ[R] N')).mkQ (c v) := rfl

end q
variable {O A T Γ 𝒢 : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing T] [Algebra A T] [Algebra O T]
  [IsScalarTower O A T] [Group Γ] [Group 𝒢] {L : Level A 𝒢} {K' : Subgroup 𝒢} {𝔫 : Ideal A} {d : ℕ}
  (b : Module.Basis (Fin d) O 𝔫)

def cf (i : Fin d) : 𝔫 →+ O := (b.coord i).toAddMonoidHom
def ef (i : Fin d) : O →+ 𝔫 := (LinearMap.toSpanSingleton O 𝔫 (b i)).toAddMonoidHom

theorem basisCoordinate_smul (i : Fin d) (o : O) (v : 𝔫) : cf b i (algebraMap O A o • v) = o • cf b i v := by
  rw [algebraMap_smul]
  exact (b.coord i).map_smul o v

theorem basisInclusion_smul (i : Fin d) (o c : O) : ef b i (o • c) = algebraMap O A o • ef b i c := by
  rw [algebraMap_smul]
  exact (LinearMap.toSpanSingleton O 𝔫 (b i)).map_smul o c

theorem sum_ef_cf (v : 𝔫) : ∑ i, ef b i (cf b i v) = v := b.sum_repr v

include b in
theorem mul_inj [IsDomain O] [CharZero O] {μ : ℕ} (hμ : μ ≠ 0) :
    Function.Injective (μ • LinearMap.id : 𝔫 →ₗ[A] 𝔫) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv' : μ • v = 0 := hv
  refine b.ext_elem fun i => ?_
  have h1 : μ • b.repr v i = 0 := by
    have := congrArg (fun w => b.repr w i) hv'
    simpa using this
  rw [map_zero, Finsupp.zero_apply]
  exact (smul_eq_zero.1 h1).resolve_left hμ

include b in
theorem fin_A (ι : Γ →* 𝒢) (μ : ℕ) (j : ℕ) (h : Finite (coh (Level.triv O K').scalarHeckeAction (QuotientBySmul O O μ) ι j)) :
    Finite (coh (Level.triv A K').scalarHeckeAction (QuotientBySmul A 𝔫 μ) ι j) := by
  let c : Fin d → (QuotientBySmul A 𝔫 μ →+ QuotientBySmul O O μ) := fun i => quotientBySmulMap μ (cf b i) (fun v => map_nsmul _ _ _)
  let e : Fin d → (QuotientBySmul O O μ →+ QuotientBySmul A 𝔫 μ) := fun i => quotientBySmulMap μ (ef b i) (fun v => map_nsmul _ _ _)
  have hsum : ∀ v, ∑ i, e i (c i v) = v := fun v => by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
    have h1 : ∀ i, e i (c i ((LinearMap.range (μ • LinearMap.id : 𝔫 →ₗ[A] 𝔫)).mkQ w)) =
        (LinearMap.range (μ • LinearMap.id : 𝔫 →ₗ[A] 𝔫)).mkQ (ef b i (cf b i w)) := fun i => rfl
    simp only [h1]
    rw [← map_sum, sum_ef_cf]
  have hc := fun i => eqv_res (R := O) (Level.triv A K').scalarHeckeAction ι (triv_self A K') (c i)
  have he := fun i => eqv_res (R := A) (Level.triv O K').scalarHeckeAction ι (triv_self O K') (e i)
  have hs : ∀ v : Fn (Level.triv A K').scalarHeckeAction (QuotientBySmul A 𝔫 μ), ∑ i, restrictFunctions (R := A) (Level.triv O K').scalarHeckeAction (triv_self O K') (e i)
      (restrictFunctions (R := O) (Level.triv A K').scalarHeckeAction (triv_self A K') (c i) v) = v := fun v =>
    Fn.ext (a := (Level.triv A K').scalarHeckeAction) (N := QuotientBySmul A 𝔫 μ) fun g => by
      have h2 := map_sum (StratumEmbeddingCup.evalAt (Level.triv A K').scalarHeckeAction (QuotientBySmul A 𝔫 μ) g)
        (fun i => restrictFunctions (R := A) (Level.triv O K').scalarHeckeAction (triv_self O K') (e i)
          (restrictFunctions (R := O) (Level.triv A K').scalarHeckeAction (triv_self A K') (c i) v)) Finset.univ
      exact h2.trans (hsum _)
  refine Finite.of_injective (fun x (i : Fin d) => cm (hc i) j x) fun x y hxy => ?_
  rw [← cm_decomp Finset.univ hc he hs j x, ← cm_decomp Finset.univ hc he hs j y]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun hxy i)

def changeActionFunctions {T' : Type} [CommRing T'] [Algebra A T'] {N : Type} [AddCommGroup N] [Module A N] (a : L.Act T) (a' : L.Act T') :
    Fn a N →+ Fn a' N := AddMonoidHom.mk' (fun f => ⟨f.1, f.2⟩) fun _ _ => rfl

theorem fin_lev (hL : LevDesc) (a : L.Act T) (ι : Γ →* 𝒢) (hT : Triv L K') (hle : K' ≤ L.K)
    (hn : (K'.subgroupOf L.K).Normal) (hf : (K'.subgroupOf L.K).FiniteIndex) (N : Type) [AddCommGroup N] [Module A N]
    (hN : ∀ j, Finite (coh (Level.triv A K').scalarHeckeAction N ι j)) (j : ℕ) : Finite (coh a N ι j) := by
  have h1 : Finite (coh L.scalarHeckeAction N ι j) := (hL A A Γ 𝒢 ι L (Level.triv A K') L.scalarHeckeAction (Level.triv A K').scalarHeckeAction N hle hn hf
    (fun k => by
      obtain ⟨hk, e⟩ := hT k.1 k.2
      show ((1 : Aˣ) : A) = ((L.χ ⟨k.1, hk⟩ : Aˣ) : A)
      rw [e])
    (fun _ => rfl)
    (fun t k => by
      show algebraMap A _ t * _ - _ * algebraMap A _ t ∈ _
      rw [Algebra.commutes, sub_self]
      exact Ideal.zero_mem _)).2.2.1 j fun i _ => hN i
  have hs : Eqv (coef a N ι) (coef L.scalarHeckeAction N ι) (changeActionFunctions a L.scalarHeckeAction) := fun _ _ => rfl
  have hs' : Eqv (coef L.scalarHeckeAction N ι) (coef a N ι) (changeActionFunctions L.scalarHeckeAction a) := fun _ _ => rfl
  refine Finite.of_injective (cm hs j) (Function.LeftInverse.injective (g := cm hs' j) fun x => ?_)
  exact (cm_comp hs hs' j (eqv_comp hs hs') x).trans (cm_id _ (fun _ => rfl) j x)

theorem finite_cohomology_triv_quotientBySmul [IsDomain O] [CharZero O] [IsNoetherianRing O] (ι : Γ →* 𝒢) (μ : ℕ) (hμ : μ ≠ 0)
    (hR : Finite (O ⧸ Ideal.span {(μ : O)})) (hF : ∀ j, Module.Finite O (coh (Level.triv O K').scalarHeckeAction O ι j)) (j : ℕ) :
    Finite (coh (Level.triv O K').scalarHeckeAction (QuotientBySmul O O μ) ι j) := by
  have hi : Function.Injective (μ • LinearMap.id : O →ₗ[O] O) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact (smul_eq_zero.1 (show μ • v = 0 from hv)).resolve_left hμ
  haveI := hF j
  haveI := hF (j + 1)
  obtain ⟨s, hs, hA⟩ := fin_reps (R := O) (X := coh (Level.triv O K').scalarHeckeAction O ι j) μ hR
  exact finite_cohomology_quotientBySmul _ ι hi j s hs hA (fin_torsion (R := O) μ hR)

theorem fin_ker {R X Y : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] [Module.Finite R Y] (f : X →ₗ[R] Y) (hk : Finite (LinearMap.ker f)) : Module.Finite R X := by
  haveI : Module.Finite R (LinearMap.ker f) := Module.Finite.of_finite
  haveI : Module.Finite R (LinearMap.range f) := Module.IsNoetherian.finite R _
  haveI : Module.Finite R (X ⧸ LinearMap.ker f) := Module.Finite.equiv f.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

include b in
theorem fin_main [IsNoetherianRing O] (a : L.Act T) (ι : Γ →* 𝒢) (hT : Triv L K') [Fintype (L.K ⧸ K'.subgroupOf L.K)]
    (n : ℕ) (hF : Module.Finite O (coh (Level.triv O K').scalarHeckeAction O ι n))
    (ht : Set.Finite {x : coh a 𝔫 ι n | Fintype.card (L.K ⧸ K'.subgroupOf L.K) • x = 0}) :
    Module.Finite O (RestrictScalars O T (coh a 𝔫 ι n)) := by
  letI : Module O (coh a 𝔫 ι n) := Module.compHom _ (algebraMap O T)
  let Rm : coh a 𝔫 ι n →ₗ[O] (Fin d → coh (Level.triv O K').scalarHeckeAction O ι n) :=
    { toFun := fun x i => restrictCohomology (R := O) a ι hT (cf b i) n x
      map_add' := fun x y => by
        funext i
        exact map_add _ _ _
      map_smul' := fun o x => by
        funext i
        show restrictCohomology (R := O) a ι hT (cf b i) n (algebraMap O T o • x) = o • _
        rw [IsScalarTower.algebraMap_apply O A T]
        exact restrictCohomology_smul a ι hT _ _ _ (basisCoordinate_smul b i o) n _ }
  have hk : Finite (LinearMap.ker Rm) := by
    have h0 : ((LinearMap.ker Rm : Set (coh a 𝔫 ι n))) ⊆
        {x : coh a 𝔫 ι n | Fintype.card (L.K ⧸ K'.subgroupOf L.K) • x = 0} := fun x hx => by
      have h1 := sum_avg_res (R := O) a ι Finset.univ hT (ef b) (cf b) (sum_ef_cf b) n x
      have h2 : ∀ i, restrictCohomology (R := O) a ι hT (cf b i) n x = 0 := fun i =>
        congrFun (show Rm x = 0 from hx) i
      simp only [h2, map_zero, Finset.sum_const_zero] at h1
      exact h1.symm
    exact Set.Finite.to_subtype (ht.subset h0)
  have h : Module.Finite O (coh a 𝔫 ι n) := fin_ker Rm hk
  exact h

end UniformisedCompactification.GroupCohomologyBaseChange
end
end
