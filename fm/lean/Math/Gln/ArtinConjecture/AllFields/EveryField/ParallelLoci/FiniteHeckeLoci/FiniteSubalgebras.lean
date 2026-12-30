import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FramePolydisc
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.LiftFromStages
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.ParallelLoci.FiniteHeckeLoci
open ArtinSoluble ArtinSoluble.CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O Λ σ : Type} [CommRing O] [IsCNL O] [CommRing Λ]

theorem exists_gens [IsCNL Λ] {G ι : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (x : ι → G) (hp : (p : Λ) ∈ maximalIdeal Λ) :
    ∃ t : Finset ι, ∀ {A : Type} [CommRing A] [IsCNL A] (φ : A →+* Λ) [IsLocalHom φ] (δ : G →* Λ), (∀ g, δ g - 1 ∈ maximalIdeal Λ) →
      (∀ i ∈ t, δ (x i) ∈ φ.range) → ∀ i, δ (x i) ∈ φ.range := by
  obtain ⟨κ, _, π, su⟩ := IsFiniteZpModule.exists_surjective (p := p) (G := G)
  choose y hy using fun i => su (x i)
  obtain ⟨t, ht⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ ((Submodule.fg_iff_compact _).1 (IsNoetherian.noetherian _))
    (fun i => ℤ_[p] ∙ (y i).toAdd) le_rfl
  refine ⟨t, fun {A} _ _ φ _ δ sm h i => ?_⟩
  simp only [← hy] at h ⊢
  let M : Submodule ℤ_[p] (κ → ℤ_[p]) :=
    { carrier := {z | δ (π (.ofAdd z)) ∈ φ.range}
      zero_mem' := ⟨1, by simp⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by simp [ha, hb]⟩
      smul_mem' := fun c z ⟨a, ha⟩ => by
        obtain ⟨χ, s, e⟩ := RankInduction₂.Fr.exists_char (p := p) (B := A) (fun u => hp (by simpa only [map_natCast] using u.map φ)) (fun _ : Fin 1 => a - 1)
          fun _ u => sm (π (.ofAdd z)) (by simpa only [map_sub, map_one, ha] using u.map φ)
        exact ⟨_, Sh.FixedFieldPlaces.padicInt_monoidHom_ext hp (f := ⟨⟨fun c => φ (χ (.ofAdd (Pi.single 0 c.toAdd))), by simp⟩, by simp [Pi.single_add]⟩)
          (f' := ⟨⟨fun c => δ (π (.ofAdd (c.toAdd • z))), by simp⟩, by simp [add_smul]⟩)
          (fun c u => s (.ofAdd (Pi.single 0 c.toAdd)) (.of_map φ _ (by rw [map_sub, map_one]; exact u))) (fun _ => sm _) (by simp [e, ha]) (.ofAdd c)⟩ }
  exact iSup_le_iff.1 (ht.trans (iSup₂_le fun i m => (Submodule.span_singleton_le_iff_mem _ M).2 (h i m))) i (Submodule.mem_span_singleton_self _)

theorem local_scal [Algebra O Λ] (g : Ser O σ →ₐ[O] Λ) [IsLocalHom g] : IsLocalHom (algebraMap O Λ) :=
  ⟨fun a u => by rw [← g.commutes] at u; simpa using (u.of_map g _).map (Ser.const O)⟩

theorem ser_mem [IsCNL Λ] [IsDomain Λ] {A : Type} [CommRing A] [IsCNL A] [Algebra O A] [Algebra O Λ] [Algebra A Λ] [IsScalarTower O A Λ]
    [IsLocalHom (algebraMap A Λ)] (g : Ser O σ →ₐ[O] Λ) [IsLocalHom g] (B : Subalgebra A Λ) [Module.Finite A B] (h : ∀ i, g (Ser.X O i) ∈ B) (r) : g r ∈ B := by
  have : IsCNL B := isCNL_of_finite_of_isDomain (algebraMap A B) (RingHom.finite_algebraMap.2 ‹_›)
  have lo := local_scal g
  have : IsLocalHom (algebraMap O B) := ⟨fun a u => lo.1 a (u.map B.val)⟩
  have : ((maximalIdeal Λ).comap B.val).IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) _ (by
    show ((maximalIdeal Λ).comap (algebraMap A Λ)).IsMaximal
    rw [maximalIdeal_comap]; infer_instance)
  obtain ⟨f, hf⟩ := AnalyticLocalRing.ex (O := O) (fun i => (⟨_, h i⟩ : B)) fun i => (eq_maximalIdeal this).le fun u => Ser.X_mem i (IsUnit.of_map g _ u)
  rw [Ser.hom_ext g ((B.val.restrictScalars O).comp f) fun i => by simp [hf]]
  exact (f r).2

open Polynomial RankInduction₂ in
theorem a_mem [Nontrivial Λ] {E : ImagQuad p} {F : Fld E} {n} (P : RankInduction₂.Dat F n Λ) {v} (B : Subring Λ) (h : ∀ i : Fin (n + 1), P.rev v (i + 1) ∈ B) (i) : P.a v i ∈ B := by
  have lt := degree_sum_fin_lt (P.a v)
  have m : (P.Q v).Monic := monic_X_pow_add lt
  have d : (P.Q v).natDegree = n + 1 := (natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow])).trans (natDegree_X_pow _)
  have e : (P.Q v).comp (X - 1) = taylor (-1) (P.Q v) := by simp [taylor_apply, sub_eq_add_neg]
  have c (k) : (taylor (-1) (P.Q v)).coeff k ∈ B := by
    obtain l | l | l := lt_trichotomy k (n + 1)
    · have := h ⟨n - k, by omega⟩
      rwa [Dat.rev, coeff_reflect, e, Fin.val_mk, revAt_le (by omega), show n + 1 - (n - k + 1) = k by omega] at this
    · rw [l.trans d.symm, coeff_taylor_natDegree, m]; exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor, d])]; exact zero_mem _
  obtain ⟨q, hq⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := B.subtype) (taylor (-1) (P.Q v))).2 fun k => ⟨⟨_, c k⟩, rfl⟩)
  have : P.Q v = (taylor 1 q).map B.subtype := by rw [map_taylor, hq, taylor_taylor]; simp
  rw [show P.a v i = (P.Q v).coeff i by simp [Dat.Q, RankInduction₂.poly, i.2.ne, Fin.val_inj], this, coeff_map]
  exact Subtype.prop _

theorem ser_max {O : Type} [CommRing O] [IsScal p O] {𝔮 : Ideal (Ser O σ)} [q : 𝔮.IsPrime] (hp : ↑p ∈ 𝔮) (h : ∀ i, Ser.X O i ∈ 𝔮) : 𝔮.IsMaximal := by
  have : (𝔮.under O).IsMaximal := Ideal.IsPrime.isMaximal inferInstance ((Submodule.ne_bot_iff _).2
    ⟨p, by rwa [Ideal.mem_comap, map_natCast], NeZero.ne _⟩)
  have le : maximalIdeal _ ≤ 𝔮 := fun r m => (𝔮.sub_mem_iff_left ((eq_maximalIdeal this).ge (Ser.mem_max_iff.1 m))).1
    (Ideal.span_le.2 (Set.range_subset_iff.2 h) (Ser.sub_const_mem r))
  exact (maximalIdeal.isMaximal _).eq_of_le q.ne_top le ▸ maximalIdeal.isMaximal _

theorem exists_quot {I : Ideal (Ser O σ)} (h : I ≠ ⊤) [IsNoetherianRing (Ser O σ ⧸ I)] :
    ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (q : Ser O σ →+* A), IsLocalHom q ∧ Function.Surjective q ∧ RingHom.ker q = I :=
  have := Ser.isCompleteNoetherianLocal_series_quotient h
  ⟨_, _, this, Ideal.Quotient.mk I, .of_surjective _ Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_surjective, I.mk_ker⟩

theorem exists_factor {T A : Type} [CommRing T] [CommRing A] {q : T →+* A} (su : Function.Surjective q) (g : T →+* Λ) [lo : IsLocalHom g]
    (le : RingHom.ker q ≤ RingHom.ker g) : ∃ f : A →+* Λ, IsLocalHom f ∧ f.comp q = g := by
  obtain ⟨f, rfl⟩ : ∃ f : A →+* Λ, f.comp q = g := ⟨q.liftOfSurjective su ⟨g, le⟩, q.liftOfRightInverse_comp ..⟩
  exact ⟨f, ⟨su.forall.2 fun a u => (lo.1 a u).map q⟩, rfl⟩

end ArtinAllFields.EF.ParallelLoci.FiniteHeckeLoci
