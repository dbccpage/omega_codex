import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz.ValuesOfPowers
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory IsLocalRing ArtinSoluble.CA ArtinAllFields.OperatorCalculus Polynomial
variable {A R C : Type} [CommRing A] [CommRing R] [CommRing C] {x : A →+* R} {Y Y' : CyclicPatchedModules.Cx A} {z w f : End Y} {j : ℤ} {n : ℕ} {r : R}
  {I J : Ideal R} {v : End Y → R} {𝔟 : Ideal A}

variable (R) in
theorem isCompleteNoetherianLocal_mk [a : IsLocalRing R] [b : IsNoetherianRing R] [c : IsAdicComplete (maximalIdeal R) R] : IsCNL R := @IsCNL.mk R _ a b c

scoped instance completeNoetherianLocal_iwasawa {p : ℕ} {O Γ : Type} [CommRing O] [CommGroup Γ] [TopologicalSpace Γ] [ArtinSoluble.IsFiniteZpModule p Γ] [IsCoef p O] :
    IsCNL (ArtinSoluble.Iwasawa O Γ) := isCompleteNoetherianLocal_mk _

theorem vanishesMod_of_null {f : Y ⟶ Y'} (h : CyclicPatchedModules.Null 𝔟 0 (mat f)) (i) : RieszCalculus.HasRankModIdealHomotopy 𝔟 0 f i := by
  obtain ⟨a, b, e⟩ := h i i (add_zero i)
  rw [mat_same] at e
  exact (RieszCalculus.hasRankModIdealHomotopy_iff rfl rfl).2 ⟨ModuleCat.ofHom a, ModuleCat.ofHom b,
    .of_mem (Mod.Sm.map e (ModuleCat.homLinearEquiv (S := A) (M := Y.X i) (N := Y'.X i)).symm.toLinearMap)⟩

theorem null_op {f : Y ⟶ Y'} (h : CyclicPatchedModules.Null 𝔟 0 (mat f)) (le : 𝔟 ≤ RingHom.ker x) : OperatorCalculus.Null x f := fun i => ((vanishesMod_of_null h i).le le).rankAt

theorem inter_op {f : Y ⟶ Y'} {a b} (h : Inter ⊥ 0 (mat f) a b) : OperatorCalculus.Null x (a ≫ f - f ≫ b) :=
  null_op (𝔟 := ⊥) (by rwa [mat_sub, mat_comp, mat_comp]) bot_le

theorem null_self (f : Y ⟶ Y') : OperatorCalculus.Null x (f - f) := Htpy.null x ⟨.refl f⟩

theorem null_symm {f g : Y ⟶ Y'} (h : OperatorCalculus.Null x (f - g)) : OperatorCalculus.Null x (g - f) := fun i => RieszCalculus.of_eq ((h i).smul (-1)) (by simp)

theorem val_pow (hn : n ≠ 0) : Val x (z ^ n) j f r ↔ Val x z j f r := by
  simpa only [one_smul] using val_pow_smul (x := x) (z := z) (j := j) (f := f) (r := r) hn (c := 1) (by simp)

theorem cuts_pow (hn : n ≠ 0) : Cuts x (z ^ n) j ↔ Cuts x z j := by
  refine ⟨fun h => ⟨(riesz_pow hn).1 h.1, fun i hi => ?_, ?_⟩, fun h => by simpa only [one_smul] using h.pow_smul hn (c := 1) (by simp)⟩
  · obtain ⟨m, e⟩ := h.2 i hi; exact ⟨n * m, by rwa [pow_mul]⟩
  · obtain ⟨m, e⟩ := h.3; exact ⟨n * m, by rwa [pow_mul]⟩

theorem defines_pow (hn : n ≠ 0) : Defines x J (z ^ n) j I v ↔ Defines x J z j I v := by
  simp only [Defines, OperatorCalculus.ideal, val_pow hn, cuts_pow hn]

theorem oneModule_of_pow [IsCNL R] (hn : n ≠ 0) (h : OneModule x (z ^ n) j) : OneModule x z j :=
  ⟨(cuts_pow hn).1 h.1, fun m => h.2 (Model.serves m isUnit_one hn
    ⟨.ofEq ((map_pow ((hat x).cx.mapEnd Y) z n).trans (one_smul R _).symm)⟩).model⟩

theorem isNilpotent_of_le_maximalIdeal [IsLocalRing C] [IsArtinianRing C] {J : Ideal C} (h : J ≤ maximalIdeal C) : IsNilpotent J := by
  obtain ⟨k, e⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal C).1 ‹_›
  exact ⟨k, le_bot_iff.1 ((Ideal.pow_right_mono h k).trans e.le)⟩

theorem cuts_ideal_val_comp_of_isArtinianRing [IsLocalRing R] (h : Defines x (maximalIdeal R) z j I v) [IsLocalRing C] [IsArtinianRing C] (g : R →+* C) [IsLocalHom g] :
    Cuts (g.comp x) z j ∧ ideal (g.comp x) z j = I.map g ∧ ∀ f, Val (g.comp x) z j f (g (v f)) :=
  h C g (isNilpotent_of_le_maximalIdeal (map_maximalIdeal_le g))

theorem val_unique {r' : R} (h : Val x z j f r) (h' : Val x z j f r') (e : ideal x z j = ⊥) : r = r' :=
  sub_eq_zero.1 (e.le (h.iff.1 h'))

theorem exists_unit [IsLocalRing R] (h : Cuts x z j) (ne : ideal x z j ≠ ⊤) {c} (v : Val ((residue R).comp x) z j f c) (hc : c ≠ 0) :
    ∃ r, IsUnit r ∧ Val x z j f r := by
  obtain ⟨r, e⟩ := h.exists_val f
  refine ⟨r, (residue_ne_zero_iff_isUnit r).1 ?_, e⟩
  rwa [val_unique (h.val_map (residue R) e) v]
  rw [h.ideal_map, Ideal.map_eq_bot_iff_le_ker, ker_residue]; exact le_maximalIdeal ne

section
variable {X B : Type} [Monoid X] [Monoid B] {M : Submonoid (X × B)} {f g : X} {a b : B}
theorem pair_mul (h : (f, a) ∈ M) (k : (g, b) ∈ M) : (f * g, a * b) ∈ M := mul_mem h k
theorem pair_pow (h : (f, a) ∈ M) (n : ℕ) : (f ^ n, a ^ n) ∈ M := pow_mem h n
theorem pair_prod {ι : Type} {f : ι → X} {a : ι → B} : ∀ l : List ι, (∀ i ∈ l, (f i, a i) ∈ M) → ((l.map f).prod, (l.map a).prod) ∈ M
  | [], _ => one_mem M
  | i :: l, h => pair_mul (h i (.head _)) (pair_prod l fun i k => h i (.tail _ k))
end

theorem val_transfer (h : Cuts x w j) (le : ideal x z j ≤ ideal x w j) {M : Submonoid (End Y × A)} (hM : ∀ f a, (f, a) ∈ M → Val x z j f (x a))
    {c a : A} (hw : (w, c) ∈ M) (u : IsUnit (x c)) (hf : (f, a) ∈ M) : Val x w j f (x a) := by
  obtain ⟨r, e⟩ := h.exists_val f
  obtain ⟨E, _, _, H, -, -, k⟩ := RieszCalculus.exists_coh x Y j
  obtain ⟨n, hn⟩ := (k ..).1 e
  have v₁ := hM _ _ (pair_mul (pair_mul (pair_pow hw n) hf) (pair_pow hw n))
  have v₂ := hM _ _ (pair_mul (pair_pow hw n) (pair_pow hw n))
  have v₃ : Val x z j (w ^ n * f * w ^ n) (r * x (c ^ n * c ^ n)) := by
    obtain ⟨m, hm⟩ := (k ..).1 v₂
    refine (k ..).2 ⟨m, ?_⟩
    rw [mul_smul, ← hm]; simp only [map_mul, map_pow, hn, mul_smul_comm, smul_mul_assoc]
  refine e.iff.2 (le ((Ideal.unit_mul_mem_iff_mem _ ((u.pow n).mul (u.pow n))).1 ?_))
  convert v₃.iff.1 v₁ using 1; simp only [map_mul, map_pow]; ring

theorem val_sandwich (s : SplitAt x z j n) (w : End Y) (h : Val x z j f r) : Val x (z ^ n * w * z ^ n) j f r := by
  obtain ⟨E, _, _, H, sm, nu, k⟩ := RieszCalculus.exists_coh x Y j
  obtain ⟨-, Q, ⟨c, hc⟩, e⟩ := s
  have cm : Commute z (aeval z Q.divX) := by simpa only [aeval_X] using (Commute.all X Q.divX).map (aeval z)
  obtain ⟨u, cu, eu⟩ : ∃ u, Commute (H z) u ∧ H z ^ n * (H z * u) = H z ^ n := by
    refine ⟨(-c⁻¹ : Rˣ).1 • H (aeval z Q.divX), (cm.map H).smul_right _, ?_⟩
    have := nu _ e
    rw [← X_mul_divX_add Q] at this
    simp only [map_mul, map_add, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sm, ← hc, mul_add, mul_smul_comm, mul_one] at this
    simp [eq_neg_of_add_eq_zero_left this, smul_smul]
  obtain ⟨m, hm⟩ := (k ..).1 h
  have e : H z ^ n * (H z * u) ^ m = H z ^ n := by
    clear hm; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, eu]
  obtain ⟨a, ha⟩ : ∃ a, H (z ^ n * w * z ^ n) = a * H z ^ m :=
    ⟨H (z ^ n * w) * (H z ^ n * u ^ m), by rw [mul_assoc (H _), mul_assoc (H z ^ n), ← cu.symm.mul_pow, ← cu.eq, e, map_mul, map_pow]⟩
  obtain ⟨b, hb⟩ : ∃ b, H (z ^ n * w * z ^ n) = H z ^ m * b :=
    ⟨u ^ m * H z ^ n * H (w * z ^ n), by
      rw [← mul_assoc, ← mul_assoc, ← cu.mul_pow, ← (((Commute.refl _).mul_right cu).pow_pow n m).eq, e, mul_assoc, map_mul, map_pow]⟩
  refine (k ..).2 ⟨1, ?_⟩
  have : a * H z ^ m * H f * (H z ^ m * b) = r • (a * H z ^ m * (H z ^ m * b)) := by
    simpa only [mul_assoc, mul_smul_comm, smul_mul_assoc] using congr(a * $hm * b)
  rwa [← ha, ← hb, ← pow_one (H (_ * _))] at this

theorem exists_stalk (p : ℕ) [Fact p.Prime] [IsNoetherianRing A] [FFinite p A] [IsCNL R] (x : A →+* R) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : FFinite p B) (u : A →+* B) (g : B →+* R),
      IsStalk p u (residue B) ∧ IsLocalHom g ∧ (x.Flat → g.Flat) ∧ x = g.comp u := by
  obtain ⟨𝔰, h𝔰⟩ : ∃ 𝔰, 𝔰 = (maximalIdeal R).comap x := ⟨_, rfl⟩
  have : 𝔰.IsPrime := h𝔰 ▸ inferInstance
  have le : 𝔰.map x ≤ maximalIdeal R := Ideal.map_le_iff_le_comap.2 h𝔰.le
  obtain ⟨B, _, ff, u, c, et⟩ : ∃ (B : Type) (_ : CommRing B) (_ : FFinite p B) (u : A →+* B), AdicCompletionLimits.IsLocalisedAdicCompletion 𝔰 𝔰.primeCompl u ∧ PEtale p u :=
    ⟨_, _, inferInstance, _, AdicCompletionLimits.isCpl (I := 𝔰) (M := 𝔰.primeCompl) (Localization.AtPrime 𝔰), (PEtale.adicCompletion _ _ _).comp (Stalk.etale_loc _)⟩
  obtain ⟨lo, m, -⟩ := c.isLocalRing le_rfl
  have cnl : IsCNL B := @IsCNL.mk B _ lo c.noetherian (m ▸ c.complete)
  obtain ⟨g, rfl⟩ := c.lift (y := x) ⟨ArtinAllFields.complete_of_le (J := maximalIdeal R) inferInstance (IsNoetherian.noetherian _) (le.trans Ideal.le_radical),
    fun a ha => not_not.1 fun k => ha (h𝔰.ge k)⟩
  exact ⟨B, _, cnl, ff, u, g, ⟨cnl, residue_surjective, et, c.flat⟩,
    ⟨fun b hb => not_not.1 fun k => le (by rw [← Ideal.map_map, m]; exact Ideal.mem_map_of_mem g k) hb⟩,
    c.flat_of_comp (le.trans (maximalIdeal_le_jacobson _)), rfl⟩

end ArtinAllFields.CyclicPatchedModules.Sd
