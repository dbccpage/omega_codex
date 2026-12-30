import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiInduction.Shapiro
open scoped TensorProduct
noncomputable section
namespace ArtinAllFields.EF.MC.XiInduction
open ArtinSoluble ArtinSoluble.CA IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {A C G μ : Type} [CommRing A] [CommRing C] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup μ] [TopologicalSpace μ] [IsFiniteZpModule p μ]

variable (p) in
theorem eventually_pow {χ : G →* ℂˣ} (h : IsOfFinOrder χ) : ∀ᶠ e in .atTop, ∀ g, χ g ∈ rootsOfUnity (p ^ e) ℂ := by
  obtain ⟨n, n0, h⟩ := h.exists_pow_eq_one
  obtain ⟨e, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p (Nat.Prime.ne_one Fact.out)
  obtain ⟨u, hu⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 nd))).exists_right_inv
  refine (Filter.eventually_ge_atTop e).mono fun k le g => rootsOfUnity_le_of_dvd (pow_dvd_pow p le) ?_
  obtain ⟨f, rfl⟩ := IsFiniteZpModule.exists_zpow g
  rw [mem_rootsOfUnity, ← hu, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, map_pow, ← pow_mul']
  exact congr($h _)

variable (A) in
theorem exists_ev [DiscreteTopology μ] (ω : μ →* ℂˣ) : ∃ e : Iwasawa A μ →+* ℂ ⊗[ℤ] A, (∀ z, e (of A z) = algebraMap ℂ _ (ω z)) ∧
    ∀ {G : Type} [CommGroup G] [TopologicalSpace G] (χ : G →ₜ* μ) θ, evFin (ω.comp χ.toMonoidHom) θ = e (push A χ θ) := by
  obtain ⟨V, hV⟩ : ∃ V : OpenSubgroup μ, ∀ g, g ∈ V ↔ ω g = 1 := ⟨⟨ω.ker, isOpen_discrete _⟩, fun _ => .rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Level A V →+* ℂ ⊗[ℤ] A, ∀ (g : μ) a, e (.single g a) = (ω g).1 ⊗ₜ a :=
    ⟨evalLevel Algebra.TensorProduct.includeRight.toRingHom ((Units.map (algebraMap ℂ _).toMonoidHom).comp ω) V (by simp +contextual [hV]), by simp⟩
  refine ⟨e.comp (proj V).toRingHom, by simp [he], fun {G} _ _ χ θ => ?_⟩
  have o : IsOpen ((ω.comp χ.toMonoidHom).ker : Set G) := (isOpen_discrete (ω.ker : Set μ)).preimage χ.continuous
  simp only [evFin, dif_pos o, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toGroupRing, AlgHom.comp_apply]
  have le : ∀ g ∈ (⟨_, o⟩ : OpenSubgroup G), χ g ∈ V := fun g => (hV _).2
  rw [proj_push χ ⟨_, o⟩ V le]
  induction proj ⟨_, o⟩ θ using Level.induction with
  | single g a =>
    rw [levelMap_single χ ⟨_, o⟩ V _ g a, he, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    exact Finsupp.sum_single_index (TensorProduct.tmul_zero ..)
  | add x y a b => simp only [map_add, ← a, ← b, MonoidAlgebra.coeff_add]; exact Finsupp.sum_add_index' (by simp) (by simp [TensorProduct.tmul_add])

variable [IsCNL A] [PComplete p A]
include p

theorem hom_ext [IsCNL C] [PComplete p C] (f : Iwasawa A G →+* C) (l : IsLocalHom f) (g : Iwasawa A G →+* C)
    (a : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a)) (b : ∀ x, f (of A x) = g (of A x)) (x) : g x = f x := by
  rw [ringHom_ext' (maximalIdeal C) (PComplete.mem_maximalIdeal p C) (fun x => ?_) a b]
  simpa only [map_sub, map_one] using map_nonunit f (of A x - 1) fun u => by simpa using u.map (aug A G)

scoped instance instIsLocalHomIwasawaRingHomPush (π : G →ₜ* μ) : IsLocalHom (push A π).toRingHom := ⟨(isLocalHom_push π).1⟩

theorem cancel (e : A →+* C) {m x : Iwasawa A G} (h : IsPrimitive m) (k : mapCoeff G e (x * m) = 0) : mapCoeff G e x = 0 := by
  have : IsAdicComplete ((maximalIdeal A).map (algebraMap A (A ⧸ RingHom.ker e))) (A ⧸ RingHom.ker e) :=
    (IsAdicComplete.map_algebraMap_iff ..).2 (isAdicComplete_of_finite _)
  have reg := h.mapCoeff_mem_nonZeroDivisors (algebraMap A _) ((maximalIdeal A).map (algebraMap A (A ⧸ RingHom.ker e)))
    fun a m => Ideal.le_radical (Ideal.mem_map_of_mem _ m)
  have E (x) : mapCoeff G e.kerLift (mapCoeff G (algebraMap A _) x) = mapCoeff G e x := mapCoeff_mapCoeff ..
  rw [← E, map_eq_zero_iff _ (mapCoeff_injective e.kerLift_injective)] at k ⊢
  exact reg.2 _ ((map_mul ..).symm.trans k)

variable (G) in
theorem exists_cancel (e : Iwasawa A μ →+* C) : ∃ q : Iwasawa A (μ × G) →+* Iwasawa C G, (∀ z, q (of A (z, 1)) = algebraMap C _ (e (of A z))) ∧
    ∀ m x y, IsPrimitive (push A (.snd μ G) m) → q (m * x) = q (m * y) → e (push A (.fst μ G) x) = e (push A (.fst μ G) y) := by
  have al (a) : algebraMap A (Iwasawa (Iwasawa A μ) G) a = algebraMap (Iwasawa A μ) _ (algebraMap A _ a) := algebraMap_apply a
  have a : ∀ x, aug _ G (prodEquiv A μ G x) = push A (.fst μ G) x :=
    hom_ext (push A (.fst μ G)).toRingHom inferInstance ((aug _ G).toRingHom.comp (prodEquiv A μ G).toRingHom) (by simp [al]) (by simp [prodEquiv_of])
  have b : ∀ x, mapCoeff G (aug A μ).toRingHom (prodEquiv A μ G x) = push A (.snd μ G) x :=
    hom_ext (push A (.snd μ G)).toRingHom inferInstance ((mapCoeff G (aug A μ).toRingHom).comp (prodEquiv A μ G).toRingHom) (by simp [al]) (by simp [prodEquiv_of])
  refine ⟨(mapCoeff G e).comp (prodEquiv A μ G).toRingHom, by simp [prodEquiv_of], fun m x y h k => ?_⟩
  have : IsLocalHom (aug A μ).toRingHom := ⟨isLocalHom_aug.1⟩
  rw [← b, isPrimitive_mapCoeff] at h
  simpa [aug_mapCoeff, a, sub_eq_zero] using congrArg (aug C G)
    (cancel (x := prodEquiv A μ G (x - y)) e h (by rw [← map_mul, mul_comm, mul_sub, map_sub, map_sub, sub_eq_zero]; exact k))

variable (A G) in
theorem exists_ideal : ∃ P : Ideal (Iwasawa A G), P.IsPrime ∧ ↑p ∈ P ∧ ∀ x, IsPrimitive x ↔ x ∉ P := by
  refine ⟨(nilradical _).comap (mapCoeff G (residue A)), ⟨(Ideal.ne_top_iff_one _).2 (IsPrimitive.of_isUnit isUnit_one),
    fun h => by_contra fun n => isPrimitive_mul.2 (not_or.1 n) h⟩, ?_, fun _ => .rfl⟩
  rw [Ideal.mem_comap, ← map_natCast (algebraMap A _), mapCoeff_algebraMap, (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p A)]; simp

open Gal
variable {E : ImagQuad p} {K F : Fld E}

theorem trace_mon (χ : F.G →* ℂˣ) (g) : (mon K.G χ g).trace = ind K (fun g => (χ g : ℂ)) g := by
  simp only [Matrix.trace, Matrix.diag_apply, mon_eq, ind, finsum_eq_sum_of_fintype]

theorem ind_sub (a b : F.G → ℂ) (g) : ind K (fun g => a g - b g) g = ind K a g - ind K b g := by
  simp only [ind, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib, dite_sub_dite, sub_self]

theorem mon_pow (ex : IsInGaloisPExtension K F) {χ : F.G →* Cˣ} {e} (h : ∀ g, χ g ^ p ^ e = 1) (g) : ∃ e, mon K.G χ g ^ p ^ e = 1 := by
  obtain ⟨n, k⟩ := ex.pow
  refine ⟨n + e, (map_pow ..).symm.trans (mon_one _ _ fun s => ?_)⟩
  obtain ⟨l, hl⟩ : ∃ l : F.G, (s⁻¹ * g ^ p ^ (n + e) * s).1 = (l ^ p ^ e).1 :=
    ⟨⟨_, k _ (s⁻¹ * g * s).2⟩, by simpa [pow_add, pow_mul] using (conj_pow (a := s.1⁻¹) (b := g.1) (i := p ^ (n + e))).symm⟩
  rw [hl]; exact ⟨(l ^ _).2, (map_pow χ l _).trans (h l)⟩

end ArtinAllFields.EF.MC.XiInduction
