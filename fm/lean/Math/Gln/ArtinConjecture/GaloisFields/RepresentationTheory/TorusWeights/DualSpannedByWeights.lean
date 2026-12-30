import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DualTorusWeights
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem phi_or (ι : D.K →+* ℂ) : Phi D j ι ∨ Phi D j (cj D ι) := by
  let a : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom
  let b : B.E →+* ℂ := j.comp B.E.val.toRingHom
  have hne : b ≠ ComplexEmbedding.conjugate b := fun h =>
    InfinitePlace.isComplex_mk_iff.1 (IsTotallyComplex.isComplex (InfinitePlace.mk b)) h.symm
  have hcard : Fintype.card (B.E →+* ℂ) = 2 := by rw [NumberField.Embeddings.card, B.dE]
  have hu : ({b, ComplexEmbedding.conjugate b} : Finset (B.E →+* ℂ)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hcard])
  have ha : a = b ∨ a = ComplexEmbedding.conjugate b := by
    simpa using hu.ge (Finset.mem_univ a)
  rcases ha with ha | ha
  · left
    intro x hx
    exact RingHom.congr_fun ha ⟨x, hx⟩
  · right
    intro x hx
    have h1 : ι x = starRingEnd ℂ (j x) := RingHom.congr_fun ha ⟨x, hx⟩
    show starRingEnd ℂ (ι x) = j x
    rw [h1, Complex.conj_conj]

abbrev ComplexGLProduct₂ : Type := (D.K →+* ℂ) → GL (Fin D.N) ℂ

theorem eq_diagonal_of_inCompactTorus {k : ComplexGLProduct₂ D} (hk : InCompactTorus D k) (ι : D.K →+* ℂ) :
    (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) = Matrix.diagonal fun a => (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) a a := by
  ext a b
  by_cases h : a = b
  · subst h; simp
  · simp [h, hk.2 ι a b h]

theorem inv_val {k : ComplexGLProduct₂ D} (hk : InCompactTorus D k) (ι : D.K →+* ℂ) :
    (((k ι)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = star (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) :=
  Units.inv_eq_of_mul_eq_one_right (Matrix.mem_unitaryGroup_iff.1 (hk.1 ι).2)

def Tor : Subgroup (ComplexGLProduct₂ D) where
  carrier := {k | InCompactTorus D k}
  one_mem' := ⟨fun ι => ⟨rfl, by simp [one_mem]⟩, fun ι a b h => by simp [Matrix.one_apply_ne h]⟩
  mul_mem' {k l} hk hl := by
    refine ⟨fun ι => ⟨by simp [(hk.1 ι).1, (hl.1 ι).1], ?_⟩, fun ι a b h => ?_⟩
    · simpa using mul_mem (hk.1 ι).2 (hl.1 ι).2
    · rw [Pi.mul_apply, Units.val_mul, eq_diagonal_of_inCompactTorus D hk ι, eq_diagonal_of_inCompactTorus D hl ι, Matrix.diagonal_mul_diagonal]
      simp [h]
  inv_mem' {k} hk := by
    refine ⟨fun ι => ⟨by simp [(hk.1 ι).1], ?_⟩, fun ι a b h => ?_⟩
    · rw [Pi.inv_apply, inv_val D hk ι]
      exact Unitary.star_mem (hk.1 ι).2
    · rw [Pi.inv_apply, inv_val D hk ι, Matrix.star_apply, hk.2 ι b a (Ne.symm h), star_zero]

theorem diag_mul (k l : Tor D) (ι : D.K →+* ℂ) (a : Fin D.N) :
    (((k * l : Tor D) : ComplexGLProduct₂ D) ι : Matrix (Fin D.N) (Fin D.N) ℂ) a a =
      ((k : ComplexGLProduct₂ D) ι : Matrix (Fin D.N) (Fin D.N) ℂ) a a * ((l : ComplexGLProduct₂ D) ι : Matrix (Fin D.N) (Fin D.N) ℂ) a a := by
  rw [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, eq_diagonal_of_inCompactTorus D k.2 ι, eq_diagonal_of_inCompactTorus D l.2 ι,
    Matrix.diagonal_mul_diagonal]
  simp

theorem diag_ne (k : Tor D) (ι : D.K →+* ℂ) (a : Fin D.N) : ((k : ComplexGLProduct₂ D) ι : Matrix (Fin D.N) (Fin D.N) ℂ) a a ≠ 0 := by
  intro h
  have h2 := diag_mul D k k⁻¹ ι a
  rw [mul_inv_cancel, h, zero_mul] at h2
  simp at h2

def chi (e : (D.K →+* ℂ) → Fin D.N → ℤ) : Tor D →* ℂ where
  toFun k := CompactTorusCharacter D j e (k : ComplexGLProduct₂ D)
  map_one' := by simp [CompactTorusCharacter]
  map_mul' k l := by simp only [CompactTorusCharacter, diag_mul, mul_zpow, Finset.prod_mul_distrib]

theorem chi_add (e f : (D.K →+* ℂ) → Fin D.N → ℤ) (k : Tor D) :
    chi D j (e + f) k = chi D j e k * chi D j f k := by
  show CompactTorusCharacter D j (e + f) (k : ComplexGLProduct₂ D) = CompactTorusCharacter D j e (k : ComplexGLProduct₂ D) * CompactTorusCharacter D j f (k : ComplexGLProduct₂ D)
  simp only [CompactTorusCharacter, Pi.add_apply, zpow_add₀ (diag_ne D k _ _), Finset.prod_mul_distrib]

theorem chi_zero (k : Tor D) : chi D j 0 k = 1 := by
  show CompactTorusCharacter D j 0 (k : ComplexGLProduct₂ D) = 1
  simp [CompactTorusCharacter]

theorem chi_inv (e : (D.K →+* ℂ) → Fin D.N → ℤ) (k : Tor D) : chi D j e k⁻¹ = chi D j (-e) k := by
  have h1 : chi D j e k⁻¹ * chi D j e k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : chi D j (-e) k * chi D j e k = 1 := by rw [← chi_add, neg_add_cancel, chi_zero]
  have h3 : chi D j e k ≠ 0 := right_ne_zero_of_mul_eq_one h1
  exact mul_right_cancel₀ h3 (h1.trans h2.symm)

theorem chi_single (ι : D.K →+* ℂ) (hι : Phi D j ι) (a : Fin D.N) (n : ℤ) (k : Tor D) :
    chi D j (Pi.single ι (Pi.single a n)) k = ((k : ComplexGLProduct₂ D) ι : Matrix (Fin D.N) (Fin D.N) ℂ) a a ^ n := by
  show CompactTorusCharacter D j _ (k : ComplexGLProduct₂ D) = _
  unfold CompactTorusCharacter
  rw [Finset.prod_eq_single ι (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (fun h => absurd (by simp [hι]) h),
    Finset.prod_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp

def TorusCharacterSpan : Submodule ℂ (Tor D → ℂ) := Submodule.span ℂ (Set.range fun e => (chi D j e : Tor D → ℂ))

theorem one_mem_Cs : (1 : Tor D → ℂ) ∈ TorusCharacterSpan D j :=
  Submodule.subset_span ⟨0, funext fun k => chi_zero D j k⟩

theorem mul_mem_Cs {f g : Tor D → ℂ} (hf : f ∈ TorusCharacterSpan D j) (hg : g ∈ TorusCharacterSpan D j) : f * g ∈ TorusCharacterSpan D j := by
  have h : TorusCharacterSpan D j * TorusCharacterSpan D j ≤ TorusCharacterSpan D j := by
    unfold TorusCharacterSpan
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.2
    rintro x ⟨u, ⟨e, rfl⟩, v, ⟨e', rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨e + e', funext fun k => chi_add D j e e' k⟩
  exact h (Submodule.mul_mem_mul hf hg)

def TorusPolynomialAlgebra : Subalgebra ℂ (Tor D → ℂ) :=
  (TorusCharacterSpan D j).toSubalgebra (one_mem_Cs D j) fun _ _ hf hg => mul_mem_Cs D j hf hg

theorem entry_mem (ι : D.K →+* ℂ) (a b : Fin D.N) :
    (fun k : Tor D => ((k : ComplexGLProduct₂ D) ι : Matrix (Fin D.N) (Fin D.N) ℂ) a b) ∈ TorusPolynomialAlgebra D j := by
  by_cases h : a = b
  · subst h
    rcases phi_or D j ι with hp | hp
    · exact Submodule.subset_span ⟨Pi.single ι (Pi.single a 1), funext fun k => by simp [chi_single D j ι hp a 1 k]⟩ 
    · refine Submodule.subset_span ⟨Pi.single (cj D ι) (Pi.single a 1), funext fun k => ?_⟩
      simp [chi_single D j _ hp a 1 k, (k.2.1 ι).1]
  · have h0 : (fun k : Tor D => ((k : ComplexGLProduct₂ D) ι : Matrix (Fin D.N) (Fin D.N) ℂ) a b) = 0 := funext fun k => k.2.2 ι a b h
    rw [h0]
    exact zero_mem _

theorem inv_mem_Cs {f : Tor D → ℂ} (hf : f ∈ TorusCharacterSpan D j) : (fun k => f k⁻¹) ∈ TorusCharacterSpan D j := by
  unfold TorusCharacterSpan at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    exact Submodule.subset_span ⟨-e, funext fun k => (chi_inv D j e k).symm⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact (TorusCharacterSpan D j).smul_mem c hx

theorem det_eq (k : Tor D) (ι : D.K →+* ℂ) :
    ((k : ComplexGLProduct₂ D) ι : Matrix (Fin D.N) (Fin D.N) ℂ).det = ∏ a, ((k : ComplexGLProduct₂ D) ι : Matrix (Fin D.N) (Fin D.N) ℂ) a a := by
  conv_lhs => rw [eq_diagonal_of_inCompactTorus D k.2 ι, Matrix.det_diagonal]

theorem coef_mem {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ (ComplexGLProduct₂ D) V) (v : V) (ℓ : Module.Dual ℂ V)
    (h : ∃ P : MvPolynomial ((D.K →+* ℂ) × Fin D.N × Fin D.N) ℂ, ∃ m : ℕ,
      ∀ k, ℓ (ρi k v) = MvPolynomial.eval (fun x => ((k x.1 : Matrix (Fin D.N) (Fin D.N) ℂ) x.2.1 x.2.2)) P /
        ∏ ι, ((k ι : Matrix (Fin D.N) (Fin D.N) ℂ).det) ^ m) :
    (fun k : Tor D => ℓ (ρi (k : ComplexGLProduct₂ D) v)) ∈ TorusPolynomialAlgebra D j := by
  obtain ⟨P, m, hP⟩ := h
  let F : Tor D → ℂ := fun k =>
    MvPolynomial.eval (fun x => (((k : ComplexGLProduct₂ D) x.1 : Matrix (Fin D.N) (Fin D.N) ℂ) x.2.1 x.2.2)) P
  have hF : F ∈ TorusPolynomialAlgebra D j := by
    have hX : ∀ Q : MvPolynomial ((D.K →+* ℂ) × Fin D.N × Fin D.N) ℂ, (fun k : Tor D =>
        MvPolynomial.eval (fun x => (((k : ComplexGLProduct₂ D) x.1 : Matrix (Fin D.N) (Fin D.N) ℂ) x.2.1 x.2.2)) Q) ∈ TorusPolynomialAlgebra D j := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
        convert (TorusPolynomialAlgebra D j).algebraMap_mem c using 1
        funext k; simp
      | add p q hp hq =>
        convert (TorusPolynomialAlgebra D j).add_mem hp hq using 1
        funext k; simp
      | mul_X p i hp =>
        convert (TorusPolynomialAlgebra D j).mul_mem hp (entry_mem D j i.1 i.2.1 i.2.2) using 1
        funext k; simp
    exact hX P
  let Dt : Tor D → ℂ := fun k => ∏ ι, (((k : ComplexGLProduct₂ D) ι : Matrix (Fin D.N) (Fin D.N) ℂ).det) ^ m
  have hD : Dt ∈ TorusPolynomialAlgebra D j := by
    have : Dt = ∏ ι : D.K →+* ℂ, (∏ a, fun k : Tor D => ((k : ComplexGLProduct₂ D) ι : Matrix (Fin D.N) (Fin D.N) ℂ) a a) ^ m := by
      funext k; simp [Dt, det_eq, Finset.prod_apply]
    rw [this]
    exact prod_mem fun ι _ => pow_mem (prod_mem fun a _ => entry_mem D j ι a a) m
  have hDm : ∀ k l, Dt (k * l) = Dt k * Dt l := by
    intro k l
    simp [Dt, Matrix.det_mul, mul_pow, Finset.prod_mul_distrib]
  have hD1 : Dt 1 = 1 := by simp [Dt]
  have hinv : ∀ k, Dt k⁻¹ = (Dt k)⁻¹ := fun k =>
    eq_inv_of_mul_eq_one_left (by rw [← hDm, inv_mul_cancel, hD1])
  have e : (fun k : Tor D => ℓ (ρi (k : ComplexGLProduct₂ D) v)) = F * fun k => Dt k⁻¹ := by
    funext k
    rw [Pi.mul_apply, hinv, hP, div_eq_mul_inv]
  rw [e]
  exact (TorusPolynomialAlgebra D j).mul_mem hF (inv_mem_Cs D j hD)

theorem dual_mem {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρi : Representation ℂ (ComplexGLProduct₂ D) V)
    (hc : ∀ v (ℓ : Module.Dual ℂ V), (fun k : Tor D => ℓ (ρi (k : ComplexGLProduct₂ D) v)) ∈ TorusPolynomialAlgebra D j)
    (ℓ : Module.Dual ℂ V) : ℓ ∈ Submodule.span ℂ {ℓ : Module.Dual ℂ V | ∃ e, HasDualTorusWeight D j ρi e ℓ} := by
  let bs := Module.finBasis ℂ V
  let R : Set (Tor D →* ℂ) := Set.range (chi D j)
  have hs : ∀ i, ∃ c : (Tor D →* ℂ) →₀ ℂ, (↑c.support : Set (Tor D →* ℂ)) ⊆ R ∧
      ∀ k : Tor D, ℓ (ρi (k : ComplexGLProduct₂ D)⁻¹ (bs i)) = c.sum fun χ x => x * χ k := by
    intro i
    have h := inv_mem_Cs D j (hc (bs i) ℓ)
    have h2 : (fun k : Tor D => ℓ (ρi (k : ComplexGLProduct₂ D)⁻¹ (bs i))) ∈
        Submodule.span ℂ ((fun χ : Tor D →* ℂ => (χ : Tor D → ℂ)) '' R) := by
      have he : (fun χ : Tor D →* ℂ => (χ : Tor D → ℂ)) '' R = Set.range fun e => (chi D j e : Tor D → ℂ) :=
        (Set.range_comp _ _).symm
      rw [he]
      exact h
    obtain ⟨c, hc1, hc2⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h2
    refine ⟨c, (Finsupp.mem_supported ℂ c).1 hc1, fun k => ?_⟩
    have h3 := congrFun hc2 k
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
    exact h3.symm
  choose c hc1 hc2 using hs
  let S : Finset (Tor D →* ℂ) := Finset.univ.biUnion fun i => (c i).support
  let mc : (Tor D →* ℂ) → Module.Dual ℂ V := fun χ => bs.constr ℂ fun i => c i χ
  have hm : ∀ k : Tor D, ℓ ∘ₗ ρi (k : ComplexGLProduct₂ D)⁻¹ = ∑ χ ∈ S, χ k • mc χ := by
    intro k
    refine bs.ext fun i => ?_
    rw [LinearMap.comp_apply, hc2 i k, LinearMap.sum_apply,
      Finsupp.sum_of_support_subset (c i) (Finset.subset_biUnion_of_mem (fun i => (c i).support) (Finset.mem_univ i))
        _ (by simp)]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp [mc, mul_comm]
  have hw : ∀ χ ∈ S, ∀ k : Tor D, mc χ ∘ₗ ρi (k : ComplexGLProduct₂ D)⁻¹ = χ k • mc χ := by
    intro χ hχ k
    refine LinearMap.ext fun v => ?_
    have li : LinearIndependent ℂ (fun φ : Tor D →* ℂ => (φ : Tor D → ℂ)) := linearIndependent_monoidHom (Tor D) ℂ
    have hz : ∑ φ ∈ S, (mc φ (ρi (k : ComplexGLProduct₂ D)⁻¹ v) - φ k * mc φ v) • (φ : Tor D → ℂ) = 0 := by
      funext l
      have h1 := LinearMap.congr_fun (hm l) (ρi (k : ComplexGLProduct₂ D)⁻¹ v)
      have h2 := LinearMap.congr_fun (hm (k * l)) v
      rw [Subgroup.coe_mul, mul_inv_rev, map_mul] at h2
      simp only [LinearMap.comp_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, map_mul] at h1 h2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib,
        sub_eq_zero]
      calc ∑ φ ∈ S, mc φ (ρi (k : ComplexGLProduct₂ D)⁻¹ v) * φ l = ∑ φ ∈ S, φ l * mc φ (ρi (k : ComplexGLProduct₂ D)⁻¹ v) := by
            simp only [mul_comm]
        _ = ℓ (ρi (l : ComplexGLProduct₂ D)⁻¹ (ρi (k : ComplexGLProduct₂ D)⁻¹ v)) := h1.symm
        _ = ∑ φ ∈ S, φ k * φ l * mc φ v := h2
        _ = ∑ φ ∈ S, φ k * mc φ v * φ l := Finset.sum_congr rfl fun φ _ => by ring
    have := linearIndependent_iff'.1 li S _ hz χ hχ
    simpa [sub_eq_zero] using this
  have he : ℓ = ∑ χ ∈ S, mc χ := by
    have := hm 1
    simpa [Module.End.one_eq_id] using this
  rw [he]
  refine Submodule.sum_mem _ fun χ hχ => Submodule.subset_span ?_
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hχ
  obtain ⟨e, rfl⟩ := hc1 i hi
  refine ⟨e, fun k hk => ?_⟩
  exact hw _ hχ ⟨k, hk⟩

end ArtinGaloisProofs.DualTorusWeights

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem dualSpannedByWeights_holds : ArtinGalois.HarmonicFormComparison.DualSpannedByWeights := by
  unfold ArtinGalois.HarmonicFormComparison.DualSpannedByWeights
  intro B D j wt V _ _ σ ρi hwt hext
  obtain ⟨l, e, -⟩ := hwt
  have : FiniteDimensional ℂ V := Module.Finite.equiv e.symm
  refine ⟨inferInstance, ?_⟩
  rw [eq_top_iff]
  intro ℓ _
  exact ArtinGaloisProofs.DualTorusWeights.dual_mem D j ρi (fun v ℓ => ArtinGaloisProofs.DualTorusWeights.coef_mem D j ρi v ℓ (hext.2 v ℓ)) ℓ

end ArtinGalois.HarmonicFormComparison
