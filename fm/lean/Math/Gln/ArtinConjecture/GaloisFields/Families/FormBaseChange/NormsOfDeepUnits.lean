import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.Statements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8f_lev

theorem isIntegralElem_map₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : R} (h : IsIntegral ℤ a) :
    (Int.castRingHom S).IsIntegralElem (f a) := h.map f.toIntAlgHom

theorem isIntegral_of_isIntegralElem_intCast {S : Type} [CommRing S] [Algebra ℤ S] {a : S} (h : (Int.castRingHom S).IsIntegralElem a) :
    IsIntegral ℤ a := by
  rw [IsIntegral, RingHom.ext_int (algebraMap ℤ S) (Int.castRingHom S)]
  exact h

theorem norm_one_add {K L : Type} [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L]
    (c : K) (a : L) (hc : (Int.castRingHom K).IsIntegralElem c) (ha : (Int.castRingHom L).IsIntegralElem a) :
    ∃ s : K, (Int.castRingHom K).IsIntegralElem s ∧ Algebra.norm K (1 + algebraMap K L c * a) = 1 + c * s := by
  replace hc : IsIntegral ℤ c := hc
  replace ha : IsIntegral ℤ a := ha
  by_cases h0 : c = 0
  · exact ⟨0, isIntegral_zero, by simp [h0]⟩
  let C : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) c
  have hC : IsIntegral ℤ C := hc.map (algebraMap K (AlgebraicClosure K)).toIntAlgHom
  have key : ∀ t : Finset (L →ₐ[K] AlgebraicClosure K),
      ∃ S, IsIntegral ℤ S ∧ ∏ σ ∈ t, (1 + C * σ a) = 1 + C * S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, isIntegral_zero, by simp⟩
    | @insert σ t hσ ih =>
      obtain ⟨S, hS, e⟩ := ih
      have hσa : IsIntegral ℤ (σ a) := ha.map σ.toRingHom.toIntAlgHom
      exact ⟨σ a + S + C * σ a * S, (hσa.add hS).add ((hC.mul hσa).mul hS), by rw [Finset.prod_insert hσ, e]; ring⟩
  obtain ⟨S, hS, e⟩ := key Finset.univ
  have hN := Algebra.norm_eq_prod_embeddings K (AlgebraicClosure K) (1 + algebraMap K L c * a)
  simp only [map_add, map_one, map_mul, AlgHom.commutes] at hN
  rw [e] at hN
  refine ⟨(Algebra.norm K (1 + algebraMap K L c * a) - 1) / c, ?_, by field_simp; ring⟩
  refine (isIntegral_algHom_iff (algebraMap K (AlgebraicClosure K)).toIntAlgHom
    (algebraMap K (AlgebraicClosure K)).injective).1 ?_
  show IsIntegral ℤ (algebraMap K (AlgebraicClosure K) _)
  rw [map_div₀, map_sub, hN, map_one, add_sub_cancel_left,
    mul_div_cancel_left₀ S ((map_ne_zero _).2 h0)]
  exact hS

theorem deep {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : RamanujanSelberg.Pl K)
    (e : LocalCorrespondence.Ext (LocalCorrespondence.lf (w.under (𝓞 F))) (LocalCorrespondence.lf w)) (he : e.Over) (c : 𝓞 F) (u : (LocalCorrespondence.lf w).K)
    (hu : Valued.v (u - 1) ≤ Valued.v (e.f (algebraMap F _ (c : F)))) :
    Valued.v (e.nm u - 1) ≤ Valued.v (algebraMap F ((w.under (𝓞 F)).adicCompletion F) (c : F)) := by
  have hf : WeilDeligneTheory.F.Ex (algebraMap F K) (v := w.under (𝓞 F)) (w := w) e.f := ⟨e.cont, he⟩
  have hm : w ∈ AutomorphicRepresentationsGL.placesOver₃ K (w.under (𝓞 F)) := AutomorphicRepresentationsGL.mem_placesOver_iff₃.2 rfl
  have hnm : ∀ b, e.nm b = AutomorphicRepresentationsGL.nmL (w.under (𝓞 F)) w b := fun b => by rw [AutomorphicRepresentationsGL.localNorm_eq hf]; rfl
  set C := e.f (algebraMap F _ (c : F)) with hC
  obtain ⟨t, ht, rfl⟩ : ∃ t, Valued.v t ≤ 1 ∧ 1 + C * t = u := by
    by_cases h : C = 0
    · refine ⟨0, by simp, ?_⟩
      rw [h, map_zero, le_zero_iff, Valuation.zero_iff, sub_eq_zero] at hu
      simp [hu]
    · refine ⟨(u - 1) / C, ?_, by field_simp; ring⟩
      rw [map_div₀]
      exact div_le_one_of_le₀ hu zero_le
  have hcl : IsClosed {t : (LocalCorrespondence.lf w).K | ‖AutomorphicRepresentationsGL.nmL (w.under (𝓞 F)) w (1 + C * t) - 1‖ ≤
      ‖algebraMap F ((w.under (𝓞 F)).adicCompletion F) (c : F)‖} :=
    isClosed_le (((AutomorphicRepresentationsGL.continuous_localNorm hm).comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      continuous_const).norm continuous_const
  have := WeilDeligneTheory.F.int_dense hcl (fun a => ?_) ht
  · rw [hnm]
    exact Valued.toNormedField.norm_le_iff.1 this
  show ‖_‖ ≤ ‖_‖
  rw [AutomorphicRepresentationsGL.localNorm_eq hf]
  let _ := e.f.toAlgebra
  have := hf.fin
  have : CharZero ((w.under (𝓞 F)).adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  obtain ⟨s, hs, es⟩ := norm_one_add (K := (w.under (𝓞 F)).adicCompletion F) (L := (LocalCorrespondence.lf w).K)
    (algebraMap F _ (c : F)) (algebraMap K (LocalCorrespondence.lf w).K (a : K))
    (isIntegralElem_map₂ (algebraMap F _) c.isIntegral_coe) (isIntegralElem_map₂ (algebraMap K _) a.isIntegral_coe)
  calc ‖_‖ = ‖algebraMap F ((w.under (𝓞 F)).adicCompletion F) (c : F) * s‖ := congrArg norm (sub_eq_iff_eq_add'.2 es)
    _ ≤ _ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (WeilDeligneTheory.F.nle.2 (WeilDeligneTheory.F.int_le (isIntegral_of_isIntegralElem_intCast hs)))

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem normCharacter_zero (u : x.W) : LocalCorrespondence.LF.nrm (0 : ℂ) u = 1 := by simp [LocalCorrespondence.LF.nrm]

theorem sum_iff {V : LocalCorrespondence.WD x n} {U : Fin n → LocalCorrespondence.WD x 1} (h : LocalCorrespondence.WD.IsSum U 0 V) (u : x.W) :
    V.ρ u = 1 ↔ ∀ i, (U i).ρ u 0 0 = 1 := by
  obtain ⟨-, j, hj, hji⟩ := h
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a i => j i a 0
  have hcol : ∀ i, M.mulVecLin (Pi.single i 1) = fun a => j i a 0 := fun i => by
    ext a; simp [M]
  have hsur : Function.Surjective M.mulVecLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hj]
    refine iSup_le fun i => ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨Pi.single i (z 0), by ext a; simp [M, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have hinj : Function.Injective M.mulVecLin := LinearMap.injective_iff_surjective.2 hsur
  have hU : ∀ i, (U i).ρ u 0 0 • (fun a => j i a 0) = (V.ρ u).mulVec (fun a => j i a 0) := fun i => by
    have := (hji i).2 u
    simp only [Pi.zero_apply, normCharacter_zero, one_smul] at this
    ext a
    have := congrFun (congrFun this a) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one] at this
    show (U i).ρ u 0 0 * j i a 0 = ∑ b, V.ρ u a b * j i b 0
    rw [this, mul_comm]
  constructor
  · intro hV i
    have h0 : (fun a => j i a 0) ≠ 0 := fun h0 => by
      have := hinj ((hcol i).trans (h0.trans (map_zero M.mulVecLin).symm))
      simpa using congrFun this i
    have := hU i
    rw [hV, Matrix.one_mulVec] at this
    exact smul_left_injective ℂ h0 (this.trans (one_smul ℂ _).symm)
  · intro hi
    refine Matrix.ext_of_mulVec_single fun k => ?_
    obtain ⟨z, hz⟩ := hsur (Pi.single k 1)
    rw [← hz, Matrix.one_mulVec]
    have : (V.ρ u).mulVecLin ∘ₗ M.mulVecLin = M.mulVecLin := LinearMap.pi_ext' fun i => LinearMap.ext_ring (by
      simp only [LinearMap.comp_apply, LinearMap.coe_single]
      rw [hcol, Matrix.mulVecLin_apply, ← hU i, hi, one_smul])
    exact LinearMap.congr_fun this z

theorem iso_one {V U : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.Iso V U) {u : x.W} (hu : V.ρ u = 1) : U.ρ u = 1 := by
  obtain ⟨X, -, hρ⟩ := h
  have := hρ u
  rw [hu, mul_one] at this
  calc U.ρ u = U.ρ u * X.val * X⁻¹.val := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = 1 := by rw [this, Units.mul_inv]

theorem res_one {y : LocalCorrespondence.LF} {e : LocalCorrespondence.Ext x y} {V : LocalCorrespondence.WD x n} {U : LocalCorrespondence.WD y n} (h : LocalCorrespondence.WD.IsRes e V U)
    {u' : y.W} {u : x.W} (hi : e.Im u' u) (hu : V.ρ u = 1) : U.ρ u' = 1 := by
  obtain ⟨X, -, hρ⟩ := h
  have := hρ u' u hi
  rw [hu, mul_one] at this
  calc U.ρ u' = U.ρ u' * X.val * X⁻¹.val := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = 1 := by rw [this, Units.mul_inv]

theorem unr_one {V : LocalCorrespondence.WD x n} (h : V.Unr) {u : x.W} (hu : LocalCorrespondence.LF.deg u = 0) : V.ρ u = 1 := by
  refine Matrix.ext_of_mulVec_single fun k => ?_
  have hk : Pi.single k 1 ∈ V.inv := by rw [h.2]; exact Submodule.mem_top
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf] at hk
  have := LinearMap.mem_ker.1 (hk u hu)
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at this
  exact this

end ArtinGaloisProofs.F8f_lev
