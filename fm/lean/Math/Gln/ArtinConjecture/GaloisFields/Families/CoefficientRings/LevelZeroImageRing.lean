import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroComparison
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.ImageRing
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.WeightGroup
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Topology NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BaseImageSubring
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

lemma roots_ext {p : ℕ} [Fact p.Prime] (M : ℕ) (hM : 0 < M) :
    ∃ E : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E ∧ ∀ x : Ql p, x ^ M = 1 → x ∈ E := by
  let R : Set (Ql p) := {x | x ^ M = 1}
  have hR : R.Finite := by
    refine Set.Finite.subset (Polynomial.nthRoots M (1 : Ql p)).toFinset.finite_toSet ?_
    intro x hx
    exact Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hM).2 hx)
  have := hR.to_subtype
  exact ⟨IntermediateField.adjoin ℚ_[p] R,
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    fun x hx => IntermediateField.subset_adjoin _ _ hx⟩

lemma closed_E (E : IntermediateField ℚ_[B.p] (Ql B.p)) [FiniteDimensional ℚ_[B.p] E] :
    IsClosed (E : Set (Ql B.p)) :=
  have : FiniteDimensional ℚ_[B.p] E.toSubalgebra.toSubmodule := inferInstanceAs (FiniteDimensional ℚ_[B.p] E)
  Submodule.closed_of_finiteDimensional E.toSubalgebra.toSubmodule

lemma emb_in {v : RamanujanSelberg.Pl D.F} (σ : Emb (D := D) v) (E : IntermediateField ℚ_[B.p] (Ql B.p))
    [FiniteDimensional ℚ_[B.p] E] (hK : ∀ (s : D.K →+* Ql B.p) x, s x ∈ E) (y : v.adicCompletion D.F) :
    σ.1 y ∈ E := by
  refine DenseRange.induction_on (p := fun y => σ.1 y ∈ E) (HeightOneSpectrum.denseRange_algebraMap (K := D.F) v) y
    ((closed_E E).preimage σ.2) fun a => ?_
  letI : Algebra D.F (Ql B.p) := σ.res.toAlgebra
  have : Algebra.IsAlgebraic D.F D.K := Algebra.IsAlgebraic.tower_top (K := ℚ) D.F
  let s : D.K →ₐ[D.F] Ql B.p := IsAlgClosed.lift
  have e : σ.res a = s (algebraMap D.F D.K a) := (s.commutes a).symm
  exact e ▸ hK s.toRingHom _

lemma mu_ext (χ : Arith D)
    (h : IsOfFinOrder χ.μ ∨ (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)) :
    ∃ E : IntermediateField ℚ_[B.p] (Ql B.p), FiniteDimensional ℚ_[B.p] E ∧ c.Ep ≤ E ∧
      ∀ d : WeightGroup D, ((χ.μ d : (Ql B.p)ˣ) : Ql B.p) ∈ E := by
  have := c.fin
  rcases h with hμ | ⟨-, hK⟩
  · obtain ⟨N, hN, eN⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
    obtain ⟨E, hE, hR⟩ := roots_ext (p := B.p) N hN
    exact ⟨c.Ep ⊔ E, inferInstance, le_sup_left, fun d => (le_sup_right : E ≤ c.Ep ⊔ E) (hR _ (by
      rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, eN]; simp))⟩
  · have := ArtinGaloisProofs.F8R_S.finite_P D
    have := Fintype.ofFinite D.P
    obtain ⟨E, hE, hR⟩ := roots_ext (p := B.p) (∏ v : D.P, orderOf (χ.χ v))
      (Finset.prod_pos fun v _ => (χ.fχ v).orderOf_pos)
    refine ⟨c.Ep ⊔ E, inferInstance, le_sup_left, fun d => ?_⟩
    induction d using QuotientGroup.induction_on with
    | H y =>
      have key : ∀ (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ),
          ((χ.μ (QuotientGroup.mk (atv v x)) : (Ql B.p)ˣ) : Ql B.p) ∈ c.Ep ⊔ E := by
        intro v x
        rw [χ.eq]
        refine mul_mem ((le_sup_right : E ≤ c.Ep ⊔ E) (hR _ ?_)) ((le_sup_left : c.Ep ≤ c.Ep ⊔ E) ?_)
        · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun v : D.P => orderOf (χ.χ v)) (Finset.mem_univ v)
          rw [hk, pow_mul, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, pow_orderOf_eq_one]; simp
        · exact finprod_induction (fun z : Ql B.p => z ∈ c.Ep) (one_mem _) (fun a b ha hb => mul_mem ha hb)
            fun σ => zpow_mem (emb_in σ c.Ep hK _) _
      have hy : y = ∏ v, atv v (y v) := (Finset.univ_prod_mulSingle y).symm
      rw [hy]
      have e : ((χ.μ ((∏ v, atv v (y v) : ∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) : WeightGroup D) : (Ql B.p)ˣ) :
          Ql B.p) = ∏ v, ((χ.μ (QuotientGroup.mk (atv v (y v))) : (Ql B.p)ˣ) : Ql B.p) :=
        map_prod ((Units.coeHom (Ql B.p)).comp (χ.μ.comp (QuotientGroup.mk' _))) _ _
      exact e ▸ prod_mem fun v _ => key v _

lemma compactSpace_Wg (D : Datum B) : CompactSpace (WeightGroup D) :=
  have := fun v : D.P => ArtinGaloisProofs.F8R_S.compactSpace_O v.1
  Quotient.compactSpace

lemma mu_norm (χ : Arith D) (g : WeightGroup D) : ‖((χ.μ g : (Ql B.p)ˣ) : Ql B.p)‖ = 1 := by
  have := compactSpace_Wg D
  obtain ⟨C, hC⟩ := (isCompact_range χ.cμ).isBounded.exists_norm_le
  have h : ∀ g : WeightGroup D, ‖((χ.μ g : (Ql B.p)ˣ) : Ql B.p)‖ ≤ 1 := fun g => by
    by_contra hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (lt_of_not_ge hg)
    have h1 := hC _ ⟨g ^ n, rfl⟩
    simp only [map_pow, Units.val_pow_eq_pow_val, norm_pow] at h1
    exact absurd h1 (not_le.2 hn)
  refine le_antisymm (h g) (not_lt.1 fun hl => ?_)
  have h1 := h g⁻¹
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h1
  exact absurd h1 (not_le.2 (one_lt_inv₀ (norm_pos_iff.2 (Units.ne_zero _)) |>.2 hl))

lemma ext_le {χ : Arith D} {f : WeightIwasawaAlgebra D c →+* Ql B.p} (hf : IsIwasawaCharacterExtension χ f) (x : WeightIwasawaAlgebra D c) : ‖f x‖ ≤ 1 := by
  obtain ⟨U, hU⟩ := hf.2.2 0
  obtain ⟨y, hy, hn⟩ : ∃ y : WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U y = ArtinSoluble.Iwasawa.proj U x ∧ ‖f y‖ ≤ 1 := by
    induction ArtinSoluble.Iwasawa.proj U x using ArtinSoluble.Iwasawa.Level.induction with
    | single g a =>
      refine ⟨algebraMap c.O _ a * gl g, ?_, ?_⟩
      · rw [map_mul, AlgHom.commutes, ArtinSoluble.Iwasawa.proj_of]; simp
      · rw [map_mul, norm_mul, hf.1, hf.2.1, mu_norm, mul_one]; exact ArtinGaloisProofs.F8E_7a.O_le a
    | add a b ha hb =>
      obtain ⟨y, hy, hn⟩ := ha
      obtain ⟨z, hz, hm⟩ := hb
      exact ⟨y + z, by rw [map_add, hy, hz], by
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn hm)⟩
  have h := hU (x - y) (by rw [map_sub, hy, sub_self])
  have e : f x = f (x - y) + f y := by rw [← map_add, sub_add_cancel]
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using h) hn)

lemma algebraMap_levelZero_surjective (x : LevelWeightDiamondAlgebra D c 0) : ∃ s : WeightIwasawaAlgebra D c, algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) s = x := by
  have : Subsingleton (DiamondGroupModPow D 0) := inferInstanceAs (Subsingleton (Fin D.r → ZMod 1))
  have : ∀ y : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0), ∃ s : WeightIwasawaAlgebra D c,
      algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0)) s = y := fun y => by
    induction y using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨s, rfl⟩ := ha
      obtain ⟨t, rfl⟩ := hb
      exact ⟨s + t, map_add _ _ _⟩
    | single d s => exact ⟨s, by rw [Subsingleton.elim d 1]; simp⟩
  exact this x

theorem _root_.ArtinGalois.Fam.aInt0c_holds : ArtinGalois.Fam.AInt0c := by
  unfold ArtinGalois.Fam.AInt0c
  intro B D c χ f0 _ hh hev
  have := c.fin
  obtain ⟨E, hE, hle, hμ⟩ := mu_ext (c := c) χ hh
  have hEc := closed_E E
  have hin : ∀ x, f0 x ∈ E := fun x => by
    obtain ⟨s, rfl⟩ := algebraMap_levelZero_surjective x
    exact ArtinGaloisProofs.CoefficientImageRing.extension_mem_of_isClosed hev.1 E hEc (fun o => hle o.2.1) hμ s
  have h1 : ∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1 := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨s, rfl⟩ := algebraMap_levelZero_surjective x
    exact ext_le hev.1 s
  have hz : ∀ z : ℚ_[B.p], ‖z‖ ≤ 1 → algebraMap ℚ_[B.p] (Ql B.p) z ∈ f0.range := by
    intro z hz
    have hv : (Valued.v : Valuation (Ql B.p) NNReal) (algebraMap ℚ_[B.p] (Ql B.p) z) ≤ 1 := by
      rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, PadicAlgCl.norm_extends]
      exact hz
    exact ⟨algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) (algebraMap c.O (WeightIwasawaAlgebra D c) ⟨_, c.Ep.algebraMap_mem z, hv⟩),
      hev.1.1 _⟩
  have hA : IsCompact (f0.range : Set (Ql B.p)) :=
    ArtinGaloisProofs.CoefficientImageRing.compact_ring _ E (fun a ⟨x, hx⟩ => hx ▸ hin x) (fun a ha => h1 ⟨a, ha⟩) hz
  have hp0 : (0 : ℝ) < ‖((B.p : ℕ) : Ql B.p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : B.p.Prime).ne_zero)
  have hp1 : ‖((B.p : ℕ) : Ql B.p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt)
  exact ⟨h1, ArtinGaloisProofs.CoefficientImageRing.unit_of_norm_one _ hA, ArtinGaloisProofs.CoefficientImageRing.filt _ hA h1 _ hp0 hp1⟩

end ArtinGaloisProofs.BaseImageSubring
