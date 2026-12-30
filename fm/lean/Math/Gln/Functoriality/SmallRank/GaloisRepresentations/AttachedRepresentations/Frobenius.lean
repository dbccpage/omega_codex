import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalReciprocity
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

def tF (π : Cusp K (Fin n)) (e : ℤ) (P : Ideal Zb) : Multiset ℂ :=
  if hP : P.IsMaximal then (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).map fun α => (GaloisComparison.qq K P : ℂ) ^ e * α else 0

lemma hp_eq (π : Cusp K (Fin n)) (e : ℤ) {P : Ideal Zb} (hP : P.IsMaximal) :
    hp π e P hP = AutomorphicRepresentationsGL.polyOf (tF π e P) := by
  simp only [hp, tF, hP, dite_true, AutomorphicRepresentationsGL.polyOf, Multiset.map_map, Function.comp_def]

lemma unram_gen {P : Ideal Zb} {R : Rep n (Ol l)} : Unram K P (gen R) ↔ Unram K P R :=
  ⟨fun h g hg => gen_inj (by simpa [gen] using h g hg), fun h g hg => by simp [gen, h g hg]⟩

lemma sph_AE (π : Cusp K (Fin n)) : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ (Sph π) :=
  (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)).imp fun _ h P m o => ⟨m, h P m o m⟩

lemma isAttachedIntegerExponent_iff {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} :
    IsAttachedIntegerExponent π ι e R ↔ IsRep (Gal K) R ∧ AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ (Sph π) ∧ AutomorphicRepresentationsGL.HasFr K ι (gen R) (tF π e) := by
  constructor
  · rintro ⟨r, B, h⟩
    exact ⟨r, ⟨B, fun P m o => (h P m o).1⟩, B, fun P m o =>
      ⟨unram_gen.2 (h P m o).2.1, fun φ hφ => ((h P m o).2.2 φ hφ).trans (hp_eq π e m)⟩⟩
  · rintro ⟨r, ⟨B, s⟩, B', f⟩
    refine ⟨r, B ∪ B', fun P m o => ⟨s P m fun p hp => o p (Finset.mem_union_left _ hp), ?_⟩⟩
    have f := f P m fun p hp => o p (Finset.mem_union_right _ hp)
    exact ⟨unram_gen.1 f.1, fun φ hφ => (f.2 φ hφ).trans (hp_eq π e m).symm⟩

lemma place_point_of_place (v : AutomorphicTensorProduct.Pl K) : (pt K (WeilDeligneTheory.ptV K v).P (WeilDeligneTheory.ptV K v).max).v = v :=
  IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV K v).ov

lemma under_place_point (h : K ≤ K') (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphicTensorProduct.und h (pt K' P hP).v = (pt K P hP).v := by
  refine BaseChangeAndInduction.placeUnder_eq_iff_comap₂.2 ?_
  ext x
  change algebraMap (𝓞 K) Zb x ∈ P ↔ algebraMap (𝓞 K') Zb (RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x) ∈ P
  rfl

lemma absNorm_pt (P : Ideal Zb) (hP : P.IsMaximal) :
    Ideal.absNorm (pt K P hP).v.asIdeal = GaloisComparison.qq K P := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl

lemma fd_pt (h : K ≤ K') (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphicTensorProduct.fd h (pt K' P hP).v = AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P := by
  unfold AutomorphicTensorProduct.fd AutomorphicRepresentationsGL.relativeResidueDegree₂
  rw [show AutomorphicTensorProduct.und h (pt K' P hP).v = (pt K P hP).v from under_place_point h P hP]
  exact congrArg₂ Nat.log (absNorm_pt (K := K) P hP) (absNorm_pt (K := K') P hP)

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

lemma q0 (K : Fld) [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) (e : ℤ) : ((GaloisComparison.qq K P : ℂ) ^ e) ≠ 0 := by
  have := hP
  exact zpow_ne_zero _ (by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne')

lemma frobeniusEigenvalues_pow_eq_iff_satake (hK : K ≤ K') (π : Cusp K (Fin n)) (π' : Cusp K' (Fin n)) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) :
    (tF π e P).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P) = tF π' e P ↔
      AutomorphicTensorProduct.sat (π'.loc (pt K' P hP).v) = (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P) := by
  have := hP
  obtain ⟨f, -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hK P
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow hq]
  simp only [tF, hP, dite_true, Multiset.map_map, Function.comp_def]
  have e1 : ∀ α : ℂ, ((GaloisComparison.qq K P : ℂ) ^ e * α) ^ f = (GaloisComparison.qq K' P : ℂ) ^ e * α ^ f := fun α => by
    rw [mul_pow, hq, Nat.cast_pow]
    congr 1
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
  simp only [e1]
  rw [show (fun α : ℂ => (GaloisComparison.qq K' P : ℂ) ^ e * α ^ f) = (fun x => (GaloisComparison.qq K' P : ℂ) ^ e * x) ∘ (· ^ f) from rfl,
    ← Multiset.map_map, (Multiset.map_injective (mul_right_injective₀ (q0 K' hP e))).eq_iff, eq_comm]

lemma under_eq_place_point (hK : K ≤ K') (w : AutomorphicTensorProduct.Pl K') : AutomorphicTensorProduct.und hK w = (pt K (WeilDeligneTheory.ptV K' w).P (WeilDeligneTheory.ptV K' w).max).v := by
  refine BaseChangeAndInduction.placeUnder_eq_iff_comap₂.2 (Ideal.ext fun x => ?_)
  change algebraMap (𝓞 K) Zb x ∈ (WeilDeligneTheory.ptV K' w).P ↔ RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl hK) x ∈ w.asIdeal
  rw [← show (WeilDeligneTheory.ptV K' w).P.under (𝓞 K') = w.asIdeal from (WeilDeligneTheory.ptV K' w).ov]
  rfl

lemma residueDegree_eq_at_point (hK : K ≤ K') (w : AutomorphicTensorProduct.Pl K') : AutomorphicTensorProduct.fd hK w = AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' (WeilDeligneTheory.ptV K' w).P := by
  unfold AutomorphicTensorProduct.fd AutomorphicRepresentationsGL.relativeResidueDegree₂
  rw [under_eq_place_point hK w]
  refine congrArg₂ Nat.log (absNorm_pt (K := K) _ _) ?_
  rw [← show (WeilDeligneTheory.ptV K' w).P.under (𝓞 K') = w.asIdeal from (WeilDeligneTheory.ptV K' w).ov, Ideal.absNorm_apply,
    Submodule.cardQuot_apply]; rfl

lemma satake_isobaric_singleton (π : Cusp K (Fin n)) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl K) : AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π hn} v = AutomorphicTensorProduct.sat (π.loc v) := by
  simp [AutomorphicTensorProduct.satI]

lemma satake_baseChange_iff_at_prime (hK : K ≤ K') (π : Cusp K (Fin n)) (π' : Cusp K' (Fin n)) (hn : 0 < n) (P : Ideal Zb)
    (hP : P.IsMaximal) (v : AutomorphicTensorProduct.Pl K') (hv : (pt K' P hP).v = v) :
    AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π' hn} v = (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π hn} (AutomorphicTensorProduct.und hK v)).map (· ^ AutomorphicTensorProduct.fd hK v) ↔
      AutomorphicTensorProduct.sat (π'.loc (pt K' P hP).v) = (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P) := by
  subst hv
  simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind, fd_pt hK P hP]
  rw [show AutomorphicTensorProduct.und hK (pt K' P hP).v = (pt K P hP).v from under_place_point hK P hP]

theorem baseChange_iff_isAttachedIntegerExponent {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {e : ℤ} {R : Rep n (Ol l)} (hn : 0 < n) (h : IsAttachedIntegerExponent π ι e R)
    (π' : Cusp K' (Fin n)) (hK : K ≤ K') : IsWeakBaseChangeOf π π' ↔ IsAttachedIntegerExponent π' ι e R := by
  obtain ⟨r, -, f⟩ := isAttachedIntegerExponent_iff.1 h
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K ι (gen R) (tF π e) inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r) f
  have fb := F.2.2.2.1 K' hK inferInstance
  have F' := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K' ι (gen R) _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre (r.mono (Gal_anti hK))) fb
  constructor
  · rintro ⟨h', hn', w⟩
    refine isAttachedIntegerExponent_iff.2 ⟨r.mono (Gal_anti hK), sph_AE π', F'.2.1 _ ?_⟩
    refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance w).imp fun B hB P m o => (frobeniusEigenvalues_pow_eq_iff_satake hK π π' e P m).2 ?_
    exact (satake_baseChange_iff_at_prime h' π π' hn' P m _ rfl).1 (hB P m o m)
  · intro h'
    obtain ⟨-, -, f'⟩ := isAttachedIntegerExponent_iff.1 h'
    have u := F'.2.2.1 _ f'
    refine ⟨hK, hn, ?_⟩
    filter_upwards [AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof u] with w hw
    exact (satake_baseChange_iff_at_prime hK π π' hn _ (WeilDeligneTheory.ptV K' w).max w (place_point_of_place w)).2 ((frobeniusEigenvalues_pow_eq_iff_satake hK π π' e _ (WeilDeligneTheory.ptV K' w).max).1 hw)

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false

section lin
variable {m : ℕ} {A : Type} [Field A] [IsAlgClosed A] {H : Subgroup G} {r r' : Rep m A}

def lin (hr : IsHom H r) : MonoidAlgebra A H →ₐ[A] Matrix (Fin m) (Fin m) A :=
  MonoidAlgebra.lift A _ H ⟨⟨fun g => (r g).val, by simp [hr.one]⟩, fun a b => by simp [hr _ a.2 _ b.2]⟩

lemma lin_of (hr : IsHom H r) (g : H) : lin hr (MonoidAlgebra.of A H g) = (r g).val := by simp [lin]

theorem irr_of_tr (hm : 0 < m) (hr : IsHom H r) (hr' : IsHom H r') (h' : Irr H r')
    (e : ∀ g ∈ H, (r g).val.trace = (r' g).val.trace) : Irr H r := by
  let f := lin hr
  let f' := lin hr'
  have sj' : Function.Surjective f' := fun X => by
    have : Submodule.span A ((fun g => (r' g).val) '' H) ≤ LinearMap.range f'.toLinearMap :=
      Submodule.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, lin_of hr' ⟨g, hg⟩⟩)
    exact this (burnside hm hr' h' ▸ Submodule.mem_top)
  have tr : ∀ a, (f' a).trace = (f a).trace := fun a => by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [lin_of, lin_of, e g g.2]
    | add a b ha hb => simp [ha, hb]
    | smul c a ha => simp [ha]
  have hker : LinearMap.ker f.toLinearMap ≤ LinearMap.ker f'.toLinearMap := fun a ha => by
    simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at ha ⊢
    ext i j
    obtain ⟨b, hb⟩ := sj' (Matrix.single j i 1)
    have := tr (a * b)
    rw [map_mul, map_mul, ha, hb] at this
    simpa [Matrix.trace_mul_single] using this
  have : Module.Finite A (MonoidAlgebra A H ⧸ LinearMap.ker f.toLinearMap) :=
    Module.Finite.equiv f.toLinearMap.quotKerEquivRange.symm
  let q := (LinearMap.ker f.toLinearMap).liftQ f'.toLinearMap hker
  have hq : LinearMap.range q = ⊤ := by
    rw [Submodule.range_liftQ]; exact LinearMap.range_eq_top.2 sj'
  have hfr : Module.finrank A (Matrix (Fin m) (Fin m) A) ≤ Module.finrank A (LinearMap.range f.toLinearMap) :=
    calc Module.finrank A (Matrix (Fin m) (Fin m) A) = Module.finrank A (LinearMap.range q) := by
          rw [hq, finrank_top]
      _ ≤ Module.finrank A (MonoidAlgebra A H ⧸ LinearMap.ker f.toLinearMap) := LinearMap.finrank_range_le q
      _ = _ := f.toLinearMap.quotKerEquivRange.finrank_eq
  have sj : Function.Surjective f := fun M => by
    have := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hfr)
    obtain ⟨x, hx⟩ := (this ▸ Submodule.mem_top : M ∈ LinearMap.range f.toLinearMap)
    exact ⟨x, hx⟩
  intro V hV
  have inv : ∀ x, ∀ v ∈ V, f x *ᵥ v ∈ V := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of g => intro v hv; rw [lin_of]; exact hV g g.2 v hv
    | add a b ha hb => intro v hv; rw [map_add, Matrix.add_mulVec]; exact V.add_mem (ha v hv) (hb v hv)
    | smul c a ha => intro v hv; rw [map_smul, Matrix.smul_mulVec]; exact V.smul_mem c (ha v hv)
  by_cases h0 : V = ⊥
  · exact .inl h0
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hc; push Not at hc; exact hv0 (funext hc)
  rw [eq_top_iff]; intro w _
  obtain ⟨x, hx⟩ := sj (Matrix.vecMulVec w (Pi.single k (v k)⁻¹))
  have := inv x v hv
  rwa [hx, Matrix.vecMulVec_mulVec, single_dotProduct, inv_mul_cancel₀ hk, MulOpposite.op_one, one_smul] at this
end lin

section cp
variable {n : ℕ}
lemma charpoly_eq_poly_of_roots (A : Matrix (Fin n) (Fin n) ℂ) : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A.charpoly.roots :=
  (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic

lemma tr_pol {A : Matrix (Fin n) (Fin n) ℂ} {M : Multiset ℂ} (h : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M) (k : ℕ) :
    (A ^ k).trace = (M.map (· ^ k)).sum := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ h k, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.multiset_prod_X_sub_C_nextCoeff, neg_neg]

lemma charpoly_eq_of_trace_pow_eq₂ {E : Type} [Field E] (ι : E →+* ℂ) {A B : Matrix (Fin n) (Fin n) E}
    (h : ∀ k : ℕ, (A ^ k).trace = (B ^ k).trace) : A.charpoly = B.charpoly := by
  refine Polynomial.map_injective ι ι.injective ?_
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, charpoly_eq_poly_of_roots (A.map ι), charpoly_eq_poly_of_roots (B.map ι)]
  congr 1
  refine AutomorphicRepresentationsGL.psum_inj fun k => ?_
  rw [← tr_pol (charpoly_eq_poly_of_roots _), ← tr_pol (charpoly_eq_poly_of_roots _), ← Matrix.map_pow, ← Matrix.map_pow,
    ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace]
  exact congrArg ι (h k)

lemma trace_pow_eq_sum_of_charpoly {E : Type} [Field E] (ι : E →+* ℂ) {A : Matrix (Fin n) (Fin n) E} {M : Multiset ℂ}
    (h : A.charpoly.map ι = AutomorphicRepresentationsGL.polyOf M) (k : ℕ) : ι ((A ^ k).trace) = (M.map (· ^ k)).sum := by
  rw [AddMonoidHom.map_trace, Matrix.map_pow]
  exact tr_pol ((Matrix.charpoly_map A ι).trans h) k
end cp
end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {n m : ℕ}

lemma kron_pow {A : Type} [CommRing A] (X : Matrix (Fin n) (Fin n) A) (Y : Matrix (Fin m) (Fin m) A) (k : ℕ) :
    (X ⊗ₖ Y) ^ k = (X ^ k) ⊗ₖ (Y ^ k) := by
  induction k with
  | zero => simp [Matrix.one_kronecker_one]
  | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, pow_succ, pow_succ]

def kr {A : Type} [CommRing A] (X : Matrix (Fin n) (Fin n) A) (Y : Matrix (Fin m) (Fin m) A) :
    Matrix (Fin (n * m)) (Fin (n * m)) A :=
  Matrix.reindexAlgEquiv A A finProdFinEquiv (X ⊗ₖ Y)

lemma kronecker_mul_mul {A : Type} [CommRing A] (X X' : Matrix (Fin n) (Fin n) A) (Y Y' : Matrix (Fin m) (Fin m) A) :
    kr (X * X') (Y * Y') = kr X Y * kr X' Y' := by
  rw [kr, kr, kr, ← map_mul, Matrix.mul_kronecker_mul]

lemma tensorRep_val₃ {A : Type} [CommRing A] (r : Rep n A) (w : Rep m A) (g : G) : (tn r w g).val = kr (r g).val (w g).val := rfl

lemma kronecker_pow {A : Type} [CommRing A] (X : Matrix (Fin n) (Fin n) A) (Y : Matrix (Fin m) (Fin m) A) (k : ℕ) :
    kr X Y ^ k = kr (X ^ k) (Y ^ k) := by
  rw [kr, kr, ← map_pow, kron_pow]

lemma trace_kr₂ {A : Type} [CommRing A] (X : Matrix (Fin n) (Fin n) A) (Y : Matrix (Fin m) (Fin m) A) :
    (kr X Y).trace = X.trace * Y.trace := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, kr, Matrix.coe_reindexAlgEquiv, Matrix.charpoly_reindex,
    ← Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_kronecker]

lemma psum_tens (M N : Multiset ℂ) (k : ℕ) :
    ((AutomorphicTensorProduct.tens M N).map (· ^ k)).sum = (M.map (· ^ k)).sum * (N.map (· ^ k)).sum := by
  simp only [AutomorphicTensorProduct.tens, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul_pow,
    Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

lemma charpoly_kronecker_map_eq_tensor {E : Type} [Field E] (ι : E →+* ℂ) {X : Matrix (Fin n) (Fin n) E} {Y : Matrix (Fin m) (Fin m) E}
    {M N : Multiset ℂ} (hX : X.charpoly.map ι = AutomorphicRepresentationsGL.polyOf M) (hY : Y.charpoly.map ι = AutomorphicRepresentationsGL.polyOf N) :
    (kr X Y).charpoly.map ι = AutomorphicRepresentationsGL.polyOf (AutomorphicTensorProduct.tens M N) := by
  rw [← Matrix.charpoly_map, charpoly_eq_poly_of_roots ((kr X Y).map ι)]
  change AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _ = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _
  congr 1
  refine AutomorphicRepresentationsGL.psum_inj fun k => ?_
  rw [← tr_pol (charpoly_eq_poly_of_roots _), psum_tens, ← trace_pow_eq_sum_of_charpoly ι hX k, ← trace_pow_eq_sum_of_charpoly ι hY k, ← map_mul, ← trace_kr₂, ← kronecker_pow,
    AddMonoidHom.map_trace, Matrix.map_pow]

section rep
variable {l : ℕ} [Fact l.Prime]
lemma generic_tensorRep_apply (R : Rep n (Ol l)) (R' : Rep m (Ol l)) (g : G) : gen (tn R R') g = tn (gen R) (gen R') g := by
  refine Units.ext ?_
  ext i j
  simp [tn, gen, Matrix.coe_reindexAlgEquiv, Matrix.GeneralLinearGroup.kronecker, Matrix.kronecker_apply]

lemma continuous_kr {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous fun p : Matrix (Fin n) (Fin n) A × Matrix (Fin m) (Fin m) A => kr p.1 p.2 := by
  refine Continuous.matrix_reindex ?_ _ _
  refine continuous_pi fun a => continuous_pi fun b => ?_
  exact (continuous_fst.matrix_elem a.1 b.1).mul (continuous_snd.matrix_elem a.2 b.2)

lemma isRep_tensorRep {H : Subgroup G} {R : Rep n (Ol l)} {R' : Rep m (Ol l)} (h : IsRep H R) (h' : IsRep H R') :
    IsRep H (tn R R') := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · simp only [Units.val_mul, tensorRep_val₃, h.1 a ha b hb, h'.1 a ha b hb, kronecker_mul_mul]
  · have : (fun g => (gen (tn R R') g).val) = fun g => kr (gen R g).val (gen R' g).val :=
      funext fun g => by rw [generic_tensorRep_apply, tensorRep_val₃]
    rw [this]
    show ContinuousOn ((fun p : Matrix (Fin n) (Fin n) (Ql l) × Matrix (Fin m) (Fin m) (Ql l) => kr p.1 p.2) ∘
      fun g => ((gen R g).val, (gen R' g).val)) H
    exact Continuous.comp_continuousOn continuous_kr (h.2.prodMk h'.2)

lemma unramified_tensorRep {K : Fld} {P : Ideal Zb} {A : Type} [CommRing A] {R : Rep n A} {R' : Rep m A} (h : Unram K P R)
    (h' : Unram K P R') : Unram K P (tn R R') := fun g hg => Units.ext (by
  rw [tensorRep_val₃, h g hg, h' g hg, Units.val_one, Units.val_one, kr, Matrix.one_kronecker_one, map_one, Units.val_one])
end rep
end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n m : ℕ}

lemma hasFrobenius_tensorRep {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {R' : Rep m (Ol l)} {t t' : Ideal Zb → Multiset ℂ}
    (f : AutomorphicRepresentationsGL.HasFr K ι (gen R) t) (f' : AutomorphicRepresentationsGL.HasFr K ι (gen R') t') :
    AutomorphicRepresentationsGL.HasFr K ι (gen (tn R R')) fun P => AutomorphicTensorProduct.tens (t P) (t' P) := by
  obtain ⟨B, f⟩ := f
  obtain ⟨B', f'⟩ := f'
  refine ⟨B ∪ B', fun P mP o => ?_⟩
  have a := f P mP fun p hp => o p (Finset.mem_union_left _ hp)
  have b := f' P mP fun p hp => o p (Finset.mem_union_right _ hp)
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · rw [generic_tensorRep_apply]; exact unramified_tensorRep a.1 b.1 g hg
  · rw [generic_tensorRep_apply, tensorRep_val₃]; exact charpoly_kronecker_map_eq_tensor ι.toRingHom (a.2 φ hφ) (b.2 φ hφ)

lemma tens_map (s t : Multiset ℂ) (c d : ℂ) :
    AutomorphicTensorProduct.tens (s.map (c * ·)) (t.map (d * ·)) = (AutomorphicTensorProduct.tens s t).map ((c * d) * ·) := by
  simp only [AutomorphicTensorProduct.tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  congr 1; funext a; congr 1; funext b; ring

lemma tF_tensor_iff_satake_tens (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) (A : Cusp K (Fin (n * m))) (e e' : ℤ) (P : Ideal Zb)
    (hP : P.IsMaximal) : AutomorphicTensorProduct.tens (tF π e P) (tF π' e' P) = tF A (e + e') P ↔
      AutomorphicTensorProduct.sat (A.loc (pt K P hP).v) = AutomorphicTensorProduct.tens (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)) (AutomorphicTensorProduct.sat (π'.loc (pt K P hP).v)) := by
  simp only [tF, hP, dite_true]
  rw [tens_map, ← zpow_add₀ (by have := hP; exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'),
    (Multiset.map_injective (mul_right_injective₀ (q0 K hP (e + e')))).eq_iff, eq_comm]

theorem isWeakTensorProduct_iff_attached_tensorRep {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {e : ℤ} {R : Rep n (Ol l)} (hn : 0 < n) (h : IsAttachedIntegerExponent π ι e R)
    (π' : Cusp K (Fin m)) (e' : ℤ) (R' : Rep m (Ol l)) (A : Cusp K (Fin (n * m))) (hm : 0 < m)
    (h' : IsAttachedIntegerExponent π' ι e' R') : IsWeakTensorProduct₃ π π' A ↔ IsAttachedIntegerExponent A ι (e + e') (tn R R') := by
  obtain ⟨r, -, f⟩ := isAttachedIntegerExponent_iff.1 h
  obtain ⟨r', -, f'⟩ := isAttachedIntegerExponent_iff.1 h'
  have ft := hasFrobenius_tensorRep f f'
  have rt := isRep_tensorRep r r'
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps (n * m) l K ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rt) ft
  constructor
  · rintro ⟨h1, h2, h3, w⟩
    refine isAttachedIntegerExponent_iff.2 ⟨rt, sph_AE A, F.2.1 _ ?_⟩
    refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance w).imp fun B hB P mP o => (tF_tensor_iff_satake_tens π π' A e e' P mP).2 ?_
    have := hB P mP o mP
    simpa [AutomorphicTensorProduct.satI] using this
  · intro hA
    obtain ⟨-, -, fA⟩ := isAttachedIntegerExponent_iff.1 hA
    have u := F.2.2.1 _ fA
    refine ⟨hn, hm, Nat.mul_pos hn hm, ?_⟩
    filter_upwards [AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof u] with w hw
    have := (tF_tensor_iff_satake_tens π π' A e e' _ (WeilDeligneTheory.ptV K w).max).1 hw
    have key : ∀ v : AutomorphicTensorProduct.Pl K, (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v = v →
        AutomorphicTensorProduct.sat (A.loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v) =
          AutomorphicTensorProduct.tens (AutomorphicTensorProduct.sat (π.loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v))
            (AutomorphicTensorProduct.sat (π'.loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v)) →
        AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf A (Nat.mul_pos hn hm)} v = AutomorphicTensorProduct.tens (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π hn} v) (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π' hm} v) := by
      rintro v rfl h
      simpa [AutomorphicTensorProduct.satI] using h
    exact key w (place_point_of_place w) this

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Classical
open Polynomial Module

noncomputable section
namespace PolarisedDeformation.kc
variable {n : ℕ} {Γ : Type} [Group Γ]

theorem sim_basis {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ι : Type}
    (f : ι → End ℂ V) (hc : ∀ a b, Commute (f a) (f b)) (hs : ∀ a, (f a).IsSemisimple) :
    ∃ (κ : Type) (_ : Fintype κ) (b : Basis κ ℂ V) (lam : κ → ι → ℂ), ∀ j a, f a (b j) = lam j a • b j := by
  have T := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
    (fun a b _ => hc a b) fun a => End.iSup_maxGenEigenspace_eq_top (f a)
  have I := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    (fun a b φ => End.mapsTo_maxGenEigenspace_of_comm (hc b a) φ)
  have hI := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top I T
  let b := hI.collectedBasis fun χ => Module.finBasis ℂ (⨅ i, (f i).maxGenEigenspace (χ i) : Submodule ℂ V)
  haveI : Finite _ := Module.Finite.finite_basis b
  haveI := Fintype.ofFinite (Σ χ : ι → ℂ, Fin (finrank ℂ (⨅ i, (f i).maxGenEigenspace (χ i) : Submodule ℂ V)))
  refine ⟨_, inferInstance, b, fun x => x.1, fun x a => ?_⟩
  have m := hI.collectedBasis_mem (fun χ => Module.finBasis ℂ (⨅ i, (f i).maxGenEigenspace (χ i) : Submodule ℂ V)) x
  have m' := (Submodule.mem_iInf _).1 m a
  rw [(hs a).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at m'
  exact End.mem_eigenspace_iff.1 m'

theorem semis_of_pow {V : Type} [AddCommGroup V] [Module ℂ V] {f : End ℂ V} {e : ℕ} (he : 0 < e)
    (h : f ^ e = 1) : f.IsSemisimple := by
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ e - C 1) ?_ (by simp [h])
  exact (separable_X_pow_sub_C 1 (by exact_mod_cast he.ne') one_ne_zero).squarefree

theorem eq_one_of_pow_eq_one_of_charpoly_eq {A : Matrix (Fin n) (Fin n) ℂ} {e : ℕ} (he : 0 < e) (h : A ^ e = 1)
    (hc : A.charpoly = (X - C 1) ^ n) : A = 1 := by
  let F : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv'
  have hs : End.IsSemisimple (F A) := semis_of_pow he (by rw [← map_pow, h, map_one])
  have hs' : End.IsSemisimple (F A - algebraMap ℂ _ 1) := End.isSemisimple_sub_algebraMap_iff.2 hs
  have t : (A - 1) ^ n = 0 := by simpa [hc] using Matrix.aeval_self_charpoly A
  have hn : IsNilpotent (F A - algebraMap ℂ (End ℂ (Fin n → ℂ)) 1) :=
    ⟨n, by rw [map_one, show F A - 1 = F (A - 1) by rw [map_sub, map_one], ← map_pow, t, map_zero]⟩
  have := End.eq_zero_of_isNilpotent_isSemisimple hn hs'
  rw [map_one, sub_eq_zero] at this
  exact F.injective (this.trans (map_one F).symm)

theorem dedekind_exists_perm_of_sum_characters_eq (A B : Fin n → (Γ →* ℂ)) (h : ∀ g, ∑ j, A j g = ∑ j, B j g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, A j = B (σ j) := by
  have li := linearIndependent_monoidHom Γ ℂ
  let u : (Γ →* ℂ) →₀ ℂ := ∑ j, Finsupp.single (A j) 1 - ∑ j, Finsupp.single (B j) 1
  have hu : Finsupp.linearCombination ℂ (fun f : Γ →* ℂ => (f : Γ → ℂ)) u = 0 := by
    funext g
    simp [u, map_sub, map_sum, h g]
  have u0 := linearIndependent_iff.1 li u hu
  have cnt : ∀ φ : Γ →* ℂ, Fintype.card {j // A j = φ} = Fintype.card {j // B j = φ} := fun φ => by
    have := DFunLike.congr_fun u0 φ
    simp only [u, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
      Finsupp.coe_zero, Pi.zero_apply, sub_eq_zero, Finset.sum_boole] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast this
  refine ⟨Equiv.ofFiberEquiv (f := A) (g := B) fun φ => Fintype.equivOfCardEq (cnt φ), fun j => ?_⟩
  exact (Equiv.ofFiberEquiv_map _ j).symm

theorem diag_of_tr (M : Γ →* Matrix (Fin n) (Fin n) ℂ) (c : Fin n → Γ →* ℂ) {e : ℕ} (he : 0 < e)
    (hp : ∀ g, M g ^ e = 1) (ht : ∀ g, (M g).trace = ∑ i, c i g) :
    ∃ (Z : GL (Fin n) ℂ) (σ : Equiv.Perm (Fin n)), ∀ g,
      Z.val * M g * (Z⁻¹).val = Matrix.diagonal fun j => c (σ j) g := by
  have cp : ∀ g, (M g).charpoly.roots = Finset.univ.val.map fun i => c i g := fun g =>
    AutomorphicRepresentationsGL.psum_inj fun k => by
      rw [← ka.tr_pol (ka.charpoly_eq_poly_of_roots _) k, ← map_pow, ht, Multiset.map_map]
      simp only [map_pow]
      rfl
  have one : ∀ g, (∀ i, c i g = 1) → M g = 1 := fun g h => by
    refine eq_one_of_pow_eq_one_of_charpoly_eq he (hp g) ?_
    rw [ka.charpoly_eq_poly_of_roots (M g), cp, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol]
    simp [h, Multiset.map_const']
  have inv : ∀ i g, c i g * c i g⁻¹ = 1 := fun i g => by rw [← map_mul, mul_inv_cancel, map_one]
  have com : ∀ a b, Commute (M a) (M b) := fun a b => by
    have k := one (a * b * a⁻¹ * b⁻¹) fun i => by
      simp only [map_mul]
      calc _ = (c i a * c i a⁻¹) * (c i b * c i b⁻¹) := by ring
        _ = 1 := by rw [inv, inv, one_mul]
    have e1 : a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    show M a * M b = M b * M a
    rw [← map_mul, e1, map_mul, k, one_mul, map_mul]
  obtain ⟨κ, _, b, lam, hb⟩ := sim_basis (fun g => (Matrix.toLinAlgEquiv' (M g) : End ℂ (Fin n → ℂ)))
    (fun a b => (com a b).map Matrix.toLinAlgEquiv')
    fun a => semis_of_pow he (by rw [← map_pow, hp, map_one])
  let b' := b.reindex (b.indexEquiv (Pi.basisFun ℂ (Fin n)))
  let lam' : Fin n → Γ → ℂ := fun j => lam ((b.indexEquiv (Pi.basisFun ℂ (Fin n))).symm j)
  have hb' : ∀ j g, M g *ᵥ b' j = lam' j g • b' j := fun j g => by
    simpa [b', lam', Basis.reindex_apply] using hb ((b.indexEquiv (Pi.basisFun ℂ (Fin n))).symm j) g
  let B := (Pi.basisFun ℂ (Fin n)).toMatrix b'
  let B' := b'.toMatrix (Pi.basisFun ℂ (Fin n))
  have h1 : B * B' = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have h2 : B' * B = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hM : ∀ g, M g * B = B * Matrix.diagonal (lam' · g) := fun g => by
    ext i j
    have := congrFun (hb' j g) i
    simpa [B, Matrix.mul_apply, Basis.toMatrix_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using this
  have conj : ∀ g, B' * M g * B = Matrix.diagonal (lam' · g) := fun g => by
    rw [mul_assoc, hM, ← mul_assoc, h2, one_mul]
  have nz := b'.ne_zero
  let L : Fin n → (Γ →* ℂ) := fun j =>
    { toFun := lam' j
      map_one' := by
        have := hb' j 1
        rw [map_one, Matrix.one_mulVec] at this
        exact (smul_left_injective ℂ (nz j) ((one_smul ℂ _).trans this)).symm
      map_mul' := fun x y => by
        have := hb' j (x * y)
        rw [map_mul, ← Matrix.mulVec_mulVec, hb', Matrix.mulVec_smul, hb', smul_smul] at this
        exact smul_left_injective ℂ (nz j) (by show lam' j (x * y) • b' j = (lam' j x * lam' j y) • b' j; rw [← this, mul_comm]) }
  have tr : ∀ g, ∑ j, L j g = ∑ i, c i g := fun g => by
    rw [← ht]
    calc ∑ j, L j g = (Matrix.diagonal (lam' · g)).trace := (Matrix.trace_diagonal _).symm
      _ = (B' * M g * B).trace := by rw [conj]
      _ = (M g).trace := by rw [Matrix.trace_mul_comm, ← mul_assoc, h1, one_mul]
  obtain ⟨σ, hσ⟩ := dedekind_exists_perm_of_sum_characters_eq L c tr
  refine ⟨⟨B', B, h2, h1⟩, σ, fun g => ?_⟩
  show B' * M g * B = _
  rw [conj]
  exact congrArg _ (funext fun j => by rw [← hσ j]; rfl)

end PolarisedDeformation.kc
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n : ℕ}

lemma cheb : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂

lemma charpoly_eq_of_isAttachedIntegerExponent {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R R' : Rep n (Ol l)} (h : IsAttachedIntegerExponent π ι e R)
    (h' : IsAttachedIntegerExponent π ι e R') : ∀ g ∈ Gal K, (gen R g).val.charpoly = (gen R' g).val.charpoly := fun g hg => by
  obtain ⟨r, -, f⟩ := isAttachedIntegerExponent_iff.1 h
  obtain ⟨r', -, f'⟩ := isAttachedIntegerExponent_iff.1 h'
  refine charpoly_eq_of_trace_pow_eq₂ ι.toRingHom fun k => ?_
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob cheb inferInstance (f := fun g => ((gen R g).val ^ k).trace)
    (f' := fun g => ((gen R' g).val ^ k).trace) (((continuous_pow k).matrix_trace).comp_continuousOn r.2)
    (((continuous_pow k).matrix_trace).comp_continuousOn r'.2) ?_ hg
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f f') fun P _ hP φ hφ => ?_
  exact ι.toRingHom.injective ((trace_pow_eq_sum_of_charpoly ι.toRingHom (hP.1.2 φ hφ) k).trans
    (trace_pow_eq_sum_of_charpoly ι.toRingHom (hP.2.2 φ hφ) k).symm)

lemma trace_eq_of_isAttachedIntegerExponent {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R R' : Rep n (Ol l)} (h : IsAttachedIntegerExponent π ι e R)
    (h' : IsAttachedIntegerExponent π ι e R') : ∀ g ∈ Gal K, (gen R g).val.trace = (gen R' g).val.trace := fun g hg => by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, charpoly_eq_of_isAttachedIntegerExponent h h' g hg, ← Matrix.trace_eq_neg_charpoly_nextCoeff]

theorem uniq {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (hn : 0 < n) (h : IsAttachedIntegerExponent π ι e R)
    (R' : Rep n (Ol l)) (h' : IsAttachedIntegerExponent π ι e R') :
    (∀ g ∈ Gal K, (gen R g).val.charpoly = (gen R' g).val.charpoly) ∧
    (Irr (Gal K) (gen R) → Iso (Gal K) (gen R) (gen R')) ∧
    (Irr (Gal K) (red R) → ∃ X : GL (Fin n) (Ol l), ∀ g ∈ Gal K, R' g = cj X R g) := by
  have tr := trace_eq_of_isAttachedIntegerExponent h h'
  have iso : Irr (Gal K) (gen R) → Iso (Gal K) (gen R) (gen R') := fun i =>
    brauer_nesbitt hn h.1.1.gen h'.1.1.gen i (irr_of_tr hn h'.1.1.gen h.1.1.gen i fun g hg => (tr g hg).symm) tr
  refine ⟨charpoly_eq_of_isAttachedIntegerExponent h h', iso, fun i => ?_⟩
  have L := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.lat n l K inferInstance).2 (Gal K) R R' h.1.1 h'.1.1
  have L0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.lat n l K inferInstance).2 (Gal K) R R h.1.1 h.1.1 ⟨1, fun g _ => by simp⟩
  obtain ⟨X, hX⟩ := (L (iso (L0.2 i))).1 i
  exact ⟨X, hX⟩

theorem att_of_charpoly_eq₂ {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (h : IsAttachedIntegerExponent π ι e R)
    (R' : Rep n (Ol l)) (r : IsRep (Gal K) R')
    (c : ∀ g ∈ Gal K, (gen R g).val.charpoly = (gen R' g).val.charpoly)
    (u : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P R') : IsAttachedIntegerExponent π ι e R' := by
  obtain ⟨-, B, hB⟩ := h
  obtain ⟨B', u⟩ := u
  refine ⟨r, B ∪ B', fun P m o => ?_⟩
  have a := hB P m fun p hp => o p (Finset.mem_union_left _ hp)
  refine ⟨a.1, u P m fun p hp => o p (Finset.mem_union_right _ hp), fun φ hφ => ?_⟩
  rw [← c _ (inv_mem hφ.1)]
  exact a.2.2 φ hφ

theorem eq_of_attached_of_strongMultiplicityOne (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) {π π' : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (hn : 0 < n)
    (u : π.Unitary) (u' : π'.Unitary) (h : IsAttachedIntegerExponent π ι e R) (h' : IsAttachedIntegerExponent π' ι e R) : π' = π := by
  obtain ⟨r, -, f⟩ := isAttachedIntegerExponent_iff.1 h
  obtain ⟨-, -, f'⟩ := isAttachedIntegerExponent_iff.1 h'
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K ι (gen R) (tF π e) inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r) f
  have E := F.2.2.1 _ f'
  have := hS K {AutomorphicTensorProduct.cf π' hn} {AutomorphicTensorProduct.cf π hn} (by simpa [AutomorphicTensorProduct.Unit] using u') (by simpa [AutomorphicTensorProduct.Unit] using u) ?_
  · exact eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 this))).2
  filter_upwards [AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof E] with w hw
  simp only [tF, (WeilDeligneTheory.ptV K w).max, dite_true] at hw
  have := (Multiset.map_injective (mul_right_injective₀ (q0 K (WeilDeligneTheory.ptV K w).max e))) hw
  have key : ∀ v : AutomorphicTensorProduct.Pl K, (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v = v →
      AutomorphicTensorProduct.sat (π.loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v) =
        AutomorphicTensorProduct.sat (π'.loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v) →
      AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π' hn} v = AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π hn} v := by
    rintro v rfl h
    simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
    exact h.symm
  exact key w (place_point_of_place w) this

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false

lemma eta_frob {K K' : Fld} [NumberField K] {χ : Gal K →* ℂˣ} {η : AutomorphicRepresentationsGL.Hecke K} (fd' : FiniteDimensional ℚ K')
    (hχ : ∀ g : Gal K, χ g = 1 ↔ (g : G) ∈ Gal K') (a : AutomorphicRepresentationsGL.IsArt χ η) {P : Ideal Zb} (hP : P.IsMaximal)
    (un : Ine P ⊓ Gal K ≤ Gal K') {φ : G} (hφ : IsFrob K P φ) :
    η.loc (pt K P hP).v (SymplecticTransfer.unif (pt K P hP).v) = (χ ⟨φ, hφ.1⟩)⁻¹ := by
  have C := ClassFieldsTheory.classFieldTheory_of_reciprocity
  have Rc := WeilDeligneTheory.rec' C WeilDeligneTheory.weil
  have hc := AutomorphicRepresentationsGL.cont_fin (k := K) fd' fun g hg => (hχ g).2 hg
  have key : ∀ (w : (pt K P hP).W) (g : Gal K), (g : G) = w →
      η.loc (pt K P hP).v (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w) = χ g := fun w g e =>
    (AutomorphicRepresentationsGL.Hecke.loc_apply η _ _).trans ((a _).trans
      (WeilDeligneTheory.F.hecke_loc C hc (pt K P hP).v P hP (pt K P hP).ov w g _ e (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion (pt K P hP).v _)))
  let w₀ : (pt K P hP).W := ⟨φ, WeilDeligneTheory.mem_weilGroup_of_isFrob hφ⟩
  have n0 : ‖((WeilDeligneTheory.weilReciprocityMap (pt K P hP) w₀ : (pt K P hP).Kˣ) : (pt K P hP).K)‖ = SymplecticTransfer.qv (pt K P hP).v ^ (1 : ℤ) :=
    SymplecticTransfer.norm_of_val (pt K P hP).v ((Rc.val _ w₀).trans (congrArg _ (WeilDeligneTheory.deg_frob hφ)))
  obtain ⟨w₁, e₁⟩ := Rc.surj (pt K P hP) (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w₀ * SymplecticTransfer.unif (pt K P hP).v)
  have n1 : ‖((WeilDeligneTheory.weilReciprocityMap (pt K P hP) w₁ : (pt K P hP).Kˣ) : (pt K P hP).K)‖ = 1 := by
    rw [e₁, Units.val_mul, norm_mul, n0, SymplecticTransfer.norm_unif, zpow_one, mul_inv_cancel₀ (SymplecticTransfer.residueCard_ne_zero₄ _)]
  have d1 : WeilDeligneTheory.deg K P w₁ = 0 := by
    have := SymplecticTransfer.norm_of_val (pt K P hP).v (Rc.val _ w₁)
    rw [n1] at this
    exact zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne' (this.symm.trans (zpow_zero _).symm)
  have i1 : (w₁ : G) ∈ Ine P ⊓ Gal K := (WeilDeligneTheory.deg_eq_zero w₁.2).1 d1
  have c1 : η.loc (pt K P hP).v (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w₁) = 1 :=
    (key w₁ ⟨w₁, i1.2⟩ rfl).trans ((hχ _).2 (un i1))
  have e2 : SymplecticTransfer.unif (pt K P hP).v = (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w₀)⁻¹ * WeilDeligneTheory.weilReciprocityMap (pt K P hP) w₁ := by
    rw [e₁]; group
  rw [e2]
  have m := map_mul (η.loc (pt K P hP).v) ((WeilDeligneTheory.weilReciprocityMap (pt K P hP) w₀)⁻¹) (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w₁)
  have mi := map_inv (η.loc (pt K P hP).v) (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w₀)
  exact m.trans ((congrArg₂ (· * ·) (mi.trans (congrArg Inv.inv (key w₀ ⟨φ, hφ.1⟩ rfl))) c1).trans (mul_one _))

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n : ℕ}

lemma gen_tw {R : Rep n (Ol l)} {θ : G → (Ol l)ˣ} {a : ℤ} (hθ : ∀ g, ((θ g : Ol l) : Ql l) = eps l g ^ a)
    (g : G) : gen (TensorProductLifting.tw R θ) g = AutomorphicRepresentationsGL.twE (gen R) a g := by
  refine Units.ext ?_
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.cyclotomicTwist_val_eq_smul]
  ext i j
  simp only [gen, TensorProductLifting.tw, TensorProductLifting.dg, Matrix.GeneralLinearGroup.map_apply, Units.val_mul]
  simp [Matrix.diagonal_mul, hθ]

lemma frobeniusEigenvalues_mul_residueCard_zpow (π : Cusp K (Fin n)) (e a : ℤ) :
    (fun P => (tF π e P).map (· * (GaloisComparison.qq K P : ℂ) ^ (-a))) = tF π (e - a) := by
  funext P
  unfold tF
  split_ifs with hP
  · simp only [Multiset.map_map, Function.comp_def]
    congr 1; funext α
    rw [sub_eq_add_neg, zpow_add₀ (by have := hP; exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne')]
    ring
  · simp

theorem isAttachedIntegerExponent_twist_cyclotomic {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (h : IsAttachedIntegerExponent π ι e R) (a : ℤ)
    {θ : G → (Ol l)ˣ} (hθ : ∀ g, ((θ g : Ol l) : Ql l) = eps l g ^ a) : IsAttachedIntegerExponent π ι (e - a) (TensorProductLifting.tw R θ) := by
  obtain ⟨r, s, f⟩ := isAttachedIntegerExponent_iff.1 h
  have F := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K ι (gen R) (tF π e) inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r) f).2.2.2.2.1 a
  have eq : gen (TensorProductLifting.tw R θ) = AutomorphicRepresentationsGL.twE (gen R) a := funext (gen_tw hθ)
  refine isAttachedIntegerExponent_iff.2 ⟨⟨fun x hx y hy => gen_inj ?_, ?_⟩, s, ?_⟩
  · have := F.1.1 x hx y hy
    rw [← eq] at this
    exact this.trans (map_mul (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))) _ _).symm
  · rw [eq]; exact F.1.2
  · rw [eq, ← frobeniusEigenvalues_mul_residueCard_zpow]; exact F.2.2

theorem tw_clause {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (h : IsAttachedIntegerExponent π ι e R) (c : ℕ)
    (θ : G → (Ol l)ˣ) (hθ : ∀ g, eps l g ^ c * ((θ g : Ol l) : Ql l) = 1) :
    IsAttachedIntegerExponent π ι (e + c) (TensorProductLifting.tw R θ) ∧ IsAttachedIntegerExponent π ι (e - c) (TensorProductLifting.tw R fun g => (θ g)⁻¹) := by
  have h1 : ∀ g, ((θ g : Ol l) : Ql l) = eps l g ^ (-(c : ℤ)) := fun g => by
    rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_right (hθ g)
  have h2 : ∀ g, (((θ g)⁻¹ : (Ol l)ˣ) : Ql l) = eps l g ^ (c : ℤ) := fun g => by
    have : (((θ g)⁻¹ : (Ol l)ˣ) : Ql l) = ((θ g : Ol l) : Ql l)⁻¹ := by
      have := Units.val_inv_eq_inv_val (Units.map (algebraMap (Ol l) (Ql l)).toMonoidHom (θ g))
      rw [← map_inv, Units.coe_map, Units.coe_map] at this
      exact this
    rw [zpow_natCast, this, ← eq_inv_of_mul_eq_one_left (hθ g)]
  refine ⟨?_, isAttachedIntegerExponent_twist_cyclotomic h c h2⟩
  have := isAttachedIntegerExponent_twist_cyclotomic h (-(c : ℤ)) h1
  rwa [sub_neg_eq_add] at this

end PolarisedDeformation.ka
end
end
