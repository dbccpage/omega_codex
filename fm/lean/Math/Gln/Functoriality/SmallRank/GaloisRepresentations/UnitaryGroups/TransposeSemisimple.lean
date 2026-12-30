import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.EigenformStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
section
open scoped Matrix
open Matrix Module
noncomputable section
namespace UnitarySimilitudeShimura.SemisimpleMatrixFamilies
variable {K : Type} [Field K] {n : ℕ}
def orth (U : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin K K : LinearMap.BilinForm K (Fin n → K)) U
lemma mem_orth {U : Submodule K (Fin n → K)} {x : Fin n → K} : x ∈ orth U ↔ ∀ u ∈ U, u ⬝ᵥ x = 0 := by
  simp [orth, LinearMap.BilinForm.mem_orthogonal_iff]
lemma eq_zero_of {x : Fin n → K} (h : ∀ z, x ⬝ᵥ z = 0) : x = 0 := funext fun i => by
  simpa using h (Pi.single i 1)
lemma nd : (dotProductBilin K K : LinearMap.BilinForm K (Fin n → K)).Nondegenerate := by
  refine ⟨fun x hx => eq_zero_of fun z => by simpa using hx z, fun x hx => ?_⟩
  refine eq_zero_of fun z => ?_
  rw [dotProduct_comm]; simpa using hx z
lemma finrank_orth (U : Submodule K (Fin n → K)) : finrank K (orth U) = n - finrank K U := by
  rw [orth, LinearMap.BilinForm.finrank_orthogonal nd, finrank_fin_fun]
lemma stab_orth {A : Matrix (Fin n) (Fin n) K} {U : Submodule K (Fin n → K)} (h : ∀ v ∈ U, Aᵀ *ᵥ v ∈ U) :
    ∀ x ∈ orth U, A *ᵥ x ∈ orth U := fun x hx => mem_orth.2 fun u hu => by
  rw [dotProduct_mulVec, ← mulVec_transpose]; exact mem_orth.1 hx _ (h u hu)
lemma stab_orth' {A : Matrix (Fin n) (Fin n) K} {U : Submodule K (Fin n → K)} (h : ∀ v ∈ U, A *ᵥ v ∈ U) :
    ∀ x ∈ orth U, Aᵀ *ᵥ x ∈ orth U := fun x hx => mem_orth.2 fun u hu => by
  rw [dotProduct_mulVec, vecMul_transpose]; exact mem_orth.1 hx _ (h u hu)
theorem exists_isCompl_invariant_transpose (S : Set (Matrix (Fin n) (Fin n) K))
    (h : ∀ V : Submodule K (Fin n → K), (∀ A ∈ S, ∀ v ∈ V, A *ᵥ v ∈ V) →
      ∃ V' : Submodule K (Fin n → K), (∀ A ∈ S, ∀ v ∈ V', A *ᵥ v ∈ V') ∧ IsCompl V V')
    (V : Submodule K (Fin n → K)) (hV : ∀ A ∈ S, ∀ v ∈ V, Aᵀ *ᵥ v ∈ V) :
    ∃ V' : Submodule K (Fin n → K), (∀ A ∈ S, ∀ v ∈ V', Aᵀ *ᵥ v ∈ V') ∧ IsCompl V V' := by
  obtain ⟨W, hW, hc⟩ := h (orth V) fun A hA => stab_orth (hV A hA)
  refine ⟨orth W, fun A hA => stab_orth' (hW A hA), ?_⟩
  have dj : Disjoint V (orth W) := Submodule.disjoint_def.2 fun x hx hx' => eq_zero_of fun z => by
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (hc.codisjoint.eq_top ▸ Submodule.mem_top : z ∈ orth V ⊔ W)
    rw [dotProduct_add, dotProduct_comm x w, mem_orth.1 hx' w hw, mem_orth.1 hu x hx, add_zero]
  refine ⟨dj, codisjoint_iff.2 (Submodule.eq_top_of_finrank_eq ?_)⟩
  have e1 := Submodule.finrank_add_eq_of_isCompl hc
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq V (orth W)
  have e3 := Submodule.finrank_le V
  rw [disjoint_iff.1 dj, finrank_bot, add_zero, finrank_orth] at e2
  rw [finrank_orth, finrank_fin_fun] at e1
  rw [finrank_fin_fun] at e3 ⊢
  omega
end UnitarySimilitudeShimura.SemisimpleMatrixFamilies
end
end
section
open scoped NumberField Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.SemisimpleMatrixFamilies
variable {N l : ℕ} [Fact l.Prime]

theorem semisimple_inverse_transpose {H : Subgroup G} {R R' : Rep N (Ql l)} (e : ∀ g ∈ H, (R' g).val = (R g⁻¹).valᵀ)
    (h : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H R) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H R' := by
  intro V hV
  obtain ⟨V', a, b⟩ := exists_isCompl_invariant_transpose {A | ∃ g ∈ H, A = (R g).val} (fun V hV => by
    obtain ⟨V', a, b⟩ := h V fun g hg v hv => hV _ ⟨g, hg, rfl⟩ v hv
    exact ⟨V', by rintro _ ⟨g, hg, rfl⟩ v hv; exact a g hg v hv, b⟩) V (by
      rintro _ ⟨g, hg, rfl⟩ v hv
      have := hV g⁻¹ (inv_mem hg) v hv
      rwa [e _ (inv_mem hg), inv_inv] at this)
  exact ⟨V', fun g hg v hv => by rw [e g hg]; exact a _ ⟨g⁻¹, inv_mem hg, rfl⟩ v hv, b⟩

theorem semisimple_conj₂ {H : Subgroup G} {R : Rep N (Ql l)} {s : G} (hs : ∀ g ∈ H, s⁻¹ * g * s ∈ H)
    (hs' : ∀ g ∈ H, s * g * s⁻¹ ∈ H) (h : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H R) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H fun g => R (s⁻¹ * g * s) := by
  have st : ∀ V : Submodule (Ql l) (Fin N → Ql l), (∀ g ∈ H, ∀ v ∈ V, (R (s⁻¹ * g * s)).val *ᵥ v ∈ V) ↔
      ∀ g ∈ H, ∀ v ∈ V, (R g).val *ᵥ v ∈ V := fun V =>
    ⟨fun h g hg => by
      have := h _ (hs' g hg); rwa [show s⁻¹ * (s * g * s⁻¹) * s = g by group] at this,
     fun h g hg => h _ (hs g hg)⟩
  intro V hV
  obtain ⟨V', a, b⟩ := h V ((st V).1 hV)
  exact ⟨V', (st V').2 a, b⟩

variable {k : Fld} [NumberField k] [IsCMField k] {c : G}

theorem under_c (hc : AutomorphicRepresentationsGL.IsCx c) {P : Ideal Zb} {w : HeightOneSpectrum (𝓞 k)}
    (e : P.under (𝓞 k) = w.asIdeal) : (c⁻¹ • P).under (𝓞 k) = (conjPlace k w).asIdeal := by
  ext a
  change algebraMap _ Zb a ∈ c⁻¹ • P ↔ IsCMField.ringOfIntegersComplexConj _ a ∈ w.asIdeal
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, ← e]
  change _ ↔ algebraMap _ Zb _ ∈ P
  refine iff_of_eq (congrArg (· ∈ P) (RingOfIntegers.ext ?_))
  exact (AutomorphicRepresentationsGL.La.cc_eq (k := k) hc (a : k)).symm

theorem card_c (w : HeightOneSpectrum (𝓞 k)) :
    Nat.card (𝓞 k ⧸ (conjPlace k w).asIdeal) = Nat.card (𝓞 k ⧸ w.asIdeal) :=
  (Nat.card_congr (Ideal.quotientEquiv _ _ (IsCMField.ringOfIntegersComplexConj k).toRingEquiv
    (Ideal.map_comap_of_surjective _ (IsCMField.ringOfIntegersComplexConj k).surjective _).symm).toEquiv)

theorem frob_c {P : Ideal Zb} {φ : G} (h : IsFrob k P φ) (hm : c⁻¹ * φ * c ∈ Gal k)
    (hq : Nat.card (𝓞 k ⧸ (c⁻¹ • P).under (𝓞 k)) = Nat.card (𝓞 k ⧸ P.under (𝓞 k))) :
    IsFrob k (c⁻¹ • P) (c⁻¹ * φ * c) := by
  refine ⟨hm, fun x => ?_⟩
  rw [hq, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  simpa [mul_smul, smul_sub, smul_pow] using h.2 (c • x)

theorem nat_c (n : ℕ) {P : Ideal Zb} : (n : Zb) ∈ c⁻¹ • P ↔ (n : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  rw [show c • (n : Zb) = n from map_natCast (MulSemiringAction.toRingHom G Zb c) n]

def conjugatePlaceOver (hc : AutomorphicRepresentationsGL.IsCx c) {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) : Over k (conjPlace k w) where
  P := c⁻¹ • v.P
  max := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb c⁻¹)
  ov := (under_c hc v.ov.symm).symm
end UnitarySimilitudeShimura.SemisimpleMatrixFamilies
end
end
section
open scoped NumberField Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.SemisimpleMatrixFamilies
variable {N l : ℕ} [Fact l.Prime]

lemma pol_map {E F : Type} [Field E] [Field F] (f : E →+* F) (M : Multiset E) :
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M).map f = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (M.map f) := by
  simp [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.map_multiset_prod, Multiset.map_map]

theorem charpoly_smul_inv_transpose_eq_dual (ι : Ql l ≃+* ℂ) (A : GL (Fin N) (Ql l)) (t : Ql l) (q : ℕ) (ht : ι t = (q : ℂ) ^ (N - 1)) :
    (t • ((A⁻¹ : GL (Fin N) (Ql l)).val)ᵀ).charpoly.map ι.toRingHom =
      dualHeckePolynomial N q (A.val.charpoly.map ι.toRingHom) := by
  obtain ⟨M, hM⟩ : ∃ M, A.val.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M := ⟨A.val.charpoly.roots, by
    have := (IsAlgClosed.splits A.val.charpoly).eq_prod_roots
    rwa [(Matrix.charpoly_monic _).leadingCoeff, map_one, one_mul] at this⟩
  rw [← Matrix.transpose_smul, Matrix.charpoly_transpose,
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_smul₂ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_inv₂ hM (Units.mul_inv A)), hM, pol_map, pol_map, dualHeckePolynomial,
    show (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (M.map ι.toRingHom)).roots = M.map ι.toRingHom from
      Polynomial.roots_multiset_prod_X_sub_C _]
  simp only [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp [ht, div_eq_mul_inv, mul_comm]

def rc (c : G) (r : Rep N (Ol l)) : Rep N (Ol l) := fun g => r (c⁻¹ * g * c)
def rd (θ : G → (Ol l)ˣ) (r : Rep N (Ol l)) : Rep N (Ol l) := TensorProductLifting.tw (LocalLiftingRing.dual r) θ

lemma gen_dual (r : Rep N (Ol l)) (g : G) : (gen (LocalLiftingRing.dual r) g).val = ((gen r g)⁻¹).valᵀ := by
  rw [gen, gen, ← map_inv]; rfl

lemma generic_twistedDual_val (θ : G → (Ol l)ˣ) (r : Rep N (Ol l)) (g : G) :
    (gen (rd θ r) g).val = ((θ g : Ol l) : Ql l) • ((gen r g)⁻¹).valᵀ := by
  rw [rd, AutomorphicRepresentationsGL.gen_tw, gen_dual]

lemma gen_inv {H : Subgroup G} {r : Rep N (Ol l)} (h : IsRep H r) {g : G} (hg : g ∈ H) :
    gen r g⁻¹ = (gen r g)⁻¹ := by
  simp only [gen, h.1.inv hg, map_inv]
end UnitarySimilitudeShimura.SemisimpleMatrixFamilies
end
end
section
open scoped NumberField Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.SemisimpleMatrixFamilies
variable {N l : ℕ} [Fact l.Prime]

theorem theta_frob {θ : G → (Ol l)ˣ} (hθ : ∀ g, eps l g ^ (N - 1) * ((θ g : Ol l) : Ql l) = 1) {φ : G} :
    ((θ φ⁻¹ : Ol l) : Ql l) = eps l φ ^ (N - 1) := by
  have e1 : eps l φ * eps l φ⁻¹ = 1 := by
    rw [← LocalLiftingRing.B.eps_mul, mul_inv_cancel]
    have : (1 : G).toRingEquiv = 1 := rfl
    simp [eps, this]
  calc ((θ φ⁻¹ : Ol l) : Ql l) = (eps l φ * eps l φ⁻¹) ^ (N - 1) * ((θ φ⁻¹ : Ol l) : Ql l) := by
        rw [e1, one_pow, one_mul]
    _ = eps l φ ^ (N - 1) := by rw [mul_pow, mul_assoc, hθ, mul_one]

theorem theta_one {θ : G → (Ol l)ˣ} (hθ : ∀ g, eps l g ^ (N - 1) * ((θ g : Ol l) : Ql l) = 1) {g : G}
    (h : eps l g = 1) : θ g = 1 :=
  Units.ext (Subtype.ext (by simpa [h] using hθ g))
end UnitarySimilitudeShimura.SemisimpleMatrixFamilies
namespace UnitarySimilitudeShimura
open SemisimpleMatrixFamilies in
theorem conjSelfDualOfFrobeniusPoly_of_EIso (hI : IsoOfChebotarevBrauerNesbitt) : ConjSelfDualOfFrobeniusPoly := by
  intro k E₀ _ cm N l _ ι r hB hr hss ⟨R, hR⟩ c hc
  have fd : FiniteDimensional ℚ k := inferInstance
  obtain ⟨F, hF⟩ := AutomorphicRepresentationsGL.La.ex_plus fd (.inr cm)
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (AutomorphicRepresentationsGL.La.complexConjugation_sq hc)
  have hs : ∀ g ∈ Gal k, c⁻¹ * g * c ∈ Gal k := fun g hg => by rw [ci]; exact AutomorphicRepresentationsGL.La.P.conj_mul_conj_mem_gal hF hc hg
  have hs' : ∀ g ∈ Gal k, c * g * c⁻¹ ∈ Gal k := fun g hg => by rw [ci]; exact AutomorphicRepresentationsGL.La.P.conj_mul_conj_mem_gal hF hc hg
  obtain ⟨θ, hθ, hθr⟩ := LocalLiftingRing.exists_theta (l := l) (N - 1)
  have rep1 : IsRep (Gal k) (rc c r) := by
    have := LocalLiftingRing.isRep_move hr 1 hs; rwa [LocalLiftingRing.conjRep_one₂] at this
  have rep2 : IsRep (Gal k) (rd θ r) := LocalLiftingRing.isRep_dual hr (hθr N _)
  have ss1 : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen (rc c r)) := semisimple_conj₂ hs hs' hss
  have ss2 : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen (rd θ r)) := by
    refine AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.semisimple_of_scalar_multiple (R := gen (LocalLiftingRing.dual r)) (fun g _ => ⟨_, right_ne_zero_of_mul_eq_one (hθ g), ?_⟩)
      (semisimple_inverse_transpose (fun g hg => by rw [gen_dual, gen_inv hr hg]) hss)
    rw [generic_twistedDual_val, gen_dual]
  have hfr : ∃ R' : Finset (Pl k), ∀ w ∉ R', SplitE E₀ w → ∀ v : Over k w, (l : Zb) ∉ v.P →
      ∃ H, HasFrobeniusCharpoly ι k v.P (rc c r) H ∧ HasFrobeniusCharpoly ι k v.P (rd θ r) H := by
    refine ⟨R, fun w hw hsp v hl => ?_⟩
    obtain ⟨H, h1, h2⟩ := hR w hw hsp
    have hl' : (l : Zb) ∉ (conjugatePlaceOver hc v).P := fun h => hl ((nat_c (c := c) l).1 h)
    have F1 := h1 v hl
    have F2 := h2 (conjugatePlaceOver hc v) hl'
    have hq : Nat.card (𝓞 k ⧸ (c⁻¹ • v.P).under (𝓞 k)) = Nat.card (𝓞 k ⧸ v.P.under (𝓞 k)) := by
      rw [under_c hc v.ov.symm, card_c, v.ov]
    refine ⟨dualHeckePolynomial N (qw w) H, ⟨fun g hg => ?_, fun φ hφ => ?_⟩, ⟨fun g hg => ?_, fun φ hφ => ?_⟩⟩
    · exact F2.1 _ ⟨mem_Ine_smul.2 (by rw [show c⁻¹⁻¹ * (c⁻¹ * g * c) * c⁻¹ = g by group]; exact hg.1),
        hs g hg.2⟩
    · have := F2.2 _ (frob_c hφ (hs φ hφ.1) hq)
      rwa [show (c⁻¹ * φ * c)⁻¹ = c⁻¹ * φ⁻¹ * c by group] at this
    · have hθ1 := theta_one hθ (LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia v.max hl hg.1)
      refine Units.ext ?_
      rw [rd, AutomorphicRepresentationsGL.tw_val, hθ1]
      simp [LocalLiftingRing.dual, F1.1 g hg]
    · rw [generic_twistedDual_val, charpoly_smul_inv_transpose_eq_dual ι _ _ (qw w), F1.2 φ hφ]
      rw [theta_frob hθ, LocalLiftingRing.B.eps_frob v.max hl hφ, map_pow, map_natCast]
      simp only [GaloisComparison.qq, qw, v.ov]
  obtain ⟨X, hX⟩ := hI k E₀ N l ι (rc c r) (rd θ r) hB rep1 rep2 ss1 ss2 hfr
  · refine ⟨X⁻¹, fun g hg => ?_⟩
    have e1 : gen (rc c r) g = X⁻¹ * gen (rd θ r) g * X := by rw [hX g hg]; group
    have e2 : (gen (rc c r) g).val * (X⁻¹ : GL (Fin N) (Ql l)).val * (gen r g).valᵀ =
        ((θ g : Ol l) : Ql l) • (X⁻¹ : GL (Fin N) (Ql l)).val := by
      rw [← Units.val_mul, e1, show X⁻¹ * gen (rd θ r) g * X * X⁻¹ = X⁻¹ * gen (rd θ r) g by group,
        Units.val_mul, generic_twistedDual_val, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.transpose_mul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one, Matrix.mul_one]
    have e3 : gen r (c * g * c⁻¹) = gen (rc c r) g := by rw [show c * g * c⁻¹ = c⁻¹ * g * c by rw [ci]]; rfl
    rw [e3, e2, smul_smul, hθ, one_smul]
end UnitarySimilitudeShimura
end
end
