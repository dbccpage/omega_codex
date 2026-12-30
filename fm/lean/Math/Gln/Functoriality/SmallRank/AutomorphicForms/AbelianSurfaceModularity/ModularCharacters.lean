import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.CharacterWeights
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CharacterLifting
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open EllipticTateModule (IsOpenKernelHom ez normOfPlaceUnder)
open AutomorphicRepresentationsGL (Hecke)
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AbelianSurfaceModularity
namespace CharacterExactModularity
open GaloisCharacterHeckeWeights EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]

theorem twist_character_infinite_embedding {w : ℕ} {η : Hecke k} {a : (k →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η a) (hp : ∀ τ, a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) = w)
    (φ : k →+* ℂ) (z : ℂˣ) : ((tw w η).χ (AutomorphicRepresentationsGL.iE φ z) : ℂ) = AutomorphicRepresentationsGL.chC (a (AutomorphicRepresentationsGL.conjugation₂ φ) - a φ) 0 z := by
  have e : ((tw w η).χ (AutomorphicRepresentationsGL.iE φ z) : ℂ) =
      (η.χ (AutomorphicRepresentationsGL.iE φ z) : ℂ) * ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.iE φ z) : ℝ) : ℂ) ^ ((w : ℂ) / 2) := rfl
  have n0 : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simp
  have c : (((-a φ : ℤ) : ℂ) + (-a (AutomorphicRepresentationsGL.conjugation₂ φ) : ℤ)) / 2 = -(w : ℂ) / 2 := by
    have : ((a φ : ℂ) + a (AutomorphicRepresentationsGL.conjugation₂ φ)) = w := by exact_mod_cast hp φ
    push_cast; linear_combination -this / 2
  rw [e, TotallyRealModularity.Ch.algebraicCharacter_apply_iE h, TotallyRealModularity.Ch.abI_iE_eq_norm_sq, c, show -a φ - -a (AutomorphicRepresentationsGL.conjugation₂ φ) = a (AutomorphicRepresentationsGL.conjugation₂ φ) - a φ by ring]
  have s : ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ ((w : ℂ) / 2) = (‖(z : ℂ)‖ : ℂ) ^ w := by
    rw [show (w : ℂ) / 2 = (((w : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (by positivity),
      ← Real.rpow_natCast ‖(z : ℂ)‖ 2, ← Real.rpow_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * ((w : ℝ) / 2) = w by push_cast; ring,
      Real.rpow_natCast]
    push_cast; rfl
  rw [s]
  simp only [AutomorphicRepresentationsGL.chC, mul_zero, Complex.cpow_zero, mul_one, mul_assoc]
  rw [show (2 : ℂ) * (-(w : ℂ) / 2) = ((-(w : ℤ) : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast, zpow_neg,
    zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ n0), mul_one]

theorem tw_inf {w : ℕ} {η : Hecke k} {a : (k →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η a) (hp : ∀ τ, a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) = w)
    (φ : k →+* ℂ) : (tw w η).cusp.inf φ = {((a (AutomorphicRepresentationsGL.conjugation₂ φ) - a φ : ℤ) : ℂ) / 2} := by
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, show (tw w η).cusp.parameterAtEmbedding φ = _ from Hecke.embeddingParam_cusp_eq LocalCoefficients.locInf (tw w η) φ _ 0 (twist_character_infinite_embedding h hp φ)]
  simp [AutomorphicRepresentationsGL.pz]

lemma exJ (ι : Ql l ≃+* ℂ) (τ : k →+* ℂ) : ∃ j : Qb →+* Ql l, ι.toRingHom.comp (j.comp (algebraMap k Qb)) = τ := by
  letI : Algebra k (Ql l) := (ι.symm.toRingHom.comp τ).toAlgebra
  refine ⟨(IsAlgClosed.lift (R := k) (S := Qb) (M := Ql l)).toRingHom, RingHom.ext fun x => ?_⟩
  have e := (IsAlgClosed.lift (R := k) (S := Qb) (M := Ql l)).commutes x
  show ι ((IsAlgClosed.lift (R := k) (S := Qb) (M := Ql l)) (algebraMap k Qb x)) = τ x
  rw [e]
  show ι (ι.symm (τ x)) = τ x
  simp

lemma not_mem_of_over {p : ℕ} {P : Ideal Zb} (hP : P.IsMaximal) (o : LiesOverPrimeNe l p P) : (l : Zb) ∉ P := fun hl => by
  obtain ⟨hp, ne, hpP⟩ := o
  obtain ⟨u, v, e⟩ : IsCoprime (l : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Fact.out hp).2 ne)
  refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have e2 := congrArg (Int.cast : ℤ → Zb) e
  push_cast at e2
  rw [← e2]
  exact P.add_mem (P.mul_mem_left _ hl) (P.mul_mem_left _ hpP)

lemma uni_unr {χ : G → (Ql l)ˣ} {P : Ideal Zb} (u : Uni k P (WeilDeligneTheory.r1 χ)) : Unram k P (WeilDeligneTheory.r1 χ) := fun g hg => by
  have e := congrArg Polynomial.roots (u g hg)
  rw [roots_charpoly_rankOne_character, pow_one, ← Polynomial.C_1, Polynomial.roots_X_sub_C] at e
  have h1 : χ g = 1 := Units.ext (Multiset.singleton_inj.1 e)
  exact Units.ext (by ext i j; simp [WeilDeligneTheory.r1, TensorProductLifting.dg, h1, Matrix.one_apply])

end CharacterExactModularity
open GaloisCharacterHeckeWeights CharacterExactModularity EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter

theorem m1c : T.M1c := by
  intro p l _ ι k _ χ m w h ht hw hm
  obtain ⟨η, a, al, rc, H⟩ := hke ι h ht
  obtain ⟨r, hr, e⟩ := abr rc h hw
  have hp : ∀ τ, a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) = w := fun τ => by
    have s := LocalCoefficients.Gal.alg_abs η al hr τ
    rw [e] at s
    exact_mod_cast s
  have hb : ∀ τ, 0 ≤ a τ ∧ a τ ≤ w := fun τ => by
    obtain ⟨j, rfl⟩ := exJ ι τ
    obtain ⟨P, hP, hl, hi⟩ := exI j
    rw [H, weight_eq_of_induces hi]
    exact hm P hP hl
  have uη : (tw w η).cusp.Unitary := Hecke.unitary_of _ (tw_norm hr e _)
  let A : AutomorphicTensorProduct.Isob k := {AutomorphicTensorProduct.cf (tw w η).cusp one_pos}
  have uA : AutomorphicTensorProduct.Unit A := fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact uη
  obtain ⟨pl, hpl, S, hSU, hSS, hSI⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.trans (RingEquiv.refl k) A uA
  have pe : ∀ v, pl v = v := fun v => HeightOneSpectrum.ext (Ideal.ext fun x => hpl v x)
  obtain ⟨B, hB⟩ := gd h hw
  have key : ∀ P hP, (l : Zb) ∉ P → Unram k P (WeilDeligneTheory.r1 χ) → ∀ φ, IsFrob k P φ →
      S.HasIsobaricSatakeParameters (TotallyRealModularity.pl k P hP) {(((√(normOfPlaceUnder k P : ℝ))⁻¹ ^ w : ℝ) : ℂ) * ι (χ φ : Ql l)} := fun P hP hl un φ hφ => by
    obtain ⟨u, x⟩ := frb rc h hP hl un hφ
    have u' := tw_unr w u
    have s := hSS (PolarisedDeformation.pt k P hP).v fun π hπ => by
      rw [Multiset.mem_singleton.1 hπ]; exact EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.sph_hf u'
    rw [pe] at s
    have s1 := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton (tw w η) u'
    rw [tw_unif, x, EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qv_pt_eq_qP] at s1
    have : AutomorphicTensorProduct.satI A (PolarisedDeformation.pt k P hP).v = _ := (Multiset.singleton_bind _ _).trans s1
    rw [this] at s
    exact s
  have cc : ∀ τ : k →+* ℂ, AutomorphicRepresentationsGL.conjugation₂ (AutomorphicRepresentationsGL.conjugation₂ τ) = τ := fun τ => RingHom.ext fun x => by simp
  refine ⟨S, hSU, ?_, ⟨fun τ => {((a (AutomorphicRepresentationsGL.conjugation₂ τ) - a τ : ℤ) : ℂ) / 2}, fun τ => ⟨?_, ?_, ?_⟩⟩,
    B, fun P hP o φ hφ => ⟨_, key P hP ?_ ?_ φ hφ, ?_⟩⟩
  · obtain ⟨P, hP, o⟩ := good l B
    obtain ⟨φ, hφ⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := k) P hP
    simpa using EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.rank_of_sat (key P hP (hB P hP o).1 (hB P hP o).2.1 φ hφ)
  · have s := hSI τ
    have e2 : BaseChangeAndInduction.isobaricInfinitesimalCharacter A τ = _ := (Multiset.singleton_bind _ _).trans (tw_inf al hp τ)
    rw [e2] at s
    exact s
  · show ({((a (AutomorphicRepresentationsGL.conjugation₂ (AutomorphicRepresentationsGL.conjugation₂ τ)) - a (AutomorphicRepresentationsGL.conjugation₂ τ) : ℤ) : ℂ) / 2} : Multiset ℂ) = _
    rw [cc, Multiset.map_singleton]
    congr 1
    push_cast; ring
  · intro z hz
    obtain rfl := Multiset.mem_singleton.1 hz
    refine ⟨(a τ).toNat, by have := hb τ; omega, ?_⟩
    have e1 : ((a τ).toNat : ℂ) = (a τ : ℂ) := by
      have : (((a τ).toNat : ℤ) : ℂ) = (a τ : ℂ) := by rw [Int.toNat_of_nonneg (hb τ).1]
      exact_mod_cast this
    have e2 : (a (AutomorphicRepresentationsGL.conjugation₂ τ) : ℂ) = w - a τ := by
      have : ((a τ : ℂ) + a (AutomorphicRepresentationsGL.conjugation₂ τ)) = w := by exact_mod_cast hp τ
      linear_combination this
    rw [e1]; push_cast; rw [e2]; ring
  · rcases o with o | o
    · exact (hB P hP o).1
    · exact not_mem_of_over hP o.1
  · rcases o with o | o
    · exact (hB P hP o).2.1
    · exact uni_unr o.2
  · have q0 : (√(normOfPlaceUnder k P : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.q_pos k P hP)).ne'
    rw [PolarisedDeformation.quotientKrullDim.charpoly1, r1v, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.roots_X_sub_C,
      Multiset.map_singleton]
    congr 1
    push_cast
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by exact_mod_cast q0), one_pow, one_mul]
    rfl

end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField TensorProductLifting
open EllipticTateModule (IsOpenKernelHom ez IsQuadraticExtensionFld IsComplexConjugation₄)
open WeilDeligneTheory WeilDeligneTheory.A
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace CharacterExactModularity
open CMTypeCharacterWeights₂
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {F k : Fld} {m : Ideal Zb → ℤ} {p : ℕ}

lemma cyclotomic_eq_one_of_mem_inertia (fd : FiniteDimensional ℚ k) {P : Ideal Zb} (hP : P.IsMaximal) (lP : (l : Zb) ∉ P) {g : G}
    (hg : g ∈ LocalInertiaGroup k P) : integralCyclotomicCharacter₂ l g = 1 := by
  have := hP
  have mw := localInertiaGroup_le_weilGroup hg
  exact Units.ext (Subtype.ext (by rw [coe_integralCyclotomicCharacter, WeilDeligneTheory.eps_W lP mw, (deg_eq_zero mw).2 hg, zpow_zero]; rfl))

def mz (l : ℕ) (m : Ideal Zb → ℤ) (P : Ideal Zb) : ℤ := if (l : Zb) ∈ P then m P else 0

lemma hmz (hm : IsCMTypeAtPlaces l k m) : IsCMTypeAtPlaces l k (mz l m) := fun P hP hl => by
  have e : ∀ g : G, mz l m (g • P) = m (g • P) := fun g => if_pos (l_smul hl g)
  have e0 : mz l m P = m P := if_pos hl
  obtain ⟨a, b, c⟩ := hm P hP hl
  exact ⟨by rw [e0]; exact a, fun g hg => by rw [e, e0]; exact b g hg, fun c' h => by rw [e, e0]; exact c c' h⟩

lemma prime_notMem_smul₂ {P : Ideal Zb} (hl : (l : Zb) ∉ P) (h : G) : (l : Zb) ∉ h • P := fun c =>
  hl (by simpa [smul_smul] using l_smul c h⁻¹)

lemma mz_smul_eq_of_mem_Gal (hm : IsCMTypeAtPlaces l k m) {P : Ideal Zb} (hP : P.IsMaximal) {h : G} (hh : h ∈ Gal k) :
    mz l m (h • P) = mz l m P := by
  by_cases hl : (l : Zb) ∈ P
  · exact ((hmz hm) P hP hl).2.1 h hh
  · rw [mz, mz, if_neg hl, if_neg (prime_notMem_smul₂ hl h)]

lemma o_smul {P : Ideal Zb} (o : LiesOverPrimeNe l p P) (g : G) : LiesOverPrimeNe l p (g • P) := ⟨o.1, o.2.1, by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, show g⁻¹ • (p : Zb) = p from
    map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p]
  exact o.2.2⟩

theorem exists_character_mul_conj_eq_cyclotomic_unramified (hF : TR F) (hQ : IsQuadraticExtensionFld F k) (hc : ∀ c, IsComplexConjugation₄ c → c ∉ Gal k) (hm : IsCMTypeAtPlaces l k m)
    (hI : ∀ P : Ideal Zb, P.IsMaximal → LiesOverPrimeNe l p P → Ine P ≤ Gal k) :
    ∃ θ : G → (Ol l)ˣ, IsRep (Gal k) (r1 θ) ∧
      (∀ s ∈ Gal F, s ∉ Gal k → ∀ g ∈ Gal k, θ g * θ (s * g * s⁻¹) = integralCyclotomicCharacter₂ l g) ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q ⊓ Gal k, θ g = integralCyclotomicCharacter₂ l g ^ m Q) ∧
      ∀ P : Ideal Zb, P.IsMaximal → LiesOverPrimeNe l p P → ∀ g ∈ Ine P, θ g = 1 := by
  have fd := hQ.fd
  have := EllipticTateModule.InertiaCyclotomicReciprocity.numberField_intermediateField k fd
  have hz := hmz hm
  let A : Ideal Zb → Prop := fun P => P.IsMaximal ∧ ((l : Zb) ∈ P ∨ LiesOverPrimeNe l p P)
  obtain ⟨T, t1, t2, t3⟩ := reps fd A {l, p} (fun P h => ⟨h.1, fun o => h.2.elim
    (fun e => o l (by simp) Fact.out e) (fun e => o p (by simp) e.1 e.2.2)⟩)
  have hT : ∀ i : T, A i.1 := fun i => t1 _ i.2
  have co : ∀ Q, A Q → ∃ i : T, Same k i.1 Q := fun Q a => by
    obtain ⟨P', h1, h2⟩ := t3 Q a
    exact ⟨⟨P', h1⟩, h2⟩
  obtain ⟨θ, a1, a2, a3⟩ := WeilDeligneTheory.cmCharacterExistence_of_classFieldTheory ClassFieldsTheory.classFieldTheory_of_reciprocity l F k T (fun i => i.1) (integralCyclotomicCharacter₂ l) (fun i g => integralCyclotomicCharacter₂ l g ^ mz l m i.1) hF hQ.le
    (relfinrank_eq_two_of_quadratic hQ) (tc hc) (fun i => (hT i).1) (fun i i' h => Subtype.ext (t2 _ i.2 _ i'.2 h)) (fun Q a b => co Q ⟨a, .inl b⟩)
    (fun i s _ => co _ ⟨WeilDeligneTheory.max_smul _ (hT i).1, (hT i).2.elim (fun e => .inl (l_smul e s)) (fun e => .inr (o_smul e s))⟩)
    (isRep_rankOne_iff_isWeilCharacter.2 isWeilCharacter_integralCyclotomicCharacter) (fun i => isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter _))
    (fun i i' s hs hn e g hg => by
      have e' : i'.1 = s • i.1 := e
      have c : integralCyclotomicCharacter₂ l (s * g * s⁻¹) = integralCyclotomicCharacter₂ l g := by simp [map_mul]
      simp only [c]
      by_cases hl : (l : Zb) ∈ i.1
      · have f := cmType_smul_eq_one_sub hF hQ hc hz hs hn (hT i).1 hl
        rw [← e'] at f
        simp only [f]
        rw [← zpow_add]
        simp
      · have hl' : (l : Zb) ∉ i'.1 := e' ▸ prime_notMem_smul₂ hl s
        simp only [mz, if_neg hl, if_neg hl', zpow_zero, mul_one]
        exact (cyclotomic_eq_one_of_mem_inertia fd (hT i).1 hl hg).symm)
    (fun i hl j hj => (PadicHodge.local_admissibility_laws l).cris_dR _ _ _ ((EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.character_crystalline_and_deRham (t := fun g => integralCyclotomicCharacter₂ l g ^ mz l m i.1)
      (b := fun g => integralCyclotomicCharacter₂ l g ^ mz l m i.1) (c := -mz l m i.1) fd (hT i).1 hl (isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter _))
      (fun g => eps_d g _) fun _ _ => rfl).1.2 j hj))
    (fun i => (hT i).2.elim (fun e => inertia_le_gal_of_isCMTypeAtPlaces hF hQ hc hz (hT i).1 e) (fun e g hg => hI _ (hT i).1 e hg.1))
    (fun v v' c c' a b => Units.ext (Subtype.ext (by
      obtain ⟨φ, -, h⟩ := a
      obtain ⟨φ', -, h'⟩ := b
      rw [coe_integralCyclotomicCharacter, coe_integralCyclotomicCharacter, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation (c := c) ⟨φ, h⟩, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation (c := c') ⟨φ', h'⟩])))
  have ty : ∀ Q, A Q → ∀ g ∈ Ine Q ⊓ Gal k, θ g = integralCyclotomicCharacter₂ l g ^ mz l m Q := fun Q hq g hg => by
    obtain ⟨i, h, hh, rfl⟩ := co Q hq
    have j : h⁻¹ * g * h ∈ LocalInertiaGroup k i.1 := ⟨mem_Ine_smul.1 hg.1, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hh) hg.2) hh⟩
    have b := a3 i _ j
    have c := hom_conj (isRep_rankOne_iff_isWeilCharacter.1 a1).1 hh hg.2
    have d : integralCyclotomicCharacter₂ l (h⁻¹ * g * h) = integralCyclotomicCharacter₂ l g := by simp [map_mul, mul_comm]
    rw [mz_smul_eq_of_mem_Gal hm (hT i).1 hh, ← c, b, d]
  refine ⟨θ, a1, a2, fun Q hQ' hl g hg => ?_, fun P hP o g hg => ?_⟩
  · rw [ty Q ⟨hQ', .inl hl⟩ g hg, mz, if_pos hl]
  · rw [ty P ⟨hP, .inr o⟩ g ⟨hg, hI P hP o hg⟩, mz, if_neg (not_mem_of_over hP o), zpow_zero]

end CharacterExactModularity
open CMTypeCharacterWeights₂ CharacterExactModularity

theorem cmTypeCharacterExact_holds : T.CMTypeCharacterExact := by
  rintro p l _ k m ⟨F, hF, hQ, hc⟩ hm hI
  obtain ⟨θ, a1, a2, a3, a4⟩ := exists_character_mul_conj_eq_cyclotomic_unramified hF hQ hc hm hI
  have := EllipticTateModule.InertiaCyclotomicReciprocity.numberField_intermediateField k hQ.fd
  have hθ := (isRep_rankOne_iff_isWeilCharacter.1 a1).1
  have ct := (isRep_rankOne_iff_isWeilCharacter.1 a1).2
  have one : θ 1 = 1 := by simpa using hθ 1 (one_mem _) 1 (one_mem _)
  have ch : AutomorphicRepresentationsGL.IsChr (Gal k) (fun g => ((θ g : Ol l) : Ql l)) :=
    ⟨fun a ha b hb => by simp [hθ a ha b hb], by simp [one], ct⟩
  obtain ⟨B, hB⟩ := fin_ram ch
  refine ⟨fun g => uq l (θ g), ⟨TensorProductLifting.isHom_diagonalCharacters_iff.2 fun _ a ha b hb => by simp [hθ a ha b hb], ?_, B, fun P hP off g hg => ?_⟩,
    fun P hP hl g hg => ?_, wt_of hQ a1 a2 a3, fun P hP o g hg => ?_⟩
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [r1v]
    exact ct
  · exact r1_one' (Units.ext (hB P hP off g hg))
  · show (uq l (θ g) : Ql l) = _
    rw [a3 P hP hl g hg]
    exact coe_epsO_zpow g _
  · show uq l (θ g) = 1
    rw [a4 P hP o g hg, map_one]

end AbelianSurfaceModularity
end
end
section
end
