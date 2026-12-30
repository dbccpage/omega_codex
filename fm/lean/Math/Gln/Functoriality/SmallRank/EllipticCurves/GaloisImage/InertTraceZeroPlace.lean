import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.HarrisTrick
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnramifiedEulerFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LargeSplitPrimes
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.NumberFields.Towers.InertCyclicStep
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Matrix
noncomputable section
namespace EllipticTateModule
namespace InertPlaceTraceZero
variable {l : ℕ} [Fact l.Prime]

theorem pm {d : ℕ} {δ : Qb} (hδ : δ ^ 2 = -(d : Qb)) (g : G) : g δ = δ ∨ g δ = -δ :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hδ]; simp)

theorem mul_self_mem_gal_imaginaryQuadratic {E₀ : Fld} (h : ImaginaryQuadratic E₀) (g : G) : g * g ∈ Gal E₀ := by
  obtain ⟨d, δ, -, hδ, rfl⟩ := h
  rw [mem_Gal_adjoin]
  rcases pm hδ g with e | e <;> simp [AlgEquiv.mul_apply, e]

theorem conj_mem_gal_imaginaryQuadratic {E₀ : Fld} (h : ImaginaryQuadratic E₀) (g h' : G) (hh : h' ∈ Gal E₀) : g * h' * g⁻¹ ∈ Gal E₀ := by
  obtain ⟨d, δ, -, hδ, rfl⟩ := h
  rw [mem_Gal_adjoin] at *
  have : h' (g⁻¹ δ) = g⁻¹ δ := by rcases pm hδ g⁻¹ with e | e <;> simp [e, hh]
  simp only [AlgEquiv.mul_apply, this]
  exact AlgEquiv.apply_symm_apply g δ

theorem sq_M {F M : Fld} (hQ : IsQuadraticExtensionFld F M) {g : G} (hg : g ∈ Gal F) : g * g ∈ Gal M := by
  by_cases h : g ∈ Gal M
  · exact mul_mem h h
  · exact hQ.two g hg g hg h h

theorem conj_mem_gal_of_quadraticExtension {F M : Fld} (hQ : IsQuadraticExtensionFld F M) {g h : G} (hg : g ∈ Gal F) (hh : h ∈ Gal M) : g * h * g⁻¹ ∈ Gal M := by
  by_cases e : g ∈ Gal M
  · exact mul_mem (mul_mem e hh) (inv_mem e)
  · refine hQ.two _ (mul_mem hg (Gal_anti hQ.le hh)) _ (inv_mem hg) (fun m => e ?_) (fun m => e ?_)
    · simpa using mul_mem m (inv_mem hh)
    · simpa using inv_mem m

variable {K : Type} [Field K]

theorem tz (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0) :
    ∃ x y : K, (A * !![1, x; 0, 1] * !![1, 0; y, 1]).trace = 0 := by
  rw [Matrix.det_fin_two] at hA
  by_cases a : A 0 0 = 0
  · have hb : A 0 1 ≠ 0 := fun hb => hA (by rw [a, hb]; ring)
    refine ⟨0, -A 1 1 / A 0 1, ?_⟩
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, a]
    field_simp; ring
  · refine ⟨(1 - A 0 1) / A 0 0, -(A 0 0 + A 1 1 + A 1 0 * ((1 - A 0 1) / A 0 0)), ?_⟩
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp; ring
end InertPlaceTraceZero
end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Matrix
noncomputable section
namespace EllipticTateModule
namespace InertPlaceTraceZero
variable {l : ℕ} [Fact l.Prime]

theorem md_eq_one_of_dvd_sub_one {ρ : Rep 2 ℤ_[l]} {x : G} (h : ∀ i j, (l : ℤ_[l]) ^ 1 ∣ ((ρ x).val - 1) i j) :
    md ρ x = 1 := by
  refine Units.ext ?_; ext i j
  obtain ⟨c, hc⟩ := h i j
  have e : PadicInt.toZMod (((ρ x).val - 1) i j) = 0 := by
    rw [hc, map_mul, map_pow, map_natCast, ZMod.natCast_self]; simp
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at e
  simp [md, e, Matrix.one_apply]

theorem v2 (hCh : Chebotarev) (hX : T.TateModuleExistence) (hD : T.TateDeterminantCyclotomic) : T.V2 := by
  refine ⟨2, fun l _ F E₀ M W e ρ B hl hO hT hFu hE hQ ⟨s, hs, hsM⟩ => ?_⟩
  have hT' := ((hX F W hO).2.2.2.2 l).2 e ρ hT
  have hF := hO.fd
  have lp : l.Prime := Fact.out
  have two : (2 : ZMod l) ≠ 0 := fun h => (by omega : l ≠ 2) ((Nat.prime_dvd_prime_iff_eq lp
    Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast h)))
  have sF : s ∈ Gal F := (mem_Gal_sup.1 hs).1
  have sE : s ∈ Gal E₀ := (mem_Gal_sup.1 hs).2
  have mm : ∀ a ∈ Gal F, ∀ b ∈ Gal F, md ρ (a * b) = md ρ a * md ρ b := fun a ha b hb => by
    simp only [md]; rw [hT'.1 a ha b hb, map_mul]
  have hdet : (md ρ s).val.det ≠ 0 := ((md ρ s).isUnit.map Matrix.detMonoidHom).ne_zero
  obtain ⟨x, y, hxy⟩ := tz (md ρ s).val hdet
  let U : GL (Fin 2) (ZMod l) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, x / 2; 0, 1]
    (by simp [Matrix.det_fin_two_of])
  let L : GL (Fin 2) (ZMod l) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; y / 2, 1]
    (by simp [Matrix.det_fin_two_of])
  obtain ⟨h₁, ⟨h₁F, -⟩, e₁⟩ := hFu U (by simp [U, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two_of])
  obtain ⟨h₂, ⟨h₂F, -⟩, e₂⟩ := hFu L (by simp [L, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two_of])
  have q₁ := mul_mem h₁F h₁F
  have q₂ := mul_mem h₂F h₂F
  have gF : s * (h₁ * h₁) * (h₂ * h₂) ∈ Gal F := mul_mem (mul_mem sF q₁) q₂
  have gE : s * (h₁ * h₁) * (h₂ * h₂) ∈ Gal E₀ := mul_mem (mul_mem sE (mul_self_mem_gal_imaginaryQuadratic hE h₁)) (mul_self_mem_gal_imaginaryQuadratic hE h₂)
  have gM : s * (h₁ * h₁) * (h₂ * h₂) ∉ Gal M := fun m => hsM (by
    have := mul_mem m (inv_mem (mul_mem (sq_M hQ h₁F) (sq_M hQ h₂F)))
    rwa [show s * (h₁ * h₁) * (h₂ * h₂) * (h₁ * h₁ * (h₂ * h₂))⁻¹ = s by group] at this)
  have gt : (md ρ (s * (h₁ * h₁) * (h₂ * h₂))).val.trace = 0 := by
    rw [mm _ (mul_mem sF q₁) _ q₂, mm _ sF _ q₁, mm _ h₁F _ h₁F, mm _ h₂F _ h₂F, e₁, e₂]
    have hx : x / 2 + x / 2 = x := by rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ two]
    have hy : y / 2 + y / 2 = y := by rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ two]
    have eU : (U * U).val = !![1, x; 0, 1] := by
      simp only [Units.val_mul, U, Matrix.GeneralLinearGroup.mkOfDetNeZero]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx]
    have eL : (L * L).val = !![1, 0; y, 1] := by
      simp only [Units.val_mul, L, Matrix.GeneralLinearGroup.mkOfDetNeZero]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hy]
    rw [Units.val_mul, Units.val_mul, eU, eL]; exact hxy
  set g := s * (h₁ * h₁) * (h₂ * h₂)
  have ht := (hX F W hO).2.2.2.1 l lp.ne_zero
  have hEfd : FiniteDimensional ℚ E₀ := by
    obtain ⟨d, δ, -, -, rfl⟩ := hE
    exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)
  have := ht.1
  have := hQ.fd
  have hN : GalOver F (tf F W l ⊔ E₀ ⊔ M) := ⟨le_sup_left.trans (le_sup_left.trans le_sup_left), fun a ha b hb => by
    have hb' := mem_Gal_sup.1 hb
    have hb'' := mem_Gal_sup.1 hb'.1
    exact mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨ht.2.1.2 a ha b hb''.1, conj_mem_gal_imaginaryQuadratic hE a b hb''.2⟩, conj_mem_gal_of_quadraticExtension hQ ha hb'.2⟩⟩
  obtain ⟨P, hPm, hoff, -, φ, hφ, hφN⟩ := hCh F _ inferInstance hN g gF (B.filter Nat.Prime)
    (fun p hp => (Finset.mem_filter.1 hp).2)
  have n1 := mem_Gal_sup.1 hφN
  have n2 := mem_Gal_sup.1 n1.1
  have φF := hφ.1
  refine ⟨P, φ, hPm, fun p hp pp => hoff p (Finset.mem_filter.2 ⟨hp, pp⟩), hφ, ?_, ?_, ?_⟩
  · simpa using mul_mem gE (inv_mem n2.2)
  · intro m; exact gM (by simpa using mul_mem m n1.2)
  · have e : md ρ (φ⁻¹ * g) = 1 := md_eq_one_of_dvd_sub_one ((hT'.2.2.1 1 _ (mul_mem (inv_mem φF) gF)).1 (by rw [pow_one]; exact n2.1))
    have := mm φ φF _ (mul_mem (inv_mem φF) gF)
    rw [e, mul_one, mul_inv_cancel_left] at this
    rw [← this]; exact gt
end InertPlaceTraceZero
end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Pointwise Classical
noncomputable section
namespace EllipticTateModule
namespace SolubleExtensionBadPlaces
variable {F K X N N' : Fld}

lemma loc_smul (gN : GalOver F N) {g x : G} (hg : g ∈ Gal F) {P : Ideal Zb} :
    x ∈ loc N (g • P) ↔ g⁻¹ * x * g ∈ loc N P := by
  show x ∈ Dec _ ⊓ Gal N ↔ g⁻¹ * x * g ∈ Dec _ ⊓ Gal N
  rw [Subgroup.mem_inf, Subgroup.mem_inf, mem_Dec_smul, WeilDeligneTheory.GalOver.conj_iff gN hg]

lemma galOver_sup (a : GalOver F N) (b : GalOver F N') : GalOver F (N ⊔ N') :=
  ⟨a.1.trans le_sup_left, fun g hg h hh => by
    obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨a.2 g hg h h1, b.2 g hg h h2⟩⟩

theorem exK (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) (hF : TR F) (fX : FiniteDimensional ℚ X) (gX : GalOver F X)
    (U : Set (Ideal Zb)) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (hU : ∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U) :
    ∃ K : Fld, SolStep F K ∧ TR K ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P →
      (P ∈ U → loc K P = loc X P) ∧ (P ∉ U → loc K P = loc F P) := by
  have := hF.1
  have := CharactersWithLocalConditions.nf F
  choose Pv hPv ho using WeilDeligneTheory.exists_over F
  obtain ⟨S, hS⟩ := exists_places F B hB
  let M : HeightOneSpectrum (𝓞 F) → Fld := fun v => if Pv v ∈ U then X else F
  have gF : GalOver F F := ⟨le_rfl, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  have gM : ∀ v, GalOver F (M v) ∧ FiniteDimensional ℚ (M v) := fun v => by
    by_cases h : Pv v ∈ U
    · have e : M v = X := if_pos h
      rw [e]; exact ⟨gX, fX⟩
    · have e : M v = F := if_neg h
      rw [e]; exact ⟨gF, hF.1⟩
  obtain ⟨K, s, -, lK, rK⟩ := h21 F F inferInstance gF S Finset.univ Pv M (fun _ => True) fun v _ =>
    ⟨hPv v, ho v, (gM v).1.1, (gM v).2, fun g hg x hx =>
      ⟨(CharactersWithLocalConditions.Dec _).mul_mem ((CharactersWithLocalConditions.Dec _).mul_mem hg.1 hx.1) ((CharactersWithLocalConditions.Dec _).inv_mem hg.1), (gM v).1.2 g hg.2 x hx.2⟩⟩
  have gK := WeilDeligneTheory.SolStep.galOver s
  refine ⟨K, s, ⟨s.2.1, ⟨fun v => ?_⟩⟩, fun P hP off => ?_⟩
  · have := s.2.1
    have := CharactersWithLocalConditions.nf K
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    obtain ⟨φ, hφ⟩ := exists_ext K v.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    have h4 := (rK _ (Finset.mem_univ _) (hF.2.isReal _) c ⟨φ, rfl, hc⟩).2 trivial
    ext x
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq, ← hφ, ← hc, mem_Gal.1 h4 x x.2]
  · have : ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal := by
      simp only [Off, not_forall, not_not] at off
      obtain ⟨p, hp, hp', hpP⟩ := off
      have := hP
      exact ⟨placeUnderMaximalIdeal₃ F P, (hS _).2 ⟨p, hp, (nat_mem_under F P p).2 hpP⟩, rfl⟩
    obtain ⟨v, hv, hv'⟩ := this
    have := hPv v
    have := hP
    obtain ⟨g, hg, rfl⟩ := trans_primes F (Pv v) P ((ho v).trans hv'.symm)
    have e : loc K (g • Pv v) = loc (M v) (g • Pv v) := by
      ext x
      rw [loc_smul gK hg, loc_smul (gM v).1 hg, lK v hv]
    have e' : g • Pv v ∈ U ↔ Pv v ∈ U := ⟨fun h => by
      simpa using hU _ h g⁻¹ (inv_mem hg), fun h => hU _ h g hg⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [e, show M v = X from if_pos (e'.1 h)]
    · rw [e, show M v = F from if_neg (fun h' => h (e'.2 h'))]

lemma conj_K (h : TR K) {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c ∈ Gal K :=
  Gal_anti (PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield h le_rfl) (PolarisedDeformation.hu.conj_mem hc)

lemma sq_cases {d : ℕ} {δ : Qb} (g : G) (h : δ ^ 2 = -(d : Qb)) : g δ = δ ∨ g δ = -δ := by
  have e : (g δ) ^ 2 = δ ^ 2 := by rw [← map_pow, h]; simp
  exact sq_eq_sq_iff_eq_or_eq_neg.1 e

lemma gal_two {d : ℕ} {δ : Qb} {g h : G} (hδ : δ ^ 2 = -(d : Qb)) (a : g ∉ Gal (IntermediateField.adjoin ℚ {δ}))
    (b : h ∉ Gal (IntermediateField.adjoin ℚ {δ})) : g * h ∈ Gal (IntermediateField.adjoin ℚ {δ}) := by
  rw [mem_Gal_adjoin] at a b ⊢
  have a' := (sq_cases g hδ).resolve_left a
  have b' := (sq_cases h hδ).resolve_left b
  rw [AlgEquiv.mul_apply, b', map_neg, a', neg_neg]

theorem bs {E₀ : Fld} (hK : TR K) (im : ∃ (d : ℕ) (δ : Qb), d % 8 = 7 ∧ δ ^ 2 = -(d : Qb) ∧
    E₀ = IntermediateField.adjoin ℚ {δ}) (hu : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K ≤ Gal E₀)
    (hr : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m) : TotallyRealModularity.IsAdmissibleBasePair K E₀ := by
  obtain ⟨d, δ, h7, hδ, e⟩ := im
  have d0 : 0 < d := by omega
  have fE : FiniteDimensional ℚ E₀ := e ▸ IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  have δ0 : δ ≠ 0 := fun z => by
    rw [z] at hδ
    have : (d : Qb) = 0 := by simpa using hδ.symm
    exact d0.ne' (by exact_mod_cast this)
  have cm : PolarisedDeformation.CM K (K ⊔ E₀) := by
    refine ⟨hK, le_sup_left, fd_sup hK.1 fE, fun g hg h hh g' h' => ?_, fun c hc z => ?_,
      fun P hP g hg => mem_Gal_sup.2 ⟨hg.2, hu P hP hg⟩⟩
    · refine mem_Gal_sup.2 ⟨mul_mem hg hh, ?_⟩
      rw [e]
      exact gal_two hδ (fun w => g' (mem_Gal_sup.2 ⟨hg, e ▸ w⟩)) fun w => h' (mem_Gal_sup.2 ⟨hh, e ▸ w⟩)
    · have a := (mem_Gal_sup.1 z).2
      rw [e, mem_Gal_adjoin, PolarisedDeformation.mh1.conj_neg d0 hδ hc] at a
      exact δ0 (self_eq_neg.1 a.symm)
  have ek : PolarisedDeformation.kp (K ⊔ E₀) = K := by
    refine le_antisymm (fun x hx => mem_of_fixed fun g hg => ?_) (PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield hK le_sup_left)
    obtain ⟨hxL, hxc⟩ := PolarisedDeformation.hf.mem_maximalRealSubfield_iff₂.1 hx
    by_cases hgL : g ∈ Gal (K ⊔ E₀)
    · exact mem_Gal.1 hgL x hxL
    have := hK.1
    have := CharactersWithLocalConditions.nf K
    obtain ⟨φ, -⟩ := CharactersWithLocalConditions.exists_ext K (Classical.choice inferInstance : K →+* ℂ)
    obtain ⟨c, hc⟩ := exists_conj φ
    have hc' : PolarisedDeformation.GreenbergWilesCohomology.Conj c := ⟨φ, hc⟩
    have w := mem_Gal.1 (cm.two g hg c (conj_K hK hc') hgL (cm.cx c hc')) x hxL
    rwa [AlgEquiv.mul_apply, hxc c hc'] at w
  obtain ⟨m, x, h1, h2, h3⟩ := hr
  refine ⟨hK, ⟨d, δ, h7, hδ, e⟩, ⟨ek.symm ▸ cm, ⟨E₀, ⟨d, δ, d0, hδ, e⟩, le_sup_right, d, δ, h7,
    e ▸ IntermediateField.subset_adjoin _ _ rfl, hδ⟩, m, x, h1, (le_sup_left : K ≤ K ⊔ E₀) h2, h3⟩, ek⟩

lemma inertia_le_gal_adjoin_sqrt_neg {d : ℕ} {δ : Qb} (d0 : 0 < d) (hδ : δ ^ 2 = -(d : Qb)) {P : Ideal Zb} (hP : P.IsMaximal)
    (o : Off (4 * d).primeFactors P) : Ine P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := fun g hg => by
  rw [mem_Gal_adjoin]
  refine (sq_cases g hδ).resolve_right fun h => ?_
  have hi : IsIntegral ℤ δ := IsIntegral.of_pow two_pos (by
    rw [hδ, show -(d : Qb) = algebraMap ℤ Qb (-(d : ℤ)) by simp]; exact isIntegral_algebraMap)
  let z : Zb := ⟨δ, hi⟩
  have m : g • z - z ∈ P := hg z
  have e : ((4 * d : ℕ) : Zb) = -(g • z - z) ^ 2 := by
    apply RingOfIntegers.ext
    show ((4 * d : ℕ) : Qb) = -(g δ - δ) ^ 2
    rw [h, show (-δ - δ) ^ 2 = 4 * δ ^ 2 by ring, hδ]; push_cast; ring
  exact LocalLanglandsCorrespondence.ml.off_ne (by omega) hP o (e ▸ P.neg_mem_iff.2 (P.pow_mem_of_mem m 2 two_pos))
end SolubleExtensionBadPlaces
end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeierstrassCurve
open scoped Pointwise Classical Matrix
noncomputable section
namespace EllipticTateModule
namespace SolubleExtensionBadPlaces
variable {l : ℕ} [Fact l.Prime] {F K E₀ : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → Pt W} {ρ : Rep 2 ℤ_[l]}

lemma tate_mono (h : F ≤ K) (t : Tate F W e ρ) : Tate K W e ρ := ⟨t.1, fun g hg => t.2 g (Gal_anti h hg)⟩
lemma isEllipticCurveOver_mono (h : F ≤ K) (f : FiniteDimensional ℚ K) (o : IsEllipticCurveOver F W) : IsEllipticCurveOver K W :=
  ⟨f, h o.a₁, h o.a₂, h o.a₃, h o.a₄, h o.a₆, o.ne⟩

lemma md_eq_one_of_mem_gal_torsionField (hX : T.TateModuleExistence) (o : IsEllipticCurveOver F W) (t : Tate F W e ρ) {g : G} (hg : g ∈ Gal (tf F W l)) : md ρ g = 1 := by
  have h := ((((hX F W o).2.2.2.2 l).2 e ρ t).2.2.1 1 g (Gal_anti le_sup_left hg)).1 (by simpa using hg)
  apply Units.ext; ext i j
  obtain ⟨y, hy⟩ := h i j
  have z : PadicInt.toZMod ((ρ g).val i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) i j) = 0 := by
    rw [← Matrix.sub_apply, hy, pow_one, map_mul]; simp
  rw [map_sub, sub_eq_zero] at z
  show PadicInt.toZMod ((ρ g).val i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) i j
  rw [z, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

def cO (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* Ql l := (algebraMap (Ol l) (Ql l)).comp (zO l)

lemma det_gen_dual (g : G) : (gen (du ρ) g).val.det = cO l ((ρ g)⁻¹.val.det) := by
  show (((ρ g)⁻¹.val)ᵀ.map (cO l)).det = _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]

theorem tg (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hD : T.TateDeterminantCyclotomic) (hU : T.ResiduallyTrivialInertiaUnipotent) (hC : T.GoodReductionCrystalline) (hDU : T.DualReductionDictionary) (hl : l ≠ 2)
    (fK : FiniteDimensional ℚ K) (o : IsEllipticCurveOver K W) (t : Tate K W e ρ) {U : Set (Ideal Zb)}
    (hg : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → ∃ a, GoodAt K W P a)
    (hU' : ∀ P ∈ U, P.IsMaximal ∧ (l : Zb) ∉ P ∧ ∀ g ∈ loc K P, md ρ g = 1)
    (hb : HasBigImageWithConjugation (K ⊔ E₀) ρ) : TotallyRealModularity.ModularityLiftingTarget K E₀ U (du ρ) := by
  obtain ⟨hom, rep, -, -⟩ := ((hX K W o).2.2.2.2 l).2 e ρ t
  have irr : Irr (Gal K) (gen (du ρ)) := TensorProductLifting.irr_gen fun V hV =>
    hb.1.1 V fun h hh => hV h (Gal_anti le_sup_left hh.1)
  refine ⟨rep, fun g hg' => ?_, fun P hP hU₁ hl' => ?_, fun P hP hl' => ?_, fun P hP g hg' => ?_,
    fun P hP g hg' => ?_, hb.1, hb.2⟩
  · have h1 : eps l g = cO l (ez l g : ℤ_[l]) := rfl
    have h2 := hD l K W e ρ o t g hg'
    rw [det_gen_dual, h1, ← map_mul]
    show cO l ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) * _) = 1
    rw [← h2, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  · obtain ⟨a, ga⟩ := hg P hP hU₁
    intro g hg'
    exact ((hDU l ⊤ ρ).1 g).2.2.1 ((hT l K W e ρ P a o t hP ga hl').1 g hg')
  · have hU₁ : P ∉ U := fun h => (hU' P h).2.1 hl'
    obtain ⟨a, ga⟩ := hg P hP hU₁
    exact (hC l K W e ρ P a o t irr hP ga hl').2
  · exact ((hDU l ⊤ ρ).1 g).2.1.1 ((hU' P hP).2.2 g hg')
  · obtain ⟨m1, m2, m3⟩ := hU' P hP
    have hm : P.IsMaximal := m1
    exact hU l K ρ P hl ⟨fK, m1, m2⟩ (fun a ha b hb => hom a ha.2 b hb.2)
      ⟨fun a ha b hb => rep.1 a ha.2 b hb.2, rep.2.mono fun x hx => hx.2⟩
      (fun x hx => m3 x ⟨Ine_le_Dec P hx.1, hx.2⟩) g hg'

open Polynomial in
lemma cp (hDU : T.DualReductionDictionary) (hom : IsHom (Gal K) ρ) {g : G} (hg : g ∈ Gal K) {t d : ℤ} (ht : (ρ g).val.trace = t)
    (hd : (ρ g).val.det = d) :
    (du ρ g⁻¹).val.charpoly = (X ^ 2 - C t * X + C d : ℤ[X]).map (Int.castRingHom _) := by
  have h := (hDU l (Gal K) ρ).2.1 hom g hg t d ht hd
  apply Polynomial.map_injective (algebraMap (Ol l) (Ql l)) Subtype.val_injective
  rw [← Matrix.charpoly_map]
  refine Eq.trans h ?_
  simp

open Polynomial in
lemma charpoly_red (R : Rep 2 (Ol l)) {g : G} {H : ℤ[X]} (h : (R g).val.charpoly = H.map (Int.castRingHom _)) :
    (AutomorphyLiftingStatement.red R g).val.charpoly = H.map (Int.castRingHom _) := by
  have : (AutomorphyLiftingStatement.red R g).val = (R g).val.map (IsLocalRing.residue (Ol l)) := rfl
  rw [this, Matrix.charpoly_map, h, Polynomial.map_map]
  congr 1

lemma charpoly_units_conj₃ {A : Type} [CommRing A] [Nontrivial A] (Y : (Matrix (Fin 2) (Fin 2) A)ˣ)
    (R : Matrix (Fin 2) (Fin 2) A) : (Y.val * R * (Y⁻¹).val).charpoly = R.charpoly := by
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, Matrix.trace_units_conj, Matrix.det_units_conj]

lemma charpoly_eq_of_iso {A : Type} [CommRing A] [Nontrivial A] {H' : Subgroup G} {R R' : Rep 2 A} (h : Iso H' R R') {g : G}
    (hg : g ∈ H') : (R' g).val.charpoly = (R g).val.charpoly := by
  obtain ⟨Y, hY⟩ := h
  rw [hY g hg, Units.val_mul, Units.val_mul]
  exact charpoly_units_conj₃ Y (R g).val

theorem cmp {l' : ℕ} [Fact l'.Prime] {A : WeierstrassCurve Qb} {e' e₁ : ℕ → Fin 2 → Pt A}
    {ρ' : Rep 2 ℤ_[l']} {ρ₁ : Rep 2 ℤ_[l]}
    (hX : T.TateModuleExistence) (hB : T.GoodReductionBasics) (hT : T.TateModuleGoodReduction) (hDU : T.DualReductionDictionary) (o : IsEllipticCurveOver K A) (t' : Tate K A e' ρ') (t₁ : Tate K A e₁ ρ₁)
    (iso : Iso (Gal K) (AutomorphyLiftingStatement.red (du ρ₁)) (AutomorphyLiftingStatement.red (du ρ))) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ φ, IsFrob K P φ → ∃ H : Polynomial ℤ,
      (du ρ' φ⁻¹).val.charpoly = H.map (Int.castRingHom _) ∧
      (AutomorphyLiftingStatement.red (du ρ) φ⁻¹).val.charpoly = H.map (Int.castRingHom _) := by
  obtain ⟨B, hB'⟩ := (hB K A o).1
  refine ⟨B ∪ {l, l'}, fun P hP off φ hφ => ?_⟩
  obtain ⟨a, ga⟩ := hB' P hP fun p hp => off p (Finset.mem_union_left _ hp)
  have nl : (l : Zb) ∉ P := off l (by simp) (Fact.out)
  have nl' : (l' : Zb) ∉ P := off l' (by simp) (Fact.out)
  obtain ⟨-, f'⟩ := hT l' K A e' ρ' P a o t' hP ga nl'
  obtain ⟨-, f₁⟩ := hT l K A e₁ ρ₁ P a o t₁ hP ga nl
  have h' := cp hDU (((hX K A o).2.2.2.2 l').2 e' ρ' t').1 hφ.1 (f' φ hφ).1 (by exact_mod_cast (f' φ hφ).2.1)
  have h₁ := cp hDU (((hX K A o).2.2.2.2 l).2 e₁ ρ₁ t₁).1 hφ.1 (f₁ φ hφ).1 (by exact_mod_cast (f₁ φ hφ).2.1)
  exact ⟨_, h', (charpoly_eq_of_iso iso (inv_mem hφ.1)).trans (charpoly_red _ h₁)⟩
end SolubleExtensionBadPlaces
end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeierstrassCurve
open scoped Pointwise Classical Matrix
noncomputable section
namespace EllipticTateModule
namespace SolubleExtensionBadPlaces
variable {F K E₀ M N N' : Fld}

lemma galOver_sup_of_normal (a : GalOver F N) (b : ∀ g : G, ∀ h ∈ Gal N', g * h * g⁻¹ ∈ Gal N') : GalOver F (N ⊔ N') :=
  ⟨a.1.trans le_sup_left, fun g hg h hh => by
    obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨a.2 g hg h h1, b g h h2⟩⟩

lemma spl_mono {p : ℕ} (h : N' ≤ N) (s : SplC p N) : SplC p N' := fun P hP hp => (s P hP hp).trans (Gal_anti h)

lemma spl_up {p : ℕ} (s : SplC p (F ⊔ N)) (h : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc K P = loc F P) :
    SplC p (K ⊔ N) := fun P hP hp x hx => by
  obtain ⟨a, b⟩ := mem_Gal_sup.1 (s P hP hp hx)
  have : x ∈ loc K P := h P hP hp ▸ (⟨hx, a⟩ : x ∈ loc F P)
  exact mem_Gal_sup.2 ⟨this.2, b⟩

def BadOrRamifiedPlaces (F E₀ : Fld) (W A : WeierstrassCurve Qb) (l l' : ℕ) (S : Set (Ideal Zb)) : Set (Ideal Zb) :=
  {P | P.IsMaximal ∧ P ∉ S ∧ (l : Zb) ∉ P ∧ (l' : Zb) ∉ P ∧
    ¬ ((∃ a, GoodAt F W P a) ∧ (∃ a, GoodAt F A P a) ∧ Ine P ⊓ Gal F ≤ Gal E₀)}

lemma max_smul {P : Ideal Zb} (hP : P.IsMaximal) (g : G) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

lemma good_back (hB : T.GoodReductionBasics) {W : WeierstrassCurve Qb} (o : IsEllipticCurveOver F W) {P : Ideal Zb} (hP : P.IsMaximal) {g : G}
    (hg : g ∈ Gal F) (h : ∃ a, GoodAt F W (g • P) a) : ∃ a, GoodAt F W P a := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by simpa [smul_smul] using ((hB F W o).2 _ a (max_smul hP g) ha).2.1 g⁻¹ (inv_mem hg)⟩

lemma smul_mem_badOrRamifiedPlaces {W A : WeierstrassCurve Qb} {l l' : ℕ} {S : Set (Ideal Zb)} (hB : T.GoodReductionBasics) (oW : IsEllipticCurveOver F W)
    (oA : IsEllipticCurveOver F A) (im : ImaginaryQuadratic E₀) (inv : ∀ P ∈ S, ∀ g ∈ Gal F, g • P ∈ S) :
    ∀ P ∈ BadOrRamifiedPlaces F E₀ W A l l' S, ∀ g ∈ Gal F, g • P ∈ BadOrRamifiedPlaces F E₀ W A l l' S := by
  rintro P ⟨hP, hS, hl, hl', hb⟩ g hg
  have sm : Same F (g • P) P := ⟨g⁻¹, inv_mem hg, by simp [smul_smul]⟩
  refine ⟨max_smul hP g, fun h => hS (by simpa [smul_smul] using inv _ h g⁻¹ (inv_mem hg)),
    fun h => hl (sm.nat h), fun h => hl' (sm.nat h), fun ⟨a, b, c⟩ => hb ⟨good_back hB oW hP hg a,
      good_back hB oA hP hg b, fun x hx => ?_⟩⟩
  have : g * x * g⁻¹ ∈ Ine (g • P) ⊓ Gal F :=
    Subgroup.mem_inf.2 ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hx.1), mul_mem (mul_mem hg hx.2) (inv_mem hg)⟩
  simpa [mul_assoc] using im.conj g (c this)

lemma exists_finset_badOrRamifiedPlaces {W A : WeierstrassCurve Qb} {l l' : ℕ} {S : Set (Ideal Zb)} (hB : T.GoodReductionBasics) (oW : IsEllipticCurveOver F W)
    (oA : IsEllipticCurveOver F A) {d : ℕ} {δ : Qb} (d0 : 0 < d) (hδ : δ ^ 2 = -(d : Qb)) (hE : E₀ = IntermediateField.adjoin ℚ {δ}) :
    ∃ B : Finset ℕ, ∀ P ∈ BadOrRamifiedPlaces F E₀ W A l l' S, ¬ Off B P := by
  obtain ⟨B₁, h₁⟩ := (hB F W oW).1
  obtain ⟨B₂, h₂⟩ := (hB F A oA).1
  refine ⟨B₁ ∪ B₂ ∪ (4 * d).primeFactors, fun P ⟨hP, _, _, _, hb⟩ o => hb ⟨h₁ P hP fun p hp => o p (by simp [hp]),
    h₂ P hP fun p hp => o p (by simp [hp]), fun x hx => ?_⟩⟩
  rw [hE]
  exact inertia_le_gal_adjoin_sqrt_neg d0 hδ hP (fun p hp => o p (by simp [hp])) hx.1

theorem dih (hS : T.InducedCharacterBaseCase) {l' : ℕ} [Fact l'.Prime] (hl' : l' ≠ 2) {ρ' : Rep 2 ℤ_[l']} {θ : G → ℤ_[l']ˣ}
    (tK : TR K) (FK : F ≤ K) (qd : IsQuadraticExtensionFld F M) (cx : ∀ c, IsComplexConjugation₄ c → c ∉ Gal M) (spl : SplC l' (K ⊔ M))
    (cm : IsCMTypeCharacter F M θ) (mon : Mon F M (fun g => um l' (θ g)) (md ρ')) (hom : IsHom (Gal K) ρ')
    (det : ∀ g ∈ Gal K, (ρ' g).val.det = ez l' g)
    (unr : ∀ P : Ideal Zb, P.IsMaximal → (l' : Zb) ∉ P → Unram K P (md ρ')) {s : G} (hs : s ∈ Gal K)
    (hsM : s ∉ Gal M) : ∃ M' θ' σ T, TotallyRealModularity.DihedralInducedData K M' θ' σ T ∧
      ∀ g ∈ Gal K, (AutomorphyLiftingStatement.red T g).val.charpoly = (AutomorphyLiftingStatement.red (du ρ') g).val.charpoly := by
  have MS : Gal (K ⊔ M) ≤ Gal M := Gal_sup_le_right
  have nM : ∀ g ∈ Gal K, g ∉ Gal (K ⊔ M) → g ∉ Gal M := fun g hg h w => h (mem_Gal_sup.2 ⟨hg, w⟩)
  have qd' : IsQuadraticExtensionFld K (K ⊔ M) := ⟨le_sup_left, fd_sup tK.1 qd.fd, fun g hg h hh g' h' =>
    mem_Gal_sup.2 ⟨mul_mem hg hh, qd.two g (Gal_anti FK hg) h (Gal_anti FK hh) (nM g hg g') (nM h hh h')⟩,
    ⟨s, hs, fun w => hsM (MS w)⟩⟩
  have cm' : IsCMTypeCharacter K (K ⊔ M) θ := ⟨⟨fun a ha b hb => cm.cz.1 a (MS ha) b (MS hb), fun n => by
      obtain ⟨N, f, h⟩ := cm.cz.2 n
      exact ⟨N, f, fun g hg => h g ⟨MS hg.1, hg.2⟩⟩⟩,
    fun s hs hs' g hg => cm.nrm s (Gal_anti FK hs) (nM s hs hs') g (MS hg), cm.ell, by
      obtain ⟨B, hB⟩ := cm.fin
      exact ⟨B, fun P hP o g hg => hB P hP o g ⟨hg.1, MS hg.2⟩⟩⟩
  obtain ⟨X, s₀, hs₀, hs₀M, hX⟩ := mon
  have mon' : Mon K (K ⊔ M) (fun g => um l' (θ g)) (md ρ') := ⟨X, s, hs, fun w => hsM (MS w), fun g hg =>
    ⟨fun hgM => ?_, fun hgM => (hX g (Gal_anti FK hg)).2 (nM g hg hgM)⟩⟩
  · obtain ⟨θ', σ, T, h1, h2⟩ := hS l' K (K ⊔ M) ρ' θ hl' tK qd' (fun c hc w => cx c hc (MS w)) spl cm' hom det
      mon' unr
    exact ⟨K ⊔ M, θ', σ, T, h1, h2⟩
  · have e : θ (s₀ * g * s₀⁻¹) = θ (s * g * s⁻¹) := mul_left_cancel ((cm.nrm s₀ hs₀ hs₀M g (MS hgM)).trans
      (cm.nrm s (Gal_anti FK hs) hsM g (MS hgM)).symm)
    rw [(hX g (Gal_anti FK hg)).1 (MS hgM)]
    simp only [e]
end SolubleExtensionBadPlaces
end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeierstrassCurve
open scoped Pointwise Classical Matrix
noncomputable section
namespace EllipticTateModule
open SolubleExtensionBadPlaces in
theorem fin (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) (hX : T.TateModuleExistence) (hB : T.GoodReductionBasics) (hT : T.TateModuleGoodReduction) (hD : T.TateDeterminantCyclotomic) (hU : T.ResiduallyTrivialInertiaUnipotent) (hC : T.GoodReductionCrystalline)
    (hDU : T.DualReductionDictionary) (hG : T.MonomialImageBigPersists) (hS : T.InducedCharacterBaseCase) (_hI : T.AbelianInertiaImages) : T.FinalSolubleExtension := by
  obtain ⟨C₁, hC₁⟩ := hG
  refine ⟨C₁ + 2, fun C l l' _ _ F E₀ M W A ρ ρ' θ S h1 h2 h3 h4 pre => ?_⟩
  have hl : l ≠ 2 := by omega
  have hl' : l' ≠ 2 := by omega
  obtain ⟨⟨e, t⟩, ⟨e', t'⟩⟩ := pre.tate
  obtain ⟨oW, oA⟩ := pre.ovr
  obtain ⟨d, δ, h7, hδ, hE⟩ := pre.im
  have d0 : 0 < d := by omega
  have im : ImaginaryQuadratic E₀ := ⟨d, δ, d0, hδ, hE⟩
  have fE := im.fd
  let U := BadOrRamifiedPlaces F E₀ W A l l' S
  have invU : ∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U := smul_mem_badOrRamifiedPlaces hB oW oA im pre.inv
  obtain ⟨B₁, hB₁⟩ : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P := exists_finset_badOrRamifiedPlaces hB oW oA d0 hδ hE
  obtain ⟨B₂, hB₂⟩ := pre.fin
  let B : Finset ℕ := (B₁ ∪ B₂ ∪ {l, l'}).filter Nat.Prime
  have offB : ∀ P : Ideal Zb, (P ∈ U ∨ P ∈ S ∨ (l : Zb) ∈ P ∨ (l' : Zb) ∈ P) → ¬ Off B P := by
    intro P h o
    have o' : ∀ p ∈ B₁ ∪ B₂ ∪ {l, l'}, p.Prime → (p : Zb) ∉ P := fun p hp pp =>
      o p (Finset.mem_filter.2 ⟨hp, pp⟩) pp
    rcases h with h | h | h | h
    · exact hB₁ P h fun p hp => o' p (by simp [hp])
    · exact hB₂ P h fun p hp => o' p (by simp [hp])
    · exact o' l (by simp) Fact.out h
    · exact o' l' (by simp) Fact.out h
  have tf₁ := (hX F W oW).2.2.2.1 l (NeZero.ne _)
  have tf₂ := (hX F A oA).2.2.2.1 l' (NeZero.ne _)
  have lp : 0 < l ^ 2 := pow_pos (Fact.out : l.Prime).pos 2
  have lp' : 0 < l' ^ 2 := pow_pos (Fact.out : l'.Prime).pos 2
  let X : Fld := tf F W l ⊔ tf F A l' ⊔ cyc (l ^ 2) ⊔ cyc (l' ^ 2) ⊔ E₀
  have fX : FiniteDimensional ℚ X :=
    fd_sup (fd_sup (fd_sup (fd_sup tf₁.1 tf₂.1) (fd_cyc lp)) (fd_cyc lp')) fE
  have gX : GalOver F X := galOver_sup_of_normal (galOver_sup_of_normal (galOver_sup_of_normal (galOver_sup tf₁.2.1 tf₂.2.1)
    fun g => (PolarisedDeformation.mm1.galOver_cyc _).2 g (Gal_bot g)) fun g => (PolarisedDeformation.mm1.galOver_cyc _).2 g (Gal_bot g))
    fun g h hh => by simpa using im.conj g⁻¹ hh
  obtain ⟨K, sK, tK, hK⟩ := exK h21 pre.tr fX gX U B (by simp [B]) invU
  have FK : F ≤ K := sK.1
  have fK : FiniteDimensional ℚ K := sK.2.1
  have GK : Gal K ≤ Gal F := Gal_anti FK
  have locS : ∀ P ∈ S, loc K P = loc F P := fun P hP =>
    (hK P (pre.max P hP).1 (offB P (.inr (.inl hP)))).2 fun h => h.2.1 hP
  have locl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P = loc F P := fun P hP h =>
    (hK P hP (offB P (.inr (.inr (.inl h))))).2 fun w => w.2.2.1 h
  have locl' : ∀ P : Ideal Zb, P.IsMaximal → (l' : Zb) ∈ P → loc K P = loc F P := fun P hP h =>
    (hK P hP (offB P (.inr (.inr (.inr h))))).2 fun w => w.2.2.2.1 h
  have locU : ∀ P ∈ U, loc K P ≤ Gal X := fun P hP => by
    rw [(hK P hP.1 (offB P (.inl hP))).1 hP]; exact inf_le_right
  have hgood : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (∃ a, GoodAt F W P a) ∧ (∃ a, GoodAt F A P a) ∧
      Ine P ⊓ Gal F ≤ Gal E₀ := fun P hP hn => by
    by_cases a : P ∈ S
    · exact ⟨(pre.good P hP (.inl a)).1, (pre.good P hP (.inl a)).2, (pre.max P a).2⟩
    by_cases b : (l : Zb) ∈ P
    · exact ⟨(pre.good P hP (.inr (.inl b))).1, (pre.good P hP (.inr (.inl b))).2, fun x hx =>
        (mem_Gal_sup.1 (pre.spl.1 P hP b (Ine_le_Dec P hx.1))).2⟩
    by_cases c : (l' : Zb) ∈ P
    · exact ⟨(pre.good P hP (.inr (.inr c))).1, (pre.good P hP (.inr (.inr c))).2, fun x hx =>
        (mem_Gal_sup.1 (mem_Gal_sup.1 (pre.spl.2 P hP c (Ine_le_Dec P hx.1))).1).2⟩
    by_contra w
    exact hn ⟨hP, a, b, c, w⟩
  have goodK : ∀ {V : WeierstrassCurve Qb}, IsEllipticCurveOver F V → (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → ∃ a, GoodAt F V P a) →
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → ∃ a, GoodAt K V P a := fun {V} o h P hP hn => by
    obtain ⟨a, ga⟩ := h P hP hn
    exact (((hB F V o).2 P a hP ga).2.2.2 K FK fK).1
  have unrE : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K ≤ Gal E₀ := fun P hP x hx => by
    by_cases a : P ∈ U
    · exact Gal_anti le_sup_right (locU P a ⟨Ine_le_Dec P hx.1, hx.2⟩)
    · exact (hgood P hP a).2.2 ⟨hx.1, GK hx.2⟩
  have bsK : TotallyRealModularity.IsAdmissibleBasePair K E₀ := by
    obtain ⟨m, x, a, b, c⟩ := pre.real
    exact bs tK ⟨d, δ, h7, hδ, hE⟩ unrE ⟨m, x, a, FK b, c⟩
  have splK : SplC l (K ⊔ E₀) := spl_up pre.spl.1 locl
  have splK' : SplC l' (K ⊔ E₀ ⊔ M) := by
    have := pre.spl.2
    rw [sup_assoc] at this ⊢
    exact spl_up this locl'
  obtain ⟨P₀, hP₀, s, hs, hsM⟩ := pre.out
  have sK' : s ∈ Gal K := by
    have : s ∈ loc K P₀ := (locS P₀ hP₀) ▸ hs.1
    exact this.2
  have sL : s ∈ Gal (K ⊔ E₀) := mem_Gal_sup.2 ⟨sK', hs.2⟩
  have homF := (((hX F A oA).2.2.2.2 l').2 e' ρ' t').1
  have fL : FiniteDimensional ℚ (K ⊔ E₀ : Fld) := fd_sup fK fE
  have big : HasBigImageWithConjugation (K ⊔ E₀) ρ := pre.big K FK fK splK ⟨s, sL, hsM⟩
  have big' : HasBigImageWithConjugation (K ⊔ E₀) ρ' := hC₁ l' F M (K ⊔ E₀) ρ' θ (by omega) pre.qd homF (hD l' F A e' ρ' oA t') pre.cm
    pre.mon (FK.trans le_sup_left) fL splK' ⟨s, sL, hsM⟩
  have oWK := isEllipticCurveOver_mono FK fK oW
  have oAK := isEllipticCurveOver_mono FK fK oA
  have tK₁ := tate_mono FK t
  have tK₂ := tate_mono FK t'
  have XW : Gal X ≤ Gal (tf F W l) := Gal_anti (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have XA : Gal X ≤ Gal (tf F A l') := Gal_anti (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have Xc : Gal X ≤ Gal (cyc (l ^ 2)) := Gal_anti (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have Xc' : Gal X ≤ Gal (cyc (l' ^ 2)) := Gal_anti (le_sup_right.trans le_sup_left)
  have XE : Gal X ≤ Gal E₀ := Gal_anti le_sup_right
  have tg₁ : TotallyRealModularity.ModularityLiftingTarget K E₀ U (du ρ) := tg hX hT hD hU hC hDU hl fK oWK tK₁
    (goodK oW fun P hP hn => (hgood P hP hn).1)
    (fun P hP => ⟨hP.1, hP.2.2.1, fun g hg => md_eq_one_of_mem_gal_torsionField hX oW t (XW (locU P hP hg))⟩) big
  have tg₂ : TotallyRealModularity.ModularityLiftingTarget K E₀ U (du ρ') := tg hX hT hD hU hC hDU hl' fK oAK tK₂
    (goodK oA fun P hP hn => (hgood P hP hn).2.1)
    (fun P hP => ⟨hP.1, hP.2.2.2.1, fun g hg => md_eq_one_of_mem_gal_torsionField hX oA t' (XA (locU P hP hg))⟩) big'
  have lv₁ : TotallyRealModularity.IsAuxiliaryLevelSet l K E₀ U := ⟨fun P h => h.1, fun P h => h.2.2.1, ⟨B₁, hB₁⟩, fun P h g hg => invU P h g (GK hg),
    fun P h => (locU P h).trans XE, fun P h => (locU P h).trans Xc⟩
  have lv₂ : TotallyRealModularity.IsAuxiliaryLevelSet l' K E₀ U := ⟨fun P h => h.1, fun P h => h.2.2.2.1, ⟨B₁, hB₁⟩,
    fun P h g hg => invU P h g (GK hg), fun P h => (locU P h).trans XE, fun P h => (locU P h).trans Xc'⟩
  obtain ⟨eA, ρA, tA⟩ := ((hX F A oA).2.2.2.2 l).1
  obtain ⟨Y, hY⟩ := pre.iso eA ρA tA
  have iso : Iso (Gal K) (AutomorphyLiftingStatement.red (du ρA)) (AutomorphyLiftingStatement.red (du ρ)) := ((hDU l (Gal K) ρA).2.2 (md ρ)
    ⟨Y, fun h hh => hY h (GK hh)⟩ ρ ⟨1, fun h _ => by simp⟩)
  have cmp' := cmp hX hB hT hDU oAK tK₂ (tate_mono FK tA) iso
  have unr' : ∀ P : Ideal Zb, P.IsMaximal → (l' : Zb) ∉ P → Unram K P (md ρ') := fun P hP hn g hg => by
    by_cases a : P ∈ U
    · exact md_eq_one_of_mem_gal_torsionField hX oA t' (XA (locU P a ⟨Ine_le_Dec P hg.1, hg.2⟩))
    · obtain ⟨b, gb⟩ := goodK oA (fun P hP hn => (hgood P hP hn).2.1) P hP a
      simp [md, (hT l' K A e' ρ' P b oAK tK₂ hP gb hn).1 g hg]
  have dih' := dih hS hl' tK FK pre.qd pre.cx (spl_mono (sup_le (le_sup_left.trans le_sup_left) le_sup_right) splK')
    pre.cm pre.mon (((hX K A oAK).2.2.2.2 l').2 e' ρ' tK₂).1 (hD l' K A e' ρ' oAK tK₂) unr' sK' hsM
  exact ⟨K, U, FK, ⟨bsK, ⟨⟨h3, splK⟩, ⟨h4, spl_mono le_sup_left splK'⟩⟩, ⟨lv₁, lv₂⟩, ⟨tg₁, tg₂⟩, cmp', dih'⟩,
    fun P hP => ⟨by rw [← locS P hP]; exact inf_le_right, fun h => h.2.1 hP⟩⟩
end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Matrix
open scoped Pointwise
noncomputable section
namespace EllipticTateModule
namespace ComplexConjugationCMFields
variable {l : ℕ} [Fact l.Prime] {K M : Fld} {ρ : Rep 2 ℤ_[l]} {θ : G → ℤ_[l]ˣ}

lemma gal_le (hq : IsQuadraticExtensionFld K M) {g : G} (h : g ∈ Gal M) : g ∈ Gal K :=
  mem_Gal.2 fun x hx => mem_Gal.1 h x (hq.le hx)

theorem cm (hK : TR K) (hq : IsQuadraticExtensionFld K M) (hc : ∀ c, IsComplexConjugation₄ c → c ∉ Gal M) (hs : SplC l M)
    (hm : Mon K M (fun g => um l (θ g)) (md ρ)) (hu : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P (md ρ)) :
    PolarisedDeformation.CM K M := by
  refine ⟨hK, hq.le, hq.fd, hq.two, hc, fun P hP g hg => ?_⟩
  by_cases hl : (l : Zb) ∈ P
  · exact hs P hP hl (Ine_le_Dec P hg.1)
  · by_contra hM
    obtain ⟨X, s, -, -, h⟩ := hm
    have := ((h g hg.2).2 hM).1
    rw [hu P hP hl g hg] at this
    simp at this

lemma um_eq_one_of_mem_inertia (hq : IsQuadraticExtensionFld K M) (hm : Mon K M (fun g => um l (θ g)) (md ρ))
    {P : Ideal Zb} (hu : Unram K P (md ρ)) {g : G} (hg : g ∈ Ine P ⊓ Gal M) : um l (θ g) = 1 := by
  obtain ⟨X, s, -, -, h⟩ := hm
  have h2 := gal_le hq hg.2
  have := (h g h2).1 hg.2
  rw [hu g ⟨hg.1, h2⟩] at this
  have e := congrFun (congrFun this 0) 0
  simp at e
  exact Units.ext e.symm

section conj
variable {c : G} (hq : IsQuadraticExtensionFld K M) (cK : c ∈ Gal K) (cM : c ∉ Gal M) (cc : c * c = 1)
include hq cK cM cc

lemma inv_eq_self_involution : c⁻¹ = c := inv_eq_of_mul_eq_one_left cc

lemma conj_mem {g : G} (hg : g ∈ Gal M) : c * g * c ∈ Gal M :=
  hq.two _ ((Gal K).mul_mem cK (gal_le hq hg)) _ cK
    (fun h => cM (by simpa using (Gal M).mul_mem h ((Gal M).inv_mem hg))) cM

lemma cos : (∀ j, ![1, c] j ∈ Gal K) ∧ ∀ g ∈ Gal K, ∃! j, (![1, c] j)⁻¹ * g ∈ Gal M := by
  refine ⟨fun j => by fin_cases j <;> simp [cK, one_mem], fun g hg => ?_⟩
  have hc1 : c⁻¹ = c := inv_eq_self_involution hq cK cM cc
  by_cases h : g ∈ Gal M
  · refine ⟨0, by simpa using h, fun j hj => ?_⟩
    fin_cases j
    · rfl
    · refine (cM ?_).elim
      have : c * g ∈ Gal M := by simpa [hc1] using hj
      simpa using (Gal M).mul_mem this ((Gal M).inv_mem h)
  · have h1 : c * g ∈ Gal M := hq.two _ cK _ hg cM h
    refine ⟨1, by simpa [hc1] using h1, fun j hj => ?_⟩
    fin_cases j
    · exact (h (by simpa using hj)).elim
    · rfl

variable {W : Rep 2 (Ol l)} {t : G → (Ol l)ˣ} (hW : TensorProductLifting.IsInd K M ![1, c] t W)
include hW

lemma W_in {g : G} (hg : g ∈ Gal M) : (W g).val = !![(t g : Ol l), 0; 0, t (c * g * c)] := by
  have hc1 : c⁻¹ = c := inv_eq_self_involution hq cK cM cc
  have k := gal_le hq hg
  have a : g * c ∉ Gal M := fun h => cM (by simpa using (Gal M).mul_mem ((Gal M).inv_mem hg) h)
  have b : c * g ∉ Gal M := fun h => cM (by simpa using (Gal M).mul_mem h ((Gal M).inv_mem hg))
  ext i j
  rw [hW g k]
  fin_cases i <;> fin_cases j <;> simp [hc1, hg, a, b, conj_mem hq cK cM cc hg]

lemma W_out {g : G} (hg : g ∈ Gal K) (hM : g ∉ Gal M) : (W g).val = !![0, (t (g * c) : Ol l); (t (c * g) : Ol l), 0] := by
  have hc1 : c⁻¹ = c := inv_eq_self_involution hq cK cM cc
  have a : g * c ∈ Gal M := hq.two _ hg _ cK hM cM
  have b : c * g ∈ Gal M := hq.two _ cK _ hg cM hM
  have d : c * g * c ∉ Gal M := fun h => cM (by
    have := (Gal M).mul_mem ((Gal M).inv_mem b) h
    rwa [show (c * g)⁻¹ * (c * g * c) = c by group] at this)
  ext i j
  rw [hW g hg]
  fin_cases i <;> fin_cases j <;> simp [hc1, hM, a, b, d]

end conj

lemma two_ne : (-1 : ℤ_[l]ˣ) ≠ 1 := fun h => by
  have e : (-1 : ℤ_[l]) = 1 := by simpa using congrArg Units.val h
  have : (2 : ℤ_[l]) = 0 := by linear_combination -e
  exact two_ne_zero this

section det
variable {c : G} (hq : IsQuadraticExtensionFld K M) (cK : c ∈ Gal K) (cM : c ∉ Gal M) (cc : c * c = 1) (hcx : IsComplexConjugation₄ c) (hc : IsCMTypeCharacter K M θ)
  {W : Rep 2 (Ol l)} (hW : TensorProductLifting.IsInd K M ![1, c] (th θ) W)
include hq cK cM cc hcx hc hW

lemma nrm' {g : G} (hg : g ∈ Gal M) : th θ g * th θ (c * g * c) = th (ez l) g := by
  have e := hc.nrm c cK cM g hg
  rw [inv_eq_self_involution hq cK cM cc] at e
  simp only [th, ← map_mul, ← mul_inv, e]

theorem W_det {g : G} (hg : g ∈ Gal K) : (W g).val.det = (th (ez l) g : Ol l) := by
  by_cases h : g ∈ Gal M
  · rw [W_in hq cK cM cc hW h, det_fin_two_of, mul_zero, sub_zero, ← Units.val_mul, ← nrm' hq cK cM cc hcx hc hW h]
  · have a : g * c ∈ Gal M := hq.two _ hg _ cK h cM
    have n := nrm' hq cK cM cc hcx hc hW a
    have e : c * (g * c) * c = c * g := by rw [mul_assoc, mul_assoc, cc, mul_one]
    rw [e] at n
    have e2 : th (ez l) (g * c) = -th (ez l) g := by
      simp only [th, padicCyclotomic_mul₂, ez_eq_neg_one_of_Cc hcx, mul_neg, mul_one, inv_neg]
      ext1
      simp
    rw [W_out hq cK cM cc hW hg h, det_fin_two_of, zero_mul, zero_sub, ← Units.val_mul, n, e2]
    simp

end det

lemma det_dual_eq_th_ez (hd : ∀ g ∈ Gal K, (ρ g).val.det = ez l g) {g : G} (hg : g ∈ Gal K) :
    (du ρ g).val.det = (th (ez l) g : Ol l) := by
  have e : ((ρ g)⁻¹.val).det = ((ez l g)⁻¹ : ℤ_[l]ˣ) := by
    have : ((ρ g)⁻¹.val).det * (ρ g).val.det = 1 := by
      rw [← det_mul, Units.inv_mul, det_one]
    rw [hd g hg] at this
    exact Units.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact this)
  show ((((ρ g)⁻¹.val)ᵀ).map (zO l)).det = _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_transpose, e]
  rfl

abbrev io (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l := ZMod.castHom (dvd_refl l) (kl l)

lemma res (x : ℤ_[l]) : IsLocalRing.residue (Ol l) (zO l x) = io l (PadicInt.toZMod x) := by
  have := PadicInt.toZMod_spec x
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
  obtain ⟨y, e⟩ := this
  have e' : x = (PadicInt.toZMod x).val + l * y := by rw [← e, ZMod.natCast_val]; ring
  have h : ∀ z : ZMod l, ((z.val : ℕ) : kl l) = io l z := fun z => by
    rw [← map_natCast (io l), ZMod.natCast_zmod_val]
  conv_lhs => rw [e']
  rw [map_add, map_mul, map_add, map_mul]
  simp only [map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]
  exact h _

lemma res_th (x : G) : IsLocalRing.residue (Ol l) (th θ x : Ol l) = io l (((um l (θ x))⁻¹ : (ZMod l)ˣ) : ZMod l) := by
  rw [← map_inv]
  exact res _

lemma red_tr (g : G) : (AutomorphyLiftingStatement.red (du ρ) g).val.trace = io l ((md ρ g)⁻¹.val.trace) := by
  rw [trace_fin_two, trace_fin_two, map_add, md, ← map_inv]
  exact congrArg₂ (· + ·) (res _) (res _)

lemma tr_out (a : GL (Fin 2) (ZMod l)) (h0 : a.val 0 0 = 0) (h1 : a.val 1 1 = 0) : a⁻¹.val.trace = 0 := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, adjugate_fin_two]
  simp [trace_fin_two, h0, h1]

lemma tr_in (a : GL (Fin 2) (ZMod l)) {u v : (ZMod l)ˣ} (h : a.val = !![(u : ZMod l), 0; 0, v]) :
    a⁻¹.val.trace = ((u⁻¹ : (ZMod l)ˣ) : ZMod l) + ((v⁻¹ : (ZMod l)ˣ) : ZMod l) := by
  have : a⁻¹.val = !![((u⁻¹ : (ZMod l)ˣ) : ZMod l), 0; 0, ((v⁻¹ : (ZMod l)ˣ) : ZMod l)] :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [h, mul_fin_two]
      simp only [Units.mul_inv, mul_zero, zero_mul, add_zero, zero_add]
      exact one_fin_two.symm)
  rw [this, trace_fin_two_of]

theorem charpoly_red_eq_charpoly_red_dual {c : G} (hq : IsQuadraticExtensionFld K M) (cK : c ∈ Gal K) (cM : c ∉ Gal M) (cc : c * c = 1) (hcx : IsComplexConjugation₄ c) (hc : IsCMTypeCharacter K M θ)
    {W : Rep 2 (Ol l)} (hW : TensorProductLifting.IsInd K M ![1, c] (th θ) W) (hd : ∀ g ∈ Gal K, (ρ g).val.det = ez l g)
    (hm : Mon K M (fun g => um l (θ g)) (md ρ)) {g : G} (hg : g ∈ Gal K) :
    (AutomorphyLiftingStatement.red W g).val.charpoly = (AutomorphyLiftingStatement.red (du ρ) g).val.charpoly := by
  have d : (AutomorphyLiftingStatement.red W g).val.det = (AutomorphyLiftingStatement.red (du ρ) g).val.det := by
    show ((W g).val.map _).det = (((du ρ g).val).map _).det
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
      W_det hq cK cM cc hcx hc hW hg, det_dual_eq_th_ez hd hg]
  have t : (AutomorphyLiftingStatement.red W g).val.trace = (AutomorphyLiftingStatement.red (du ρ) g).val.trace := by
    obtain ⟨X, s, sK, sM, h⟩ := hm
    have e : (md ρ g)⁻¹.val.trace = (X * md ρ g * X⁻¹)⁻¹.val.trace := by
      rw [show (X * md ρ g * X⁻¹)⁻¹ = X * (md ρ g)⁻¹ * X⁻¹ by group, Units.val_mul, Units.val_mul]
      exact (trace_units_conj X _).symm
    rw [red_tr, e]
    show ((W g).val.map _).trace = _
    by_cases hM : g ∈ Gal M
    · have e1 := hc.nrm s sK sM g hM
      have e2 := hc.nrm c cK cM g hM
      rw [inv_eq_self_involution hq cK cM cc, ← e1] at e2
      have hh := (h g hg).1 hM
      beta_reduce at hh
      rw [← mul_left_cancel e2] at hh
      rw [tr_in _ hh, W_in hq cK cM cc hW hM, map_add, ← res_th, ← res_th]
      simp [trace_fin_two]
    · rw [tr_out _ ((h g hg).2 hM).1 ((h g hg).2 hM).2, W_out hq cK cM cc hW hg hM]
      simp [trace_fin_two]
  rw [charpoly_fin_two, charpoly_fin_two, d, t]

end ComplexConjugationCMFields
end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Matrix
open scoped Pointwise Classical
noncomputable section
namespace EllipticTateModule
namespace ComplexConjugationCMFields
variable {l : ℕ} [Fact l.Prime] {K M : Fld} {θ : G → ℤ_[l]ˣ}

lemma sl (g : G) : g • (l : Zb) = l := map_natCast (MulSemiringAction.toRingHom G Zb g) l

lemma exI (j : Qb →+* Ql l) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧ LocalLiftingRing.Induces j P := by
  obtain ⟨P₀, h0, h1⟩ := exists_over (Fact.out : l.Prime)
  obtain ⟨j₀, hj⟩ := TameTaylorWilesSystems.FontaineLaffailleLifts.ex_j (k := ⊥) (l := l) ⟨inferInstance, h0, h1⟩
  obtain ⟨g, e⟩ := PolarisedDeformation.th2.emb_conj j₀ j
  refine ⟨g⁻¹ • P₀, WeilDeligneTheory.max_smul _ h0, ?_, PolarisedDeformation.th2.induces_smul e hj⟩
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, sl]
  exact h1

def nP (θ : G → ℤ_[l]ˣ) (P : Ideal Zb) : ℤ := if ∀ g ∈ Ine P, θ g = ez l g then 1 else 0
def wj (θ : G → ℤ_[l]ˣ) (j : Qb →+* Ql l) : ℤ :=
  if ∃ P : Ideal Zb, LocalLiftingRing.Induces j P ∧ ∀ g ∈ Ine P, θ g = ez l g then 1 else 0

lemma wj_eq_nP {j : Qb →+* Ql l} {P : Ideal Zb} (h : LocalLiftingRing.Induces j P) : wj θ j = nP θ P :=
  if_congr ⟨fun ⟨P', h', a⟩ => PolarisedDeformation.th2.induces_uniq h h' ▸ a, fun a => ⟨P, h, a⟩⟩ rfl rfl

lemma cmType_add_conj_eq_one (hI : T.AbelianInertiaImages) (hs : SplC l M) (hc : IsCMTypeCharacter K M θ) {c : G} (cK : c ∈ Gal K) (cM : c ∉ Gal M)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : nP θ P + nP θ (c⁻¹ • P) = 1 := by
  have hQ : (c⁻¹ • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
  have lQ : (l : Zb) ∈ c⁻¹ • P := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, sl]
    exact hl
  obtain ⟨g, gI, ge⟩ := hI.2.1 l _ hQ lQ (-1)
  have gI' : c * g * c⁻¹ ∈ Ine P := by simpa using mem_Ine_smul.1 gI
  have gM := hs _ hQ lQ (Ine_le_Dec _ gI)
  have e' : ez l (c * g * c⁻¹) = -1 := by
    rw [padicCyclotomic_mul₂, padicCyclotomic_mul₂, ge, mul_comm (ez l c), mul_assoc, ← padicCyclotomic_mul₂, mul_inv_cancel,
      show ez l (1 : G) = 1 from map_one (cyclotomicCharacter Qb l), mul_one]
  have n := hc.nrm c cK cM g gM
  rw [ge] at n
  have ne := two_ne (l := l)
  unfold nP
  by_cases A : ∀ g ∈ Ine P, θ g = ez l g <;> by_cases B : ∀ g ∈ Ine (c⁻¹ • P), θ g = ez l g
  · rw [B g gI, A _ gI', ge, e'] at n
    exact (ne (by simpa using n.symm)).elim
  · rw [if_pos A, if_neg B, add_zero]
  · rw [if_neg A, if_pos B, zero_add]
  · rw [((hc.ell _ hQ lQ).resolve_left B) g gI, ((hc.ell P hP hl).resolve_left A) _ gI'] at n
    exact (ne (by simpa using n.symm)).elim

lemma character_crystalline_and_deRham {t b : G → (Ol l)ˣ} {P : Ideal Zb} {c : ℤ} (fd : FiniteDimensional ℚ M) (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (r : IsRep (Gal M) (PolarisedDeformation.c1 t)) (he : ∀ g, eps l g ^ c * ((b g : Ol l) : Ql l) = 1)
    (hb : ∀ g ∈ Ine P ⊓ Gal M, t g = b g) :
    PadicHodge.D.cris 1 l M P (PolarisedDeformation.c1 t) ∧ PadicHodge.D.dR 1 l M P (PolarisedDeformation.c1 t) fun _ => {c} := by
  have a : LocalLiftingRing.At l M P := ⟨fd, hP, hl⟩
  have rt : IsRep (loc M P) (PolarisedDeformation.c1 t) := ⟨fun x hx y hy => r.1 x hx.2 y hy.2, r.2.mono fun _ h => h.2⟩
  obtain ⟨rb, cb, db⟩ := (PolarisedDeformation.K.sim l 1 1 M P _ _ a rt rt).2.2.2.2.2.1 c b he
  have i := PadicHodge.laws'.ine 1 l M P (fun _ => t) (fun _ => b) a rt rb (fun _ => hb) cb
  exact ⟨i.1, i.2 _ db⟩

lemma eps_th (g : G) : eps l g * ((th (ez l) g : Ol l) : Ql l) = 1 := by
  have e : zO l (ez l g) * (th (ez l) g : Ol l) = 1 := by
    show zO l _ * zO l _ = 1
    rw [← map_mul, Units.mul_inv, map_one]
  exact congrArg Subtype.val e

lemma rep (hc : IsCMTypeCharacter K M θ) : IsRep (Gal M) (PolarisedDeformation.c1 (th θ)) := PolarisedDeformation.hf.c1_rep (th_hom hc.cz.1) (th_cont hc.cz)

theorem ht (hI : T.AbelianInertiaImages) (hK : TR K) (hq : IsQuadraticExtensionFld K M) (hx : ∀ c, IsComplexConjugation₄ c → c ∉ Gal M) (hs : SplC l M) (hc : IsCMTypeCharacter K M θ) :
    ∃ w : (Qb →+* Ql l) → ℤ, (∀ j, w j = 0 ∨ w j = 1) ∧
      (∀ j c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w j + w (j.comp (c : Qb →+* Qb)) = 1) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l M P (PolarisedDeformation.c1 (th θ)) ∧
        PadicHodge.D.dR 1 l M P (PolarisedDeformation.c1 (th θ)) fun j => {w j} := by
  refine ⟨wj θ, fun j => ?_, fun j c h => ?_, fun P hP hl => ?_⟩
  · unfold wj
    split_ifs <;> simp
  · obtain ⟨P, hP, hl, hj⟩ := exI j
    rw [wj_eq_nP hj, wj_eq_nP (PolarisedDeformation.hs.ind_conj hj c)]
    exact cmType_add_conj_eq_one hI hs hc (complexConjugation_mem_gal_of_totallyReal hK h) (hx c h) hP hl
  · have key : PadicHodge.D.cris 1 l M P (PolarisedDeformation.c1 (th θ)) ∧ PadicHodge.D.dR 1 l M P (PolarisedDeformation.c1 (th θ)) fun _ => {nP θ P} := by
      by_cases A : ∀ g ∈ Ine P, θ g = ez l g
      · rw [nP, if_pos A]
        exact character_crystalline_and_deRham hq.fd hP hl (rep hc) (b := th (ez l)) (fun g => by simpa using eps_th g)
          fun g hg => by simp only [th, A g hg.1]
      · rw [nP, if_neg A]
        exact character_crystalline_and_deRham hq.fd hP hl (rep hc) (b := 1) (fun g => by simp)
          fun g hg => by simp [th, (hc.ell P hP hl).resolve_left A g hg.1]
    exact ⟨key.1, PolarisedDeformation.hf.deRham_congr_weights₂ key.2 fun j hj => by rw [wj_eq_nP hj]⟩

end ComplexConjugationCMFields
end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace EllipticTateModule

theorem seed (hI : T.AbelianInertiaImages) : T.InducedCharacterBaseCase := by
  intro l _ K M ρ θ hl2 hK hq hx hs hc _ hd hm hu
  obtain ⟨c, hcc⟩ := PolarisedDeformation.hu.conj_ex
  have hcx : IsComplexConjugation₄ c := hcc
  have cK := ComplexConjugationCMFields.complexConjugation_mem_gal_of_totallyReal hK hcx
  have cM := hx c hcx
  have cc := PolarisedDeformation.df3.conj_sq hcc
  obtain ⟨cs1, cs2⟩ := ComplexConjugationCMFields.cos hq cK cM cc
  have := hq.fd
  obtain ⟨W, hW, -⟩ := PolarisedDeformation.hi.ind_ex (K := K) (M := M) cs1 cs2 (ComplexConjugationCMFields.rep hc)
  refine ⟨ComplexConjugationCMFields.th θ, ![1, c], W, ⟨ComplexConjugationCMFields.cm hK hq (fun c h => hx c h) hs hm hu, ComplexConjugationCMFields.rep hc,
    fun P hP hl g hg => ?_, ComplexConjugationCMFields.ht hI hK hq hx hs hc, ⟨cs1, cs2⟩, hW, fun g hg => ?_⟩,
    fun g hg => ComplexConjugationCMFields.charpoly_red_eq_charpoly_red_dual hq cK cM cc hcx hc hW hd hm hg⟩
  · simp [ComplexConjugationCMFields.th, ComplexConjugationCMFields.unr hI hl2 hq.fd hc.cz hP hl hg (ComplexConjugationCMFields.um_eq_one_of_mem_inertia hq hm (hu P hP hl) hg)]
  · show eps l g * ((W g).val.map (algebraMap _ _)).det = 1
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ComplexConjugationCMFields.W_det hq cK cM cc hcx hc hW hg]
    exact ComplexConjugationCMFields.eps_th g

end EllipticTateModule

end
end
