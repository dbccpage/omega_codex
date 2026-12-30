import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.InertTraceZeroPlace
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.AuxiliaryPlaces
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
open EllipticTateModule (SplC)
open EllipticTateModule.SolubleExtensionBadPlaces
noncomputable section
namespace TotallyRealModularity.SmoothingRotationAverages

theorem tr_of {a : Fld} (f : FiniteDimensional ℚ a) (h : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal a) : TR a := by
  refine ⟨f, ⟨fun v => ?_⟩⟩
  have := CharactersWithLocalConditions.nf a
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.exists_ext a v.embedding
  obtain ⟨c, hc⟩ := exists_conj φ
  have h4 := h c ⟨φ, hc⟩
  ext x
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq, ← hφ]
  exact (hc x).symm.trans (congrArg φ (mem_Gal.1 h4 x x.2))

theorem tr_sup {a b : Fld} (ha : TR a) (hb : TR b) : TR (a ⊔ b) :=
  tr_of (fd_sup ha.1 hb.1) fun _ hc => mem_Gal_sup.2 ⟨conj_K ha hc, conj_K hb hc⟩

theorem tr_le {a b : Fld} (h : a ≤ b) (hb : TR b) : TR a := by
  have := hb.1
  exact tr_of (FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap (RingHom.injective _))
    fun _ hc => Gal_anti h (conj_K hb hc)

theorem apply_eq_or_eq_neg_of_sq_eq_natCast {x : Qb} {m : ℕ} (h : x ^ 2 = (m : Qb)) (g : G) : g x = x ∨ g x = -x := by
  have e : (g x) ^ 2 = x ^ 2 := by rw [← map_pow, h]; simp
  exact sq_eq_sq_iff_eq_or_eq_neg.1 e

theorem conj_x {x : Qb} {m : ℕ} (h : x ^ 2 = (m : Qb)) (g k : G) (hk : k x = x) : (g * k * g⁻¹) x = x := by
  have e : g⁻¹ x = x ∨ g⁻¹ x = -x := apply_eq_or_eq_neg_of_sq_eq_natCast h _
  rcases e with e | e <;> simp only [AlgEquiv.mul_apply, e, map_neg, hk]
  · have : g (g⁻¹ x) = x := by simp
    rwa [e] at this
  · have : g (g⁻¹ x) = x := by simp
    rw [e, map_neg] at this
    simpa using this

theorem two_primes {P : Ideal Zb} (hP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (a : (p : Zb) ∈ P) (b : (q : Zb) ∈ P) : False := by
  obtain ⟨u, v, e⟩ : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 ne)
  have : ((u : Zb) * p + (v : Zb) * q) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (this ▸ P.add_mem (P.mul_mem_left _ a) (P.mul_mem_left _ b)))

theorem not_sq {d d₁ : ℕ} (hd : d.Prime) (h₁ : d₁.Prime) (ne : d ≠ d₁) : ¬ IsSquare (d * d₁) := fun ⟨r, e⟩ => by
  have dr : d ∣ r := (hd.dvd_mul.1 (e ▸ Nat.dvd_mul_right d d₁)).elim id id
  obtain ⟨t, rfl⟩ := dr
  have : d₁ = d * (t * t) := Nat.eq_of_mul_eq_mul_left hd.pos (by rw [e]; ring)
  exact ne ((Nat.prime_dvd_prime_iff_eq hd h₁).1 (this ▸ Nat.dvd_mul_right _ _))

theorem exD (B : Finset ℕ) (b : ℕ) : ∃ (d : ℕ) (δ : Qb), d.Prime ∧ b < d ∧ d % 8 = 7 ∧ δ ^ 2 = -(d : Qb) ∧
    (∀ p ∈ B, p.Prime → SplC p (IntermediateField.adjoin ℚ {δ})) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (d : Zb) ∉ P → Ine P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := by
  obtain ⟨d, δ, hd, hb, h8, h2, sp, -, ine⟩ := (EllipticTateModule.sel EllipticTateModule.L.cheb).2 ⊥ B b (-1) inferInstance
  refine ⟨d, δ, hd, hb, ?_, ?_, sp, ine⟩
  · simp at h8; omega
  · rw [h2]; simp

theorem exX (F N : Fld) (fF : FiniteDimensional ℚ F) (fN : FiniteDimensional ℚ N) :
    ∃ X : Fld, FiniteDimensional ℚ X ∧ GalOver F X ∧ N ≤ X := by
  obtain ⟨L, h1, h2, h3⟩ := (have := fN; PolarisedDeformation.kb.gal_closure N)
  exact ⟨F ⊔ L, fd_sup fF h2, ⟨le_sup_left, fun g hg h hh => mem_Gal_sup.2 ⟨mul_mem (mul_mem hg (mem_Gal_sup.1 hh).1)
    (inv_mem hg), h3.2 g (Gal_anti bot_le hg) h (mem_Gal_sup.1 hh).2⟩⟩, h1.trans le_sup_right⟩

theorem splitAbsorbingFieldTower_explicit : SplitAbsorbingFieldTower := by
  intro l F F' N₀ S U B lp l2 tF' gF uF' fN dSU hSU iS iU dS
  have hF : TR F := tr_le gF.1 tF'
  have fF := hF.1
  let Bp : Finset ℕ := (insert l B).filter Nat.Prime
  have mB : ∀ {p}, p ∈ B → p.Prime → p ∈ Bp := fun hp h => Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hp, h⟩
  have mL : l ∈ Bp := Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, lp⟩
  obtain ⟨d, δ, dp, ld, d7, dδ, spE, inE⟩ := exD Bp l
  obtain ⟨d₁, δ₁, d1p, dd, -, dδ₁, spE₁, inE₁⟩ := exD Bp d
  set E₀ := IntermediateField.adjoin ℚ {δ} with hE₀
  set x := δ * δ₁ with hx
  have x2 : x ^ 2 = ((d * d₁ : ℕ) : Qb) := by rw [hx, mul_pow, dδ, dδ₁]; push_cast; ring
  have dpos : 0 < d * d₁ := Nat.mul_pos dp.pos d1p.pos
  have δ₁0 : δ₁ ≠ 0 := fun z => by
    rw [z] at dδ₁
    have : (d₁ : Qb) = 0 := by simpa using dδ₁.symm
    exact d1p.ne_zero (by exact_mod_cast this)
  obtain ⟨X, fX, gX, NX⟩ := exX F N₀ fF fN
  obtain ⟨K₁, s₁, t₁, h₁⟩ := exK (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) hF fX gX U Bp
    (fun p hp => (Finset.mem_filter.1 hp).2) iU
  set K₀ := F' ⊔ IntermediateField.adjoin ℚ {x} with hK₀
  have t₀ : TR K₀ := (EllipticTateModule.InertPlaceTraceZero.quadratic_adjoin_sqrt_imaginary_or_real F' (d * d₁) x tF' dpos).2 x2
  have tK : TR (K₀ ⊔ K₁) := tr_sup t₀ t₁
  have gK₀ : GalOver F K₀ := ⟨gF.1.trans le_sup_left, fun g hg k hk => by
    obtain ⟨k1, k2⟩ := mem_Gal_sup.1 hk
    exact mem_Gal_sup.2 ⟨gF.2 g hg k k1, mem_Gal_adjoin.2 (conj_x x2 g k (mem_Gal_adjoin.1 k2))⟩⟩
  have mK : ∀ {g : G}, g ∈ Gal F' → g δ = δ → g δ₁ = δ₁ → g ∈ Gal K₁ → g ∈ Gal (K₀ ⊔ K₁) := fun a b c e =>
    mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨a, mem_Gal_adjoin.2 (by rw [hx, map_mul, b, c])⟩, e⟩
  have sp : ∀ {P : Ideal Zb}, P.IsMaximal → ¬ Off Bp P → Dec P ≤ Gal E₀ ∧ Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ₁}) :=
    fun {P} hP o => by
    simp only [Off, not_forall, not_not] at o
    obtain ⟨p, hp, hp', hpP⟩ := o
    exact ⟨spE p hp hp' P hP hpP, spE₁ p hp hp' P hP hpP⟩
  have oB : ∀ {P : Ideal Zb}, ¬ Off B P → ¬ Off Bp P := fun o o' => o fun p hp h => o' p (mB hp h) h
  refine ⟨K₀ ⊔ K₁, E₀, galOver_sup gK₀ (WeilDeligneTheory.SolStep.galOver s₁), le_sup_left.trans le_sup_left,
    bs tK ⟨d, δ, d7, dδ, rfl⟩ (fun P hP g hg => ?_) ⟨d * d₁, x, not_sq dp d1p dd.ne, ?_, x2⟩, fun P hP hl g hg => ?_,
    fun P hP hl => spE l mL lp P hP hl, fun P hS g hg => ?_, fun P hU g hg => ?_⟩
  · by_cases hd : (d : Zb) ∈ P
    · have h1 : (d₁ : Zb) ∉ P := fun c => two_primes hP dp d1p dd.ne hd c
      have e1 : g δ₁ = δ₁ := mem_Gal_adjoin.1 (inE₁ P hP h1 hg.1)
      have e2 : g x = x := mem_Gal_adjoin.1 (mem_Gal_sup.1 (mem_Gal_sup.1 hg.2).1).2
      rw [hx, map_mul, e1] at e2
      exact mem_Gal_adjoin.2 (mul_right_cancel₀ δ₁0 e2)
    · exact inE P hP hd hg.1
  · exact (le_sup_left : K₀ ≤ K₀ ⊔ K₁) ((le_sup_right : _ ≤ K₀) (IntermediateField.mem_adjoin_simple_self ℚ x))
  · have h0 : (d : Zb) ∉ P := fun c => two_primes hP lp dp ld.ne hl c
    have h1 : (d₁ : Zb) ∉ P := fun c => two_primes hP lp d1p (ld.trans dd).ne hl c
    have hu : P ∉ U := fun c => (hSU P (Or.inr c)).2.1 hl
    have e := (h₁ P hP fun o => o l mL lp hl).2 hu
    have gF' : g ∈ Gal F' := uF' P hP hl hg
    have : g ∈ loc K₁ P := e ▸ ⟨Ine_le_Dec P hg, Gal_anti gF.1 gF'⟩
    exact mK gF' (mem_Gal_adjoin.1 (inE P hP h0 hg)) (mem_Gal_adjoin.1 (inE₁ P hP h1 hg)) this.2
  · obtain ⟨hP, -, o⟩ := hSU P (Or.inl hS)
    have hu : P ∉ U := fun c => Set.disjoint_left.1 dSU hS c
    have e := (h₁ P hP (oB o)).2 hu
    have gF' := dS P hS hg
    have : g ∈ loc K₁ P := e ▸ ⟨hg, Gal_anti gF.1 gF'⟩
    obtain ⟨a, b⟩ := sp hP (oB o)
    exact mem_Gal_sup.2 ⟨mK gF' (mem_Gal_adjoin.1 (a hg)) (mem_Gal_adjoin.1 (b hg)) this.2, a hg⟩
  · obtain ⟨hP, -, o⟩ := hSU P (Or.inr hU)
    have e := (h₁ P hP (oB o)).1 hU
    have k1 : g ∈ loc K₁ P := ⟨hg.1, (mem_Gal_sup.1 hg.2).2⟩
    rw [e] at k1
    exact ⟨Gal_anti NX k1.2, (sp hP (oB o)).1 hg.1⟩

end TotallyRealModularity.SmoothingRotationAverages
end
end
section
open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
open EllipticTateModule EllipticTateModule.TeichmullerQuadraticTwisting EllipticTateModule.SolubleExtensionBadPlaces
noncomputable section
namespace TotallyRealModularity.SmoothingRotationAverages
variable {l : ℕ} [Fact l.Prime] {F : Fld} {e : ℕ → Fin 2 → Pt E₁} {ρ : Rep 2 ℤ_[l]}

theorem par {K : Type} [Field K] {w₁ w₂ w₃ u₁ u₂ u₃ v₁ v₂ : K} (hw : w₁ ≠ 0 ∨ w₂ ≠ 0 ∨ w₃ ≠ 0)
    (h₁₂ : w₁ * u₂ = w₂ * u₁) (h₁₃ : w₁ * u₃ = w₃ * u₁) (h₂₃ : w₂ * u₃ = w₃ * u₂) (k₁₂ : w₁ * v₂ = w₂ * v₁) :
    u₁ * v₂ = u₂ * v₁ := by
  rcases hw with h | h | h <;> apply mul_left_cancel₀ h
  · linear_combination u₁ * k₁₂ - v₁ * h₁₂
  · linear_combination -v₂ * h₁₂ + u₂ * k₁₂
  · linear_combination -v₂ * h₁₃ + v₁ * h₂₃ + u₃ * k₁₂

theorem comm2 {K : Type} [Field K] (A B C : Matrix (Fin 2) (Fin 2) K) (hA : ∀ c : K, A ≠ c • 1)
    (hB : A * B = B * A) (hC : A * C = C * A) : B * C = C * B := by
  have hw : A 0 0 - A 1 1 ≠ 0 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    refine hA (A 1 1) (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [h.2.1, h.2.2, sub_eq_zero.1 h.1]
  have b := fun i j => congrFun (congrFun hB i) j
  have c := fun i j => congrFun (congrFun hC i) j
  have b0 := b 0 0; have b1 := b 0 1; have b2 := b 1 0
  have c0 := c 0 0; have c1 := c 0 1; have c2 := c 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at b0 b1 b2 c0 c1 c2
  have u₁₂ : (A 0 0 - A 1 1) * B 0 1 = A 0 1 * (B 0 0 - B 1 1) := by linear_combination b1
  have u₁₃ : (A 0 0 - A 1 1) * B 1 0 = A 1 0 * (B 0 0 - B 1 1) := by linear_combination -b2
  have u₂₃ : A 0 1 * B 1 0 = A 1 0 * B 0 1 := by linear_combination b0
  have v₁₂ : (A 0 0 - A 1 1) * C 0 1 = A 0 1 * (C 0 0 - C 1 1) := by linear_combination c1
  have v₁₃ : (A 0 0 - A 1 1) * C 1 0 = A 1 0 * (C 0 0 - C 1 1) := by linear_combination -c2
  have v₂₃ : A 0 1 * C 1 0 = A 1 0 * C 0 1 := by linear_combination c0
  have p1 := par hw u₁₂ u₁₃ u₂₃ v₁₂
  have p2 := par (w₂ := A 1 0) (w₃ := A 0 1) (hw.imp id (Or.symm)) u₁₃ u₁₂ (by linear_combination -u₂₃) v₁₃
  have p3 := par (w₁ := A 0 1) (w₂ := A 1 0) (w₃ := A 0 0 - A 1 1) (by tauto) u₂₃ u₁₂.symm u₁₃.symm v₂₃
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination p3
  · linear_combination p1
  · linear_combination -p2
  · linear_combination -p3

theorem complexMultiplication_not_scalar_on_torsion {f : Pt E₁ →+ Pt E₁} (hf : ∀ x y h, ∃ h', f (.some x y h) = .some (-x) (-ii * y) h')
    (hb : Bas l e) (l2 : 2 < l) : ∀ m : ℤ, ¬ ∀ Q, l ^ 1 • Q = 0 → f Q = m • Q := fun m h => by
  have hP := EllipticTateModule.L.pm
  obtain ⟨σ, hσ⟩ := ex_conj
  have t0 : l ^ 1 • e 1 0 = 0 := by rw [pow_one, hb.succ 0 0, hb.zero]
  have t1 : l ^ 1 • ga hP σ (e 1 0) = 0 := by rw [← map_nsmul, t0, map_zero]
  have c := comm_m hf σ hσ (e 1 0)
  rw [h _ t0] at c
  change ga hP σ (m • e 1 0) = -f (ga hP σ (e 1 0)) at c
  rw [h _ t1, map_zsmul] at c
  have d1 : (2 * m) • e 1 0 = 0 := act_inj hP σ (by
    change ga hP σ _ = ga hP σ 0
    rw [map_zero, map_zsmul, two_mul, add_zsmul]; exact eq_neg_iff_add_eq_zero.1 c)
  have d2 : (m * m + 1) • e 1 0 = 0 := by
    have := f_sq hf (e 1 0)
    rw [h _ t0, map_zsmul, h _ t0, smul_smul] at this
    rw [add_zsmul, one_zsmul, this, neg_add_cancel]
  have d3 : (2 : ℤ) • e 1 0 = 0 := by
    rw [show (2 : ℤ) = 2 * (m * m + 1) - m * (2 * m) by ring, sub_zsmul, ← smul_smul, d2, ← smul_smul, d1]; simp
  have := hb.free 1 ![2, 0] (by simp [Fin.sum_univ_two, d3]) 0
  have : (l : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) (by simpa using this)
  omega

theorem modReduction_commute_of_fix_sqrt_neg_one (l2 : 2 < l) (t : Tate F E₁ e ρ) {a b : G} (ha : a ∈ Gal F) (hb : b ∈ Gal F) (ia : a ii = ii)
    (ib : b ii = ii) : md ρ a * md ρ b = md ρ b * md ρ a := by
  obtain ⟨f, hf⟩ := ex_f EllipticTateModule.L.pm
  obtain ⟨hex, -, hcomp, hsc, -⟩ := (ta l _).2 e t.1
  obtain ⟨M, hM, -⟩ := hex f
  let φ := (PadicInt.toZMod (p := l)).mapMatrix (m := Fin 2)
  have c1 : ∀ g ∈ Gal F, g ii = ii → M * (ρ g).val = (ρ g).val * M := fun g hg hi =>
    (hex (f.comp (ga EllipticTateModule.L.pm g))).unique (hcomp f (ga _ g) M _ hM (t.2 g hg)).1 (by
      have := (hcomp (ga EllipticTateModule.L.pm g) f _ M (t.2 g hg) hM).1
      convert this using 2; funext Q; exact (comm_p hf g hi Q).symm)
  have c3 : ∀ c : ZMod l, φ M ≠ c • 1 := fun c e' => complexMultiplication_not_scalar_on_torsion hf t.1 l2 c.val ((hsc f M 1 c.val hM).2 fun i j => by
    rw [pow_one, dvd_iff]
    have := congrFun (congrFun e' i) j
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply] at this
    rw [Matrix.sub_apply, map_sub, this]
    fin_cases i <;> fin_cases j <;> simp)
  have key : ∀ g ∈ Gal F, g ii = ii → φ M * (md ρ g).val = (md ρ g).val * φ M := fun g hg hi => by
    have : (md ρ g).val = φ (ρ g).val := rfl
    rw [this, ← map_mul, c1 g hg hi, map_mul]
  exact Units.ext (comm2 (φ M) _ _ c3 (key a ha ia) (key b hb ib))

theorem galois_ii_eq_or_eq_neg (g : G) : g ii = ii ∨ g ii = -ii := by
  have e : (g ii) ^ 2 = ii ^ 2 := by rw [← map_pow, sqrtNegOne_sq]; simp
  exact sq_eq_sq_iff_eq_or_eq_neg.1 e

theorem commutator_apply_sqrt_neg_one (a b : G) : (a * b * a⁻¹ * b⁻¹) ii = ii := by
  have ia : ∀ g : G, (g ii = ii ∧ g⁻¹ ii = ii) ∨ (g ii = -ii ∧ g⁻¹ ii = -ii) := fun g => by
    have i1 : g (g⁻¹ ii) = ii := by simp
    rcases galois_ii_eq_or_eq_neg g with h | h <;> rcases galois_ii_eq_or_eq_neg g⁻¹ with k | k <;> rw [k] at i1 <;> simp [h, k] at i1 ⊢
    all_goals exact absurd (self_eq_neg.1 (by first | exact i1 | exact i1.symm)) sqrtNegOne_ne_zero
  rcases ia a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases ia b with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    simp only [AlgEquiv.mul_apply, a1, a2, b1, b2, map_neg, neg_neg]

theorem sol_of {T : Fld} (g : GalOver F T) (fT : FiniteDimensional ℚ T) (C : Subgroup G)
    (h₁ : ∀ a ∈ Gal F, ∀ b ∈ Gal F, a * b * a⁻¹ * b⁻¹ ∈ C)
    (h₂ : ∀ a ∈ Gal F, ∀ b ∈ Gal F, a ∈ C → b ∈ C → a * b * a⁻¹ * b⁻¹ ∈ Gal T) : SolStep F T := by
  have nrm : ((Gal T).subgroupOf (Gal F)).Normal := ⟨fun n hn x => Subgroup.mem_subgroupOf.2 (by
    simpa using g.2 x x.2 n (Subgroup.mem_subgroupOf.1 hn))⟩
  refine ⟨g.1, fT, nrm, ?_⟩
  let N := (Gal T).subgroupOf (Gal F)
  let π : Gal F →* Gal F ⧸ N := QuotientGroup.mk' N
  let D : Subgroup (Gal F ⧸ N) := (C.subgroupOf (Gal F)).map π
  have d1 : derivedSeries (Gal F ⧸ N) 1 ≤ D := by
    refine Subgroup.commutator_le.2 fun x _ y _ => ?_
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨⁅a, b⁆, Subgroup.mem_subgroupOf.2 (by simpa [commutatorElement_def] using h₁ a a.2 b b.2),
      map_commutatorElement π a b⟩
  rw [Group.isSolvable_def]
  refine ⟨2, eq_bot_iff.2 (Subgroup.commutator_le.2 fun x hx y hy => ?_)⟩
  obtain ⟨a, ha, rfl⟩ := d1 hx
  obtain ⟨b, hb, rfl⟩ := d1 hy
  have m : ⁅a, b⁆ ∈ N := Subgroup.mem_subgroupOf.2 (by
    simpa [commutatorElement_def] using h₂ a a.2 b b.2 (Subgroup.mem_subgroupOf.1 ha) (Subgroup.mem_subgroupOf.1 hb))
  show ⁅π a, π b⁆ ∈ (⊥ : Subgroup _)
  rw [← map_commutatorElement, Subgroup.mem_bot]
  exact (QuotientGroup.eq_one_iff _).2 m

theorem hom_one {A : Type} [Group A] {H : Subgroup G} {r : G → A} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem hom_inv {A : Type} [Group A] {H : Subgroup G} {r : G → A} (h : IsHom H r) {g : G} (hg : g ∈ H) :
    r g⁻¹ = (r g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← h _ (inv_mem hg) _ hg, inv_mul_cancel, hom_one h]

theorem isHom_modReduction (h : IsHom (Gal F) ρ) : IsHom (Gal F) (md ρ) := fun a ha b hb => by
  simp only [md, h a ha b hb, map_mul]

theorem soluble_torsionField (tF : TR F) (l2 : l ≠ 2) : SolStep F (tf F E₁ l) := by
  have fF := tF.1
  have lp : l.Prime := Fact.out
  have l3 : 2 < l := lt_of_le_of_ne lp.two_le (Ne.symm l2)
  have o : IsEllipticCurveOver F E₁ := ovr F
  obtain ⟨-, -, -, tor, tat⟩ := EllipticTateModule.L.existenceProperty F E₁ o
  obtain ⟨fT, gT, -⟩ := tor l lp.ne_zero
  obtain ⟨⟨e₀, ρ₀, t₀⟩, hall⟩ := tat l
  refine sol_of gT fT (Gal (IntermediateField.adjoin ℚ {ii})) (fun a _ b _ => mem_Gal_adjoin.2 (commutator_apply_sqrt_neg_one a b)) ?_
  intro a ha b hb ia ib
  obtain ⟨hom, -, htf, -⟩ := hall e₀ ρ₀ t₀
  have cm := modReduction_commute_of_fix_sqrt_neg_one l3 t₀ ha hb (mem_Gal_adjoin.1 ia) (mem_Gal_adjoin.1 ib)
  have mh := isHom_modReduction hom
  have ma := inv_mem ha
  have mb := inv_mem hb
  have mab : a * b ∈ Gal F := mul_mem ha hb
  have g1 : md ρ₀ (a * b * a⁻¹ * b⁻¹) = 1 := by
    rw [mh _ (mul_mem mab ma) _ mb, mh _ mab _ ma, mh _ ha _ hb, hom_inv mh ha, hom_inv mh hb, cm]
    group
  have hx : a * b * a⁻¹ * b⁻¹ ∈ Gal F := mul_mem (mul_mem mab ma) mb
  have := (htf 1 _ hx).2 fun i j => by
    rw [pow_one, dvd_iff, Matrix.sub_apply, map_sub, sub_eq_zero]
    have h := congrArg (fun x : GL (Fin 2) (ZMod l) => x.val i j) g1
    refine h.trans ?_
    fin_cases i <;> fin_cases j <;> simp
  rwa [pow_one] at this

end TotallyRealModularity.SmoothingRotationAverages
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
open EllipticTateModule EllipticTateModule.TeichmullerQuadraticTwisting EllipticTateModule.SolubleExtensionBadPlaces
noncomputable section
namespace TotallyRealModularity
namespace SmoothingRotationAverages
variable {l : ℕ} [Fact l.Prime] {F : Fld} {e : ℕ → Fin 2 → Pt E₁} {ρ : Rep 2 ℤ_[l]}

theorem tr0 {K : Type} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (h : M * M = 1) (d : M.det = -1) : M.trace = 0 := by
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a b
  rw [Matrix.det_fin_two] at d
  rw [Matrix.trace_fin_two]
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linear_combination a + b + 2 * d)

theorem trace_eq_zero_of_involution_det_neg_one {s : Rep 2 (ZMod l)} (hs : IsHom (Gal F) s) {c : G} (hc : c ∈ Gal F) (cc : c * c = 1)
    (d : (s c).val.det = -1) : (s c).val.trace = 0 :=
  tr0 _ (by rw [← Units.val_mul, ← hs c hc c hc, cc, hom_one hs, Units.val_one]) d

theorem cc_sq {c : G} (h : IsComplexConjugation₄ c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := h
  exact AlgEquiv.ext fun z => φ.injective (by rw [AlgEquiv.mul_apply, hφ, hφ]; simp)

theorem eb_eq_neg_one_of_Cc {c : G} (h : IsComplexConjugation₄ c) : eb l c = -1 := by
  rw [eb, ComplexConjugationCMFields.ez_eq_neg_one_of_Cc h]; simp [um]

theorem det_modReduction_eq_modCyclotomic (fF : FiniteDimensional ℚ F) (t : Tate F E₁ e ρ) {g : G} (hg : g ∈ Gal F) :
    (md ρ g).val.det = eb l g := by
  have := EllipticTateModule.L.tateDeterminantCyclotomic_holds l F E₁ e ρ (ovr F) t g hg
  show ((PadicInt.toZMod (p := l)).mapMatrix (ρ g).val).det = _
  rw [← RingHom.map_det, this]; rfl

theorem sol2 (tF : TR F) (l2 : l ≠ 2) (r : Rep 2 (ZMod l)) (P : Ideal Zb) (φ c : G) (hz : IsOpenKernelHom (Gal F) r)
    (hdet : ∀ g ∈ Gal F, (r g).val.det = eb l g) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (h2 : (2 : Zb) ∉ P)
    (hU : Unram F P r) (hφ : IsFrob F P φ) (hc : c = 1 ∨ IsComplexConjugation₄ c) (hcφ : c⁻¹ * φ ∈ Gal (tf F E₁ l))
    (heq : r φ = r c) : TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r := by
  have fF := tF.1
  have lp : l.Prime := Fact.out
  have o : IsEllipticCurveOver F E₁ := ovr F
  have hL := EllipticTateModule.li1 EllipticTateModule.ine
  have cF : c ∈ Gal F := by
    rcases hc with rfl | h
    · exact one_mem _
    · exact ComplexConjugationCMFields.complexConjugation_mem_gal_of_totallyReal tF h
  have fzl : ∀ s : Rep 2 (ZMod l), IsOpenKernelHom (Gal F) s → IsOpenKernelHom (loc F P) s := fun s h =>
    ⟨fun a ha b hb => h.1 a ha.2 b hb.2, let ⟨N, fN, hN⟩ := h.2; ⟨N, fN, fun g hg => hN g ⟨hg.1.2, hg.2⟩⟩⟩
  obtain ⟨-, -, -, tor, tat⟩ := EllipticTateModule.L.existenceProperty F E₁ o
  obtain ⟨a, ga⟩ := good F hP h2
  have mdF : ∀ (e : ℕ → Fin 2 → Pt E₁) (ρ : Rep 2 ℤ_[l]), Tate F E₁ e ρ →
      IsOpenKernelHom (Gal F) (md ρ) ∧ Unram F P (md ρ) ∧ md ρ φ = md ρ c := fun e ρ t => by
    obtain ⟨hom, -, -, -⟩ := (tat l).2 e ρ t
    have mh := isHom_modReduction hom
    refine ⟨⟨mh, tf F E₁ l, (tor l lp.ne_zero).1, fun g hg => md_eq_one_of_mem_gal_torsionField EllipticTateModule.L.existenceProperty o t hg.2⟩, fun g hg => ?_, ?_⟩
    · have := (EllipticTateModule.L.tateModuleGoodReduction₂ l F E₁ e ρ P a o t hP ga hl).1 g hg
      simp [md, this]
    · have e1 : φ = c * (c⁻¹ * φ) := by group
      rw [e1, mh c cF _ (Gal_anti le_sup_left hcφ), md_eq_one_of_mem_gal_torsionField EllipticTateModule.L.existenceProperty o t hcφ, mul_one]
  rcases hc with rfl | hc
  · have r1 : r φ = 1 := heq.trans (hom_one hz.1)
    let t : Rep 2 (ZMod l) := fun _ => 1
    have ft : IsOpenKernelHom (Gal F) t := ⟨fun _ _ _ _ => (mul_one _).symm, ⊥, inferInstance, fun _ _ => rfl⟩
    have tr : ∀ s : Rep 2 (ZMod l), IsOpenKernelHom (Gal F) s → Unram F P s → s φ = 1 → ∀ g ∈ loc F P, s g = 1 :=
      fun s hs hu h1 g hg => by
      obtain ⟨X, hX⟩ := (hL l F P φ t s l2 fF hP hφ (fzl t ft) (fzl s hs) (fun _ _ => rfl) hu).1
        (by simp [t, h1]) (by simp [t, h1]) (Or.inr ⟨⟨1, by simp [t]⟩, ⟨1, by simp [h1]⟩⟩)
      rw [hX g hg]; simp [t]
    refine ⟨fun e ρ T => ?_, fun d => ?_⟩
    · obtain ⟨fz, un, me⟩ := mdF e ρ T
      refine ⟨1, fun g hg => ?_⟩
      rw [tr r hz hU r1 g hg, tr (md ρ) fz un (me.trans (hom_one fz.1)) g hg]; simp
    · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![(d : ZMod l), 0; 0, 1] (by simp [Matrix.det_fin_two_of]),
        by simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two_of], fun g hg => ?_⟩
      rw [tr r hz hU r1 g hg, mul_one, one_mul]
  · have cc := cc_sq hc
    have ebc : eb l c = -1 := eb_eq_neg_one_of_Cc hc
    have dr : (r c).val.det = -1 := (hdet c cF).trans ebc
    have tc := trace_eq_zero_of_involution_det_neg_one hz.1 cF cc dr
    have h4 : (0 : ZMod l) ^ 2 ≠ 4 * -1 := fun z => by
      have : (2 : ZMod l) * 2 = 0 := by linear_combination z
      have h2' : (2 : ZMod l) = 0 := (mul_self_eq_zero.1 this)
      have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h2'
      exact l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 l).1 this))
    refine ⟨fun e ρ T => ?_, (hL l F P φ r r l2 fF hP hφ (fzl r hz) (fzl r hz) hU hU).2 (by rw [heq, tc])⟩
    obtain ⟨fz, un, me⟩ := mdF e ρ T
    have dm : (md ρ c).val.det = -1 := (det_modReduction_eq_modCyclotomic fF T cF).trans ebc
    have tm := trace_eq_zero_of_involution_det_neg_one fz.1 cF cc dm
    exact (hL l F P φ (md ρ) r l2 fF hP hφ (fzl _ fz) (fzl r hz) un hU).1 (by rw [me, tm, heq, tc])
      (by rw [me, dm, heq, dr]) (Or.inl (by rw [me, tm, dm]; exact h4))
end SmoothingRotationAverages

theorem splitAbsorbingFieldTower_holds : SplitAbsorbingFieldTower := SmoothingRotationAverages.splitAbsorbingFieldTower_explicit

theorem cmCurveTorsionFieldSoluble_holds : CMCurveTorsionFieldSoluble := fun _ _ _ l2 tF =>
  ⟨SmoothingRotationAverages.soluble_torsionField tF l2, fun r P φ c hz hd hP hl h2 hU hφ hc hcφ heq => SmoothingRotationAverages.sol2 tF l2 r P φ c hz hd hP hl h2 hU hφ hc hcφ heq⟩

end TotallyRealModularity
end
end
