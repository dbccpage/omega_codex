import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
open NumberField IsDedekindDomain Filter Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
def unitaryCharSqInt {K : Type} [Field K] [NumberField K] (v : AdelicSymplecticBasics.Pl K) (ι : Type) [Fintype ι] [DecidableEq ι] [Unique ι]
    (c : (AdelicSymplecticBasics.Fv K v)ˣ →* ℂˣ) (hc : Continuous c) (hu : ∀ x, ‖(c x : ℂ)‖ = 1) : SymplecticTransfer.SqInt v ι where
  V := ℂ
  π := (twC (triv (AutomorphicComparison.GLv ι v)) (c.comp GeneralLinearGroup.det)).π
  smooth := ((LocalCoefficients.BaseChangeRankOne.one_chr c).good hc).1
  irr := ((LocalCoefficients.BaseChangeRankOne.one_chr c).good hc).2
  ip := innerₛₗ ℂ
  ip_pos := (TemperedForms.trivSq v ι).ip_pos
  ip_symm := (TemperedForms.trivSq v ι).ip_symm
  ip_inv g x y := by
    show inner ℂ ((c (GeneralLinearGroup.det g) : ℂ) • x) ((c (GeneralLinearGroup.det g) : ℂ) • y) = inner ℂ x y
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hu]; simp
  sq x y := by
    refine lt_of_eq_of_lt (lintegral_congr fun g => ?_) ((TemperedForms.trivSq v ι).sq x y)
    show ‖inner ℂ x ((c (GeneralLinearGroup.det g) : ℂ) • y)‖ₑ ^ 2 = ‖inner ℂ x y‖ₑ ^ 2
    rw [inner_smul_right, enorm_mul, ← ofReal_norm (c _ : ℂ), hu]; simp
theorem normChar_eq_one_of_norm_eq_one {x : Pt} {u : x.Kˣ} (h : ‖u.val‖ = 1) (z : ℂ) : nu x z u = 1 := Units.ext (by
  have e := LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := x) u
  rw [h, eq_comm, zpow_eq_one_iff_right₀ (SymplecticTransfer.residueCard_pos₃ _).le (SymplecticTransfer.one_lt_residueCard₇ _).ne', neg_eq_zero] at e
  rw [QuadraticCharacterInduction.nu_apply, show E.F.od u = 0 from e, zpow_zero]; rfl)
theorem twistedChar_continuous_and_norm_eq_one {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)} {χ : Hecke k} {ζ : SymplecticTransfer.Pf k S → Fin n → ℂ}
    (h0 : Fin0 χ) (hζ : ∀ v i, (ζ v i).re = 0) : (∀ v i, Continuous (cz χ ζ v i)) ∧ ∀ v i x, ‖(cz χ ζ v i x : ℂ)‖ = 1 := by
  have u : UH χ := fun a => by
    obtain ⟨m, m0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h0.1
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, e]; rfl) m0.ne'
  have c1 : ∀ v i, Continuous (cz χ ζ v i) := fun v i => (E.continuous_normQuasicharacter (x := ptV k v.1) (ζ v i)).mul (BaseChangeAndInduction.continuous_heckeChar_localChar χ v.1)
  have c2 : ∀ v i x, ‖(cz χ ζ v i x : ℂ)‖ = 1 := fun v i x => by
    simp only [cz, MonoidHom.mul_apply, Units.val_mul, norm_mul, norm_localCharacter_eq_one u, QuadraticCharacterInduction.nu_apply, norm_zpow, mul_one]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _)]; simp [hζ]
  exact ⟨c1, c2⟩
def unitaryCharFamily {K : Type} [Field K] [NumberField K] (v : AdelicSymplecticBasics.Pl K) {n : ℕ} (c : Fin n → (AdelicSymplecticBasics.Fv K v)ˣ →* ℂˣ)
    (hc : ∀ i, Continuous (c i)) (hu : ∀ i x, ‖(c i x : ℂ)‖ = 1) : SymplecticTransfer.Fam n v :=
  ⟨TemperedForms.trivialBlocks n, fun i => unitaryCharSqInt v _ (c i) (hc i) (hu i)⟩
theorem unitaryCharFamily_π {K : Type} [Field K] [NumberField K] (v : AdelicSymplecticBasics.Pl K) {n : ℕ} (c : Fin n → (AdelicSymplecticBasics.Fv K v)ˣ →* ℂˣ) hc hu
    (a : Fin n) g y : ((unitaryCharFamily v c hc hu).δ ((unitaryCharFamily v c hc hu).β.blk a)).π g y = (c a (GeneralLinearGroup.det g) : ℂ) • y := rfl
theorem unitaryCharSqInt_unr {K : Type} [Field K] [NumberField K] (v : AdelicSymplecticBasics.Pl K) (ι : Type) [Fintype ι] [DecidableEq ι] [Unique ι]
    (c : (AdelicSymplecticBasics.Fv K v)ˣ →* ℂˣ) hc hu (h : ∀ x, ‖x.val‖ = 1 → c x = 1) : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup v ι, (unitaryCharSqInt v ι c hc hu).π g = 1 :=
  fun g hg => LinearMap.ext fun y => by
    show (c (GeneralLinearGroup.det g) : ℂ) • y = y
    have d : ‖(GeneralLinearGroup.det g).val‖ = 1 := by rw [GeneralLinearGroup.val_det_apply]; exact SymplecticTransfer.norm_det_integralGLSubgroup hg
    rw [h _ d, Units.val_one, one_smul]
theorem unitaryCharFamily_unr {K : Type} [Field K] [NumberField K] (v : AdelicSymplecticBasics.Pl K) {n : ℕ} (c : Fin n → (AdelicSymplecticBasics.Fv K v)ˣ →* ℂˣ) hc hu
    (h : ∀ i x, ‖x.val‖ = 1 → c i x = 1) : (unitaryCharFamily v c hc hu).Unr :=
  ⟨Function.injective_id, fun i => unitaryCharSqInt_unr v ((TemperedForms.trivialBlocks n).B i) (c i) (hc i) (hu i) (h i)⟩
def unitaryCharDatum {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)}
    (c : ∀ v : SymplecticTransfer.Pf k S, Fin n → (AdelicSymplecticBasics.Fv k v.1)ˣ →* ℂˣ) (hc : ∀ v i, Continuous (c v i))
    (hu : ∀ v i x, ‖(c v i x : ℂ)‖ = 1) (h : ∀ᶠ v in cofinite, ∀ i x, ‖x.val‖ = 1 → c v i x = 1) : AutomorphicTensorProduct.Datum S n 0 where
  fam v := unitaryCharFamily v.1 (c v) (hc v) (hu v)
  z _ _ := 0
  lang _ _ _ _ := le_rfl
  bd _ _ := by simp
  unr := h.mono fun v hv => unitaryCharFamily_unr _ _ _ _ hv
theorem exists_characterDatum : CharacterDatumExists := fun k _ _ _ n S χ ζ h0 hζ => by
  obtain ⟨c1, c2⟩ := twistedChar_continuous_and_norm_eq_one h0 hζ
  have h : ∀ᶠ v : SymplecticTransfer.Pf k S in cofinite, ∀ i (x : (AdelicSymplecticBasics.Fv k v.1)ˣ), ‖x.val‖ = 1 → cz χ ζ v i x = 1 :=
    (Subtype.val_injective.tendsto_cofinite.eventually (LocalCoefficients.BaseChangeRankOne.unr_ae χ)).mono fun v hv i x d => by
      have a := normChar_eq_one_of_norm_eq_one (x := ptV k v.1) (u := x) d (ζ v i)
      have b : lch χ v.1 x = 1 := hv x d
      exact (MonoidHom.mul_apply _ _ _).trans (by rw [a, b, one_mul])
  exact ⟨unitaryCharDatum (cz χ ζ) c1 c2 h, fun v => ⟨rfl, Function.injective_id, unitaryCharFamily_π v.1 (cz χ ζ v) (c1 v) (c2 v)⟩⟩
theorem tNV : NonvanishingReduction := fun I hU h0 hC hA hB k _ _ hk n T Y hn hp hY hr hs => by
  obtain ⟨κ0, h0⟩ := h0 k n T hk hn hp
  have ex : ∀ v : SymplecticTransfer.Pf k T.S, ∃ ζ : Fin n → ℂ, (∀ i, (ζ i).re = 0) ∧
      satI Y v.1 + Multiset.replicate (n - rank Y) 1 = ms fun i => (SymplecticTransfer.qv v.1 : ℂ) ^ (-ζ i) := fun v => by
    set M := satI Y v.1 + Multiset.replicate (n - rank Y) 1
    have c : M.card = n := by simp only [M, Multiset.card_add, card_isobaricSatake_of_spherical I (hs v.1 v.2).1, Multiset.card_replicate]; omega
    have u : ∀ a ∈ M, ‖a‖ = 1 := fun a h => by
      rcases Multiset.mem_add.1 h with h | h
      exacts [(hs v.1 v.2).2 a h, by rw [Multiset.eq_of_mem_replicate h, norm_one]]
    obtain ⟨α, e⟩ : ∃ α : Fin n → ℂ, M = ms α := by
      obtain ⟨l, hl⟩ := Quot.exists_rep M
      have : l.length = n := by rw [← c, ← hl]; rfl
      subst this
      exact ⟨l.get, by rw [← hl, ms, Fin.univ_val_map, List.ofFn_get]; rfl⟩
    have hα : ∀ i, ‖α i‖ = 1 := fun i => u _ (e ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
    choose ζ hζ using fun i => QuadraticCharacterInduction.exists_q (ptV k v.1) (c := α i) fun z => by simpa [z] using hα i
    refine ⟨ζ, fun i => ?_, e.trans (congrArg ms (funext fun i => (hζ i).symm))⟩
    have := hα i
    rw [← hζ, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _), ← Real.rpow_zero (SymplecticTransfer.qv (ptV k v.1).v),
      Real.rpow_right_inj (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne'] at this
    simpa using this
  choose ζ z1 z2 using ex
  have cs : CSt T.S := fun v h => by
    simp only [Types.S, Finset.mem_union, Finset.mem_image] at h ⊢
    rcases h with h | ⟨w, h, rfl⟩
    exacts [.inr ⟨v, h, rfl⟩, .inl (by rwa [conjPlace_conjPlace₂])]
  obtain ⟨χ, f0, hχ⟩ := hA k hk n T.S ζ hn cs z1
  obtain ⟨φ, hφ⟩ := hC k hk n T.S χ ζ f0 z1
  refine ⟨max κ0 (2 * (2 * n + 1) + 1), fun l hl => ?_⟩
  obtain ⟨N, R⟩ := hB k hk n T Y l χ ζ φ hn hY hr f0 (fun v h => (hs v h).1) z1 z2 hφ
    fun e => Nat.lt_of_succ_le ((le_max_right _ _).trans (hl e))
  obtain ⟨τ, z, t, ne⟩ := h0 l (fun e => (le_max_left _ _).trans (hl e)) φ N (hχ φ hφ)
  exact ⟨χ, τ, f0, ⟨z, t⟩, R τ z t ne⟩
end UnitaryConverseTheorem.N
