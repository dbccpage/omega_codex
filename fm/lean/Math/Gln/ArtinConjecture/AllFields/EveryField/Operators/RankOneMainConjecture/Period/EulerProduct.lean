import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Period.Eisenstein
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Period.AlgebraicCharacter
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Euler
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Period
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Hecke
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.AlgebraicCharacterPeriod
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open ArtinSoluble.L (Chars)
open ArtinSoluble.C.Mix (fixedGrp)
open ArtinSoluble.C.Zeta (grp)
open ArtinAllFields.EF.Op.EulerCycleRatio (evZ)
open ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant (lv un pr un_surjective un_mem_level_iff rc_unif proj_unitOfPlace_eq_prime pl_pr_eq_self primes)
variable {p k : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {S : F.Lev} {χ : Chars S.LevelClassGroup ℂ_[p]}

theorem fixed (𝔫 : Sh.Num F) : IsFixedField F.G := fun g e => 𝔫.eq.ge (show toAbsoluteGalois p g ∈ 𝔫.fld.fixingSubgroup from e ▸ one_mem _)

theorem grp_eq (𝔫 : Sh.Num F) : fixedGrp F.K = grp 𝔫.fld := Subgroup.ext fun g => by
  rw [𝔫.eq]; exact iff_of_eq (congrArg (· ∈ grp 𝔫.fld) (toAbsGaloisRat_ofAbsGaloisRat (p := p) g))

theorem period {g} (m : g ∈ L.CharacterCase.half B 𝔨.s) : letI := 𝔬.alg; (L.CharacterCase.halfSystemType B 𝔨.s).Ω g = -𝔬.𝔰.𝔭.Ω 𝔨.s := by
  letI := 𝔬.alg
  have := isParam 𝔬.𝔰.eis
  rw [𝔬.s_eq] at this
  exact L.CharacterCase.period_eq_neg (Q := 𝔨.Q) (RingHom.ext 𝔨.j_eq) ⟨⟨B.root, IntermediateField.mem_adjoin_simple_self ℚ B.root⟩, Subtype.ext B.root_sq⟩ this m

theorem crit (t) (h : 1 ≤ k) : (L.CharacterCase.halfSystemType B t).Crit (k • (L.CharacterCase.half B t).indicator 1) := fun g => by
  by_cases m : g ∈ L.CharacterCase.half B t <;> simp [m, L.CharacterCase.halfSystemType, h]

set_option synthInstance.maxHeartbeats 80000 in
open PowerSeries in
theorem evZ_onePow_pow_eq_one (O : Type) [CommRing O] [IsCNL O] [PComplete p O] [Ints p O] {ζ : ℂ_[p]} {n : ℕ} (r : ζ ^ p ^ n = 1) (a : Multiplicative ℤ_[p]) :
    evZ ζ (onePow O a).1 ^ p ^ n = 1 := by
  obtain ⟨f, e, x, -⟩ := Val.exists_hom O (C.GaussSum.norm_sub_one_lt Z.norm_p_lt_one r)
  rw [show evZ ζ = f from e]
  have := RingHom.ker_isPrime f
  let π := Ideal.Quotient.mk (RingHom.ker f)
  have := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
  have := Sh.FixedFieldPlaces.padicInt_monoidHom_ext (p := p) (map_natCast π p ▸ map_nonunit π _ (PComplete.mem_maximalIdeal p O⟦X⟧))
    (f := π.toMonoidHom.comp ((Units.coeHom _).comp (onePow O) ^ p ^ n)) (f' := 1)
    (fun a => map_nonunit π ((onePow O a).val ^ p ^ n - 1) fun u => by
      have c : constantCoeff (onePow O a).val = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact (coeff_map ..).trans (by simp)
      simpa [c] using u.map constantCoeff) (by simp) (f.kerLift_injective <| by
      have c : binomialSeries ℤ_[p] (1 : ℤ_[p]) = 1 + X := by simpa using binomialSeries_nat (A := ℤ_[p]) (R := ℤ_[p]) 1
      have o : (onePow (p := p) O (.ofAdd 1)).val = 1 + X := by simp [onePow, c]
      change f ((onePow (p := p) O (.ofAdd 1)).val ^ p ^ n) = f 1
      rw [o, f.map_pow, f.map_add, f.map_one, x, add_sub_cancel, r]) a
  rw [← f.map_pow, ← f.map_one]
  exact congrArg f.kerLift this

theorem eulerFactor_eq_one_sub_frobenius (fx : ∀ w ∈ S, w.IsFixed) {η : AutomorphicRepresentationsGL.Hecke 𝔫.fld} (a : Z.IsPadicAvatar₂ B.ι η (av χ)) {v} (n : v ∉ lv 𝔫 S) :
    B.ι (C.Zeta.TateFactors.eu η v 0) = 1 - (χ (S.toCl (Gal.frob (pr 𝔫 v)))).1 := by
  obtain ⟨P, rfl⟩ := un_surjective 𝔫 v
  have o := mt (un_mem_level_iff 𝔫 fx).2 n
  have ne : P.char ≠ p := fun e => o (S.isLevel.2 ((ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant.char_ofQ P).trans (congrArg _ e)))
  have u : η.Unr (un 𝔫 P) := (a.unr_iff ne).2 (grp_eq 𝔫 ▸ (isChar χ (fixed 𝔫) fx).unr P o)
  obtain ⟨φ, f⟩ : ∃ φ, Z.IsFrob (grp 𝔫.fld) P φ := Z.PartialLFunctionIdentity.exists_frob (Z.Form.ofHecke (k := 1) (LocalCoefficients.Gal.alg_norm 𝔫.fld 1)) P
  have f' := DeterminantLimit.EulerFactorLimit.isFrob_ofQ (fixed 𝔫) (show Z.IsFrob (fixedGrp F.K) P φ from grp_eq 𝔫 ▸ f)
  have e := (𝔫.isLimCl S).frob _ o ⟨_, f'.1⟩ f'
  simp only [← proj_unitOfPlace_eq_prime 𝔫, pl_pr_eq_self] at e
  rw [(rc_unif 𝔫 fx n).symm.trans e, C.Zeta.TateFactors.eu, C.Zeta.TateFactors.sa_eq, if_pos u, neg_zero, Complex.cpow_zero, mul_one, map_sub, map_one]
  exact congrArg _ ((a.frob ne u f (SymplecticTransfer.norm_unif _)).symm.trans (congrArg (fun c => (χ c).1) (cl_of_mem f'.1)))

variable [ov : B.Over F.G]

theorem per_eq (ev : Even k) : C.Zeta.TateFactors.per (L.CharacterCase.halfSystemType B 𝔨.s) (grp 𝔫.fld) (k • (L.CharacterCase.half B 𝔨.s).indicator 1) = gam k 𝔬 := by
  letI := 𝔬.alg
  have le : grp 𝔫.fld ≤ (L.CharacterCase.halfSystemType B 𝔨.s).k := fun g m => by
    rw [← grp_eq] at m
    rw [← toAbsGaloisRat_ofAbsGaloisRat (p := p) g]; exact ⟨ov.1 m, ov.2 m⟩
  obtain ⟨n, σ, i, e⟩ := (L.CharacterCase.good B 𝔨.s).exists_enum le Z.PadicHeckeCharacter.open_grp
  have d : Module.finrank B.F₀ 𝔫.fld = n + 1 := by
    have a := Module.finrank_mul_finrank ℚ B.F₀ 𝔫.fld
    have b : Module.finrank ℚ 𝔫.fld = _ := 𝔫.fld.finrank_eq_fixingSubgroup_index.trans i
    have c : Module.finrank ℚ B.F₀ = 2 := by convert 𝔨.Q.rank
    rw [b, c] at a; omega
  rw [← natCast_zsmul]
  refine (C.Zeta.TateFactors.per_eta (L.CharacterCase.good B 𝔨.s) le e k).trans ?_
  rw [Finset.prod_congr rfl fun i _ => period 𝔬 (e.mem i), Fin.prod_const, pow_right_comm, ev.neg_pow, gam, d, div_pow]

theorem val_eq (fx : ∀ w ∈ S, w.IsFixed) (big : 3 ≤ k) (ev : Even k) (a : C.IsAlg B.toZ (fixedGrp F.K) (av χ) (k • (L.CharacterCase.half B 𝔨.s).indicator 1)) {y} (h : IsPartialLValueAtZero B χ y) :
    (L.CharacterCase.halfSystemType B 𝔨.s).val (fixedGrp F.K) {v | Place.ofQ p v ∈ S} ∅ (av χ) = gam k 𝔬 * y := by
  obtain ⟨P, l, l0, hp, e, rfl⟩ := h
  rw [grp_eq 𝔫] at a ⊢
  obtain ⟨η, κ, v, al, w⟩ := C.Zeta.TateFactors.exists_hecke a
  obtain ⟨x, g⟩ := C.Zeta.TateFactors.exists_gen (L.CharacterCase.good B 𝔨.s) a (crit _ (by omega)) v
  have im : C.Zeta.pl 𝔫.fld '' {v | Place.ofQ p v ∈ S} = lv 𝔫 S := by
    simp only [← un_mem_level_iff 𝔫 fx]; exact (un_surjective 𝔫).image_preimage _
  have ws : κ (C.Zeta.emb 𝔫.fld 1) + κ (C.Zeta.emb 𝔫.fld (Qb.conj * 1)) = k ∧ κ (C.Zeta.emb 𝔫.fld (Qb.conj * 1)) ≠ κ (C.Zeta.emb 𝔫.fld 1) := by
    have c : Qb.conj * 1 ∈ L.CharacterCase.half B 𝔨.s ↔ 1 ∉ L.CharacterCase.half B 𝔨.s := (L.CharacterCase.good B 𝔨.s).conj_mem 1
    rw [mul_one] at c
    by_cases m : 1 ∈ L.CharacterCase.half B 𝔨.s <;> simp [w, c, m] <;> omega
  rw [← C.Zeta.TateFactors.conj_emb] at ws
  have wx : 2 * x = k := (C.Zeta.FunctionalEquation₂.weight g al (mt (congrArg κ) ws.2)).trans (mod_cast ws.1)
  have k3 : (3 : ℝ) ≤ k := mod_cast big
  obtain ⟨L, hL, q⟩ := g.isLGammaQuotientAt_bracket (S := lv 𝔫 S) (𝔫.isLev S 0).1 (Set.empty_subset _) (s := 0) (by rw [Complex.zero_re]; linarith)
  have : HasProd (fun v => (P (primes 𝔫 fx v))⁻¹) l := by
    simpa only [HasProd, Finset.prod_inv_distrib, inv_inv, Function.comp_apply] using Tendsto.inv₀ ((primes 𝔫 fx).hasProd_iff.2 hp) (inv_ne_zero l0)
  obtain rfl : L = l := hL.unique (this.congr_fun fun u => congrArg _ (B.ι.injective ((eulerFactor_eq_one_sub_frobenius fx v u.2).trans (e (primes 𝔫 fx u)).symm)))
  rw [C.Zeta.TateFactors.val_eq a v, per_eq 𝔬 ev, im, Set.image_empty, q, finprod_mem_empty, mul_one]

variable {W : Type} [CommRing W] [IsCNL W] [Ints p W]

theorem wt_of_pow {K : L.PField p} [FiniteDimensional ℚ_[p] K] (δ : Kˣ →ₜ* ℂ_[p]ˣ) (l : L.Emb p K → ℤ) {N : ℕ} (N0 : N ≠ 0)
    (h : ∀ᶠ u : Kˣ in nhds 1, (δ u).1 ^ N = algebraMap (PadicAlgCl p) ℂ_[p] ((∏ σ : L.Emb p K, σ u.1 ^ l σ) ^ N)) (σ) : L.wt δ σ = (l σ : ℂ_[p]) := by
  have := (L.wt_eq_int_iff (δ ^ N) fun σ => l σ * N).2 (h.mono fun u q => by
    simpa only [ContinuousMonoidHom.pow_apply, Units.val_pow_eq_pow_val, zpow_mul, zpow_natCast, Finset.prod_pow] using q) σ
  rw [L.wt_pow, Int.cast_mul, Int.cast_natCast, mul_comm] at this
  exact mul_right_cancel₀ (Nat.cast_ne_zero.2 N0) this

set_option maxHeartbeats 400000 in
omit ov in
theorem of_isAt {x : OneSidedWeightCharacter k 𝔨 S W} {n ζ} (h : x.IsAt n ζ χ) : (∀ c, IsIntegral (PadicAlgCl p) (χ c).1) ∧
    ∀ (v : B.PrimesAboveP F.K) (σ : L.Emb p v.K), L.wt (B.comp v.emb (χ.comp S.toCl)) σ = ((if L.side σ = 𝔨.s then k else 0 : ℤ) : ℂ_[p]) := by
  obtain ⟨χ₀, w, e⟩ := x.wt
  obtain ⟨N, N0, pw⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ g, (χ (S.toCl g)).1 ^ N = algebraMap (PadicAlgCl p) ℂ_[p] (χ₀ g ^ N) :=
    ⟨p ^ (2 * n), NeZero.ne _, fun g => by rw [h.eq, mul_pow, evZ_onePow_pow_eq_one _ h.root.1, one_mul, e, map_pow]; rfl⟩
  refine ⟨(toCl_surjective _ _).forall.2 fun g => .of_pow N0.bot_lt ((congrArg _ (pw g)).mpr isIntegral_algebraMap), fun v => wt_of_pow _ _ N0 ((w F le_rfl v).mono fun u q => ?_)⟩
  rw [B.comp_apply]
  generalize L.art v.K u = s at q ⊢
  have d : (B.loc F.K v.emb s).1 = B.dec v.emb s := rfl
  generalize B.loc F.K v.emb s = g at d ⊢
  refine (pw g).trans ?_
  rw [q g (by rw [d, L.Fam.Hecke.toAbsoluteGalois_dec])]

end ArtinAllFields.EF.MC.RankOneMainConjecture.AlgebraicCharacterPeriod
