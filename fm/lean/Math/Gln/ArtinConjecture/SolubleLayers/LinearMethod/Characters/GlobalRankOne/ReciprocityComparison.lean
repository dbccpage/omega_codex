import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.TypesAndFrames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ClassFieldTheory.ArtinMapComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCharacters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Tate
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.TrivialCharacter
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
noncomputable section
namespace ArtinSoluble.L.CharacterCase.GlobalRankOne
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} {t : Bool}

theorem gal_art_uniformiser {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] (A : C.Rec.Ab K 𝒢) (U : C.Rec.Unif p K) :
    A.gal (art K (.mk0 U.π U.ne)) = A.art (.mk0 U.π U.ne) := by
  have Y := ClassFieldTheory₃.model K
  let X : C.Rec.Model K := ⟨Y.x, _, Y.e, Y.emb, Y.eq⟩
  obtain ⟨w, a, b⟩ := Y.artin_eq_iff.1 (mk_art_eq_artin K (.mk0 U.π U.ne)).symm
  exact A.symbol U _ (X.isSymbol U (X.mem_R.2 ⟨w, a, b⟩))

theorem hom_ext {K L : Type} [NormedField K] [Field L] (f g : Kˣ →* L) (π : Kˣ) (H : ∀ u : Kˣ, ‖u.1‖ = ‖π.1‖ → f u = g u) {u : Kˣ} {j : ℤ}
    (hj : ‖u.1‖ = ‖π.1‖ ^ j) : f u = g u := by
  rw [← div_mul_cancel u (π ^ (j - 1)), map_mul, map_mul, map_zpow, map_zpow, H π rfl, H]
  simp [hj, ← zpow_sub₀]

theorem eq_on_art {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] {A : C.Rec.Ab K 𝒢} {ψ : C.Rec.Char p 𝒢}
    {χ : Kˣ →ₜ* ℂ_[p]ˣ} (h : ∀ u, (χ u : ℂ_[p]) = ψ.toC (A.gal (art K u))) (u : Kˣ) : (χ u : ℂ_[p]) = ψ.on A.art u := by
  obtain ⟨U⟩ := C.Rec.LF.nonempty_unif (p := p) (K := K)
  have H (u : Kˣ) (e : ‖u.1‖ = ‖U.π‖) : (χ u : ℂ_[p]) = ψ.on A.art u := by
    obtain ⟨V, hV⟩ := C.Rec.LF.exists_unif (p := p) (π := u.1) (e ▸ U.lt) (e ▸ U.max)
    obtain rfl : Units.mk0 V.π V.ne = u := Units.ext hV
    rw [h, gal_art_uniformiser]; simp [C.Rec.Char.on, V.ne]
  obtain ⟨j, hj⟩ := C.Rec.LF.exists_zpow U.ne U.lt U.max u.ne_zero
  exact hom_ext ((Units.coeHom _).comp χ.toMonoidHom) ((ψ.on A.art).toMonoidHom.comp (Units.coeHom _)) (.mk0 _ U.ne) H hj

theorem witt_le (E : PField p) [FiniteDimensional ℚ_[p] E] : Op.Witt p ≤ C.Rec.CompletedUnramifiedIntegers p E := by
  refine Subring.topologicalClosure_minimal _ (Subring.closure_le.2 fun x ⟨n, h, e⟩ => ?_)
    ((Subring.isClosed_topologicalClosure _).inter (isClosed_le continuous_norm continuous_const))
  have n0 : 0 < n := Nat.pos_of_ne_zero fun e => h (e ▸ dvd_zero _)
  refine ⟨subset_closure (Subring.subset_closure (.inr ⟨_, Nat.totient_pos.2 n0, ?_⟩)), (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, e⟩).norm_eq_one.le⟩
  rw [pow_eq_pow_mod _ e, Nat.ModEq.pow_totient (hp.1.coprime_iff_not_dvd.2 h), ← pow_eq_pow_mod _ e, pow_one]

theorem type_eq : Fam.type B t = half B t := Set.ext fun g => by simpa [Fam.type] using (mem_half (B := B) (t := t) (g := ofAbsGaloisRat p g)).symm

theorem eps_frob {F : IntermediateField ℚ Qb} [NumberField F] {q w φ} (u : ArtinGalois.Z.Under F q w) (ne : q.char ≠ p) (h : Z.IsFrob F.fixingSubgroup q φ) :
    (algebraMap ℚ_[p] ℂ_[p] (eps p (ofAbsGaloisRat p φ) : ℤ_[p]))⁻¹ = Ideal.absNorm w.asIdeal := by
  obtain ⟨-, ψ, a, b⟩ := h
  have b := Cheb.padicCyclotomicCharacter_inertia ne b
  rw [map_mul, map_inv, inv_mul_eq_one, map_pow] at b
  have : (eps p (ofAbsGaloisRat p φ) : ℤ_[p]) * Ideal.absNorm w.asIdeal = 1 := by
    rw [show eps p (ofAbsGaloisRat p φ) = Cheb.padicCyclotomicCharacter₂ p φ from congrArg (Cheb.padicCyclotomicCharacter₂ p) (show toAbsoluteGalois p (ofAbsGaloisRat p φ) = φ by simp), ← b,
      show Ideal.absNorm w.asIdeal = q.char ^ Z.resDeg F.fixingSubgroup q from (congrArg _ u).trans (C.Zeta.FunctionalEquation₂.absNorm_eq (F := F) (v := q))]
    push_cast; rw [← mul_pow, Cheb.padicCyclotomicCharacter_frobenius ne a, one_pow]
  exact inv_eq_of_mul_eq_one_right (by simpa using congrArg (fun x : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] x) this)

theorem exists_sign {G : Subgroup GQ} (o : IsOpen (G : Set GQ)) (le : G ≤ (halfSystemType B t).k) {Ω} (hΩ : ∀ g ∈ half B t, (halfSystemType B t).Ω g = -Ω) : ∃ u : WeightSign B,
    ∀ (f : Z.Form) χ k S, f.G = G → f.IsPadicAvatar B.ι χ → (∀ g, f.wt g = {k g}) → (halfSystemType B t).Crit k →
      Op.Val B.ι Ω f {g | ∀ w ∈ f.wt g, 1 ≤ w} S = (u.u k : ℤ) * (halfSystemType B t).val G S ∅ χ := by
  classical
  have := G.quotient_finite_of_isOpen o
  obtain ⟨T, hT⟩ : ∃ T : Finset (GQ ⧸ G), ∀ σ, σ.out ∈ half B t ↔ σ ∈ T := ⟨(Set.toFinite {σ : GQ ⧸ G | σ.out ∈ half B t}).toFinset, by simp⟩
  refine ⟨⟨⟨fun k => ∏ σ ∈ T, (k σ.out).negOnePow, by simp, by simp [Int.negOnePow_add, Finset.prod_mul_distrib]⟩, fun s => ?_⟩, ?_⟩
  · obtain ⟨c, hc⟩ := Subgroup.index_eq_two_iff.1 B.index_EL_eq_two
    obtain ⟨a, a0, e⟩ := B.exists_place (B.place_mem c)
    have a1 : a ∉ B.LimitFieldOfE.toSubgroup := by
      obtain ⟨d, rfl⟩ := B.place_eq_iff.1 e
      rw [← B.dec_one, Subgroup.mul_mem_cancel_left _ B.auxElement_mem_limitFieldOfE]; simpa [Xor] using hc 1
    have m (σ : GQ ⧸ G) : (toAbsoluteGalois p a • σ ∈ T ↔ σ ∈ T) ∧ ((toAbsoluteGalois p a • σ).out ∈ B.E ↔ σ.out ∉ B.E) := by
      obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul G (toAbsoluteGalois p a • σ.out)
      obtain ⟨g, hg⟩ := toAbsGaloisRat_surjective (p := p) σ.out
      rw [MulAction.Quotient.mk_smul_out] at e
      rw [← hT, ← hT, e, ← hg, smul_eq_mul, ← map_mul]
      refine ⟨((good B t).mul_mem _ _ (le h.2)).trans (mem_half.trans (.trans ?_ mem_half.symm)), (B.E.toSubgroup.mul_mem_cancel_right (le h.2).1).trans
        ((Subgroup.mul_mem_iff_of_index_two B.index_EL_eq_two).trans (iff_false_left a1))⟩
      simp [Base.side, mul_mem_cancel_left a0]
    have ev : Even T.card := ⟨_, (T.card_filter_add_card_filter_not (·.out ∈ B.E)).symm.trans
      (congrArg _ (Finset.card_equiv (MulAction.toPerm (toAbsoluteGalois p a)) fun σ => by simp [m σ]))⟩
    refine (Finset.prod_eq_pow_card (b := if s = t then -1 else 1) fun σ h => ?_).trans (by split_ifs; exacts [ev.neg_one_pow, one_pow _])
    have := (hT σ).2 h
    cases s <;> cases t <;> simp [half] at this <;> simp [half, this]
  rintro f χ k S rfl av w cr
  change _ = (((∏ σ ∈ T, (k σ.out).negOnePow : ℤˣ) : ℤ) : ℂ_[p]) * _
  rw [show {g | ∀ w ∈ f.wt g, 1 ≤ w} = half B t from Set.ext fun g => .trans (by simp [w]) (cr g), C.Typ.val_eq av, show (halfSystemType B t).Φ = half B t from rfl]
  simp only [Op.Val, Z.Form.Val, Z.Form.Per, hT, finprod_mem_finset_eq_prod, w, Finset.prod_singleton, ← mul_assoc, AddChar.coe_mk, Units.coe_prod,
    Int.cast_prod, ← Finset.prod_mul_distrib, Int.cast_negOnePow]
  refine congrArg (· * _) (Finset.prod_congr rfl fun σ h => ?_)
  rw [hΩ _ ((hT σ).2 h), div_neg]
  obtain a | a := (k σ.out).even_or_odd <;> obtain b | b := (k (Qb.conj * σ.out)).even_or_odd <;> simp [a.neg_zpow, b.neg_zpow]

variable {K : LimitField p} (hK : Ground B K)

theorem decompositionEmbedding_toAbsoluteGalois (g s) : Fam.decompositionEmbedding₂ B (toAbsoluteGalois p g) s = toAbsoluteGalois p (B.dec g s) := by simp [Fam.decompositionEmbedding₂, B.dec_apply]

include hK
theorem mem_fixed {g} : toAbsoluteGalois p g ∈ C.Mix.fixedGrp K ↔ g ∈ K := by
  rw [Subgroup.mem_comap, ← K.toSubgroup.mul_mem_cancel_right (hK.fixed ((ofAbsGaloisRat p (toAbsoluteGalois p g))⁻¹ * g) (by simp)), mul_inv_cancel_left]; rfl

theorem fixed_open : IsOpen (C.Mix.fixedGrp K : Set GQ) := by
  rw [← ((map_continuous (toAbsoluteGalois p)).isClosedMap.isQuotientMap (map_continuous _) toAbsGaloisRat_surjective).isOpen_preimage,
    show toAbsoluteGalois p ⁻¹' C.Mix.fixedGrp K = K from Set.ext fun _ => mem_fixed hK]
  exact K.isOpen

theorem fixed_le : C.Mix.fixedGrp K ≤ biquadraticSubgroup B := (toAbsGaloisRat_surjective (p := p)).forall.2 fun _ h =>
  ⟨hK.le.le_E ((mem_fixed hK).1 h), hK.le.le_E₀ ((mem_fixed hK).1 h)⟩

theorem rep (P : Places B K) (x : GQ) : ∃! v, ∃ s, ∃ h ∈ C.Mix.fixedGrp K, x = toAbsoluteGalois p (B.dec₀ s) * toAbsoluteGalois p (P.g v) * h := by
  obtain ⟨x, rfl⟩ := toAbsGaloisRat_surjective (p := p) x
  obtain ⟨v, g, hg, e⟩ := P.reps.surj _ (B.place_mem x)
  obtain ⟨s, hs⟩ := (B.place_eq_iff (a := x) (g := P.g v * g⁻¹)).1 (by rw [B.place_mul, inv_inv, e])
  refine ⟨v, ⟨s, _, (mem_fixed hK).2 (inv_mem (s := K) hg), by simp [hs, mul_assoc]⟩, fun u ⟨s, h, m, k⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := mul_left_surjective (B.dec₀ s * P.g u) x
  obtain rfl : toAbsoluteGalois p y = h := by simpa using k
  refine (P.reps.inj v u (y * g) (mul_mem ((mem_fixed hK).1 m) hg) ?_).symm
  rw [mul_smul, e, B.place_mul, smul_inv_smul]; exact B.place_eq_iff.2 ⟨s, rfl⟩

theorem exists_root {F : IntermediateField ℚ Qb} (e : F.fixingSubgroup = C.Mix.fixedGrp K) : ∃ ζ : F, IsPrimitiveRoot ζ p := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  refine ⟨⟨ζ, (InfiniteGalois.fixedField_fixingSubgroup F).le fun ⟨a, ha⟩ => ?_⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩
  refine (cyclotomicCharacter.spec p (n := 1) a.toRingEquiv ζ (by simpa using h.1)).trans ?_
  obtain ⟨g, rfl⟩ := toAbsGaloisRat_surjective (p := p) a
  obtain ⟨d, e⟩ := hK.mu g ((mem_fixed hK).1 (e.le ha))
  have z : (p : ZMod (p ^ 1)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by simp)
  change ζ ^ (PadicInt.toZModPow 1 (eps p g).1).val = _
  rw [eq_add_of_sub_eq e, map_add, map_mul, map_natCast, z, zero_mul, zero_add, map_one, ZMod.val_one'' (by simpa using hp.1.ne_one), pow_one]
end ArtinSoluble.L.CharacterCase.GlobalRankOne
