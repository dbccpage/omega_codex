import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
section
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace AbelianSurfaceModularity.IdelicHilbert90
variable {L : Type} [Field L] [NumberField L] {σ : L ≃+* L} {v w : HeightOneSpectrum (𝓞 L)}
lemma liesOver_symm_of_involutive (s : ∀ x, σ (σ x) = x) (h : PlaceLiesOverAlong₂ σ.toRingHom v w) : PlaceLiesOverAlong₂ σ.toRingHom w v := by
  rw [F.PlaceLiesOverAlong₂, ← h, Ideal.comap_comap]
  convert Ideal.comap_id _
  ext a; exact s a
lemma uu (s : ∀ x, σ (σ x) = x) (w) : und σ.toRingHom (und σ.toRingHom w) = w := placeUnder_eq_of_liesOver₂ (liesOver_symm_of_involutive s (liesOver_placeBelow₂ _ w))
lemma jj (s : ∀ x, σ (σ x) = x) (a : IdeleGroup₄ L) (w) : evI w (io σ.toRingHom (io σ.toRingHom a)) = evI w a := by
  have h := liesOver_placeBelow₂ σ.toRingHom w
  obtain ⟨f, hf⟩ := h.ex
  obtain ⟨g, hg⟩ := (liesOver_symm_of_involutive s h).ex
  have e := hf.comp hg
  rw [show σ.toRingHom.comp σ.toRingHom = RingHom.id L from RingHom.ext s] at e
  rw [ideleComponent_ideleInclusion₂ h hf, ideleComponent_ideleInclusion₂ (liesOver_symm_of_involutive s h) hg]
  exact Units.ext (DFunLike.congr_fun (e.uniq ex_id) _)
lemma vj (a : IdeleGroup₄ L) (w) (r : ℤ) : Valued.v ((evI w (io σ.toRingHom a) : FinitePlaceCompletion w) - r) =
    Valued.v ((evI (und σ.toRingHom w) a : FinitePlaceCompletion (und σ.toRingHom w)) - r) := by
  have h := liesOver_placeBelow₂ σ.toRingHom w
  obtain ⟨f, hf⟩ := h.equiv
  rw [ideleComponent_ideleInclusion₂ h hf, ← val_eq hf h f.surjective, RingHom.map_sub, map_intCast f.toRingHom]; rfl
lemma ord_eval_idele_conj (a : IdeleGroup₄ L) (w) : od (evI w (io σ.toRingHom a)) = od (evI (und σ.toRingHom w) a) := by
  have := vj (σ := σ) a w 0
  simp only [Int.cast_zero, sub_zero] at this
  rw [od, this, od]
lemma eval_idele_conj_mem_principalUnits {a : IdeleGroup₄ L} {w n} (h : evI (und σ.toRingHom w) a ∈ PrincipalUnits₅ _ n) : evI w (io σ.toRingHom a) ∈ PrincipalUnits₅ w n :=
  ⟨mem_completionUnits_iff_valued.1 ((ord_eval_idele_conj a w).trans (mem_completionUnits_iff_valued.2 h.1)), by simpa using (vj a w 1).trans_le (by rw [Int.cast_one]; exact h.2)⟩
lemma j_at (h : PlaceLiesOverAlong₂ σ.toRingHom v w) {f} (hf : Ex σ.toRingHom f) (s : ∀ x, σ (σ x) = x) (b) :
    io σ.toRingHom (atF v b) = atF w (un f b) := R.idele_ext_component₂ (by rw [ideleInclusion_fst₂, localIdele_fst₃]) fun u => by
  by_cases e : u = w
  · subst e; rw [ideleComponent_ideleInclusion₂ h hf, (localIdele_spec _ _).self, (localIdele_spec _ _).self]
  · obtain ⟨g, hg⟩ := (liesOver_placeBelow₂ σ.toRingHom u).ex
    rw [ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ _ u) hg, (localIdele_spec _ _).ne e, (localIdele_spec v b).ne fun c => e ?_, map_one]
    rw [← uu s u, c, placeUnder_eq_of_liesOver₂ (liesOver_symm_of_involutive s h)]
lemma h90 (ne : ∃ t, σ t ≠ t) (s : ∀ x, σ (σ x) = x) {γ : L} (h : γ * σ γ = 1) : ∃ β : Lˣ, γ * β = σ β := by
  obtain ⟨t, ht⟩ := ne
  have k : ∀ t, t + σ γ * σ t ≠ 0 → ∃ β : Lˣ, γ * β = σ β := fun t e =>
    ⟨Units.mk0 _ e, by simp only [Units.val_mk0, map_add, map_mul, s]; linear_combination σ t * h⟩
  by_contra c
  have a := not_not.1 (mt (k 1) c)
  have b := not_not.1 (mt (k t) c)
  rw [map_one] at a
  exact ht (by linear_combination σ t * a - b)
variable {A : Type} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A] {μ : IdeleGroup₄ L →* A}
lemma avg (c : Continuous μ) (w) : ∀ᶠ n in atBot, ∀ p ∈ PrincipalUnits₅ w n, ∀ q ∈ PrincipalUnits₅ w n, ∃ t : (FinitePlaceCompletion w)ˣ,
    (t : FinitePlaceCompletion w) = ((p : FinitePlaceCompletion w) + (q : FinitePlaceCompletion w)) / 2 ∧ μ (atF w t) = 1 := by
  have : CharZero (FinitePlaceCompletion w) := algebraRat.charZero _
  have c1 : Continuous (atF w) := (ClassFieldsTheory.B.continuous_localIdele₄ w).congr fun b => R.eq_of_isLocalIdeleAtFinitePlace (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele w b) (localIdele_spec w b)
  have o : Units.val '' {t | μ (atF w t) = 1} ∈ 𝓝 (1 : FinitePlaceCompletion w) := Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds
    (x := 1) (((isOpen_discrete {1}).preimage (c.comp c1)).mem_nhds (by simp))
  have t : Tendsto (fun x : (FinitePlaceCompletion w)ˣ × (FinitePlaceCompletion w)ˣ => ((x.1 : FinitePlaceCompletion w) + x.2) / 2) (𝓝 (1, 1)) (𝓝 1) :=
    Continuous.tendsto' (by fun_prop) _ _ (by norm_num)
  obtain ⟨s, hs, s', hs', e⟩ := mem_nhds_prod_iff.1 (t o)
  obtain ⟨m, hm⟩ := exists_principalUnits_subset (inter_mem hs hs')
  filter_upwards [eventually_le_atBot m] with n hn p hp q hq
  have k : ∀ p ∈ PrincipalUnits₅ w n, p ∈ s ∩ s' := fun p h => hm ⟨h.1, h.2.trans (exp_le_exp.2 hn)⟩
  obtain ⟨t, a, b⟩ := e (Set.mk_mem_prod (k p hp).1 (k q hq).2)
  exact ⟨t, b, a⟩
structure HilbertNinetyLocalData (σ : L ≃+* L) (μ : IdeleGroup₄ L →* A) (S : Finset (HeightOneSpectrum (𝓞 L))) : Prop where
  sq : ∀ x, σ (σ x) = x
  ne : ∃ t, σ t ≠ t
  nm : ∀ γ : L, (∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (γ * σ γ) = 1) → γ * σ γ = 1
  cont : Continuous μ
  pr : ∀ u, μ (principalIdele₄ L u) = 1
  inf : ∀ x, μ (x, 1) = 1
  inv : ∀ w b, μ (atF w b) * μ (io σ.toRingHom (atF w b)) = 1
  unr : ∀ w ∉ S, ∀ b ∈ CompletionUnits w, μ (atF w b) = 1
  ine : ∀ w ∉ S, und σ.toRingHom w = w → ∀ b, μ (atF w b) = 1
  st : ∀ w, und σ.toRingHom w ∈ S ↔ w ∈ S
  ex : S.Nonempty
variable {S : Finset (HeightOneSpectrum (𝓞 L))}
lemma HilbertNinetyLocalData.pair (D : HilbertNinetyLocalData σ μ S) {y : IdeleGroup₄ L} (h1 : ∀ w ∈ S, μ (atF w (evI w y)) = 1)
    (h2 : ∀ w, od (evI w (io σ.toRingHom y)) = od (evI w y)) : μ y = 1 := by
  obtain ⟨T, hT⟩ := exists_finset_ideleComponent_mem_units₂ y
  have m : ∀ w, w ∈ T.filter (fun w => evI w y ∉ CompletionUnits w) ↔ od (evI w y) ≠ 0 := fun w =>
    Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨by_contra fun c => h (hT w c), h⟩⟩
  rw [prod_formula D.cont (T.filter fun w => evI w y ∉ CompletionUnits w) (D.inf _) fun w hw =>
    if c : w ∈ S then h1 w c else D.unr w c _ (not_not.1 (mt (m w).2 hw))]
  refine Finset.prod_involution (fun w _ => und σ.toRingHom w) (fun w _ => ?_)
    (fun w _ n e => n (if c : w ∈ S then h1 w c else D.ine w c e _))
    (fun w hw => by rw [m, ← ord_eval_idele_conj, h2]; exact (m w).1 hw) fun w _ => uu D.sq w
  by_cases c : w ∈ S
  · rw [h1 w c, h1 _ ((D.st w).2 c), one_mul]
  obtain ⟨f, hf⟩ := (liesOver_placeBelow₂ σ.toRingHom w).ex
  have := D.inv (und σ.toRingHom w) (evI _ y)
  rw [j_at (liesOver_placeBelow₂ _ w) hf D.sq, ← ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ _ w) hf] at this
  have e := D.unr w c (evI w (io σ.toRingHom y) * (evI w y) ^ (-1 : ℤ)) (by rw [mem_completionUnits_iff_ord, completion_ord_mul, completion_ord_zpow, h2]; simp)
  rw [zpow_neg_one, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at e
  rw [← e, mul_comm, this]
def LevelUnits (S : Finset (HeightOneSpectrum (𝓞 L))) (n : ℤ) : Subgroup (IdeleGroup₄ L) := IdelesUnitOutside₂ ∅ ⊓ ⨅ w ∈ S, (PrincipalUnits₅ w n).comap (evI w)
lemma mem_levelUnits_iff {n u} : u ∈ LevelUnits S n ↔ (∀ w, evI w u ∈ CompletionUnits w) ∧ ∀ w ∈ S, evI w u ∈ PrincipalUnits₅ w n := by
  simp [LevelUnits, mem_idelesUnitOutside₂, mem_completionUnits_iff_valued, Subgroup.mem_iInf]
lemma UL_mem_nhds_one (n) : (LevelUnits S n : Set (IdeleGroup₄ L)) ∈ 𝓝 1 := by
  filter_upwards [(isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _), (eventually_all_finset S).2 fun w _ =>
    ((isOpen_principalUnits₃ w n).preimage (continuous_ideleComponent₄ w)).mem_nhds (x := 1) (by simp)] with u h1 h2
  exact mem_levelUnits_iff.2 ⟨fun w => mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 h1 w (by simp)), h2⟩
lemma HilbertNinetyLocalData.fix (D : HilbertNinetyLocalData σ μ S) : ∃ n, ∀ x : IdeleGroup₄ L, io σ.toRingHom x / x ∈ LevelUnits S n → μ x = 1 := by
  obtain ⟨n, hn⟩ := ((eventually_all_finset S).2 fun w _ => avg D.cont w).exists
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨u1, u2⟩ := mem_levelUnits_iff.1 hx
  obtain ⟨b, hb, -⟩ := ClassFieldsTheory.B.approx x S (fun w => PrincipalUnits₅ w n) fun w => (isOpen_principalUnits₃ w n).mem_nhds (one_mem _)
  have h1 : ∀ w ∈ S, evI w (principalIdele₄ L b / x) ∈ PrincipalUnits₅ w n := fun w hw => by
    have := inv_mem (show _ ∈ PrincipalUnits₅ w n from hb w hw)
    rwa [← map_inv, mul_inv_rev, inv_inv, ← div_eq_mul_inv] at this
  have h2 : ∀ w ∈ S, ∃ t : (FinitePlaceCompletion w)ˣ, t * (evI w x : FinitePlaceCompletion w) = algebraMap L _ ((b + σ b) / 2) ∧ μ (atF w t) = 1 :=
    fun w hw => by
      obtain ⟨t, a, c⟩ := hn w hw _ (h1 w hw) _ (mul_mem (eval_idele_conj_mem_principalUnits (σ := σ) (h1 _ ((D.st w).2 hw))) (u2 w hw))
      refine ⟨t, ?_, c⟩
      simp only [map_div, div_mul_div_cancel, ideleInclusion_principalIdele₂, ideleComponent_principalIdele₂] at a
      rw [a, map_div₀, map_add, map_ofNat]
      simp [div_mul_eq_mul_div, add_mul]
  have r0 : ((b : L) + σ b) / 2 ≠ 0 := fun e => by
    obtain ⟨w, hw⟩ := D.ex
    obtain ⟨t, a, -⟩ := h2 w hw
    simp [e] at a
  have := D.pair (y := principalIdele₄ L (Units.mk0 _ r0) / x) (fun w hw => by
    obtain ⟨t, a, c⟩ := h2 w hw
    rw [← c, map_div]; congr 2
    exact div_eq_iff_eq_mul.2 (Units.ext a.symm)) fun w => by
      have e : un σ.toRingHom (Units.mk0 _ r0) = Units.mk0 _ r0 := Units.ext (by simp [D.sq, add_comm, map_ofNat])
      have := u1 w
      generalize Units.mk0 _ r0 = r at e ⊢
      simp only [ideleInclusion_principalIdele₂, e, div_eq_mul_inv, ← zpow_neg_one, completion_ord_mul, completion_ord_zpow, map_mul, map_zpow, mem_completionUnits_iff_ord] at this ⊢
      omega
  simpa [D.pr] using this
lemma grp {M : Type} [CommGroup M] {a j u g b : M} (h : a / j * u * g = 1) : j / (g * b) / (a / b) = u := by
  rw [eq_inv_of_mul_eq_one_right h]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_inv]; abel
theorem HilbertNinetyLocalData.key (D : HilbertNinetyLocalData σ μ S) : ∃ n, ∀ a, ∀ u ∈ LevelUnits S n, ∀ γ, a / io σ.toRingHom a * u * principalIdele₄ L γ = 1 → μ a = 1 := by
  obtain ⟨n, hn⟩ := D.fix
  refine ⟨n, fun a u hu γ h => ?_⟩
  obtain ⟨u1, u2⟩ := mem_levelUnits_iff.1 hu
  obtain ⟨β, hβ⟩ := h90 D.ne D.sq (D.nm γ fun w => by
    have e1 := congrArg (fun x => od (evI w x)) h
    have e2 := congrArg (fun x => od (evI w (io σ.toRingHom x))) h
    have e3 := u1 w
    have e4 := (ord_eval_idele_conj u w).trans (u1 (und σ.toRingHom w))
    have e5 : od (evI w (principalIdele₄ L (γ * un σ.toRingHom γ))) = 0 := by
      simp only [map_one, jj D.sq, ideleInclusion_principalIdele₂, div_eq_mul_inv, ← zpow_neg_one, completion_ord_mul, completion_ord_zpow, map_mul, map_zpow, mem_completionUnits_iff_ord,
        mem_completionUnits_iff_ord.1 (one_mem _)] at e1 e2 e3 ⊢
      omega
    exact (EllipticTateModule.ImaginaryQuadraticHeckeChar.valued_evI_prin_eq_valuation w _).symm.trans (mem_completionUnits_iff_valued.1 e5))
  have e : ∀ w, evI w (io σ.toRingHom (a / principalIdele₄ L β) / (a / principalIdele₄ L β)) = evI w u := fun w => by
    have e1 := congrArg (evI w) h
    have e2 : un σ.toRingHom β = γ * β := Units.ext hβ.symm
    simp only [map_div, map_mul, map_one, ideleInclusion_principalIdele₂, e2] at e1 ⊢
    exact grp e1
  simpa [D.pr] using hn (a / principalIdele₄ L β) (mem_levelUnits_iff.2 ⟨fun w => e w ▸ u1 w, fun w hw => e w ▸ u2 w hw⟩)
end AbelianSurfaceModularity.IdelicHilbert90
end
end
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AbelianSurfaceModularity.IdelicHilbert90
variable {F : Fld} [NumberField F] {σ : F ≃+* F} {c : G} {φ : Qb →+* ℂ}
lemma rat (q : A.Qd ⊥ F bot_le σ) {x : F} (h : σ x = x) : ∃ t : ℚ, (t : F) = x := by
  obtain ⟨y, rfl⟩ := q.fx x h
  obtain ⟨t, ht⟩ := IntermediateField.mem_bot.1 y.2
  exact ⟨t, Subtype.ext (by simpa using ht)⟩
variable (q : A.Qd ⊥ F bot_le σ) (hn : c ∉ Gal F) (hφ : ∀ z, φ (c z) = star (φ z))
include q hn hφ
lemma st (x : F) : φ (σ x) = star (φ x) := by rw [q.res c (Gal_bot c) hn, hφ]
lemma ss (x : F) : σ (σ x) = x := Subtype.ext (φ.injective (by rw [st q hn hφ, st q hn hφ, star_star]))
lemma tc : IsTotallyComplex F := ⟨fun w => by
  by_contra r
  have r := InfinitePlace.isReal_iff.1 (InfinitePlace.not_isComplex_iff_isReal.1 r)
  refine q.ne (RingHom.ext fun a => ?_)
  have e : σ (a - σ a) = -(a - σ a) := by simp [ss q hn hφ]
  obtain ⟨t, ht⟩ := rat q (x := (a - σ a) ^ 2) (by rw [map_pow, e, neg_sq])
  have e1 := st q hn hφ (a - σ a)
  have e2 : star (w.embedding (a - σ a)) = w.embedding (a - σ a) := RingHom.congr_fun r _
  have e3 := congrArg w.embedding ht
  have e4 := congrArg (φ.comp F.val.toRingHom) ht
  rw [map_ratCast, map_pow] at e3 e4
  rw [e] at e1
  generalize hd : a - σ a = d at *
  have : φ d = 0 := by
    have e1 : -φ d = star (φ d) := by simpa using e1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (e3.symm.trans e4) with h | h <;> rw [h] at e2 <;>
      [skip; rw [star_neg, neg_inj] at e2] <;> exact neg_eq_self.1 (e1.trans e2)
  exact (sub_eq_zero.1 (hd.trans (by simpa using this))).symm⟩
lemma nm1 (γ : F) (h : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (γ * σ γ) = 1) : γ * σ γ = 1 := by
  obtain ⟨t, ht⟩ := rat q (x := γ * σ γ) (by rw [map_mul, ss q hn hφ, mul_comm])
  have a : ∀ s : ℚ, (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F s ≤ 1) → ∃ m : ℤ, (m : ℚ) = s := fun s h => by
    obtain ⟨y, e⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F _ h
    have : IsIntegral ℤ (algebraMap ℚ F s) := by rw [eq_ratCast, ← e]; exact y.2
    exact IsIntegrallyClosed.isIntegral_iff.1 ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ F).injective).1 this)
  obtain ⟨m, rfl⟩ := a t fun w => by rw [ht, h]
  obtain ⟨k, hk⟩ := a (m : ℚ)⁻¹ fun w => by rw [Rat.cast_inv, map_inv₀, ht, h, inv_one]
  obtain ⟨w⟩ := (infinite_heightOneSpectrum₂ (K := F)).nonempty
  have m0 : (m : ℚ) ≠ 0 := fun e => by simpa [← ht, e] using h w
  have e := congrArg (φ.comp F.val.toRingHom) ht
  rw [map_ratCast, map_mul] at e
  have e : ((m : ℝ) : ℂ) = Complex.normSq (φ γ) := by
    rw [← Complex.mul_conj]; exact (by simp : _ = ((m : ℚ) : ℂ)).trans (e.trans (congrArg _ (st q hn hφ γ)))
  have p : (0 : ℝ) ≤ m := Complex.ofReal_injective e ▸ Complex.normSq_nonneg _
  have : m = 1 := Int.eq_one_of_mul_eq_one_right (b := k) (by exact_mod_cast p)
    (by have := mul_inv_cancel₀ m0; rw [← hk] at this; exact_mod_cast this)
  simp [← ht, this]
variable {A : Type} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A] {θ : Gal F →* A}
lemma tw (h : Continuous θ) {w P hP ho} (g : WW F P) (a b : Gal F) (ea : (a : G) = g) (eb : (b : G) = c * g * c⁻¹) :
    hecke F θ (atF w (weilReciprocityMap ⟨F, inferInstance, w, P, hP, ho⟩ g)) = θ a ∧
    hecke F θ (io σ.toRingHom (atF w (weilReciprocityMap ⟨F, inferInstance, w, P, hP, ho⟩ g))) = θ b := by
  have := max_smul hP c
  obtain ⟨f, t⟩ := exists_localTransport (x := ⟨F, inferInstance, w, P, hP, ho⟩)
    (x' := ⟨F, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ F (c • P), c • P, this, rfl⟩) (σ := σ) (q.res c (Gal_bot c) hn) rfl
  obtain ⟨g', e1, e2⟩ := t.rc ClassFieldsTheory.classFieldTheory_of_reciprocity g
  refine ⟨hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity h w P hP ho g a _ ea (localIdele_spec _ _), ?_⟩
  rw [j_at t.ov t.ex (ss q hn hφ)]
  exact (congrArg (fun t => hecke F θ (atF _ t)) e2).symm.trans
    (hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity h (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ F (c • P)) _ this rfl g' b _ (eb.trans e1.symm) (localIdele_spec _ _))
omit hφ in
lemma inert (h : ∀ a b : Gal F, (b : G) = c * a * c⁻¹ → θ a * θ b = 1) (cc : c * c = 1) {P : Ideal Zb} [hP : P.IsMaximal]
    (h1 : Ine P ≤ Gal F) (h2 : ∀ g : Gal F, (g : G) ∈ Ine P → θ g = 1) (h3 : Same F P (c • P)) (g : Gal F)
    (hg : (g : G) ∈ WW F P) : θ g = 1 := by
  obtain ⟨f, hf⟩ := ex_frob ⊥ P
  obtain ⟨r, r1, r2⟩ := h3
  have n : f ∉ Gal F := fun m => hn ((mul_mem_cancel_left (inv_mem r1)).1 (dec_le inferInstance hP h1 hf m
    (show (r⁻¹ * c) • P = P by rw [mul_smul, r2, inv_smul_smul])))
  have m : ∀ a b : G, a * b ∈ Gal F ↔ (a ∈ Gal F ↔ b ∈ Gal F) := fun a b => mul_iff q.two (Gal_bot a) (Gal_bot b)
  have m1 : f * c ∈ Gal F := (m _ _).2 (by simp [n, hn])
  have m2 : f * f ∈ Gal F := (m _ _).2 Iff.rfl
  have e : θ ⟨_, m2⟩ = 1 := by
    rw [← h ⟨_, m1⟩ ⟨_, conj_mem_gal_of_relIndex_two q.two bot_le (Gal_bot c) m1⟩ rfl, ← map_mul]
    congr 2; simp [← mul_assoc, mul_assoc f c c, cc]
  have i := (frob_dec hf (weilGroup_le_of_le bot_le hg)).1
  have m3 : f ^ deg ⊥ P g ∈ Gal F := inv_mem_iff.1 ((mul_mem_cancel_right g.2).1 (h1 i))
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (deg ⊥ P g) <;> rw [hk] at i m3
  · rw [← mul_inv_cancel_left ((⟨_, m2⟩ : Gal F) ^ k) g, map_mul, map_zpow, e, one_zpow, one_mul]
    exact h2 _ (by rw [zpow_mul, zpow_two] at i; exact i)
  · rw [zpow_add_one, zpow_mul, zpow_two] at m3
    exact absurd ((mul_mem_cancel_left (zpow_mem m2 k)).1 m3) n
omit q hn hφ in
lemma cont {N : Fld} (f : FiniteDimensional ℚ N) (h : ∀ g : Gal F, (g : G) ∈ Gal N → θ g = 1) : Continuous θ :=
  cont_of_ker θ (s := Subtype.val ⁻¹' Gal N) (((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (Gal N).one_mem) h
lemma dat (h : ∀ a b : Gal F, (b : G) = c * a * c⁻¹ → θ a * θ b = 1) {N : Fld} (f : FiniteDimensional ℚ N)
    (h1 : ∀ g : Gal F, (g : G) ∈ Gal N → θ g = 1) : ∃ S, HilbertNinetyLocalData σ (hecke F θ) S := by
  have := tc q hn hφ
  have : IsTotallyReal (⊥ : Fld) := IsTotallyReal.ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv
  have := q.isCMField_of_isTotallyComplex
  have cc : c * c = 1 := AlgEquiv.ext fun z => φ.injective (by rw [AlgEquiv.mul_apply, hφ, hφ]; simp)
  have ct := cont f h1
  have := fd_sup (inferInstance : FiniteDimensional ℚ F) f
  obtain ⟨n, n0, hI⟩ := ram_finite (F ⊔ N)
  obtain ⟨S, hS⟩ := exists_places F (insert 2 n.primeFactors) fun p hp =>
    (Finset.mem_insert.1 hp).elim (· ▸ Nat.prime_two) Nat.prime_of_mem_primeFactors
  have key : ∀ w b, ∃ (P : Ideal Zb) (_ : P.IsMaximal) (g : Gal F) (hg : (g : G) ∈ WW F P), P.under (𝓞 F) = w.asIdeal ∧
      od b = -deg F P g ∧ (w ∉ S → Ine P ≤ Gal (F ⊔ N)) ∧ hecke F θ (atF w b) = θ g ∧
      hecke F θ (io σ.toRingHom (atF w b)) = θ ⟨_, conj_mem_gal_of_relIndex_two q.two bot_le (Gal_bot c) g.2⟩ := fun w b => by
    obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over F w
    obtain ⟨g, rfl⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨F, inferInstance, w, P, hP, ho⟩ b
    refine ⟨P, hP, ⟨g, loc_le (weilGroup_le_loc g.2)⟩, g.2, ho, ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity _ g, fun hw => hI P fun m => hw ?_,
      tw q hn hφ ct g _ _ rfl rfl⟩
    obtain ⟨p, p1, p2⟩ := exists_prime_mem n0 m
    exact (hS w).2 ⟨p, Finset.mem_insert_of_mem p1, ho ▸ (nat_mem_under F P p).2 p2⟩
  refine ⟨S, ss q hn hφ, not_forall.1 fun e => q.ne (RingHom.ext e), nm1 q hn hφ,
    ((hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec F _ θ ct).1, ((hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec F _ θ ct).2.1,
    fun x => by simpa using hecke_spec ct _ 1 (phi_inf ClassFieldsTheory.classFieldTheory_of_reciprocity x), fun w b => ?_, fun w hw b hb => ?_,
    fun w hw e b => ?_, fun w => ?_, ?_⟩
  · obtain ⟨P, _, g, hg, -, -, -, a, b⟩ := key w b
    rw [a, b, h _ _ rfl]
  · obtain ⟨P, _, g, hg, -, o, i, a, -⟩ := key w b
    exact a.trans (h1 g (Gal_anti le_sup_right (i hw ((deg_eq_zero hg).1 (neg_eq_zero.1 (o.symm.trans hb))).1)))
  · obtain ⟨P, hP, g, hg, ho, -, i, a, -⟩ := key w b
    have := max_smul hP c
    refine a.trans (inert q hn h cc (fun g hg => Gal_anti le_sup_left (i hw hg))
      (fun g hg => h1 g (Gal_anti le_sup_right (i hw hg))) (trans_primes F _ _ ?_) g hg)
    have o := liesOver_of_smul_eq (x := ⟨F, inferInstance, w, P, hP, ho⟩) (y := ⟨F, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ F (c • P), c • P, this, rfl⟩)
      σ.toRingHom c (q.res c (Gal_bot c) hn) rfl
    exact ho.trans (congrArg (·.asIdeal) (e.symm.trans (placeUnder_eq_of_liesOver₂ (liesOver_symm_of_involutive (ss q hn hφ) o))))
  · simp only [hS, ← show _ = _ from liesOver_placeBelow₂ σ.toRingHom w, Ideal.mem_comap, map_natCast]
  · obtain ⟨P, hP, p⟩ := AutomorphyLiftingStatement.exists_over Nat.prime_two
    exact ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ F P, (hS _).2 ⟨2, by simp, (nat_mem_under F P 2).2 p⟩⟩
end AbelianSurfaceModularity.IdelicHilbert90
namespace AbelianSurfaceModularity
open IdelicHilbert90
theorem h90 : T.HilbertNinetyCharacters := by
  rintro F c η q ⟨φ, hφ⟩ hn ⟨h1, N, fN, h2⟩ h3
  have := q.fd
  have := nf F
  obtain ⟨σ, Q⟩ := exists_isQuadraticWithConj (K := ⊥) (L := F) bot_le (Subgroup.index_eq_two_iff.2 ⟨⟨c, Gal_bot c⟩, fun b =>
    if h : (b : G) ∈ Gal F then .inr ⟨h, fun m => hn ((mul_mem_cancel_left h).1 m)⟩
    else .inl ⟨q.two _ b.2 _ (Gal_bot c) h hn, h⟩⟩)
  let _ : TopologicalSpace Qbˣ := ⊥
  have : DiscreteTopology Qbˣ := ⟨rfl⟩
  let θ : Gal F →* Qbˣ := MonoidHom.mk' (fun g => η g) fun a b => h1 _ a.2 _ b.2
  have t1 : ∀ g : Gal F, (g : G) ∈ Gal N → θ g = 1 := fun g hg => h2 g ⟨g.2, hg⟩
  obtain ⟨S, D⟩ := dat Q hn hφ (θ := θ) (fun a b e => by rw [← h3 a a.2, ← e]; rfl) fN t1
  obtain ⟨n, H⟩ := D.key
  obtain ⟨ν, e⟩ := EllipticTateModule.ImaginaryQuadraticHeckeChar.ext_hom (((MonoidHom.id _ / io σ.toRingHom).coprod (LevelUnits S n).subtype).coprod (principalIdele₄ F))
    ((hecke F θ).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))) fun ⟨⟨a, u⟩, γ⟩ h => H a u u.2 γ h
  have o : IsOpen (ν.ker : Set (IdeleGroup₄ F)) := Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (mem_of_superset (UL_mem_nhds_one (S := S) n) fun u hu => by simpa using e ((1, ⟨u, hu⟩), 1))
  have p : ∀ u, ν (principalIdele₄ F u) = 1 := fun u => by simpa using e ((1, 1), u)
  obtain ⟨χ, M, fM, c1, rfl⟩ := (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).surj F _ ν o (ClassFieldsTheory.B.fin_idx o (by rintro _ ⟨u, rfl⟩; exact p u)) p
  have ct := cont fM c1
  refine ⟨ext1 χ, ⟨fun a ha b hb => ?_, M, fM, fun g hg => (ext1_mem _ hg.1).trans (c1 _ hg.2)⟩, fun g hg => ?_⟩
  · rw [ext1_mem _ ha, ext1_mem _ hb, ext1_mem _ (mul_mem ha hb), ← map_mul]; rfl
  let cj : Gal F →* Gal F := MonoidHom.mk' (fun g => ⟨_, conj_mem_gal_of_relIndex_two Q.two bot_le (Gal_bot c) g.2⟩) fun a b =>
    Subtype.ext (by simp [mul_assoc])
  have cc : Continuous cj := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  rw [ext1_mem _ hg, ext1_mem _ (conj_mem_gal_of_relIndex_two Q.two bot_le (Gal_bot c) hg)]
  refine EllipticTateModule.ImaginaryQuadraticHeckeChar.mem_of_isClosed_of_frobenius_inv_mem (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) ∅ (by simp) (Z := {g | χ g = θ g * χ (cj g)})
    (isClosed_eq ct ((cont fN t1).mul (ct.comp cc))) (fun P hP _ f hf => ?_) ⟨g, hg⟩
  have m := inv_mem (mem_weilGroup_of_isFrob hf)
  obtain ⟨a, b⟩ := tw Q hn hφ ct (w := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ F P) (hP := hP) (ho := rfl) ⟨_, m⟩ f⁻¹ (cj f⁻¹) rfl rfl
  obtain ⟨a', -⟩ := tw Q hn hφ (cont fN t1) (w := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ F P) (hP := hP) (ho := rfl) ⟨_, m⟩ f⁻¹ (cj f⁻¹) rfl rfl
  show _ = _
  rw [← a, ← b, ← a', ← div_eq_iff_eq_mul, ← map_div]
  simpa using e ((atF _ _, 1), 1)
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity
namespace EigenPiecesOfSystem
variable {R : Type} [CommRing R]

theorem inj_mul {m n p : ℕ} {j : Matrix (Fin m) (Fin n) R} (hj : Function.Injective j.mulVec)
    {A B : Matrix (Fin n) (Fin p) R} (h : j * A = j * B) : A = B := by
  ext a b
  have : j.mulVec (fun i => A i b) = j.mulVec (fun i => B i b) := funext fun r => congrFun (congrFun h r) b
  exact congrFun (hj this) a

theorem ker_mat [IsDomain R] [IsPrincipalIdealRing R] (A : SquareMatrix₄ 4 R) :
    ∃ (n : ℕ) (j : Matrix (Fin 4) (Fin n) R), Function.Injective j.mulVec ∧ A * j = 0 ∧
      ∀ (m : ℕ) (Y : Matrix (Fin 4) (Fin m) R), A * Y = 0 → ∃ C : Matrix (Fin n) (Fin m) R, Y = j * C := by
  let M := LinearMap.ker A.mulVecLin
  let b := Module.finBasis R M
  let j : Matrix (Fin 4) (Fin (Module.finrank R M)) R := Matrix.of fun i c => (b c : Fin 4 → R) i
  have hv : ∀ v, j.mulVec v = ((∑ c, v c • b c : M) : Fin 4 → R) := by
    intro v; ext i
    simp [j, Matrix.mulVec, dotProduct, mul_comm]
  have hcol : ∀ c, A.mulVec (fun i => j i c) = 0 := fun c => LinearMap.mem_ker.1 (b c).2
  refine ⟨_, j, ?_, ?_, ?_⟩
  · intro u v e
    rw [hv, hv] at e
    exact b.equivFun.symm.injective (by simpa [Module.Basis.equivFun_symm_apply] using Subtype.ext e)
  · ext i c
    exact congrFun (hcol c) i
  · intro m Y hY
    have hc : ∀ d, (fun i => Y i d) ∈ M := fun d => LinearMap.mem_ker.2 (funext fun i => congrFun (congrFun hY i) d)
    refine ⟨Matrix.of fun c d => b.repr ⟨_, hc d⟩ c, ?_⟩
    ext i d
    have e : (fun i => Y i d) = j.mulVec (fun c => b.repr ⟨_, hc d⟩ c) := by rw [hv, b.sum_repr]
    exact congrFun e i

theorem exJ [IsDomain R] [IsPrincipalIdealRing R] [CharZero R] (T : SquareMatrix₄ 4 R) (β : R) (hβ : β ≠ 0)
    (h2 : T * T = (β ^ 2) • (1 : SquareMatrix₄ 4 R)) (ht : T.trace = 0) :
    ∃ j : Matrix (Fin 4) (Fin 2) R, Function.Injective j.mulVec ∧ T * j = β • j ∧
      ∀ y : SquareMatrix₄ 4 R, y * T = T * y → ∃ y' : SquareMatrix₄ 2 R, y * j = j * y' := by
  obtain ⟨n, j, hj, h0, hf⟩ := ker_mat (T - β • (1 : SquareMatrix₄ 4 R))
  have hT : T * j = β • j := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at h0; exact h0
  obtain ⟨C, hC⟩ := hf 4 (T + β • (1 : SquareMatrix₄ 4 R)) (by
    have : (T - β • (1 : SquareMatrix₄ 4 R)) * (T + β • (1 : SquareMatrix₄ 4 R)) = T * T - (β ^ 2) • (1 : SquareMatrix₄ 4 R) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [this, h2, sub_self])
  have hCj : C * j = (2 * β) • (1 : Matrix (Fin n) (Fin n) R) := inj_mul hj (by
    rw [← Matrix.mul_assoc, ← hC, Matrix.add_mul, hT, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, two_mul, add_smul])
  have tr : (4 : R) * β = n * (2 * β) := by
    have := congrArg Matrix.trace hC
    rw [Matrix.trace_mul_comm, hCj] at this
    simpa [ht, Matrix.trace_smul, Matrix.trace_one, mul_comm] using this
  have hn : n = 2 := by
    have : ((2 * n : ℕ) : R) = ((4 : ℕ) : R) := by
      push_cast
      exact mul_right_cancel₀ hβ (by linear_combination -tr)
    have := Nat.cast_injective this
    omega
  subst hn
  refine ⟨j, hj, hT, fun y hy => ?_⟩
  obtain ⟨y', e⟩ := hf 2 (y * j) (by
    have : (T - β • (1 : SquareMatrix₄ 4 R)) * y = y * (T - β • (1 : SquareMatrix₄ 4 R)) := by
      simp [sub_mul, mul_sub, hy]
    rw [← Matrix.mul_assoc, this, Matrix.mul_assoc, h0, Matrix.mul_zero])
  exact ⟨y', e⟩

theorem exS (ρ : Rep 4 R) (hρ : IsHom ⊤ ρ) (H : Subgroup G) (j : Matrix (Fin 4) (Fin 2) R)
    (hj : Function.Injective j.mulVec) (h : ∀ g ∈ H, ∃ y : SquareMatrix₄ 2 R, (ρ g).val * j = j * y) :
    ∃ s : Rep 2 R, ∀ g ∈ H, (ρ g).val * j = j * (s g).val := by
  have h1 : ρ 1 = 1 := by
    have := hρ 1 trivial 1 trivial
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have hi : ∀ g, (ρ g).val * (ρ g⁻¹).val = 1 := fun g => by
    have := hρ g trivial g⁻¹ trivial
    rw [mul_inv_cancel, h1] at this
    exact (congrArg Units.val this).symm
  choose! y hy using h
  have key : ∀ g ∈ H, y g * y g⁻¹ = 1 := fun g hg => inj_mul hj (by
    rw [← Matrix.mul_assoc, ← hy g hg, Matrix.mul_assoc, ← hy _ (H.inv_mem hg), ← Matrix.mul_assoc, hi, Matrix.one_mul, Matrix.mul_one])
  classical
  refine ⟨fun g => if hg : g ∈ H then ⟨y g, y g⁻¹, key g hg, by simpa using key g⁻¹ (H.inv_mem hg)⟩ else 1, fun g hg => ?_⟩
  simpa [hg] using hy g hg

theorem linv {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (j : Matrix m n F)
    (h : Function.Injective j.mulVec) : ∃ L : Matrix n m F, L * j = 1 := by
  obtain ⟨g, hg⟩ := j.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this

theorem blk {F : Type} [Field F] [CharZero F] (T : SquareMatrix₄ 4 F) (β : F) (hβ : β ≠ 0)
    (j j' : Matrix (Fin 4) (Fin 2) F) (hj : Function.Injective j.mulVec) (hj' : Function.Injective j'.mulVec)
    (h : T * j = β • j) (h' : T * j' = (-β) • j') (y : SquareMatrix₄ 4 F) (A A' : SquareMatrix₄ 2 F)
    (hy : y * j = j * A) (hy' : y * j' = j' * A') :
    y.charpoly = A.charpoly * A'.charpoly ∧ y.trace = A.trace + A'.trace := by
  let J := Matrix.fromCols j j'
  have hJ : Function.Injective J.mulVec := by
    have hz : ∀ w, J.mulVec w = 0 → w = 0 := fun w hw => by
      have e0 : j.mulVec (w ∘ Sum.inl) + j'.mulVec (w ∘ Sum.inr) = 0 := by rw [← Matrix.fromCols_mulVec]; exact hw
      have hp : T.mulVec (j.mulVec (w ∘ Sum.inl)) = β • j.mulVec (w ∘ Sum.inl) := by
        rw [Matrix.mulVec_mulVec, h, Matrix.smul_mulVec]
      have hq : T.mulVec (j'.mulVec (w ∘ Sum.inr)) = (-β) • j'.mulVec (w ∘ Sum.inr) := by
        rw [Matrix.mulVec_mulVec, h', Matrix.smul_mulVec]
      have e1 := congrArg T.mulVec e0
      rw [Matrix.mulVec_add, hp, hq, Matrix.mulVec_zero, eq_neg_of_add_eq_zero_right e0] at e1
      have e2 : j.mulVec (w ∘ Sum.inl) = 0 := by
        have : (2 * β) • j.mulVec (w ∘ Sum.inl) = 0 := by
          rw [← e1, two_mul, add_smul, smul_neg, neg_smul, neg_neg]
        exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hβ)
      have e3 : j'.mulVec (w ∘ Sum.inr) = 0 := by simpa [e2] using e0
      have u1 := hj (e2.trans (Matrix.mulVec_zero j).symm)
      have u2 := hj' (e3.trans (Matrix.mulVec_zero j').symm)
      funext i
      rcases i with i | i
      · exact congrFun u1 i
      · exact congrFun u2 i
    exact fun u v e => sub_eq_zero.1 (hz _ (by rw [Matrix.mulVec_sub, e, sub_self]))
  obtain ⟨K, hK⟩ := linv J hJ
  have hK' : J * K = 1 := (Matrix.mul_eq_one_comm_of_equiv (m := Fin 2 ⊕ Fin 2) (n := Fin 4) (finSumFinEquiv.trans (finCongr rfl))).1 hK
  let D : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F := Matrix.fromBlocks A 0 0 A'
  have hD : y * J = J * D := by
    simp [J, D, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, hy, hy']
  have hy2 : y = J * (D * K) := by
    rw [← Matrix.mul_assoc, ← hD, Matrix.mul_assoc, hK', Matrix.mul_one]
  have hDK : D * K * J = D := by rw [Matrix.mul_assoc, hK, Matrix.mul_one]
  constructor
  · rw [hy2, Matrix.charpoly_mul_comm_of_le _ _ (by simp), hDK]
    simp [D]
  · rw [hy2, Matrix.trace_mul_comm, hDK]
    simp [D, Matrix.trace, Fintype.sum_sum_type]

end EigenPiecesOfSystem
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity
namespace EigenPiecesOfSystem
variable {S : Sys}

theorem rho_one (h : S.Ok) (l : ℕ) [Fact l.Prime] : S.ρ l 1 = 1 := by
  have := h.hom l 1 trivial 1 trivial
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem uq (h : S.Ok) (l : ℕ) [Fact l.Prime] {g : G} {x u : S.E}
    (e : S.τ l u * (S.ρ l g).val = (S.ρ l g).val * S.τ l x) : S.a g x = u :=
  (h.inj l ((S.ρ l g).isUnit.mul_right_cancel (e.trans (h.eqv l g x).symm))).symm

theorem act_one (h : S.Ok) (x : S.E) : S.a 1 x = x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact uq h 2 (by rw [rho_one h]; simp)

theorem act_mul (h : S.Ok) (g g' : G) (x : S.E) : S.a (g * g') x = S.a g (S.a g' x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine uq h 2 ?_
  rw [h.hom 2 g trivial g' trivial, Units.val_mul, ← mul_assoc, h.eqv, mul_assoc, h.eqv, mul_assoc]

theorem act_add (h : S.Ok) (g : G) (x y : S.E) : S.a g (x + y) = S.a g x + S.a g y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine uq h 2 ?_
  rw [map_add, add_mul, h.eqv, h.eqv, map_add, mul_add]

theorem act_mul' (h : S.Ok) (g : G) (x y : S.E) : S.a g (x * y) = S.a g x * S.a g y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine uq h 2 ?_
  rw [map_mul, mul_assoc, h.eqv, ← mul_assoc, h.eqv, mul_assoc, map_mul]

theorem act_all (h : S.Ok) : (∀ g, ∃ f : S.E ≃+* S.E, ∀ x, S.a g x = f x) ∧ (∀ x, S.a 1 x = x) ∧
    (∀ g h x, S.a (g * h) x = S.a g (S.a h x)) ∧
    ∀ x, ∃ k : Fld, FiniteDimensional ℚ k ∧ ∀ g, g ∈ Gal k ↔ S.a g x = x := by
  refine ⟨fun g => ⟨{
    toFun := S.a g, invFun := S.a g⁻¹, left_inv := fun x => ?_, right_inv := fun x => ?_
    map_mul' := act_mul' h g, map_add' := act_add h g }, fun _ => rfl⟩, act_one h, act_mul h, fun x => ?_⟩
  · show S.a g⁻¹ (S.a g x) = x
    rw [← act_mul h, inv_mul_cancel, act_one h]
  · show S.a g (S.a g⁻¹ x) = x
    rw [← act_mul h, mul_inv_cancel, act_one h]
  · obtain ⟨N, hN, hg⟩ := h.opn x
    let H : Subgroup G :=
      { carrier := {g | S.a g x = x}
        mul_mem' := fun {a b} ha hb => by
          show S.a (a * b) x = x
          rw [act_mul h, show S.a b x = x from hb, show S.a a x = x from ha]
        one_mem' := act_one h x
        inv_mem' := fun {a} ha => by
          show S.a a⁻¹ x = x
          conv_lhs => rw [← show S.a a x = x from ha]
          rw [← act_mul h, inv_mul_cancel, act_one h] }
    obtain ⟨E, hE, e⟩ := EllipticTateModule.CMCurveGaloisSide.fix H (fun g hg' => hg g hg')
    refine ⟨E, Submodule.finiteDimensional_of_le (S₁ := E.toSubmodule) (S₂ := N.toSubmodule) hE, fun g => ?_⟩
    rw [e]; rfl

variable {l : ℕ} [Fact l.Prime]

theorem mem_bot (g : G) : g ∈ Gal (⊥ : Fld) := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q

theorem padicIntToAlgClosure_continuous : Continuous (zq l) :=
  (Isometry.of_dist_eq fun a b => by
    simp only [zq, RingHom.comp_apply, dist_eq_norm, ← map_sub, norm_algebraMap']
    rfl).continuous

theorem up_val {n : ℕ} (ρ : Rep n ℤ_[l]) (g : G) : (up ρ g).val = (ρ g).val.map (zq l) := rfl

theorem up_hom {n : ℕ} {ρ : Rep n ℤ_[l]} (hρ : IsHom ⊤ ρ) : IsHom ⊤ (up ρ) := fun a _ b _ => by
  simp only [up, hρ a trivial b trivial, map_mul]

theorem int_smul {R : Type} [CommRing R] (b : ℤ) : (b : SquareMatrix₄ 4 R) = (b : R) • (1 : SquareMatrix₄ 4 R) := by
  rw [← Algebra.algebraMap_eq_smul_one, map_intCast]

theorem endomorphismMatrix_eq_mapMatrix_comp (x : S.E) : S.tq l x = ((zq l).mapMatrix.comp (S.τ l)) x := rfl

theorem endomorphismMatrix_act_mul (h : S.Ok) (g : G) (x : S.E) :
    S.tq l (S.a g x) * (up (S.ρ l) g).val = (up (S.ρ l) g).val * S.tq l x := by
  simp only [Sys.tq, up_val, ← Matrix.map_mul, h.eqv]

theorem endomorphismMatrix_commute_of_fixed (h : S.Ok) {g : G} {x : S.E} (e : S.a g x = x) :
    (up (S.ρ l) g).val * S.tq l x = S.tq l x * (up (S.ρ l) g).val := by
  have := endomorphismMatrix_act_mul (l := l) h g x
  rw [e] at this; exact this.symm

theorem endomorphismMatrix_anticommute_of_act_eq_neg (h : S.Ok) {g : G} {x : S.E} (e : S.a g x = -x) :
    S.tq l x * (up (S.ρ l) g).val = -((up (S.ρ l) g).val * S.tq l x) := by
  have := endomorphismMatrix_act_mul (l := l) h g x
  rw [e, endomorphismMatrix_eq_mapMatrix_comp, map_neg, ← endomorphismMatrix_eq_mapMatrix_comp, neg_mul] at this
  rw [← this, neg_neg]

theorem sqZ {x : S.E} {b : ℤ} (hx : S.IsTraceZeroSquareRoot x b) : S.τ l x * S.τ l x = (b : ℤ_[l]) • (1 : SquareMatrix₄ 4 ℤ_[l]) := by
  rw [← map_mul, hx.2.1, map_intCast, int_smul]

theorem sqQ {x : S.E} {b : ℤ} (hx : S.IsTraceZeroSquareRoot x b) : S.tq l x * S.tq l x = (b : Ql l) • (1 : SquareMatrix₄ 4 (Ql l)) := by
  rw [endomorphismMatrix_eq_mapMatrix_comp, ← map_mul, hx.2.1, map_intCast, int_smul]

theorem trQ {x : S.E} {b : ℤ} (hx : S.IsTraceZeroSquareRoot x b) : (S.tq l x).trace = 0 := by
  have : (S.tq l x).trace = zq l (S.τ l x).trace := by simp [Sys.tq, Matrix.trace, map_sum]
  rw [this, hx.2.2 l, map_zero]

theorem exists_eigenpiece_of_sq (h : S.Ok) {k : Fld} {x : S.E} {b : ℤ} (hx : S.IsTraceZeroSquareRoot x b) (hk : ∀ g ∈ Gal k, S.a g x = x)
    {β : Ql l} (hβ : β ^ 2 = b) : ∃ s, S.IsEigenspaceAction (Gal k) x β s := by
  have h0 : β ≠ 0 := fun e => hx.1 (by simpa [e] using hβ.symm)
  obtain ⟨j, hj, hT, hy⟩ := exJ (S.tq l x) β h0 (by rw [sqQ hx, hβ]) (trQ hx)
  obtain ⟨s, hs⟩ := exS (up (S.ρ l)) (up_hom (h.hom l)) (Gal k) j hj fun g hg => hy _ (endomorphismMatrix_commute_of_fixed h (hk g hg))
  exact ⟨s, j, hj, hT, hs⟩

theorem exists_integral_piece (h : S.Ok) {k : Fld} {x : S.E} {b : ℤ} (hx : S.IsTraceZeroSquareRoot x b) (hk : ∀ g ∈ Gal k, S.a g x = x)
    {β : ℤ_[l]} (hβ : β ^ 2 = b) : ∃ s, S.IsEigenlatticeAction (Gal k) x β s := by
  have h0 : β ≠ 0 := fun e => hx.1 (by simpa [e] using hβ.symm)
  obtain ⟨j, hj, hT, hy⟩ := exJ (S.τ l x) β h0 (by rw [sqZ hx, hβ]) (hx.2.2 l)
  obtain ⟨s, hs⟩ := exS (S.ρ l) (h.hom l) (Gal k) j hj fun g hg => hy _ (by
    have := h.eqv l g x
    rw [hk g hg] at this; exact this.symm)
  exact ⟨s, j, hj, hT, hs⟩

theorem inj_up (j : Matrix (Fin 4) (Fin 2) ℤ_[l]) (h : Function.Injective j.mulVec) :
    Function.Injective (j.map (zq l)).mulVec := by
  have h1 : LinearIndependent ℤ_[l] j.col := Matrix.mulVec_injective_iff.1 h
  let f : (Fin 4 → ℤ_[l]) →ₗ[ℤ_[l]] (Fin 4 → ℚ_[l]) := (Algebra.linearMap ℤ_[l] ℚ_[l]).compLeft (Fin 4)
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun u v e => funext fun i =>
    IsFractionRing.injective ℤ_[l] ℚ_[l] (congrFun e i)
  have h3 : LinearIndependent ℚ_[l] (f ∘ j.col) :=
    (LinearIndependent.iff_fractionRing ℤ_[l] ℚ_[l]).1 (h1.map' f hf)
  let j₁ : Matrix (Fin 4) (Fin 2) ℚ_[l] := j.map (algebraMap ℤ_[l] ℚ_[l])
  have h4 : Function.Injective j₁.mulVec := Matrix.mulVec_injective_iff.2 h3
  obtain ⟨L, hL⟩ := linv j₁ h4
  have e : L.map (algebraMap ℚ_[l] (Ql l)) * j.map (zq l) = 1 := by
    have := congrArg (fun M => M.map (algebraMap ℚ_[l] (Ql l))) hL
    have hz : (⇑(algebraMap ℚ_[l] (Ql l)) ∘ ⇑(algebraMap ℤ_[l] ℚ_[l])) = zq l := rfl
    simpa [Matrix.map_mul, j₁, Matrix.map_map, hz] using this
  intro u v e'
  have := congrArg (L.map (algebraMap ℚ_[l] (Ql l))).mulVec e'
  simpa [Matrix.mulVec_mulVec, e] using this

theorem piece_of_integral_piece {H : Subgroup G} {x : S.E} {β : ℤ_[l]} {s : Rep 2 ℤ_[l]} (h : S.IsEigenlatticeAction H x β s) :
    S.IsEigenspaceAction H x (zq l β) (up s) := by
  obtain ⟨j, hj, hT, hs⟩ := h
  refine ⟨j.map (zq l), inj_up j hj, ?_, fun g hg => ?_⟩
  · show (S.τ l x).map (zq l) * j.map (zq l) = _
    rw [← Matrix.map_mul, hT]
    ext a b; simp
  · rw [up_val, up_val, ← Matrix.map_mul, hs g hg, Matrix.map_mul]

end EigenPiecesOfSystem
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity
namespace EigenPiecesOfSystem
variable {S : Sys} {l : ℕ} [Fact l.Prime]

theorem rp (h : S.SystemConsequences) {k : Fld} {x : S.E} {β : Ql l} {s : Rep 2 (Ql l)} (hs : S.IsEigenspaceAction (Gal k) x β s) : IsContinuousFinitelyRamified k s := by
  obtain ⟨j, hj, -, hρ⟩ := hs
  have hu := up_hom (h.hom l)
  obtain ⟨L, hL⟩ := linv j hj
  refine ⟨fun a ha b hb => Units.ext (inj_mul hj ?_), ?_, insert l S.B, fun P hP ho g hg => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, ← hρ a ha, Matrix.mul_assoc, ← hρ b hb, ← Matrix.mul_assoc, ← Units.val_mul,
      ← hu a trivial b trivial, hρ _ ((Gal k).mul_mem ha hb)]
  · have e : ∀ g ∈ Gal k, (s g).val = L * ((S.ρ l g).val.map (zq l) * j) := fun g hg => by
      rw [← up_val, hρ g hg, ← Matrix.mul_assoc, hL, Matrix.one_mul]
    have c : Continuous fun g => L * ((S.ρ l g).val.map (zq l) * j) :=
      continuous_const.matrix_mul (((h.cts l).matrix_map padicIntToAlgClosure_continuous).matrix_mul continuous_const)
    exact c.continuousOn.congr e
  · have oB : Off S.B P := fun p hp => ho p (Finset.mem_insert_of_mem hp)
    have ol : (l : Zb) ∉ P := ho l (Finset.mem_insert_self _ _) (Fact.out)
    have e1 := (h.frob l P hP oB ol).1 g ⟨hg.1, mem_bot g⟩
    refine Units.ext (inj_mul hj ?_)
    rw [← hρ g hg.2, up_val, e1]
    simp

theorem exists_charpoly_factor_trace_eq {k : Fld} {x : S.E} {b : ℤ} (hx : S.IsTraceZeroSquareRoot x b) {β : Ql l} (hβ : β ^ 2 = b) {s s' : Rep 2 (Ql l)}
    (hs : S.IsEigenspaceAction (Gal k) x β s) (hs' : S.IsEigenspaceAction (Gal k) x (-β) s') {g : G} (hg : g ∈ Gal k) :
    (up (S.ρ l) g).val.charpoly = (s g).val.charpoly * (s' g).val.charpoly ∧
      2 * β * (s g).val.trace = β * (up (S.ρ l) g).val.trace + (S.tq l x * (up (S.ρ l) g).val).trace := by
  have h0 : β ≠ 0 := fun e => hx.1 (by simpa [e] using hβ.symm)
  obtain ⟨j, hj, hT, hρ⟩ := hs
  obtain ⟨j', hj', hT', hρ'⟩ := hs'
  have b1 := blk _ β h0 j j' hj hj' hT hT' _ _ _ (hρ g hg) (hρ' g hg)
  have b2 := blk _ β h0 j j' hj hj' hT hT' (S.tq l x * (up (S.ρ l) g).val) (β • (s g).val) ((-β) • (s' g).val)
    (by rw [Matrix.mul_assoc, hρ g hg, ← Matrix.mul_assoc, hT, Matrix.smul_mul, Matrix.mul_smul])
    (by rw [Matrix.mul_assoc, hρ' g hg, ← Matrix.mul_assoc, hT', Matrix.smul_mul, Matrix.mul_smul])
  refine ⟨b1.1, ?_⟩
  rw [b1.2, b2.2, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem tr0 (h : S.Ok) {x : S.E} {b : ℤ} (hx : S.IsTraceZeroSquareRoot x b) {g : G} (e : S.a g x = -x) : (up (S.ρ l) g).val.trace = 0 := by
  have a := endomorphismMatrix_anticommute_of_act_eq_neg (l := l) h e
  set T := S.tq l x
  set y := (up (S.ρ l) g).val
  have q := sqQ (l := l) hx
  have t1 : (T * y * T).trace = (b : Ql l) * y.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, q, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
  have t2 : (T * y * T).trace = -((b : Ql l) * y.trace) := by
    rw [a, neg_mul, mul_assoc, q, mul_smul_comm, mul_one, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  have hb : (b : Ql l) ≠ 0 := by exact_mod_cast hx.1
  have : (2 * (b : Ql l)) * y.trace = 0 := by linear_combination t2 - t1
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hb)

theorem ind (h : S.Ok) {k : Fld} {x : S.E} {b : ℤ} (hx : S.IsTraceZeroSquareRoot x b) {β : Ql l} (hβ : β ^ 2 = b) {s : Rep 2 (Ql l)}
    (hs : S.IsEigenspaceAction (Gal k) x β s) (hq : EllipticTateModule.IsQuadraticExtensionFld ⊥ k) (hn : ∀ g, g ∉ Gal k → S.a g x = -x) :
    IsInd ⊥ k s (up (S.ρ l)) := by
  have h0 : β ≠ 0 := fun e => hx.1 (by simpa [e] using hβ.symm)
  obtain ⟨c, -, hc⟩ := hq.ne
  have two : ∀ g g', g ∉ Gal k → g' ∉ Gal k → g * g' ∈ Gal k := fun g g' => hq.two g (mem_bot g) g' (mem_bot g')
  have hci : c⁻¹ ∉ Gal k := fun e => hc (by simpa using (Gal k).inv_mem e)
  have out : ∀ g ∈ Gal k, c⁻¹ * g ∉ Gal k := fun g hg e => hci (by simpa using (Gal k).mul_mem e ((Gal k).inv_mem hg))
  refine ⟨2, ![1, c], fun _ => mem_bot _, fun g _ => ?_, fun g _ => ?_⟩
  · by_cases hg : g ∈ Gal k
    · refine ⟨0, by simpa using hg, fun i hi => ?_⟩
      fin_cases i
      · rfl
      · exact absurd hi (out g hg)
    · refine ⟨1, two _ _ hci hg, fun i hi => ?_⟩
      fin_cases i
      · exact absurd (by simpa using hi) hg
      · rfl
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, one_mul, mul_one]
    by_cases hg : g ∈ Gal k
    · have hm : c⁻¹ * g * c ∈ Gal k := two _ _ (out g hg) hc
      rw [if_pos hg]
      simp only [hm, ↓reduceIte]
      obtain ⟨j, hj, hT, hρ⟩ := hs
      have hu := up_hom (l := l) (h.hom l)
      have ja : S.tq l x * (up (S.ρ l) c).val = -((up (S.ρ l) c).val * S.tq l x) := endomorphismMatrix_anticommute_of_act_eq_neg h (hn c hc)
      refine (blk _ β h0 j ((up (S.ρ l) c).val * j) hj ?_ hT ?_ _ _ _ (hρ g hg) ?_).2
      · exact fun u v e => hj (Matrix.mulVec_injective_of_isUnit (up (S.ρ l) c).isUnit
          (by simpa [Matrix.mulVec_mulVec] using e))
      · rw [← Matrix.mul_assoc, ja, Matrix.neg_mul, Matrix.mul_assoc, hT, Matrix.mul_smul, neg_smul]
      · rw [← Matrix.mul_assoc, ← Units.val_mul, ← hu g trivial c trivial, Matrix.mul_assoc, ← hρ _ hm,
          ← Matrix.mul_assoc, ← Units.val_mul, ← hu c trivial _ trivial]
        congr 3
        group
    · have hm : c⁻¹ * g * c ∉ Gal k := fun e => hc (by
        have := (Gal k).mul_mem ((Gal k).inv_mem (two _ _ hci hg)) e
        simpa [mul_assoc] using this)
      rw [if_neg hg]
      simp only [hm, ↓reduceIte]
      rw [tr0 h hx (hn g hg), add_zero]

end EigenPiecesOfSystem

theorem endomorphismActionPieces_holds : T.EndomorphismActionPieces := fun _ h => ⟨EigenPiecesOfSystem.act_all h.toOk, fun _ _ _ _ _ hx hk =>
  ⟨fun _ hβ => ⟨EigenPiecesOfSystem.exists_eigenpiece_of_sq h.toOk hx hk hβ, fun _ _ hs hs' => ⟨EigenPiecesOfSystem.rp h hs, fun _ hg => EigenPiecesOfSystem.exists_charpoly_factor_trace_eq hx hβ hs hs' hg,
    fun hq hn => EigenPiecesOfSystem.ind h.toOk hx hβ hs hq hn⟩⟩,
   fun _ hβ => ⟨EigenPiecesOfSystem.exists_integral_piece h.toOk hx hk hβ, fun _ hs => EigenPiecesOfSystem.piece_of_integral_piece hs⟩⟩⟩

end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule.CMCurveGaloisSide (gal_le)
open scoped Classical Matrix Topology
noncomputable section
namespace AbelianSurfaceModularity.IsIntegralPureCoefficients.CliffordStepRestriction
variable {l : ℕ} [Fact l.Prime]

lemma isContinuousFinitelyRamified_of_le {n : ℕ} {k k' : Fld} {r : Rep n (Ql l)} (h : k ≤ k') (hr : IsContinuousFinitelyRamified k r) : IsContinuousFinitelyRamified k' r := by
  have hg : Gal k' ≤ Gal k := gal_le.2 h
  obtain ⟨B, hB⟩ := hr.fin
  exact ⟨fun a ha b hb => hr.hom a (hg ha) b (hg hb), hr.cont.mono hg,
    B, fun P hP ho g hgg => hB P hP ho g ⟨hgg.1, hg hgg.2⟩⟩

lemma irr_mono {m : ℕ} {H H' : Subgroup G} {r : Rep m (Ql l)} (h : H' ≤ H) (hi : Irr H' r) : Irr H r :=
  fun V hV => hi V fun g hg => hV g (h hg)

def ch (r : Rep 1 (Ql l)) (g : G) : (Ql l)ˣ := Matrix.GeneralLinearGroup.det (r g)

lemma rankOneCharacter_val (r : Rep 1 (Ql l)) (g : G) : (ch r g : Ql l) = (r g).val 0 0 := by
  simp [ch, Matrix.GeneralLinearGroup.val_det_apply]

lemma charpoly_eq_X_sub_C_ch (r : Rep 1 (Ql l)) (g : G) : (r g).val.charpoly = X - C (ch r g : Ql l) := by
  rw [rankOneCharacter_val, Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply]
  simp

lemma isHom_ch_and_continuousOn {k : Fld} {r : Rep 1 (Ql l)} (hr : IsContinuousFinitelyRamified k r) :
    IsHom (Gal k) (ch r) ∧ ContinuousOn (fun g => (ch r g : Ql l)) (Gal k) := by
  refine ⟨fun a ha b hb => by simp [ch, hr.hom a ha b hb], ?_⟩
  simp only [rankOneCharacter_val]
  exact ((continuous_id.matrix_elem 0 0).comp_continuousOn hr.cont)

lemma red {k : Fld} (hJ : T.JordanHolderCharpoly) {r : Rep 2 (Ql l)} (hr : IsContinuousFinitelyRamified k r) (hi : ¬ Irr (Gal k) r) :
    ∃ a b : G → (Ql l)ˣ, (IsHom (Gal k) a ∧ ContinuousOn (fun g => (a g : Ql l)) (Gal k)) ∧
      (IsHom (Gal k) b ∧ ContinuousOn (fun g => (b g : Ql l)) (Gal k)) ∧
      ∀ g ∈ Gal k, (r g).val.charpoly = (X - C (a g : Ql l)) * (X - C (b g : Ql l)) := by
  rcases hJ l 2 k r hr two_pos with h | ⟨n₁, n₂, r₁, r₂, p₁, p₂, e, h₁, h₂, hc, -⟩
  · exact absurd h hi
  obtain rfl : n₁ = 1 := by omega
  obtain rfl : n₂ = 1 := by omega
  exact ⟨ch r₁, ch r₂, isHom_ch_and_continuousOn h₁, isHom_ch_and_continuousOn h₂, fun g hg => by rw [hc g hg, charpoly_eq_X_sub_C_ch, charpoly_eq_X_sub_C_ch]⟩

lemma nc (k : Fld) [FiniteDimensional ℚ k] : ∃ N : Fld, FiniteDimensional ℚ N ∧ k ≤ N ∧ (Gal N).Normal :=
  ⟨IntermediateField.normalClosure ℚ k Qb, inferInstance, IntermediateField.le_normalClosure k,
    (InfiniteGalois.normal_iff_isGalois _).2 inferInstance⟩

lemma eps_one : eps l (1 : G) = 1 := by
  have : (1 : G).toRingEquiv = 1 := rfl
  simp [eps, this]

lemma core {N : Fld} (fN : FiniteDimensional ℚ N) {s : Rep 2 (Ql l)} (hs : IsContinuousFinitelyRamified N s)
    (hI : ∀ N' : Fld, FiniteDimensional ℚ N' → N ≤ N' → Irr (Gal N') s) :
    Submodule.span (Ql l) ((fun g => (s g).val) '' Gal N) = ⊤ ∧
    ((∀ h ∈ Gal N, (s h).val.det ^ 2 = eps l h ^ 2) → ∀ m : SquareMatrix₄ 2 (Ql l),
      (∀ h ∈ Gal N, (s h).val.det = eps l h → (m * (s h).val).trace = 0) → m = 0) := by
  refine ⟨burnside two_pos hs.hom (hI N fN le_rfl), fun hd m hm => ?_⟩
  have o : (Gal N : Set G) ∈ 𝓝 (1 : G) :=
    (IntermediateField.fixingSubgroup_isOpen N).mem_nhds (one_mem _)
  have c : ContinuousAt (fun g => (s g).val.det + eps l g) 1 :=
    ((continuous_id.matrix_det.comp_continuousOn hs.cont).add
      WeilDeligneTheory.eps_cont.continuousOn).continuousAt o
  have s1 : s 1 = 1 := by
    have := hs.hom 1 (one_mem _) 1 (one_mem _)
    simpa using this
  have ne : (s 1).val.det + eps l 1 ≠ 0 := by
    rw [s1, eps_one]; norm_num
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (c.eventually_ne ne)
  have fM : FiniteDimensional ℚ ↥(N ⊔ E) := inferInstance
  have hsp := burnside two_pos (isContinuousFinitelyRamified_of_le le_sup_left hs).hom (hI _ fM le_sup_left)
  have hk : ∀ x ∈ Submodule.span (Ql l) ((fun g => (s g).val) '' Gal (N ⊔ E)), (m * x).trace = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, hh, rfl⟩ := hx
      rw [CharactersWithLocalConditions.Gal_sup] at hh
      have hn : (s h).val.det + eps l h ≠ 0 := hE hh.2
      have hz : ((s h).val.det - eps l h) * ((s h).val.det + eps l h) = 0 := by
        linear_combination hd h hh.1
      exact hm h hh.1 (sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_right hn))
    | zero => simp
    | add x y _ _ a b => rw [mul_add, Matrix.trace_add, a, b, add_zero]
    | smul c x _ a => rw [Matrix.mul_smul, Matrix.trace_smul, a, smul_zero]
  ext i j
  have := hk (Matrix.single j i 1) (by rw [hsp]; trivial)
  simp only [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Matrix.diag, Fin.sum_univ_two] at this
  fin_cases i <;> fin_cases j <;> simpa using this

end AbelianSurfaceModularity.IsIntegralPureCoefficients.CliffordStepRestriction
namespace AbelianSurfaceModularity.IsIntegralPureCoefficients
open CliffordStepRestriction
theorem gal (hP : T.EndomorphismActionPieces) (hJ : T.JordanHolderCharpoly) : GaloisNonPotentiallyAbelianStructure := by
  intro S l _ u b hS hu hpa
  obtain ⟨-, hp⟩ := hP S hS
  obtain ⟨k0, f0, h0⟩ := hS.opn u
  obtain ⟨N, fN, kN, nN⟩ := nc k0
  have hu0 : ∀ g ∈ Gal N, S.a g u = u := fun g hg => h0 g (gal_le.2 kN hg)
  obtain ⟨β, hβ⟩ : ∃ β : Ql l, β ^ 2 = b := IsAlgClosed.exists_pow_nat_eq (b : Ql l) two_pos
  have hβ' : (-β) ^ 2 = b := by rw [neg_sq, hβ]
  obtain ⟨A, -⟩ := hp l N u b hu hu0
  obtain ⟨⟨s, ps⟩, B⟩ := A β hβ
  obtain ⟨⟨s', ps'⟩, B'⟩ := A (-β) hβ'
  have ps2 : S.IsEigenspaceAction (Gal N) u (- -β) s := by rwa [neg_neg]
  obtain ⟨rs, cs, -⟩ := B s s' ps ps'
  obtain ⟨rs', -, -⟩ := B' s' s ps' ps2
  by_cases h1 : ∀ N' : Fld, FiniteDimensional ℚ N' → N ≤ N' → Irr (Gal N') s
  · obtain ⟨c1, c2⟩ := core fN rs h1
    exact ⟨N, β, s, s', nN, WeilDeligneTheory.gal_fi fN, hu0, hβ, ps, ps', c1, c2⟩
  by_cases h2 : ∀ N' : Fld, FiniteDimensional ℚ N' → N ≤ N' → Irr (Gal N') s'
  · obtain ⟨c1, c2⟩ := core fN rs' h2
    exact ⟨N, -β, s', s, nN, WeilDeligneTheory.gal_fi fN, hu0, hβ', ps', ps2, c1, c2⟩
  exfalso
  push Not at h1 h2
  obtain ⟨N1, f1, l1, i1⟩ := h1
  obtain ⟨N2, f2, l2, i2⟩ := h2
  obtain ⟨a1, a2, ha1, ha2, e⟩ := red hJ (k := N1 ⊔ N2) (isContinuousFinitelyRamified_of_le (l1.trans le_sup_left) rs)
    fun h => i1 (irr_mono (gal_le.2 le_sup_left) h)
  obtain ⟨b1, b2, hb1, hb2, e'⟩ := red hJ (k := N1 ⊔ N2) (isContinuousFinitelyRamified_of_le (l2.trans le_sup_right) rs')
    fun h => i2 (irr_mono (gal_le.2 le_sup_right) h)
  refine hpa ⟨N1 ⊔ N2, ![a1, a2, b1, b2], bot_le, inferInstance, ?_, fun g hg => ?_⟩
  · intro i
    fin_cases i
    exacts [ha1, ha2, hb1, hb2]
  · have hg' : g ∈ Gal N := gal_le.2 (l1.trans le_sup_left) hg
    rw [(cs g hg').1, e g hg, e' g hg, Fin.prod_univ_four]
    simp [mul_assoc]
end AbelianSurfaceModularity.IsIntegralPureCoefficients
end
end
