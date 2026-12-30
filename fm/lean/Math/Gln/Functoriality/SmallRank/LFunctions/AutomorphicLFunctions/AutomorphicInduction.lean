import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquarePoles
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.SymmetricSquarePoles
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
theorem eq_of_restrictRealToComplex_eq {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {a : ℤ} {l : ℕ} (hl : 0 < l) (ha : a = l ∨ a = -l)
    (h : restrictRealParameterToComplex φ = {(-2 * a, 0)} + {(-2 * -a, 0)}) : φ = {(.inr (⟨2 * (l - 1) + 2, by omega⟩, 0), 0)} := by
  have k : ∀ b ∈ φ, b = (.inr (⟨2 * (l - 1) + 2, by omega⟩, 0), 0) := by
    rintro ⟨c | ⟨⟨k, hk⟩, t⟩, x⟩ hb
    · have : ((0 : ℤ), (x : ℂ) + c.2 * Complex.I) ∈ restrictRealParameterToComplex φ := Multiset.mem_bind.2 ⟨_, hb, by simp⟩
      simp only [h, Multiset.mem_add, Multiset.mem_singleton, Prod.mk.injEq] at this
      omega
    · have : ((k : ℤ), (x : ℂ) + t * Complex.I) ∈ restrictRealParameterToComplex φ := Multiset.mem_bind.2 ⟨_, hb, by simp⟩
      simp only [h, Multiset.mem_add, Multiset.mem_singleton, Prod.mk.injEq] at this
      obtain rfl : k = 2 * (l - 1) + 2 := by omega
      have e : (x : ℂ) + t * Complex.I = 0 := this.elim (·.2) (·.2)
      obtain rfl : x = 0 := by simpa using congrArg Complex.re e
      obtain rfl : t = 0 := by simpa using congrArg Complex.im e
      rfl
  rw [Multiset.eq_replicate_card.2 k] at h ⊢
  have := congrArg Multiset.card h
  simp [restrictRealParameterToComplex, Multiset.card_bind] at this
  rw [show φ.card = 1 by omega]; rfl
theorem inert {T : Multiset ℂ} (r : Rot 2 T) (h : T.map (· ^ 2) = {1} + {1}) :
    T.map (·⁻¹) = T ∧ T.prod = -1 := by
  have k : ∀ a ∈ T, a ^ 2 = 1 := fun a ha => by
    have := Multiset.mem_map_of_mem (· ^ 2) ha
    rwa [h, Multiset.mem_add, or_self, Multiset.mem_singleton] at this
  refine ⟨Q.inv one_pos (.inl k), ?_⟩
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 (by simpa using congrArg Multiset.card h)
  have a2 := k a (by simp)
  have : a * -1 ∈ ({a, b} : Multiset ℂ) := r (-1) (by simp) ▸ Multiset.mem_map_of_mem _ (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
  rcases this with e | rfl
  · obtain rfl : a = 0 := by linear_combination -e / 2
    simp at a2
  · simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
    linear_combination -a2
variable [Fact CharCusp] (W : WeilGroupTheorems) (B : Bas) (G' : GlobalGLTheorems) (Ki : GaloisRepresentationFacts)
include W B G' Ki
theorem ai2 (cm : T.HeckeCM) {F E₀ : Fld} [NumberField F] [NumberField ↥(F ⊔ E₀)] [IsCMField ↥(F ⊔ E₀)]
    (hF : TR F) (hE : ImaginaryQuadratic E₀) {s η}
    (C : CycExt F (F ⊔ E₀) 2 s (IsCMField.complexConj ↥(F ⊔ E₀)).toRingEquiv η) {χ} (aχ : IsArt χ η)
    (e : ∀ g, χ g = if (g : G) ∈ Gal E₀ then 1 else -1) (l : InfinitePlace F → ℕ) (hl : ∀ w, 0 < l w) :
    ∃ π : Cusp F (Fin (1 * 2)), π.dual = π ∧ (ForAlmostAllPrimes₂ fun P => st η.cusp P = {(st π P).prod}) ∧
      ∀ w : RP F, π.parR w = {(.inr (⟨2 * (l w.1 - 1) + 2, by omega⟩, 0), 0)} := by
  obtain ⟨fE, -, _, cx, ⟨c, hc⟩, h2, -, hcc⟩ := Ki.cmf F E₀ hF hE
  obtain ⟨c1, c2, c3⟩ := cx c hc
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left c3
  have C' : CycExt F (F ⊔ E₀) 2 c (IsCMField.complexConj ↥(F ⊔ E₀)).toRingEquiv η := by
    obtain ⟨ξ, x1, -⟩ := C.hom
    exact ⟨C.le, c1, hcc c c1 c2, ⟨ξ, x1, (by decide : ∀ x : Multiplicative (ZMod 2), x ≠ 1 →
      x = Multiplicative.ofAdd 1) _ fun h => c2 (mem_Gal_sup.1 ((x1 _).1 h)).2⟩, C.eta⟩
  let a : (↥(F ⊔ E₀) →+* ℂ) → ℤ := fun τ => if τ = (InfinitePlace.mk τ).embedding then
    l ((InfinitePlace.mk τ).comap (incl C.le)) else -l ((InfinitePlace.mk τ).comap (incl C.le))
  have ha : ∀ τ, a ((starRingEnd ℂ).comp τ) = -a τ := fun τ => by
    have n : ComplexEmbedding.conjugate τ ≠ τ := IsTotallyComplex.complexEmbedding_not_isReal τ
    show a (ComplexEmbedding.conjugate τ) = _
    simp only [a, InfinitePlace.mk_conjugate_eq]
    rcases InfinitePlace.embedding_mk_eq τ with h | h <;> rw [h]
    · rw [if_neg n, if_pos rfl]
    · rw [if_pos rfl, if_neg n.symm, neg_neg]
  have pm : ∀ τ, a τ = l (.mk (τ.comp (incl C.le))) ∨ a τ = -l (.mk (τ.comp (incl C.le))) := fun τ => by
    simp only [a]; split_ifs
    exacts [.inl rfl, .inr rfl]
  obtain ⟨ψ, -, ⟨-, rc⟩, -, pE, sp⟩ := cm _ fE a ha
  obtain ⟨π, S, tw⟩ := (G'.ac _ _ _ _ _ _ C' Nat.prime_two).2.2 1 ψ.cusp one_pos fun h => by
    obtain ⟨τ⟩ : Nonempty (↥(F ⊔ E₀) →+* ℂ) := inferInstance
    have := ((Ki.wtOps _ 1 ψ.cusp).1 τ).2.2.1
    rw [← rc, h, pE, Multiset.map_singleton, Multiset.singleton_inj] at this
    have := congrArg Prod.fst this
    have := pm τ
    have := hl (.mk (τ.comp (incl C.le)))
    simp only at *; omega
  have cj := (Ki.satOps 1 _ fE ψ.cusp).2.2.1 c (IsCMField.complexConj _).toRingEquiv (hcc c c1 c2)
  rw [rc] at cj
  have key : ForAlmostAllPrimes₂ fun P => (st π P).map (·⁻¹) = st π P ∧ st η.cusp P = {(st π P).prod} := by
    refine ((((((automorphicInduction_satake W B G' Nat.prime_two C' S tw).and cj).and (st_dual B G' ψ.cusp)).and
      (ae_card B G' ψ.cusp)).and (sp c hc)).and (st_char B G' η)).mono
      fun P hP ⟨⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ => ?_
    rw [sat_st B G' _ hP, sat_st B G' _ (max_smul c hP), h4] at h3
    rw [sat_st B G' _ hP] at h6
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 h5.1
    have z0 : z ≠ 0 := fun c => h5.2 (by simp [hz, c])
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, inv_one, one_smul, pow_one,
      ci, ← h3, hz, Multiset.map_singleton] at h1
    have m := (weil.le (ptk F P hP)).2 (weil.phi _).1
    rw [h7 hP, artinCharacter_local_reciprocity W (cont_of (N := F ⊔ E₀) fun g hg => by rw [e, if_pos (mem_Gal_sup.1 hg).2]) aχ, e]
    show _ ∧ ({((if Phi F P ∈ Gal E₀ then 1 else -1 : ℂˣ) : ℂ)} : Multiset ℂ) = _
    rcases h1 with h | h
    · rw [h.2, if_pos (mem_Gal_sup.1 h.1).2]
      simp [z0]; exact Multiset.cons_swap _ _ 0
    · have n : Phi F P ∉ Gal E₀ := fun x => h.1 (mem_Gal_sup.2 ⟨m.2, x⟩)
      have := h6 ⟨c * Phi F P, mem_Gal_sup.2 ⟨mul_mem c1 m.2, h2 _ c1 _ m.2 c2 n⟩, by
        rw [mul_smul, show Phi F P • P = P from mem_Dec.1 m.1]⟩
      obtain rfl : z = 1 := Multiset.singleton_inj.1 (hz.symm.trans this)
      have := inert h.2.1 (by simpa using h.2.2)
      rw [if_neg n, this.1, this.2]; simp
  refine ⟨π, sd_of B G' (key.mono fun _ _ h => h.1), key.mono fun _ _ h => h.2, fun w => ?_⟩
  obtain ⟨j, hj⟩ := exists_ext F w.1.embedding
  have h := S.2.1 (j.comp (algebraMap _ Qb))
  have p := pm (j.comp (algebraMap _ Qb))
  rw [show (j.comp (algebraMap ↥(F ⊔ E₀) Qb)).comp (incl C.le) = w.1.embedding from hj] at h p
  rw [InfinitePlace.mk_embedding] at p
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_one, show RingHom.comp _ (RingEquiv.toRingHom
    (IsCMField.complexConj ↥(F ⊔ E₀)).toRingEquiv) = (starRingEnd ℂ).comp _ from RingHom.ext fun x =>
      IsCMField.complexEmbedding_complexConj _ _ x, pE, pE, ha, Cusp.parameterAtEmbedding,
      dif_pos (by rw [InfinitePlace.mk_embedding]; exact w.2)] at h
  simp only [InfinitePlace.mk_embedding] at h
  exact eq_of_restrictRealToComplex_eq (hl _) p h
theorem l13 (art : T.ArtinFiniteOrderGaloisToHeckeCharacter) (cyc : T.CycOf) (cm : T.HeckeCM) {X : GaloisHodgeTateData} (A : SymmetricPowerDeduction.AutFacts (world X))
    (L : SymmetricPowerDeduction.LocalFacts (world X)) : T.ExistsIsobaricSumOfInduced := fun K n lam _ reg => by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-(1 : ℕ) : Qb) two_pos
  have hE : ImaginaryQuadratic _ := ⟨1, δ, one_pos, hδ, rfl⟩
  have hF : TR K.K := ⟨K.fd, K.tr⟩
  obtain ⟨_, _, _, -⟩ := Ki.cmf _ _ hF hE
  obtain ⟨s, η, χ, -, C, aχ, e, -, η2, re⟩ := quad Ki art cyc hF hE
  choose π sd pr pR using fun i => ai2 W B G' Ki cm hF hE C aχ e (fun w => lam w i) fun w => (reg w).2 i
  have p2 : ∀ (i : ℕ) x, (η.pow i).χ x ^ 2 = 1 := fun i x => by
    show (η.χ x ^ (i : ℤ)) ^ 2 = 1
    rw [zpow_natCast, pow_right_comm, η2, one_pow]
  let ε : ℕ → UC K.K := fun i => ⟨⟨1, (η.pow i).cusp⟩, one_pos, unit_of_cc (Cusp.IsChar.isCentralCharacter_of_isChar rfl) (p2 i)⟩
  let τ : Fin n → UC K.K := fun i => ⟨⟨_, π i⟩, by simp,
    (π i).exists_cc.elim fun _ h => unit_of_cc h (cc_sq h (sd i))⟩
  have εR : ∀ i w, (ε i).par (.inr w) = {(.inl (decide (Odd i), 0), 0)} := fun i w =>
    Hecke.parR_cusp B.locInf _ _ _ 0 0 fun y => by
      have pos : ∀ y : ℝˣ, 0 < (y : ℝ) → η.re ⟨w, K.tr.isReal w⟩ y = 1 := fun y h => by
        rw [show y = Units.mk0 _ (Real.sqrt_pos.2 h).ne' ^ 2 from Units.ext (by simp [h.le]), map_pow]
        exact η2 _
      show ((η.re _ y ^ (i : ℤ) : ℂˣ) : ℂ) = _
      rcases y.ne_zero.lt_or_gt with h | h
      · rw [show y = -1 * -y by simp, map_mul, re, pos _ (by simpa using h), mul_one]
        rcases i.even_or_odd with o | o <;> simp [chR, sign_neg h, o, Nat.not_odd_iff_even.2, o.neg_one_pow]
      · simp [pos y h, chR, sign_pos h]
  have εs : ∀ i, ∀ᶠ v in cofinite, ∀ j, sat ((ε i).par (.inl v)) = {(sat ((τ j).par (.inl v))).prod ^ i} ∧
      (sat ((τ j).par (.inl v))).prod ^ 2 = 1 ∧ (sat ((τ j).par (.inl v))).card = 2 := fun i => by
    refine eventually_all.2 fun j => ?_
    filter_upwards [GaloisRepresentationBasics.ae_cof ((((pr j).and (st_char B G' η)).and (st_char B G' (η.pow i))).and
      (ae_card B G' (π j)))] with v h
    have hP := (ptV K.K v).max
    have := Multiset.singleton_inj.1 (h.1.1.1.symm.trans (h.1.1.2 hP))
    rw [show sat ((ε i).par (.inl v)) = _ from st_pt _ v, show sat ((τ j).par (.inl v)) = _ from st_pt _ v,
      h.1.2 hP, this, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, η2]
    exact ⟨congrArg (fun u : ℂˣ => {(u : ℂ)}) (zpow_natCast _ _), rfl, h.2.1⟩
  obtain ⟨w₀⟩ : Nonempty (SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K) := inferInstance
  have τR : ∀ i w, (τ i).par (.inr w) = _ := fun i w => pR i ⟨w, K.tr.isReal w⟩
  refine ⟨ε n ::ₘ Finset.univ.val.map τ, ⟨Multiset.nodup_cons.2 ⟨fun h => ?_,
    Finset.univ.nodup.map fun i j h => ?_⟩, by simp [ε, τ, Function.comp_def]; ring, fun ρ h => ?_, ?_⟩, fun w => ?_⟩
  · obtain ⟨i, -, h⟩ := Multiset.mem_map.1 h
    exact absurd (congrArg (·.1.1) h) (by simp [ε, τ])
  · have := (τR i w₀).symm.trans ((congrArg (·.par (.inr w₀)) h).trans (τR j w₀))
    simp only [Multiset.singleton_inj, Prod.mk.injEq, Sum.inr.injEq, and_true] at this
    have := congrArg PNat.val this
    have := (reg w₀).2 i
    have := (reg w₀).2 j
    exact (reg w₀).1.injective (by simp only [PNat.mk_coe] at *; omega)
  · rcases Multiset.mem_cons.1 h with rfl | h
    · refine ⟨UC.ext' ((ε n).dual_val.trans (congrArg _ (sd_of B G' ((st_quad B G' (p2 n)).mono
        fun _ _ h => Q.inv one_pos (.inl h))))), pole_one A L _ ?_⟩
      filter_upwards [εs n] with v h
      obtain ⟨a, b, -⟩ := h ⟨0, ‹_›⟩
      exact ⟨_, by rw [pow_right_comm, b, one_pow], a⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
    have sd' : (τ i).dual = τ i := UC.ext' ((τ i).dual_val.trans (congrArg _ (sd i)))
    refine ⟨sd', pole A L G'.sym2 _ (by simp [τ]) sd' (r := 1) ?_ (away_inv A L (η := ε 1) fun h => ?_)⟩
    · filter_upwards [εs 1] with v h k
      obtain ⟨a, b, h2⟩ := Multiset.card_eq_two.1 (h i).2.2
      rw [trSym, SymmetricPowerDeduction.AutomorphicData.tr, show sat ((world X).par (ε 1) (.inl v)) = _ from (h i).1, h2]
      simp [DirichletSeriesPositivity.trPow, mul_pow, pow_mul']; ring
    · have := (εR 1 w₀).symm.trans ((congrArg (UC.par · (.inr w₀)) h).trans (one_parR B _))
      simp only [Multiset.singleton_inj, Prod.mk.injEq] at this
      simpa using Sum.inl.inj this.1
  · filter_upwards [εs n, εs 1] with v h h1
    obtain ⟨a, b, -⟩ := h ⟨0, ‹_›⟩
    have k : ∀ j, (sat ((τ j).par (.inl v))).prod = (sat ((τ ⟨0, ‹_›⟩).par (.inl v))).prod := fun j => by
      simpa using (h1 j).1.symm.trans (h1 ⟨0, ‹_›⟩).1
    rw [Sp.parI, Multiset.cons_bind, sat_add, Multiset.prod_add, a, sat.eq_1 (Multiset.bind _ _),
      Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]
    refine (congrArg (_ * Multiset.prod ·) (Multiset.map_congr rfl fun j _ => k j)).trans ?_
    simpa [← pow_two] using (by rw [pow_right_comm, b, one_pow] : (_ ^ n) ^ 2 = (1 : ℂ))
  · rw [Sp.parI, Multiset.cons_bind, εR, Multiset.bind_map, Sp.discreteSeriesSumParameter, Multiset.singleton_add]
    simp only [τR, Multiset.bind_singleton]
end AutomorphicRepresentationsGL.SymmetricSquarePoles
