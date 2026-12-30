import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.StableLineStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticExtensionPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.FiniteLevelRankTwo
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.TateModuleSaturatedLine
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.HeckeCharacterOnInertia
open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R AutomorphicRepresentationsGL
variable {l : ℕ} [Fact l.Prime] {k' : Type} [Field k'] [NumberField k']

theorem ex_d (j j₂ : Qb →+* Ql l) : ∃ d : G, ∀ x, j₂ x = j (d x) := by
  let := j.toAlgebra
  have : IsScalarTower ℚ Qb (Ql l) := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let φ : Qb →ₐ[ℚ] Ql l := j₂.toRatAlgHom
  let d' : Qb →ₐ[ℚ] Qb := φ.restrictNormal Qb
  have hb : Function.Bijective d' := Algebra.IsAlgebraic.algHom_bijective d'
  refine ⟨AlgEquiv.ofBijective d' hb, fun x => ?_⟩
  exact (AlgHom.restrictNormal_commutes φ Qb x).symm

theorem ex_ext {k : Fld} (σ : k →+* Ql l) : ∃ j : Qb →+* Ql l, ∀ a : k, j a = σ a := by
  let := σ.toAlgebra
  exact ⟨(IsAlgClosed.lift : Qb →ₐ[k] Ql l), fun a => (IsAlgClosed.lift : Qb →ₐ[k] Ql l).commutes a⟩

theorem emb_uniq {k : Fld} [NumberField k] {P : Ideal Zb} (hP : P.IsMaximal) (hD : Dec P ≤ Gal k) {j : Qb →+* Ql l}
    (hj : PadicHodge.Ind j P) {σ : k →+* Ql l} {v : HeightOneSpectrum (𝓞 k)} (hov : P.under (𝓞 k) = v.asIdeal)
    {c : FinitePlaceCompletion v →+* Ql l} (h : ExtendsEmbeddingToCompletion σ c) (a : k) : σ a = j a := by
  obtain ⟨j₂, h₂⟩ := ex_ext σ
  obtain ⟨d, hd⟩ := ex_d j j₂
  have hQ : (d⁻¹ • P).IsMaximal := smul_max hP _
  have hI : ∀ x : Zb, x ∈ d⁻¹ • P ↔ ‖j₂ x‖ < 1 := fun x => by
    rw [Ideal.mem_inv_pointwise_smul_iff, hj (d • x), hd]
    rfl
  have hu : (d⁻¹ • P).under (𝓞 k) = P.under (𝓞 k) := by
    have hm : (P.under (𝓞 k)).IsMaximal := hov ▸ v.isMaximal
    refine (hm.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) fun a ha => ?_).symm
    rw [hov] at ha
    have t := ExtendsEmbeddingToCompletion.lt h ha
    rw [← h₂] at t
    exact (hI _).2 t
  obtain ⟨g, hg, e⟩ := trans_primes k P (d⁻¹ • P) hu.symm
  have hdg : d * g ∈ Dec P := by
    show (d * g) • P = P
    rw [mul_smul, ← e, smul_inv_smul]
  have hdk : d ∈ Gal k := by
    have := hD hdg
    simpa using (Gal k).mul_mem this ((Gal k).inv_mem hg)
  rw [← h₂, hd]
  congr 1
  exact hdk ⟨a, a.2⟩

theorem abs_unit (e : ℂ) {v : AdelicSymplecticBasics.Pl k'} {b : (AdelicSymplecticBasics.Fv k' v)ˣ} (hx : ‖(b : AdelicSymplecticBasics.Fv k' v)‖ = 1) :
    (Hecke.abs k' e).loc v b = 1 := by
  rw [Hecke.loc_apply]
  apply Units.ext
  simp [Hecke.abs, Hecke.mk', AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, hx]

theorem localEmbedding_localIdele_eq_one_of_ne {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {P : Ideal Zb} (hP : P.IsMaximal) (hD : Dec P ≤ Gal k)
    {j : Qb →+* Ql l} (hj : PadicHodge.Ind j P) {v : HeightOneSpectrum (𝓞 k)} (hov : P.under (𝓞 k) = v.asIdeal) (b : (FinitePlaceCompletion v)ˣ)
    {τ : k →+* ℂ} (hτ : τ ≠ ι.toRingHom.comp (j.comp (algebraMap k Qb))) :
    (lAt (ι.symm.toRingHom.comp τ) (localIdeleEmbedding₂ v b) : Ql l) = 1 := by
  obtain ⟨v', c, e⟩ := exists_ellAdicCharacterLocal (ι.symm.toRingHom.comp τ)
  rw [show (localIdeleEmbedding₂ v b : IdeleGroup₃ k) = atF v b from R.eq_of_isLocalIdeleAtFinitePlace (isConcentratedAt_localIdeleInclusion v _) (R.localIdele_spec v _), e.lAt]
  by_cases hv' : v' = v
  · subst hv'
    refine absurd (RingHom.ext fun a => ?_) hτ
    have := emb_uniq hP hD hj hov e a
    simpa using congrArg ι this
  · rw [(localIdele_spec _ _).ne hv', Units.val_one, map_one]

theorem character_inertia_eq_cyclotomic_zpow {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {η : Hecke k} {a : (k →+* ℂ) → ℤ} {ν : G → (Ol l)ˣ}
    (hν : LocalCoefficients.IsRChar ι η a ν) {P : Ideal Zb} (hP : P.IsMaximal) (hD : Dec P ≤ Gal k)
    (hu : η.Unr (ptk k P hP).v) {j : Qb →+* Ql l} (hj : PadicHodge.Ind j P) {g : G} (hg : g ∈ Ine P) :
    ((ν g : Ol l) : Ql l) = eps l g ^ (-a (ι.toRingHom.comp (j.comp (algebraMap k Qb)))) := by
  let x := ptk k P hP
  have hgI : g ∈ LocalInertiaGroup k P := ⟨hg, hD (Ine_le_Dec P hg)⟩
  let w : x.W := ⟨g, localInertiaGroup_le_weilGroup hgI⟩
  have hv : Valued.v (weilReciprocityMap x w : x.K) = 1 := by
    rw [rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity x w, show deg x.k x.P (w : G) = 0 from deg_eq_zero_of_mem_localInertiaGroup hgI]
    rfl
  have hn : ‖(weilReciprocityMap x w : x.K)‖ = 1 := by
    rw [SymplecticTransfer.norm_of_val x.v (rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity x w), show deg x.k x.P (w : G) = 0 from deg_eq_zero_of_mem_localInertiaGroup hgI]
    simp
  set τ₀ := ι.toRingHom.comp (j.comp (algebraMap k Qb)) with hτ₀
  have sing : ∀ τ : k →+* ℂ, τ ≠ τ₀ → (lAt (ι.symm.toRingHom.comp τ) (localIdeleEmbedding₂ x.v (weilReciprocityMap x w)) : Ql l) = 1 := fun τ hτ =>
    localEmbedding_localIdele_eq_one_of_ne hP hD hj x.ov _ hτ
  have pr : ∀ b : (k →+* ℂ) → ℤ, ∏ τ : k →+* ℂ, (lAt (ι.symm.toRingHom.comp τ) (localIdeleEmbedding₂ x.v (weilReciprocityMap x w)) : Ql l) ^ (-b τ) =
      (lAt (ι.symm.toRingHom.comp τ₀) (localIdeleEmbedding₂ x.v (weilReciprocityMap x w)) : Ql l) ^ (-b τ₀) := fun b =>
    Finset.prod_eq_single τ₀ (fun τ _ h => by rw [sing τ h, one_zpow]) (by simp)
  obtain ⟨ν₁, h₁⟩ := LocalCoefficients.rChar (Hecke.abs k ((1 : ℤ) : ℂ)) (fun _ => -(1 : ℤ)) (LocalCoefficients.Gal.alg_norm k 1) ι
  have e₁ := LocalCoefficients.Gal.rc_uniq h₁.rc (LocalCoefficients.Gal.rc_abs 1) g (hD (Ine_le_Dec P hg))
  have l₁ : ((ν₁ g : Ol l) : Ql l) = _ := h₁.loc P hP w
  have l₂ : ((ν g : Ol l) : Ql l) = _ := hν.loc P hP w
  have u₁ : (Hecke.abs k ((1 : ℤ) : ℂ)).loc _ (weilReciprocityMap (ptk k P hP) w) = 1 := abs_unit _ hn
  have u₂ : η.loc _ (weilReciprocityMap (ptk k P hP) w) = 1 := hu _ hn
  rw [u₁] at l₁
  rw [u₂] at l₂
  have p₁ := pr fun _ => -(1 : ℤ)
  have p₂ := pr a
  simp only [Units.val_one, map_one, one_mul] at l₁ l₂
  rw [l₂]
  refine p₂.trans ?_
  have : eps l g = (lAt (ι.symm.toRingHom.comp τ₀) (localIdeleEmbedding₂ x.v (weilReciprocityMap x w)) : Ql l) := by
    have e₂ := e₁.symm.trans (l₁.trans p₁)
    simpa using e₂
  rw [this]
end ModularityOverCMFields.HeckeCharacterOnInertia
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.HeckeCharacterOnInertia
open AutomorphicRepresentationsGL AdelicSymplecticBasics WeilDeligneTheory.F LocalCoefficients.BaseChangeRankOne ModularityOverCMFields.EllipticModularityTranslation
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem ext_chi [IsEmpty (RP K)] (hD : RamanujanSelberg.Dn) {W : WeierstrassCurve K} : TwoChars W →
    ∃ (χ : Hecke K) (k : CP K → ℤ), (∀ w, k w = 1 ∨ k w = -1) ∧ (∀ w (z : ℂˣ), ((χ.co w z : ℂˣ) : ℂ) = chC (k w) 0 z) ∧
      ∀ v, TotallyRealModularity.Good W v → χ.Unr v ∧ ∃ β : ℂ, be χ v * β = 1 ∧
        ((√(TotallyRealModularity.q v : ℝ) : ℝ) : ℂ) * (be χ v + β) = TotallyRealModularity.a W v := by
  rintro ⟨⟨n, pos, φ, cu⟩, f', hf, hf', hinf, hgd⟩
  dsimp only at hf
  subst hf
  obtain ⟨⟨⟨m, p⟩, hm, hU⟩, h1, hsat, hI, -, -⟩ := hD K ⟨1, pos, φ, cu⟩
  dsimp only at h1
  subst h1
  obtain ⟨χ, rfl⟩ := exists_hecke p
  have hu := (Hecke.unitary_iff χ).1 hU
  have hl : ∀ v, TotallyRealModularity.Good W v → χ.Unr v ∧ ∃ β : ℂ, be χ v * β = 1 ∧
      ((√(TotallyRealModularity.q v : ℝ) : ℝ) : ℂ) * (be χ v + β) = TotallyRealModularity.a W v := fun v hv => by
    obtain ⟨α, β, s1, -, ab, e⟩ := hgd v hv
    obtain ⟨h2, h3⟩ := hsat v _ s1
    obtain ⟨h4, h5⟩ := sat_loc χ v α h2 h3
    exact ⟨h4, β, by rw [be, h5, ab], by rw [be, h5]; exact e⟩
  choose k u hpar hchar using χ.exists_complexParam_cusp LocalHarmonicAnalysis.locAll.2.1
  have ha : ∀ w, u w = 0 ∧ (k w = 1 ∨ k w = -1) := fun w => by
    obtain ⟨s, t, i1, -, e⟩ := hinf (coE w)
    have hs : s = 1 / 2 ∨ s = -1 / 2 := by
      have : s ∈ ({s, t} : Multiset ℂ) := by simp
      rw [e] at this
      simpa using this
    exact par_one χ hu w _ _ s (hpar w) (hchar w) (hI _ _ i1) hs
  refine ⟨χ, k, fun w => (ha w).2, fun w z => ?_, hl⟩
  rw [hchar, (ha w).1]

def tr (χ : Hecke K) (σ : L ≃+* K) : Hecke L :=
  ⟨χ.χ.comp (ideleConjHom σ), χ.cont.comp (continuous_ideleConj σ), fun a => (congrArg χ.χ (ideleConj_principal σ a)).trans (χ.triv _)⟩

theorem tr_val (χ : Hecke K) (σ : L ≃+* K) (x) : (tr χ σ).χ x = χ.χ (cjI σ x) := rfl

theorem transportIdele_localIdele (σ : L ≃+* K) (w : Pl K) (b : (Fv L (plE σ w))ˣ) :
    cjI σ (localIdeleEmbedding₂ (plE σ w) b) = localIdeleEmbedding₂ w (Units.map (completionTransportEquiv σ w).toRingHom.toMonoidHom b) := by
  refine Prod.ext (Prod.ext rfl (funext fun w' => ?_)) (Units.ext (ext_ev fun w' => ?_))
  · exact map_one _
  · show completionTransportEquiv σ w' (ev _ (upd (plE σ w) 1 b.val)) = ev w' (upd w 1 _)
    by_cases e : w' = w
    · subst e
      rw [ev_update_self, ev_update_self]
      rfl
    · rw [ev_update_ne e, ev_update_ne (fun c => e ((plE σ).injective c))]
      exact map_one (completionTransportEquiv σ w')

theorem tr_loc (χ : Hecke K) (σ : L ≃+* K) (w : Pl K) (b : (Fv L (plE σ w))ˣ) :
    (tr χ σ).loc (plE σ w) b = χ.loc w (Units.map (completionTransportEquiv σ w).toRingHom.toMonoidHom b) := by
  rw [Hecke.loc_apply, Hecke.loc_apply, tr_val, transportIdele_localIdele]

theorem tr_unr {χ : Hecke K} (σ : L ≃+* K) {w : Pl K} (h : χ.Unr w) : (tr χ σ).Unr (plE σ w) := fun b hb => by
  rw [tr_loc]
  exact h _ ((norm_completionTransportEquiv w _).trans hb)

theorem transport_frobeniusValue_of_unramified {χ : Hecke K} (σ : L ≃+* K) {w : Pl K} (h : χ.Unr w) : be (tr χ σ) (plE σ w) = be χ w := by
  have q : SymplecticTransfer.qv w = SymplecticTransfer.qv (plE σ w) := (over_placeTransport σ w).residue_card_eq_of_over
  let u := Units.map (completionTransportEquiv σ w).toRingHom.toMonoidHom (SymplecticTransfer.unif (plE σ w))
  have n : ‖(u * (SymplecticTransfer.unif w)⁻¹ : (Fv K w)ˣ).val‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv]
    show ‖completionTransportEquiv σ w (SymplecticTransfer.unif (plE σ w)).val‖ * _ = 1
    rw [norm_completionTransportEquiv, SymplecticTransfer.norm_unif, SymplecticTransfer.norm_unif, q, inv_inv, inv_mul_cancel₀ (SymplecticTransfer.residueCard_pos₃ _).ne']
  have e : u = (u * (SymplecticTransfer.unif w)⁻¹) * SymplecticTransfer.unif w := by group
  rw [be, be, tr_loc]
  show ((χ.loc w u : ℂˣ) : ℂ) = _
  rw [e, map_mul, h _ n, one_mul]

theorem tr_co (χ : Hecke K) (σ : L ≃+* K) (w : CP K) (z : ℂˣ) :
    (tr χ σ).co (cpE σ w) z = χ.co w (Units.map (tau σ w).toMonoidHom z) := by
  show χ.χ (cjI σ ((1, Pi.mulSingle (cpE σ w) z), 1)) = χ.χ ((1, Pi.mulSingle w _), 1)
  congr 1
  refine Prod.ext (Prod.ext rfl (funext fun w' => ?_)) (map_one _)
  show Units.map (tau σ w').toMonoidHom (Pi.mulSingle (M := fun _ => ℂˣ) (cpE σ w) z (cpE σ w')) = _
  by_cases e : w' = w
  · subst e
    simp
  · rw [Pi.mulSingle_eq_of_ne (fun c => e ((cpE σ).injective c)), map_one]
    exact (Pi.mulSingle_eq_of_ne (M := fun _ => ℂˣ) e _).symm

theorem complexCharacter_conj (k : ℤ) {z : ℂ} (h : z ≠ 0) : chC k 0 ((starRingEnd ℂ) z) = chC (-k) 0 z := by
  have n : (‖z‖ : ℂ) ≠ 0 := by simpa using h
  have : (starRingEnd ℂ) z / (‖z‖ : ℂ) = (z / (‖z‖ : ℂ))⁻¹ := by
    rw [inv_div, div_eq_div_iff n h, mul_comm, Complex.mul_conj', _root_.sq]
  simp only [chC, Complex.norm_conj, this, inv_zpow']

theorem kap {χ : Hecke K} {k : CP K → ℤ} (h1 : ∀ w, k w = 1 ∨ k w = -1)
    (h2 : ∀ w (z : ℂˣ), ((χ.co w z : ℂˣ) : ℂ) = chC (k w) 0 z) (σ : L ≃+* K) (w₁ : CP L) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ ∀ z : ℂˣ, (((tr χ σ).co w₁ z : ℂˣ) : ℂ) = chC κ 0 z := by
  obtain ⟨w, rfl⟩ := (cpE σ).surjective w₁
  rcases tau_or σ w with e | e
  · refine ⟨k w, h1 w, fun z => ?_⟩
    rw [tr_co, h2, Units.coe_map, e]
    rfl
  · refine ⟨-k w, by rcases h1 w with c | c <;> simp [c], fun z => ?_⟩
    rw [tr_co, h2, Units.coe_map, e, ← complexCharacter_conj _ z.ne_zero]
    rfl

theorem abs_co (w : CP L) (z : ℂˣ) : (((Hecke.abs L (-1 / 2)).co w z : ℂˣ) : ℂ) = ((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) := by
  show ((abI (K := L) ((1, Pi.mulSingle w z), 1) : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = _
  have e : abI (K := L) ((1, Pi.mulSingle w z), 1) = ‖(z : ℂ)‖ ^ 2 := by
    simp only [abI, Pi.mulSingle_apply, apply_ite]
    simp
  rw [e, show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num
  exact Real.rpow_neg_one _

theorem alg_eta [IsEmpty (RP L)] {χ₁ : Hecke L} {κ : CP L → ℤ} (h1 : ∀ w, κ w = 1 ∨ κ w = -1)
    (h2 : ∀ w (z : ℂˣ), ((χ₁.co w z : ℂˣ) : ℂ) = chC (κ w) 0 z) :
    ∃ a : (L →+* ℂ) → ℤ, LocalCoefficients.Alg (χ₁.mul (Hecke.abs L (-1 / 2))) a ∧
      ∀ τ, (a τ = 0 ∨ a τ = 1) ∧ a τ + a (ComplexEmbedding.conjugate τ) = 1 := by
  let a : (L →+* ℂ) → ℤ := embeddingCases (fun _ => 0) (fun w => if κ w = 1 then 0 else 1) (fun w => if κ w = 1 then 1 else 0)
  have e1 : ∀ w : CP L, a w.1.embedding = if κ w = 1 then 0 else 1 := fun w => embeddingCases_complex _ _ _ w
  have e2 : ∀ w : CP L, a (ComplexEmbedding.conjugate w.1.embedding) = if κ w = 1 then 1 else 0 := fun w => embeddingCases_conj _ _ _ w
  refine ⟨a, LocalCoefficients.Gal.alg_of_loc (fun w => isEmptyElim w) fun w z => ?_, fun τ => ?_⟩
  · have e : (((χ₁.mul (Hecke.abs L (-1 / 2))).co w z : ℂˣ) : ℂ) =
        ((χ₁.co w z : ℂˣ) : ℂ) * (((Hecke.abs L (-1 / 2)).co w z : ℂˣ) : ℂ) := rfl
    rw [e, h2, abs_co, e1, e2]
    have z0 : (z : ℂ) ≠ 0 := z.ne_zero
    have n : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by simp
    have c0 : (starRingEnd ℂ) (z : ℂ) ≠ 0 := by simp
    have c : (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = (‖(z : ℂ)‖ : ℂ) ^ 2 := Complex.mul_conj' _
    rcases h1 w with c1 | c1
    · simp only [c1, if_true, chC]
      push_cast
      field_simp
      simp
      linear_combination c
    · simp only [c1, chC]
      norm_num
      field_simp
  · rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact isEmptyElim w
    · rw [e1, e2]
      split_ifs <;> simp
    · rw [show conjugation₂ w.1.embedding = ComplexEmbedding.conjugate w.1.embedding from rfl,
        show ComplexEmbedding.conjugate (ComplexEmbedding.conjugate w.1.embedding) = w.1.embedding from star_star _, e1, e2]
      split_ifs <;> simp

open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule in
theorem hc_ex (hD : RamanujanSelberg.Dn) [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic] (σ : K →+* Qb) (hT : TwoChars W) :
    ∃ (k₁ : Fld) (_ : NumberField k₁) (η : Hecke k₁) (a : (k₁ →+* ℂ) → ℤ), (∀ x, x ∈ k₁ ↔ ∃ y, σ y = x) ∧ LocalCoefficients.Alg η a ∧
      (∀ τ, (a τ = 0 ∨ a τ = 1) ∧ a τ + a (ComplexEmbedding.conjugate τ) = 1) ∧
      ∀ (P : Ideal Zb) (c : ℤ) (v₁ : AdelicSymplecticBasics.Pl k₁), P.IsMaximal → P.under (𝓞 k₁) = v₁.asIdeal → GoodAt k₁ (W.map σ) P c →
        η.Unr v₁ ∧ (((η.loc v₁ (SymplecticTransfer.unif v₁) : ℂˣ) : ℂ) + (normOfPlaceUnder k₁ P : ℂ) / ((η.loc v₁ (SymplecticTransfer.unif v₁) : ℂˣ) : ℂ) = c) := by
  have : IsEmpty (RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨χ, k, k1, k2, hl⟩ := ext_chi hD hT
  let f : K →ₐ[ℚ] Qb := σ.toRatAlgHom
  let k₁ : Fld := f.fieldRange
  let e : K ≃ₐ[ℚ] k₁ := AlgEquiv.ofInjectiveField f
  have fd : FiniteDimensional ℚ k₁ := e.toLinearEquiv.finiteDimensional
  have nf : NumberField k₁ := { to_finiteDimensional := fd }
  let s₁ : k₁ ≃+* K := e.symm.toRingEquiv
  have : IsEmpty (RP k₁) := (rpE s₁).symm.isEmpty
  choose κ c1 c2 using kap k1 k2 s₁
  obtain ⟨a, al, wt⟩ := alg_eta (χ₁ := tr χ s₁) c1 c2
  refine ⟨k₁, nf, _, a, fun x => ⟨fun ⟨y, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hy⟩⟩, al, wt, fun P c v₁ hP hov g => ?_⟩
  obtain ⟨w, rfl⟩ := (plE s₁).surjective v₁
  have hr : ∀ x, x ∈ k₁ ↔ ∃ y, σ y = x := fun x => ⟨fun ⟨y, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hy⟩⟩
  have hover : ∀ (x : 𝓞 K) (z : Zb), (z : Qb) = σ x → (z ∈ P ↔ x ∈ w.asIdeal) := fun x z hz => by
    let a : 𝓞 k₁ := RingOfIntegers.mapRingEquiv s₁.symm x
    have e1 : algebraMap (𝓞 k₁) Zb a = z := RingOfIntegers.ext (by
      rw [hz]
      rfl)
    have e2 : RingOfIntegers.mapRingHom s₁.toRingHom a = x := (RingOfIntegers.mapRingEquiv s₁).apply_symm_apply x
    have o := over_placeTransport s₁ w a
    rw [e2, ← hov] at o
    rw [← e1]
    exact o
  obtain ⟨ovr, hq, fwd, bwd⟩ := EllipticTateModule.br K σ k₁ W w P hr W.isUnit_Δ.ne_zero hP hover
  have gd := bwd c g
  obtain ⟨un, β, b1, b2⟩ := hl w gd
  have cE : c = TotallyRealModularity.a W w := ((EllipticTateModule.L.goodReductionBasics₂ k₁ _ ovr).2 P c hP g).1 _ (fwd gd)
  refine ⟨TotallyRealModularity.ChebotarevDegreeOne₃.mul_unr (tr_unr s₁ un), ?_⟩
  have hz : (((tr χ s₁).mul (Hecke.abs k₁ (-1 / 2))).loc (plE s₁ w) (SymplecticTransfer.unif _) : ℂ) =
      ((√(SymplecticTransfer.qv (plE s₁ w) : ℝ) : ℝ) : ℂ) * be χ w := by
    rw [TotallyRealModularity.ChebotarevDegreeOne₃.mul_unif, ← transport_frobeniusValue_of_unramified s₁ un]
    rfl
  have qv1 : (SymplecticTransfer.qv (plE s₁ w) : ℝ) = (normOfPlaceUnder k₁ P : ℝ) := by
    have := TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.residueCard_cast_eq_of_over (K := k₁) (w := plE s₁ w) (P := P) ⟨hP, hov⟩
    exact_mod_cast this.symm
  rw [hz, cE, qv1]
  rw [hq, ← b2]
  have qp : (0 : ℝ) < TotallyRealModularity.q w := by rw [← hq, ← qv1]; exact SymplecticTransfer.residueCard_pos₃ _
  have r0 : ((√(TotallyRealModularity.q w : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 qp).ne'
  have rr : ((√(TotallyRealModularity.q w : ℝ) : ℝ) : ℂ) ^ 2 = (TotallyRealModularity.q w : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt qp.le]
    simp
  have b0 : be χ w ≠ 0 := left_ne_zero_of_mul_eq_one b1
  have : (TotallyRealModularity.q w : ℂ) / (((√(TotallyRealModularity.q w : ℝ) : ℝ) : ℂ) * be χ w) = ((√(TotallyRealModularity.q w : ℝ) : ℝ) : ℂ) * β := by
    rw [div_eq_iff (mul_ne_zero r0 b0)]
    linear_combination (-1 : ℂ) * rr - ((√(TotallyRealModularity.q w : ℝ) : ℝ) : ℂ) ^ 2 * b1
  rw [this]
  ring
end ModularityOverCMFields.HeckeCharacterOnInertia
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Filter Topology
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.HeckeCharacterOnInertia
variable {l : ℕ} [Fact l.Prime]

theorem not_spl (p : ℕ) (hp : p.Prime) : ∃ x : Qb, ∀ N : Fld, x ∈ N → ¬ SplC p N := by
  have : Fact p.Prime := ⟨hp⟩
  let j : Qb →+* Ql p := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom
  obtain ⟨P, hP, hl, -⟩ := (PadicHodge.trans p).ind j
  have fd : FiniteDimensional ℚ (⊥ : Fld) := inferInstance
  have nf : NumberField (⊥ : Fld) := { to_finiteDimensional := fd }
  obtain ⟨φ, hφ⟩ := EllipticTateModule.ine.2.2.1 ⊥ P fd hP
  have hD : φ ∈ Dec P := (EllipticTateModule.ine.2.2.2 ⊥ ⊥ P φ fd fd hP hφ).1.1
  have q1 : 1 < Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) := (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk ⊥ P hP)).2.2.1
  set q := Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) with hq
  obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have m1 : 1 ≤ m := by omega
  let f : Polynomial ℤ := Polynomial.X ^ (m + 1) - (Polynomial.X + 1)
  have d1 : (Polynomial.X + 1 : Polynomial ℤ).degree = 1 := by
    simpa using Polynomial.degree_X_add_C (1 : ℤ)
  have fm : f.Monic := Polynomial.monic_X_pow_sub (by rw [d1]; exact_mod_cast (by omega : 1 < m + 1))
  have fd' : f.degree ≠ 0 := by
    have : f.degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rw [d1, Polynomial.degree_X_pow]; exact_mod_cast (by omega : 1 < m + 1)),
        Polynomial.degree_X_pow]
    rw [this]
    exact_mod_cast (by omega : m + 1 ≠ 0)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Qb f fd'
  have hx' : x ^ q - x - 1 = 0 := by
    rw [hm]
    have : x ^ (m + 1) - (x + 1) = 0 := by simpa [f] using hx
    linear_combination this
  have ii : IsIntegral ℤ x := ⟨f, fm, by rw [← Polynomial.aeval_def]; exact hx⟩
  refine ⟨x, fun N hN hs => ?_⟩
  let y : Zb := ⟨x, ii⟩
  have h1 : φ ∈ Gal N := hs P hP hl hD
  have h2 : φ x = x := h1 ⟨x, hN⟩
  have h3 : φ • y = y := RingOfIntegers.ext h2
  have h4 := hφ.2 y
  rw [h3] at h4
  have h5 : y - y ^ Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) = -1 := RingOfIntegers.ext (by
    show x - x ^ q = -1
    linear_combination (-1 : Qb) * hx')
  rw [h5] at h4
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using P.neg_mem h4))

lemma dense_sub (hc : Chebotarev) {k N : Fld} (fd : FiniteDimensional ℚ k) (fN : FiniteDimensional ℚ N) {X : Type}
    [TopologicalSpace X] [T2Space X] {f f' : G → X} (h : ContinuousOn f (Gal N)) (h' : ContinuousOn f' (Gal N))
    (hkN : k ≤ N) (e : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ M : Fld, N ≤ M → Ine P ⊓ Gal k ≤ Gal M → ∀ φ, IsFrob k P φ → φ ∈ Gal N → f φ⁻¹ = f' φ⁻¹)
    {g} (hg : g ∈ Gal N) : f g = f' g := by
  by_contra ne
  obtain ⟨B, e⟩ := e
  have o := (isOpen_Gal N).mem_nhds hg
  have := ((h g hg).continuousAt o).ne_iff_eventually_ne ((h' g hg).continuousAt o) |>.1 ne
  have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
  have := c.tendsto (by rwa [one_mul])
  obtain ⟨N', hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (EllipticTateModule.NonDihedralAuxiliaryChoice.fd_sup fN hN)
  obtain ⟨P, p1, p2, p5, φ, p3, p4⟩ := hc k M c1 (c3.over (hkN.trans (le_sup_left.trans c2))) g⁻¹
    (inv_mem (Gal_anti hkN hg)) (B.filter Nat.Prime) (by simp)
  have := hs (Gal_anti (le_sup_right.trans c2) p4)
  simp only [Set.mem_preimage, inv_mul_cancel_right, Set.mem_setOf_eq] at this
  refine this (e P p1 (fun p a b => p2 p (by simp [a, b])) M (le_sup_left.trans c2) p5 φ p3 ?_)
  have m : φ⁻¹ * g⁻¹ ∈ Gal N := Gal_anti (le_sup_left.trans c2) p4
  have := (Gal N).inv_mem ((Gal N).mul_mem m hg)
  simpa using this

theorem fr {k : Fld} [NumberField k] (ι : Ql l ≃+* ℂ) {η : AutomorphicRepresentationsGL.Hecke k} {a} {ν : G → (Ol l)ˣ} (hν : LocalCoefficients.IsRChar ι η a ν) :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → η.Unr (PolarisedDeformation.pt k P hP).v → ∀ φ, IsFrob k P φ →
      ι ((ν φ⁻¹ : Ol l) : Ql l) = ((η.loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) := by
  have hr : IsRep (Gal k) (PolarisedDeformation.c1 ν) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hν.ch
  obtain ⟨-, B₀, hB₀⟩ := PolarisedDeformation.quotientKrullDim.attached_of_heckeCharacter ι 0 ν hr hν.rc (fun g _ => by simp)
  refine ⟨B₀, fun P hP o u φ hφ => ?_⟩
  have F := (hB₀ P hP o).2.2 φ hφ
  rw [PolarisedDeformation.quotientKrullDim.charpoly1, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, PolarisedDeformation.quotientKrullDim.c1_val, PolarisedDeformation.hp, PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton _ u] at F
  simpa using F


open ModularityOverCMFields.CurveReductionLemmas in
theorem good_var {N : Fld} {W₁ W₂ : WeierstrassCurve Qb} {V : VariableChange Qb} (hV : V • W₁ = W₂)
    (hu : (V.u : Qb) ∈ N) (hr : V.r ∈ N) (hs : V.s ∈ N) (ht : V.t ∈ N) {P : Ideal Zb} {c : ℤ} (g : GoodAt N W₁ P c) :
    GoodAt N W₂ P c := by
  obtain ⟨O, C, W', h1, ⟨a, b, c', d⟩, h3, h4⟩ := g
  have iu : ((V.u⁻¹ : Qbˣ) : Qb) ∈ N := by
    rw [Units.val_inv_eq_inv_val]; exact inv_mem hu
  refine ⟨O, C * V⁻¹, W', h1, ⟨N.mul_mem a iu, ?_, ?_, ?_⟩, ?_, h4⟩
  · exact N.add_mem (N.mul_mem b (pow_mem iu 2)) (N.mul_mem (N.neg_mem hr) (pow_mem iu 2))
  · exact N.add_mem (N.mul_mem iu c') (N.mul_mem (N.neg_mem hs) iu)
  · exact N.add_mem (N.add_mem (N.mul_mem d (pow_mem iu 3)) (N.mul_mem (N.mul_mem b (N.mul_mem (N.neg_mem hs) iu)) (pow_mem iu 2)))
      (N.mul_mem (N.sub_mem (N.mul_mem hr hs) ht) (pow_mem iu 3))
  · rw [← hV, mul_smul, inv_smul_smul]
    exact h3

theorem ex_N (k : Fld) (fk : FiniteDimensional ℚ k) (V : VariableChange Qb) (B : Finset ℕ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ k ≤ N ∧ (∀ g : G, ∀ h ∈ Gal N, g⁻¹ * h * g ∈ Gal N) ∧
      (V.u : Qb) ∈ N ∧ V.r ∈ N ∧ V.s ∈ N ∧ V.t ∈ N ∧ ∀ p ∈ B, p.Prime → ¬ SplC p N := by
  let xs : ℕ → Qb := fun p => if h : p.Prime then (not_spl p h).choose else 0
  let S : Finset Qb := {(V.u : Qb), V.r, V.s, V.t} ∪ B.image xs
  let A : Fld := IntermediateField.adjoin ℚ (S : Set Qb)
  have fA : FiniteDimensional ℚ A := IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsIntegral.isIntegral x)
  let N₀ : Fld := k ⊔ A
  have f₀ : FiniteDimensional ℚ N₀ := EllipticTateModule.NonDihedralAuxiliaryChoice.fd_sup fk fA
  let N : Fld := IntermediateField.normalClosure ℚ N₀ Qb
  have le : N₀ ≤ N := IntermediateField.le_normalClosure N₀
  have : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  have nN : Normal ℚ N := by
    exact _root_.normalClosure.normal ℚ N₀ Qb
  have mS : ∀ x ∈ S, x ∈ N := fun x hx => le (le_sup_right (a := k) (IntermediateField.subset_adjoin ℚ _ hx))
  refine ⟨N, inferInstance, le_sup_left.trans le, fun g h hh => ?_, mS _ (by simp [S]), mS _ (by simp [S]),
    mS _ (by simp [S]), mS _ (by simp [S]), fun p hp pp => ?_⟩
  · rintro ⟨x, hx⟩
    have gx : g x ∈ N := (IntermediateField.normal_iff_forall_map_le.1 nN (g : Qb →ₐ[ℚ] Qb)) ⟨x, hx, rfl⟩
    have := hh ⟨g x, gx⟩
    show g⁻¹ (h (g x)) = x
    have e : h (g x) = g x := this
    rw [e]
    simp
  · have e : xs p = (not_spl p pp).choose := by simp [xs, pp]
    exact (not_spl p pp).choose_spec N (e ▸ mS _ (by simp only [S, Finset.coe_union, Finset.mem_union, Finset.mem_image]; exact .inr ⟨p, hp, rfl⟩))

theorem two_primes {P : Ideal Zb} (hP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h1 : (p : Zb) ∈ P)
    (h2 : (q : Zb) ∈ P) : p = q := by
  by_contra ne
  have c := (Nat.coprime_primes hp hq).2 ne
  obtain ⟨a, b, e⟩ : ∃ a b : ℤ, (a * p + b * q : ℤ) = 1 := ⟨Nat.gcdA p q, Nat.gcdB p q, by
    have := Nat.gcd_eq_gcd_ab p q
    rw [Nat.Coprime.gcd_eq_one c] at this
    push_cast at this
    linarith⟩
  have e' : ((a : Zb) * p + b * q) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h2)))

end ModularityOverCMFields.HeckeCharacterOnInertia
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.HeckeCharacterOnInertia
open ModularityOverCMFields.CurveReductionLemmas
variable {l : ℕ} [Fact l.Prime]

theorem inv_val (u : (Ol l)ˣ) : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l)⁻¹ := by
  have b : ((u : Ol l) : Ql l) * (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
    rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
  exact eq_inv_of_mul_eq_one_right b

theorem trace_dual_eq_trace_inv (ρ : Rep 2 ℤ_[l]) (g : G) : (gen (du ρ) g).val.trace = cz (((ρ g)⁻¹ : GL (Fin 2) ℤ_[l]).val.trace) := by
  simp [gen, du, Matrix.trace, Fin.sum_univ_two, cz]

theorem padicIntEmbedding_intCast (c : ℤ) : cz (c : ℤ_[l]) = (c : Ql l) := by simp [cz]
theorem cz_natCast (c : ℕ) : cz (c : ℤ_[l]) = (c : Ql l) := by simp [cz]
theorem cyclotomicChar_eq_padicIntEmbedding (g : G) : eps l g = cz (ez l g : ℤ_[l]) := rfl

theorem zy {H : Subgroup G} {θ : G → (Ol l)ˣ} {Z Y : G → ℤ_[l]ˣ} {Gk : Subgroup G} (hHk : H ≤ Gk)
    (hZ : ∀ h ∈ H, cz (Z h : ℤ_[l]) = ((θ h : Ol l) : Ql l)) (hZY : ∀ g ∈ Gk, (Z g : ℤ_[l]) * Y g = ez l g) {g : G} (hg : g ∈ H) :
    (((θ g : Ol l) : Ql l) = eps l g → Z g = ez l g ∧ Y g = 1) ∧ (((θ g : Ol l) : Ql l) = 1 → Z g = 1 ∧ Y g = ez l g) := by
  constructor
  · intro e
    have a : Z g = ez l g := Units.ext (padicIntCoe_injective ((hZ g hg).trans e))
    refine ⟨a, Units.ext ?_⟩
    have := hZY g (hHk hg)
    rw [a] at this
    have u := (ez l g).isUnit.mul_left_cancel (this.trans (mul_one _).symm)
    exact u
  · intro e
    have a : Z g = 1 := Units.ext (padicIntCoe_injective ((hZ g hg).trans (e.trans padicIntCoe_one.symm)))
    refine ⟨a, Units.ext ?_⟩
    have := hZY g (hHk hg)
    rw [a] at this
    simpa using this

theorem part (hL : StableSaturatedLineExists) {k₁ k N : Fld} [NumberField k₁] {η : AutomorphicRepresentationsGL.Hecke k₁} {a : (k₁ →+* ℂ) → ℤ} {e : Fin 3 → Qb}
    {W₁ : WeierstrassCurve Qb} (al : LocalCoefficients.Alg η a)
    (wt : ∀ τ, (a τ = 0 ∨ a τ = 1) ∧ a τ + a (ComplexEmbedding.conjugate τ) = 1) (hk1 : k₁ ≤ k) (hkN : k ≤ N)
    (fN : FiniteDimensional ℚ N) (hn : ∀ g : G, ∀ h ∈ Gal N, g⁻¹ * h * g ∈ Gal N) (O₁ : IsEllipticCurveOver k₁ W₁) (O : IsEllipticCurveOver k (lg e))
    (hgood : ∀ (P : Ideal Zb) (c : ℤ) (v₁ : AdelicSymplecticBasics.Pl k₁), P.IsMaximal → P.under (𝓞 k₁) = v₁.asIdeal → GoodAt k₁ W₁ P c →
      η.Unr v₁ ∧ (((η.loc v₁ (SymplecticTransfer.unif v₁) : ℂˣ) : ℂ) + (normOfPlaceUnder k₁ P : ℂ) / ((η.loc v₁ (SymplecticTransfer.unif v₁) : ℂˣ) : ℂ) = c))
    (hvar : ∀ (P : Ideal Zb) (c : ℤ), GoodAt N W₁ P c → GoodAt N (lg e) P c) (hs : SplC l N)
    (hun : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∈ P → η.Unr (AutomorphicRepresentationsGL.ptk k₁ P hP).v)
    {e' : ℕ → Fin 2 → Pt (lg e)} {ρ : Rep 2 ℤ_[l]} (hT : Tate k (lg e) e' ρ) :
    ∃ ν ν' : G → ℤ_[l]ˣ, IsContinuousPadicChar (Gal k) ν ∧ IsContinuousPadicChar (Gal k) ν' ∧
      (∀ g ∈ Gal k, (ρ g).val.trace = (ν g : ℤ_[l]) + ν' g ∧ (ρ g).val.det = (ν g : ℤ_[l]) * ν' g) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
        ((∀ g ∈ Ine P ⊓ Gal k, ν g = 1 ∧ ν' g = ez l g) ∨ (∀ g ∈ Ine P ⊓ Gal k, ν g = ez l g ∧ ν' g = 1)) ∧
        (∃ P' : Ideal Zb, P'.IsMaximal ∧ (l : Zb) ∈ P' ∧ ∀ g ∈ Ine P' ⊓ Gal k, ν g = ez l g) ∧
        ∃ P' : Ideal Zb, P'.IsMaximal ∧ (l : Zb) ∈ P' ∧ ∀ g ∈ Ine P' ⊓ Gal k, ν g = 1 := by
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨ν₀, hν⟩ := LocalCoefficients.rChar η a al ι
  have fk1 : FiniteDimensional ℚ k₁ := inferInstance
  have hkN1 := hk1.trans hkN
  let θ : G → (Ol l)ˣ := fun g => (ν₀ g)⁻¹
  have hHk : Gal N ≤ Gal k := Gal_anti hkN
  have hk1G : Gal k ≤ Gal k₁ := Gal_anti hk1
  have hθ : IsHom (Gal k) θ := fun x hx y hy => by
    simp only [θ, hν.ch.1 x (hk1G hx) y (hk1G hy), mul_inv]
  have ine1 : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∈ P → ∀ j : Qb →+* Ql l, PadicHodge.Ind j P → ∀ g ∈ Ine P,
      ((θ g : Ol l) : Ql l) = eps l g ^ a (ι.toRingHom.comp (j.comp (algebraMap k₁ Qb))) := fun P hP hl j hj g hg => by
    have hD : Dec P ≤ Gal k₁ := (hs P hP hl).trans (Gal_anti hkN1)
    rw [inv_val, character_inertia_eq_cyclotomic_zpow hν hP hD (hun P hP hl) hj hg, _root_.zpow_neg, inv_inv]
  have exτ : ∀ τ : k₁ →+* ℂ, ∃ (P : Ideal Zb) (_ : P.IsMaximal) (_ : (l : Zb) ∈ P) (j : Qb →+* Ql l), PadicHodge.Ind j P ∧
      ι.toRingHom.comp (j.comp (algebraMap k₁ Qb)) = τ := fun τ => by
    obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
    let j : Qb →+* Ql l := ι.symm.toRingHom.comp φ
    obtain ⟨P, hP, hl, hj⟩ := (PadicHodge.trans l).ind j
    exact ⟨P, hP, hl, j, hj, RingHom.ext fun x => by simpa [j] using hφ x⟩
  obtain ⟨τ₁, τ₀, a1, a0⟩ : ∃ τ₁ τ₀ : k₁ →+* ℂ, a τ₁ = 1 ∧ a τ₀ = 0 := by
    obtain ⟨τ⟩ : Nonempty (k₁ →+* ℂ) := inferInstance
    rcases (wt τ).1 with h | h
    · exact ⟨ComplexEmbedding.conjugate τ, τ, by have := (wt τ).2; omega, h⟩
    · exact ⟨τ, ComplexEmbedding.conjugate τ, h, by have := (wt τ).2; omega⟩
  obtain ⟨P₁, hP₁, hl₁, j₁, hj₁, e₁⟩ := exτ τ₁
  obtain ⟨P₀, hP₀, hl₀, j₀, hj₀, e₀⟩ := exτ τ₀
  have I₁ : ∀ g ∈ Ine P₁, ((θ g : Ol l) : Ql l) = eps l g := fun g hg => by
    rw [ine1 P₁ hP₁ hl₁ j₁ hj₁ g hg, e₁, a1, zpow_one]
  have I₀ : ∀ g ∈ Ine P₀, ((θ g : Ol l) : Ql l) = 1 := fun g hg => by
    rw [ine1 P₀ hP₀ hl₀ j₀ hj₀ g hg, e₀, a0, zpow_zero]
  have IN' : ∀ (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal N := fun P hP hl => (Ine_le_Dec P).trans (hs P hP hl)
  obtain ⟨g₀, hg₀, eg₀⟩ := EllipticTateModule.ine.2.1 l P₁ hP₁ hl₁ (-1)
  have h1 : ez l g₀ ≠ 1 := fun c => by
    have t : (-1 : ℤ_[l]) = 1 := by simpa using congrArg Units.val (eg₀.symm.trans c)
    have t2 : (2 : ℤ_[l]) = 0 := by linear_combination (-1 : ℤ_[l]) * t
    exact two_ne_zero t2
  obtain ⟨-, -, -, t4, t5⟩ := EllipticTateModule.L.existenceProperty k (lg e) O
  have tt := (t5 l).2 e' ρ hT
  have hρ := tt.1
  have rinv : ∀ g ∈ Gal k, (ρ g⁻¹)⁻¹ = ρ g := fun g hg => by
    have o : ρ 1 = 1 := by
      have := hρ 1 (Gal k).one_mem 1 (Gal k).one_mem
      simpa using this
    have := hρ g hg _ ((Gal k).inv_mem hg)
    rw [mul_inv_cancel, o] at this
    exact inv_eq_of_mul_eq_one_left this.symm
  have hdet : ∀ g ∈ Gal k, (ρ g).val.det = ez l g := fun g hg => EllipticTateModule.L.tateDeterminantCyclotomic_holds l k (lg e) e' ρ O hT g hg
  have hc : ∀ n : ℕ, ∃ N' : Fld, FiniteDimensional ℚ N' ∧ ∀ g ∈ Gal k ⊓ Gal N', ∀ i j, (l : ℤ_[l]) ^ n ∣ ((ρ g).val - 1) i j :=
    fun n => ⟨tf k (lg e) (l ^ n), (t4 (l ^ n) (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)).1,
      fun g hg i j => (tt.2.2.1 n g hg.1).1 hg.2 i j⟩
  have htr : ∀ h ∈ Gal N, cz (ρ h).val.trace = ((θ h : Ol l) : Ql l) + cz (ez l h : ℤ_[l]) * (((θ h)⁻¹ : (Ol l)ˣ) : Ol l) := by
    let f : G → Ql l := fun g => (gen (du ρ) g).val.trace
    let f' : G → Ql l := fun g => ((ν₀ g : Ol l) : Ql l) + eps l g⁻¹ * ((ν₀ g : Ol l) : Ql l)⁻¹
    have cn : ContinuousOn (fun g => ((ν₀ g : Ol l) : Ql l)) (Gal N) := hν.ch.2.mono (Gal_anti hkN1)
    have hf : ContinuousOn f (Gal N) := (continuous_id.matrix_trace.comp_continuousOn tt.2.1.2).mono hHk
    have ne : ∀ g, ((ν₀ g : Ol l) : Ql l) ≠ 0 := fun g c => (ν₀ g).ne_zero (Subtype.ext c)
    have hf' : ContinuousOn f' (Gal N) :=
      cn.add (((GaloisComparison.eps_cont l).comp continuous_inv).continuousOn.mul (cn.inv₀ fun g _ => ne g))
    obtain ⟨B₁, hB₁⟩ := (EllipticTateModule.L.goodReductionBasics₂ k₁ W₁ O₁).1
    obtain ⟨B₂, hB₂⟩ := fr ι hν
    have E : ∀ g ∈ Gal N, f g = f' g := fun g hg => dense_sub EllipticTateModule.L.cheb fk1 fN hf hf' hkN1
      ⟨B₁ ∪ B₂ ∪ {l}, fun P hP o M hNM hIM φ hφ hφN => ?_⟩ hg
    · intro h hh
      have e := E h⁻¹ ((Gal N).inv_mem hh)
      have nu : ν₀ h⁻¹ = θ h := by
        have o : ν₀ 1 = 1 := by
          have := hν.ch.1 1 (Gal k₁).one_mem 1 (Gal k₁).one_mem
          simpa using this
        have := hν.ch.1 h (hk1G (hHk hh)) _ ((Gal k₁).inv_mem (hk1G (hHk hh)))
        rw [mul_inv_cancel, o] at this
        exact eq_inv_of_mul_eq_one_right this.symm
      simp only [f, f', trace_dual_eq_trace_inv, rinv h (hHk hh), inv_inv, nu] at e
      rw [e, inv_val, cyclotomicChar_eq_padicIntEmbedding]
      simp only [θ, inv_inv]
    · have o₁ : Off B₁ P := fun p hp => o p (by simp [hp])
      have o₂ : Off B₂ P := fun p hp => o p (by simp [hp])
      have hlP : (l : Zb) ∉ P := o l (by simp) Fact.out
      obtain ⟨c, gc⟩ := hB₁ P hP o₁
      obtain ⟨un, eqc⟩ := hgood P c _ hP (PolarisedDeformation.pt k₁ P hP).ov gc
      have F := hB₂ P hP o₂ un φ hφ
      have hloc : loc k₁ P ≤ Gal N := fun g hg => by
        obtain ⟨m, i, h, hi, hh, rfl⟩ := (EllipticTateModule.ine.2.2.2 k₁ N P φ fk1 fN hP hφ).2 g hg
        exact (Gal N).mul_mem ((Gal N).mul_mem ((Gal N).pow_mem hφN m) (Gal_anti hNM (hIM hi))) hh
      have gN := (((EllipticTateModule.L.goodReductionBasics₂ k₁ W₁ O₁).2 P c hP gc).2.2.2 N hkN1 fN).2 hloc
      have gl := hvar P c gN
      have q : GaloisComparison.qq k₁ P = GaloisComparison.qq N P := PolarisedDeformation.ke.residueCard_eq_of_decomposition_eq fk1 fN hP
        (le_antisymm (fun g hg => ⟨hg.1, hloc hg⟩) fun g hg => ⟨hg.1, Gal_anti hkN1 hg.2⟩)
      have hfN : IsFrob N P φ := ⟨hφN, fun x => by
        have := hφ.2 x
        rwa [show Nat.card (𝓞 k₁ ⧸ P.under (𝓞 k₁)) = Nat.card (𝓞 N ⧸ P.under (𝓞 N)) from q] at this⟩
      have ON : IsEllipticCurveOver N (lg e) := ⟨fN, hkN O.a₁, hkN O.a₂, hkN O.a₃, hkN O.a₄, hkN O.a₆, O.ne⟩
      have TN : Tate N (lg e) e' ρ := ⟨hT.1, fun g hg => hT.2 g (hHk hg)⟩
      obtain ⟨-, tg⟩ := EllipticTateModule.L.tateModuleGoodReduction₂ l N (lg e) e' ρ P c ON TN hP gl hlP
      obtain ⟨t1, t2, -⟩ := tg φ hfN
      have ep : eps l φ = (normOfPlaceUnder k₁ P : Ql l) := by
        rw [cyclotomicChar_eq_padicIntEmbedding, ← hdet φ (hHk hφN), t2, cz_natCast]
        exact congrArg _ q.symm
      simp only [f, f', trace_dual_eq_trace_inv, rinv φ (hHk hφN), inv_inv, t1, padicIntEmbedding_intCast, ep]
      apply ι.injective
      rw [map_add, map_mul, map_inv₀, F, map_intCast, map_natCast, ← eqc, div_eq_mul_inv]
  obtain ⟨ν, ν', cν, cν', td, alt⟩ := core hL hHk (fun g _ h hh => hn g h hh) hρ hdet hc hθ htr (IN' P₁ hP₁ hl₁ hg₀)
    (I₁ g₀ hg₀) h1
  have ZY : ∀ g ∈ Gal k, (ν g : ℤ_[l]) * ν' g = ez l g := fun g hg => by rw [← (td g hg).2, hdet g hg]
  have YZ : ∀ g ∈ Gal k, (ν' g : ℤ_[l]) * ν g = ez l g := fun g hg => by rw [mul_comm, ZY g hg]
  refine ⟨ν, ν', cν, cν', td, fun P hP hl => ?_⟩
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P hP hl
  have IP := ine1 P hP hl j hj
  have wP := (wt (ι.toRingHom.comp (j.comp (algebraMap k₁ Qb)))).1
  have iN := IN' P hP hl
  rcases alt with hZ | hZ
  · refine ⟨?_, ⟨P₁, hP₁, hl₁, fun g hg => ?_⟩, ⟨P₀, hP₀, hl₀, fun g hg => ?_⟩⟩
    · rcases wP with w | w
      · exact .inl fun g hg => by
          obtain ⟨c1, c2⟩ := (zy hHk hZ ZY (iN hg.1)).2 (by rw [IP g hg.1, w, zpow_zero])
          exact ⟨c1, c2⟩
      · exact .inr fun g hg => by
          obtain ⟨c1, c2⟩ := (zy hHk hZ ZY (iN hg.1)).1 (by rw [IP g hg.1, w, zpow_one])
          exact ⟨c1, c2⟩
    · exact ((zy hHk hZ ZY (IN' P₁ hP₁ hl₁ hg.1)).1 (I₁ g hg.1)).1
    · exact ((zy hHk hZ ZY (IN' P₀ hP₀ hl₀ hg.1)).2 (I₀ g hg.1)).1
  · refine ⟨?_, ⟨P₀, hP₀, hl₀, fun g hg => ?_⟩, ⟨P₁, hP₁, hl₁, fun g hg => ?_⟩⟩
    · rcases wP with w | w
      · exact .inr fun g hg => by
          obtain ⟨c1, c2⟩ := (zy hHk hZ YZ (iN hg.1)).2 (by rw [IP g hg.1, w, zpow_zero])
          exact ⟨c2, c1⟩
      · exact .inl fun g hg => by
          obtain ⟨c1, c2⟩ := (zy hHk hZ YZ (iN hg.1)).1 (by rw [IP g hg.1, w, zpow_one])
          exact ⟨c2, c1⟩
    · exact ((zy hHk hZ YZ (IN' P₀ hP₀ hl₀ hg.1)).2 (I₀ g hg.1)).2
    · exact ((zy hHk hZ YZ (IN' P₁ hP₁ hl₁ hg.1)).1 (I₁ g hg.1)).2

theorem g_char (hD : RamanujanSelberg.Dn) (hL : StableSaturatedLineExists) : TateModuleTraceDetCharacters := by
  intro K _ _ _ W _ σ e V k hT M
  obtain ⟨k₁, nf, η, a, hr, al, wt, hg⟩ := hc_ex hD W σ hT
  have hk1 : k₁ ≤ k := fun x hx => by
    obtain ⟨y, rfl⟩ := (hr x).1 hx
    exact M.img y
  have fk1 : FiniteDimensional ℚ k₁ := inferInstance
  obtain ⟨B₀, hB₀⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae fk1 (LocalCoefficients.BaseChangeRankOne.unr_ae η)
  obtain ⟨N, fN, hkN, hn, hu, hr', hs', ht', hB⟩ := ex_N k M.fd V B₀
  have m : ∀ y : K, σ y ∈ k₁ := fun y => (hr _).2 ⟨y, rfl⟩
  have O₁ : IsEllipticCurveOver k₁ (W.map σ) := ⟨fk1, m _, m _, m _, m _, m _, by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 W.isUnit_Δ.ne_zero⟩
  refine ⟨N, fN, hkN, fun l _ hs h5 e' ρ hT' => part hL al wt hk1 hkN fN hn O₁ M.ovr hg
    (fun P c g => good_var M.eq hu hr' hs' ht' g) hs (fun P hP hl => ?_) hT'⟩
  have o : Off B₀ P := fun p hp pp hpP => by
    have : p = l := two_primes hP pp Fact.out hpP hl
    subst this
    exact hB p hp pp hs
  exact hB₀ P hP o hP

end ModularityOverCMFields.HeckeCharacterOnInertia

namespace ModularityOverCMFields.CurveReductionLemmas
theorem gChar (hD : RamanujanSelberg.Dn) : TateModuleTraceDetCharacters := ModularityOverCMFields.HeckeCharacterOnInertia.g_char hD gLine
end ModularityOverCMFields.CurveReductionLemmas
end
end
