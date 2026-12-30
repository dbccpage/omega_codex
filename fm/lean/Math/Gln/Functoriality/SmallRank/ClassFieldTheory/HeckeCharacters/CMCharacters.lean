import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : K ≃+* L)
theorem ideleConj_eq_det (x : IdeleGroup₃ K) : cjI σ x = adelicDet (cjG σ (scA x : GA K (Fin 1))) := by rw [adelicDet_adelicTransport, adelicDet_adelicScalar_fin_one]
def ideleConjHom : IdeleGroup₃ K →* IdeleGroup₃ L := MonoidHom.mk' (cjI σ) fun x y => by simp only [ideleConj_eq_det, adelicScalar_mul, adelicTransport_mul, adelicDet_mul]
theorem continuous_ideleConj : Continuous (cjI σ) :=
  (continuous_adelicDet.comp ((continuous_adelicTransport σ).comp continuous_adelicScalar)).congr fun x => (ideleConj_eq_det σ x).symm
theorem ideleConj_principal (a : Kˣ) : cjI σ (principalIdele₂ K a) = principalIdele₂ L (Units.map σ.toMonoidHom a) := by
  rw [ideleConj_eq_det, adelicScalar_principalIdele, adelicTransport_rational, adelicDet_rational, det_map']; congr 2; exact Units.ext (by simp)
theorem ideleConj_symm_ideleConj (x : IdeleGroup₃ K) : cjI σ.symm (cjI σ x) = x := by
  rw [← adelicDet_adelicScalar_fin_one x, ← adelicDet_adelicTransport, ← adelicDet_adelicTransport, adelicTransport_symm_apply]
theorem norm_eval_ideleConj (x : IdeleGroup₃ K) (w) : ‖ev w (cjI σ x).2.val‖ = ‖ev (plE σ w) x.2.val‖ := norm_completionTransportEquiv w _
def Uf (v : Pl K) {ε : ℝ} (h : 0 < ε) : Subgroup (FiniteAdeles₄ K)ˣ where
  carrier := {u | u ∈ IntegralFiniteAdeleUnits K ∧ ‖ev v u.val - 1‖ < ε}
  one_mem' := ⟨one_mem _, by simpa using h⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [Units.val_mul, map_mul, show ev v a.val * ev v b.val - 1 = ev v a.val * (ev v b.val - 1) +
      (ev v a.val - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ha.2)
    rw [norm_mul, mem_integralFiniteAdeleUnits_iff.1 ha.1, one_mul]; exact hb.2⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    have : ev v (a⁻¹).val * ev v a.val = 1 := by rw [← map_mul]; simp
    rw [show ev v (a⁻¹).val - 1 = -(ev v (a⁻¹).val * (ev v a.val - 1)) by rw [mul_sub, this]; ring, norm_neg,
      norm_mul, mem_integralFiniteAdeleUnits_iff.1 (inv_mem ha.1), one_mul]
    exact ha.2⟩
theorem isOpen_Uf (v : Pl K) {ε : ℝ} (h : 0 < ε) : IsOpen (Uf v h : Set (FiniteAdeles₄ K)ˣ) :=
  isOpen_integralFiniteAdeleUnits.inter (isOpen_lt (((ev_cont v).comp Units.continuous_val).sub continuous_const).norm continuous_const)
end
variable {K : Type} [Field K] [NumberField K] [IsCMField K]
abbrev cc0 (K : Type) [Field K] [NumberField K] [IsCMField K] : K ≃+* K := (IsCMField.complexConj K).toRingEquiv
theorem complexConj_symm : (cc0 K).symm = cc0 K := RingEquiv.ext fun x =>
  (cc0 K).injective (((cc0 K).apply_symm_apply x).trans (IsCMField.complexConj_apply_apply K x).symm)
instance rpEmpty : IsEmpty (RP K) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2⟩
theorem ideleConj_complexConj_complex (x : IdeleGroup₃ K) (w) : (cjI (cc0 K) x).1.2 w = uC (x.1.2 w) := by
  have e : cpE (cc0 K) w = w := Subtype.ext (Subtype.ext (AbsoluteValue.ext fun x =>
    IsCMField.infinitePlace_complexConj K w.1 x))
  have t := complexEmbedding_transport (cc0 K) w
  show Units.map _ _ = _
  rw [e] at t ⊢
  rcases tau_or (cc0 K) w with h | h
  · rw [h] at t
    exact absurd (RingHom.ext fun a => ((t a).trans (IsCMField.complexEmbedding_complexConj K _ a)).symm) (embeddingConj_complex_ne w)
  · rw [h]; rfl
theorem exists_cm (a : CP K → ℤ) : ∃ (ψ : Hecke K) (v₀ : Pl K), (∀ x, ψ.χ (cjI (cc0 K) x) = (ψ.χ x)⁻¹) ∧
    (∀ y, ψ.χ (y, 1) = ∏ w, (y.2 w / uC (y.2 w)) ^ a w) ∧ ∀ v ≠ v₀, plE (cc0 K) v = v → ψ.loc v = 1 := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K)
  let v₀ : Pl K := ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField K)⟩
  have hF := finite_principalIdele_mem_compact (K := K) (((Set.toFinite Set.univ).isCompact.prod
    (isCompact_univ_pi fun _ => log_cpt 0)).prod isCompact_UO)
  obtain ⟨ε, h1, h0⟩ := (((eventually_all_finite hF (l := 𝓝[>] (0 : ℝ))
      (p := fun b ε => b ≠ 1 → ε < ‖toV v₀ b.val - 1‖)).2 fun b _ => by
    by_cases e : b = 1
    · simp [e]
    · refine ((gt_mem_nhds (norm_pos_iff.2 fun h => e (Units.ext ?_))).filter_mono nhdsWithin_le_nhds).mono
        fun _ h _ => h
      exact (toV v₀).injective ((sub_eq_zero.1 h).trans (map_one _).symm)).and self_mem_nhdsWithin).exists
  let f : IdeleGroup₃ K →* IdeleGroup₃ K := MonoidHom.id _ / ideleConjHom (cc0 K)
  have hf : ∀ x, f x = x / cjI (cc0 K) x := fun _ => rfl
  let c : IdeleGroup₃ K →* ℂˣ := MonoidHom.mk' (fun x => ∏ w, x.1.2 w ^ a w) fun x y => by
    simp [mul_zpow, Finset.prod_mul_distrib]
  let U := (Uf v₀ h0).comap (MonoidHom.snd ((RP K → ℝˣ) × (CP K → ℂˣ)) _)
  obtain ⟨χ, c1, c2, c3⟩ := extend_char U (f.comp (principalIdele₂ K)).range ((isOpen_Uf v₀ h0).preimage continuous_snd)
    (c.comp U.subtype) (continuous_finsetProd _ fun w _ => by fun_prop) (by
      rintro ⟨u, hu⟩ ⟨q, rfl⟩
      have e : f.comp (principalIdele₂ K) q = principalIdele₂ K (q / Units.map (cc0 K).toMonoidHom q) := by
        rw [map_div, ← ideleConj_principal]; rfl
      by_cases e1 : q / Units.map (cc0 K).toMonoidHom q = 1
      · show c (f.comp (principalIdele₂ K) q) = 1
        rw [e, e1, map_one, map_one]
      refine absurd (h1 _ ⟨⟨trivial, fun w _ => ?_⟩, e ▸ hu.1⟩ e1) (not_lt.2 (le_of_lt (e ▸ hu).2))
      rw [← e]
      show |Real.log ‖((principalIdele₂ K q).1.2 w / (cjI (cc0 K) (principalIdele₂ K q)).1.2 w).val‖| ≤ 0
      simp [ideleConj_complexConj_complex, unitsConj_val])
  refine ⟨⟨χ.comp f, c1.comp (continuous_id.div' (continuous_ideleConj _)), fun q => c2 _ ⟨q, rfl⟩⟩, v₀, fun x => ?_,
    fun y => ?_, fun v hv e => MonoidHom.ext fun y => ?_⟩
  · show χ (f _) = (χ (f _))⁻¹
    rw [← map_inv, hf, hf, inv_div]
    congr 2
    conv_rhs => rw [← ideleConj_symm_ideleConj (cc0 K) x, complexConj_symm]
  · have : (f (y, 1)).2 = 1 := by
      show 1 / Units.map _ 1 = 1
      simp
    refine (c3 ⟨f (y, 1), show (f (y, 1)).2 ∈ Uf v₀ h0 by rw [this]; exact one_mem _⟩).trans (Finset.prod_congr rfl fun w _ => ?_)
    rw [← ideleConj_complexConj_complex (y, 1)]; rfl
  · have n : ∀ w ≠ v, ev w (localIdeleEmbedding₂ v y).2.val = 1 := fun w h => ev_update_ne h 1 _
    have n' : ∀ w ≠ v, plE (cc0 K) w ≠ v := fun w h e' => h ((plE (cc0 K)).injective (e'.trans e.symm))
    have m : ∀ w, ev w (f (localIdeleEmbedding₂ v y)).2.val * ev w (cjI (cc0 K) (localIdeleEmbedding₂ v y)).2.val = ev w (localIdeleEmbedding₂ v y).2.val := fun w => by
      rw [← map_mul, ← Units.val_mul, ← Prod.snd_mul, hf, div_mul_cancel]
    rw [Hecke.loc_apply]
    refine (c3 ⟨f (localIdeleEmbedding₂ v y), mem_integralFiniteAdeleUnits_iff.2 fun w => ?_, ?_⟩).trans (Finset.prod_eq_one fun w _ => ?_)
    · have := congrArg norm (m w)
      rw [norm_mul, norm_eval_ideleConj] at this
      by_cases h : w = v
      · rw [show plE (cc0 K) w = w from h ▸ e] at this
        exact (mul_eq_right₀ (left_ne_zero_of_mul_eq_one (nrm_mul_inv _ w))).1 this
      · simpa [n w h, n _ (n' w h)] using this
    · have := m v₀
      rw [n _ hv.symm, show ev v₀ (cjI (cc0 K) (localIdeleEmbedding₂ v y)).2.val = 1 from
        (congrArg (completionTransportEquiv (cc0 K) v₀) (n _ (n' _ hv.symm))).trans (map_one _), mul_one] at this
      show ‖ev v₀ (f (localIdeleEmbedding₂ v y)).2.val - 1‖ < ε
      simpa [this] using h0
    · show ((localIdeleEmbedding₂ v y).1.2 w / (cjI (cc0 K) (localIdeleEmbedding₂ v y)).1.2 w) ^ a w = 1
      simp [ideleConj_complexConj_complex, localIdeleEmbedding₂]
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory in
theorem heckeCM (W : WeilGroupTheorems) (B : Bas) (H : LocalLanglandsGL) (O : T.ParOps) : T.HeckeCM := by
  intro k fd
  let _ : NumberField k := { to_finiteDimensional := fd }
  intro _ a ha
  obtain ⟨ψ, v₀, h1, h2, h3⟩ := exists_cm (K := k) fun w => -a w.1.embedding
  have pc : ∀ w, ψ.cusp.parC w = {(-2 * a w.1.embedding, 0)} := fun w => ψ.complexParam_cusp_eq B.locInf w _ _ fun z => by
    rw [co_eq, iC, h2, Finset.prod_eq_single w (fun w' _ h => by simp [h]) (by simp), chC, mul_zero,
      Complex.cpow_zero, mul_one, neg_mul_comm, zpow_mul]
    simp only [Pi.mulSingle_eq_same, Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, unitsConj_val]
    congr 1
    have := z.ne_zero
    rw [zpow_two, div_mul_div_comm, ← sq (‖(z : ℂ)‖ : ℂ), ← Complex.mul_conj', mul_div_mul_left _ _ this]
  have pe : ∀ τ, ψ.cusp.parameterAtEmbedding τ = {(-2 * a τ, 0)} := fun τ => by
    rw [embeddingParam_eq_embeddingCases]
    rcases emb_tri τ with ⟨w, -⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact isEmptyElim w
    · rw [embeddingCases_complex, pc]
    · rw [embeddingCases_conj, pc, ha]; simp
  have wt : ψ.cusp.Wt fun τ _ => a τ := fun τ => ⟨fun _ _ _ => le_rfl, by
    have : ψ.cusp.inf τ = pz (ψ.cusp.parameterAtEmbedding τ) := by
      rw [Cusp.inf, Cusp.parameterAtEmbedding]
      split_ifs <;> simp [pz, antiholomorphicExponents, sub_eq_add_neg, neg_div]
    rw [this, pe]; simp [pz, rhoB]; ring⟩
  refine ⟨ψ, ψ.unitary_of ?_, ⟨⟨_, wt⟩, Subtype.ext ?_⟩, wt, pe, fun c hc => ?_⟩
  · rw [aI, h2, Finset.prod_eq_one fun w _ => ?_]
    · simp
    · rw [div_eq_one.2 (Units.ext (by simp [unitsConj_val, ← Complex.exp_conj])), one_zpow]
  · rw [Cusp.dual_val, (isConj_iff _).1 (ψ.cusp.isConj_cusp_conj _)]
    show Submodule.map _ (Submodule.span _ _) = Submodule.map _ (Submodule.span _ _)
    rw [Submodule.map_span, Submodule.map_span, Set.image_singleton, Set.image_singleton]
    congr 2; funext g
    simp only [LinearMap.funLeft_apply, adelicDet_adelicTransport, adelicDet_adelicOuterInvolution, h1, map_inv]
  refine GaloisRepresentationBasics.ae_mono (GaloisRepresentationBasics.cof_ae fd (eventually_cofinite_ne v₀)) fun P hP h s => ?_
  obtain ⟨φ, hφ⟩ := hc
  have e : ∀ x : k, (cc0 k x : Qb) = c x := fun x => φ.injective
    ((IsCMField.complexEmbedding_complexConj k (φ.comp (algebraMap k Qb)) x).trans (hφ _).symm)
  have o : Over (cc0 k) (ptP k fd P hP).v (ptP k fd P hP).v := fun b =>
    (GaloisRepresentationBasics.under_tr (P := P) _ e b).trans (by rw [← s.under]; rfl)
  rw [FC.sat, dif_pos hP]
  have := (O 1 (ptP k fd P hP) ψ.cusp).2.2.2.1
  refine (congrArg _ (this.trans (congrArg _ ((Hecke.par_cusp B.locF H (ptP k fd P hP) ψ).trans
    (congrArg _ (h3 _ (h hP) o.eq.symm)))))).trans ?_
  refine (GaloisRepresentationBasics.sat_shift _ _).trans ((congrArg _ (satake_localCharacterParam W.weil W.rc (ptP k fd P hP) (c := 1)
    continuous_const)).trans ?_)
  simp
end AutomorphicRepresentationsGL
