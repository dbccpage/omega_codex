import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.Criticality
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.PadicHeckeCharacter₂
open ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.KatzArtinCriticality
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

def fin (η : AutomorphicRepresentationsGL.Hecke K) : (FiniteAdeles₆ K)ˣ →* ℂˣ := η.χ.comp (MonoidHom.inr _ _)

theorem fin_apply (η : AutomorphicRepresentationsGL.Hecke K) (y : (FiniteAdeles₆ K)ˣ) : fin η y = η.χ (1, y) := rfl

theorem fin_ker {η : AutomorphicRepresentationsGL.Hecke K} {k : (K →+* ℂ) → ℤ} (al : LocalCoefficients.Alg η (-k)) :
    ∀ᶠ y in 𝓝 (1 : (FiniteAdeles₆ K)ˣ), fin η y = 1 := by
  let ν : WeilDeligneTheory.IdeleGroup₄ K →* ℂˣ := η.χ * ∏ τ, WeilDeligneTheory.R.archimedeanComponentAt τ ^ (-k τ)
  have e : ∀ x, ν x = η.χ x * ∏ τ, WeilDeligneTheory.R.archimedeanComponentAt τ x ^ (-k τ) := fun x => by simp [ν]
  have c : Continuous ν :=
    (η.cont.mul (continuous_finsetProd _ fun τ _ => (WeilDeligneTheory.R.iAt_cont τ).zpow _)).congr fun x => (e x).symm
  have p0 : ∀ x, LocalCoefficients.Gal.Pos x → ν (x, 1) = 1 := fun x p => by
    rw [e, al (x, 1) rfl p, ← Finset.prod_mul_distrib]; simp
  have t : Tendsto (fun y : (FiniteAdeles₆ K)ˣ => ((1, y) : WeilDeligneTheory.IdeleGroup₄ K)) (𝓝 1) (𝓝 1) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [t.eventually (LocalCoefficients.Gal.open_ker c p0)] with y hy
  rw [e, Finset.prod_eq_one fun τ _ => by rw [WeilDeligneTheory.R.iAt_fin τ rfl, one_zpow], mul_one] at hy
  exact hy

theorem tendsto_units {α : Type} {l : Filter α} {f : α → (FiniteAdeles₆ K)ˣ} {y : (FiniteAdeles₆ K)ˣ}
    (a : Tendsto (fun x => (f x).val) l (𝓝 y.val)) (b : Tendsto (fun x => (f x)⁻¹.val) l (𝓝 y⁻¹.val)) :
    Tendsto f l (𝓝 y) :=
  Units.isInducing_embedProduct.tendsto_nhds_iff.2
    (a.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp b))

theorem exists_near {U : Set (FiniteAdeles₆ K)ˣ} (hU : U ∈ 𝓝 1) : ∃ n, ∀ y, Near (p := p) n y → y ∈ U := by
  by_contra h
  push Not at h
  choose y hy hn using h
  have t (w : FinitePlaceType K) : Tendsto (fun n => (y n).val w) atTop (𝓝 1) := by
    by_cases hw : (p : 𝓞 K) ∈ w.asIdeal
    · exact tendsto_def.2 fun s hs => (eventually_of_nhds p w hw hs).mono fun n hn' => hn' _ ((hy n w).1 hw)
    · exact tendsto_const_nhds.congr fun n => ((hy n w).2 hw).symm
  have g : glue₀ (placesAboveP K p) (fun _ => 1) = (1 : FiniteAdeles₆ K) := ArtinSoluble.Z.K.Ad.ev_ext fun w => by
    rw [map_one]; exact ite_self 1
  have a : Tendsto (fun n => cut (placesAboveP K p) (y n)) atTop (𝓝 1) := by
    refine tendsto_units ?_ ?_
    · have := ((continuous_glue₀ (placesAboveP K p)).tendsto _).comp (tendsto_pi_nhds.2 t)
      rw [g] at this
      exact this
    · have := ((continuous_glue₀ (placesAboveP K p)).tendsto _).comp
        (tendsto_pi_nhds.2 fun w => (t w).inv₀ one_ne_zero)
      simp only [inv_one, g] at this
      refine this.congr fun n => ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
      show (if w ∈ _ then _ else 1) = (if w ∈ _ then _ else 1)
      split_ifs
      · rw [Units.val_inv_eq_inv_val]; rfl
      · rfl
  obtain ⟨n, hm⟩ := (a.eventually hU).exists
  exact hn n (by rwa [Near.cut_eq (hy n)] at hm)

theorem tendsto_cut_all {y : (FiniteAdeles₆ K)ˣ} (h : ∀ w, Valued.v (y.val w) = 1) :
    Tendsto (fun P : Finset (FinitePlaceType K) => cut P y) atTop (𝓝 y) := by
  have main : ∀ z : FiniteAdeles₆ K, (hz : ∀ w, z w ∈ w.adicCompletionIntegers K) →
      Tendsto (fun P : Finset (FinitePlaceType K) => glue₀ P fun w => z w) atTop (𝓝 z) := fun z hz => by
    let g (P : Finset (FinitePlaceType K)) (w : FinitePlaceType K) : (w.adicCompletionIntegers K : Set (w.adicCompletion K)) :=
      if w ∈ P then ⟨z w, hz w⟩ else ⟨1, one_mem _⟩
    let g₀ (w : FinitePlaceType K) : (w.adicCompletionIntegers K : Set (w.adicCompletion K)) := ⟨z w, hz w⟩
    have t : Tendsto g atTop (𝓝 g₀) := tendsto_pi_nhds.2 fun w => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop {w}] with P hP
      exact (if_pos (hP (Finset.mem_singleton_self w))).symm
    have e₀ : ArtinSoluble.Z.K.Ad.str g₀ = z := ArtinSoluble.Z.K.Ad.ev_ext fun w => rfl
    have := (ArtinSoluble.Z.K.Ad.continuous_str.tendsto g₀).comp t
    rw [e₀] at this
    refine this.congr fun P => ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
    show ((if w ∈ P then _ else _ : (w.adicCompletionIntegers K : Set (w.adicCompletion K))) :
      w.adicCompletion K) = if w ∈ P then z w else 1
    split_ifs <;> rfl
  have inv (w : FinitePlaceType K) : y⁻¹.val w = (y.val w)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      show (y⁻¹.val * y.val) w = 1
      rw [Units.inv_mul]; rfl)
  refine tendsto_units (main _ fun w => (h w).le) ?_
  refine (main _ fun w => show Valued.v (y⁻¹.val w) ≤ 1 by rw [inv, map_inv₀, h, inv_one]).congr fun P =>
    ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
  show (if w ∈ P then _ else 1) = (if w ∈ P then _ else 1)
  split_ifs <;> rfl

theorem fin_cut_one {η : AutomorphicRepresentationsGL.Hecke K} {S : Set (FinitePlaceType K)} (ur : ∀ w, w ∉ S → η.Unr w) {y : (FiniteAdeles₆ K)ˣ}
    (h : ∀ w, (w ∈ S → y.val w = 1) ∧ (w ∉ S → Valued.v (y.val w) = 1)) (P : Finset (FinitePlaceType K)) :
    fin η (cut P y) = 1 := by
  induction P using Finset.induction_on with
  | empty =>
    have : cut ∅ y = 1 := ArtinAllFieldsLemmas.KatzArtinCriticality.ext fun w => rfl
    rw [this, map_one]
  | insert w P m ih =>
    have : cut (insert w P) y = cut {w} y * cut P y := ArtinAllFieldsLemmas.KatzArtinCriticality.ext fun v => by
      rw [ArtinAllFieldsLemmas.KatzArtinCriticality.mul_apply, cut_apply, cut_apply, cut_apply]
      by_cases hv : v = w
      · subst hv; simp [m]
      · simp [hv]
    rw [this, map_mul, ih, mul_one]
    by_cases hw : w ∈ S
    · have : cut {w} y = 1 := ArtinAllFieldsLemmas.KatzArtinCriticality.ext fun v => by
        rw [cut_apply, ArtinAllFieldsLemmas.KatzArtinCriticality.one_apply]
        split_ifs with hv
        · rw [Finset.mem_singleton.1 hv]; exact (h w).1 hw
        · rfl
      rw [this, map_one]
    · let x : (w.adicCompletion K)ˣ := Units.map (ev w).toMonoidHom y
      have e : ((1, cut {w} y) : AutomorphicRepresentationsGL.IdeleGroup₃ K) = AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x := Prod.ext rfl
        (ArtinAllFieldsLemmas.KatzArtinCriticality.ext fun v => by
          by_cases hv : v = w
          · subst hv
            rw [cut_apply, if_pos (Finset.mem_singleton_self _)]
            show _ = AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd v 1 x.val)
            rw [AutomorphicRepresentationsGL.ev_update_self]; rfl
          · rw [cut_apply, if_neg (mt Finset.mem_singleton.1 hv)]
            show _ = AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd w 1 x.val)
            rw [AutomorphicRepresentationsGL.ev_update_ne hv, map_one])
      rw [fin_apply, e, ← AutomorphicRepresentationsGL.Hecke.loc_apply]
      refine ur w hw x ?_
      have hv : Valued.v (x.val) = 1 := by
        show Valued.v (y.val w) = 1
        exact (h w).2 hw
      refine le_antisymm (Valued.toNormedField.norm_le_one_iff.2 hv.le) ?_
      exact Valued.toNormedField.one_le_norm_iff.2 hv.ge

theorem fin_unitsOut {η : AutomorphicRepresentationsGL.Hecke K} {k : (K →+* ℂ) → ℤ} (al : LocalCoefficients.Alg η (-k)) {S : Set (FinitePlaceType K)}
    (ur : ∀ w, w ∉ S → η.Unr w) {y : (FiniteAdeles₆ K)ˣ}
    (h : ∀ w, (w ∈ S → y.val w = 1) ∧ (w ∉ S → Valued.v (y.val w) = 1)) : fin η y = 1 := by
  have v (w : FinitePlaceType K) : Valued.v (y.val w) = 1 := by
    by_cases hw : w ∈ S
    · rw [(h w).1 hw, map_one]
    · exact (h w).2 hw
  have t : Tendsto (fun P => (cut P y)⁻¹ * y) atTop (𝓝 1) := by
    simpa using (tendsto_cut_all v).inv.mul_const y
  obtain ⟨P, hP⟩ := (t.eventually (fin_ker al)).exists
  rwa [map_mul, map_inv, fin_cut_one ur h, inv_one, one_mul] at hP

theorem emb_mul (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) (x y : FiniteAdeles₆ K) :
    ArtinSoluble.Z.K.padicEmb ι σ (x * y) = ArtinSoluble.Z.K.padicEmb ι σ x * ArtinSoluble.Z.K.padicEmb ι σ y := by
  obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι σ
  obtain ⟨e, -, -, -, he⟩ := ArtinSoluble.Z.K.padicEmb_spec hw
  rw [he, he, he, ← map_mul]; rfl

theorem emb_one_of (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) {x : FiniteAdeles₆ K}
    (h : ∀ w : FinitePlaceType K, (p : 𝓞 K) ∈ w.asIdeal → x w = 1) : ArtinSoluble.Z.K.padicEmb ι σ x = 1 := by
  obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι σ
  obtain ⟨e, -, -, -, he⟩ := ArtinSoluble.Z.K.padicEmb_spec hw
  rw [he, h w ((ArtinSoluble.Z.K.exists_induces ι w).1 ⟨σ, hw⟩), map_one]

theorem emb_cont (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) : Continuous (ArtinSoluble.Z.K.padicEmb ι σ) := by
  obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι σ
  obtain ⟨e, c, -, -, he⟩ := ArtinSoluble.Z.K.padicEmb_spec hw
  exact (c.comp (ArtinSoluble.Z.K.Ad.continuous_ev w)).congr fun x => (he x).symm

def padicAvatarCharacter (ι : ℂ →+* ℂ_[p]) (η : AutomorphicRepresentationsGL.Hecke K) (k : (K →+* ℂ) → ℤ) : (FiniteAdeles₆ K)ˣ →* ℂ_[p]ˣ where
  toFun y := Units.mk0 (ι (fin η y : ℂ) * ∏ σ, ArtinSoluble.Z.K.padicEmb ι σ y.val ^ k σ)
    (mul_ne_zero ((map_ne_zero ι).2 (Units.ne_zero _))
      (Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ (emb_ne_zero ι σ y)))
  map_one' := Units.ext (by
    simp [show ∀ σ : K →+* ℂ, ArtinSoluble.Z.K.padicEmb ι σ (1 : FiniteAdeles₆ K) = 1 from fun σ => emb_one_of ι σ fun w _ => rfl])
  map_mul' x y := Units.ext (by
    simp only [Units.val_mk0, Units.val_mul, map_mul, emb_mul, mul_zpow, Finset.prod_mul_distrib]
    ring)

theorem padicAvatar_coe_eq (ι : ℂ →+* ℂ_[p]) (η : AutomorphicRepresentationsGL.Hecke K) (k : (K →+* ℂ) → ℤ) (y : (FiniteAdeles₆ K)ˣ) :
    (padicAvatarCharacter ι η k y : ℂ_[p]) = ι (fin η y : ℂ) * ∏ σ, ArtinSoluble.Z.K.padicEmb ι σ y.val ^ k σ := rfl

theorem continuous_padicAvatar (ι : ℂ →+* ℂ_[p]) {η : AutomorphicRepresentationsGL.Hecke K} {k : (K →+* ℂ) → ℤ} (al : LocalCoefficients.Alg η (-k)) :
    Continuous fun y => (padicAvatarCharacter ι η k y : ℂ_[p]) := by
  simp only [padicAvatar_coe_eq]
  refine .mul (continuous_iff_continuousAt.2 fun y => ?_) (continuous_finsetProd _ fun σ _ =>
    ((emb_cont ι σ).comp Units.continuous_val).zpow₀ _ fun z => .inl (emb_ne_zero ι σ z))
  have t : Tendsto (fun z => y⁻¹ * z) (𝓝 y) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 y)).const_mul y⁻¹
  refine continuousAt_const.congr ?_ (f := fun _ => ι (fin η y : ℂ))
  filter_upwards [t.eventually (fin_ker al)] with z hz
  rw [map_mul, map_inv, inv_mul_eq_one] at hz
  rw [hz]

theorem padicAvatar_principal_eq_one (ι : ℂ →+* ℂ_[p]) {η : AutomorphicRepresentationsGL.Hecke K} {k : (K →+* ℂ) → ℤ} (tc : IsTotallyComplex K)
    (al : LocalCoefficients.Alg η (-k)) (a : Kˣ) : padicAvatarCharacter ι η k (Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom a) = 1 := by
  let y : (FiniteAdeles₆ K)ˣ := Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom a
  let x : AutomorphicRepresentationsGL.IdeleGroup₃ K := ((AutomorphicRepresentationsGL.principalIdele₂ K a).1, 1)
  have inf : η.χ x = ∏ τ, WeilDeligneTheory.R.archimedeanComponentAt τ x ^ k τ := by
    simpa using al x rfl fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (tc.isComplex w.1))
  have hi (τ : K →+* ℂ) : (WeilDeligneTheory.R.archimedeanComponentAt τ x : ℂ) = τ a := WeilDeligneTheory.R.archimedeanComponentAt_principal τ a
  have e : η.χ x * fin η y = 1 := by
    rw [fin_apply, ← map_mul, show x * ((1, y) : AutomorphicRepresentationsGL.IdeleGroup₃ K) = AutomorphicRepresentationsGL.principalIdele₂ K a from Prod.ext (mul_one _) (one_mul _)]
    exact η.triv a
  have e' : (η.χ x : ℂ) * fin η y = 1 := by rw [← Units.val_mul, e, Units.val_one]
  refine Units.ext ?_
  rw [padicAvatar_coe_eq, Units.val_one]
  have hp : ∏ σ, ArtinSoluble.Z.K.padicEmb ι σ y.val ^ k σ = ι (η.χ x : ℂ) := by
    rw [inf, Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hi]
    exact congrArg (· ^ k σ) (padicEmb_algebraMap₂ ι σ a)
  rw [hp, ← map_mul, mul_comm, e', map_one]

end ArtinAllFieldsLemmas.PadicHeckeCharacter₂

open ArtinAllFieldsLemmas.PadicHeckeCharacter₂ in
theorem ArtinAllFieldsProofs.Z.G.heckePadicAll_holds : ArtinAllFieldsProofs.Z.G.HeckePadicAll := by
  unfold ArtinAllFieldsProofs.Z.G.HeckePadicAll ArtinAllFieldsProofs.Z.G.HeckePadic
  intro p _ ι K _ _ tc S hS η k al ur
  refine ⟨exists_near (fin_ker al), ?_⟩
  have cl : ArtinAllFieldsProofs.Z.clKer K S ≤ (padicAvatarCharacter ι η k).ker := by
    refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) ?_
    · rintro _ ⟨a, rfl⟩
      exact padicAvatar_principal_eq_one ι tc al a
    · refine (Subgroup.closure_le _).2 fun y hy => Units.ext ?_
      rw [padicAvatar_coe_eq, fin_unitsOut al ur hy]
      simp [emb_one_of ι _ fun w hw => (hy w).1 (hS w hw)]
    · have : ((padicAvatarCharacter ι η k).ker : Set _) = (fun y => (padicAvatarCharacter ι η k y : ℂ_[p])) ⁻¹' {1} :=
        Set.ext fun y => Units.ext_iff
      rw [this]
      exact isClosed_singleton.preimage (continuous_padicAvatar ι al)
  refine ⟨QuotientGroup.lift _ (padicAvatarCharacter ι η k) cl, ?_, fun y => rfl⟩
  exact (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_padicAvatar ι al)
