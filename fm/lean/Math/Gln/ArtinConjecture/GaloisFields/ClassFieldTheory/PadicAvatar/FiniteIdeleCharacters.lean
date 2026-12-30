import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.LocalIdeles
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.LocalIdeleConjugation
open AutomorphicRepresentationsGL (ev abF)
open AdelicSymplecticBasics (Fv toV)
open ArtinGalois.AutZ
variable {K : Type} [Field K] [NumberField K]

def prF (x : Kˣ) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := Units.map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)).toMonoidHom x

theorem infExt_exists : ∃ e : (K →+* ℂ) → InfiniteAdeles₂ K →+* ℂ, InfExt e := by
  refine ⟨fun σ => if (InfinitePlace.mk σ).embedding = σ then
      (InfinitePlace.Completion.extensionEmbedding (InfinitePlace.mk σ)).comp (Pi.evalRingHom _ (InfinitePlace.mk σ))
    else ((starRingEnd ℂ).comp (InfinitePlace.Completion.extensionEmbedding (InfinitePlace.mk σ))).comp
      (Pi.evalRingHom _ (InfinitePlace.mk σ)), fun σ => ⟨?_, fun x => ?_⟩⟩
  · dsimp only
    split_ifs
    · exact (InfinitePlace.Completion.isometry_extensionEmbedding _).continuous.comp (continuous_apply _)
    · exact Complex.continuous_conj.comp
        ((InfinitePlace.Completion.isometry_extensionEmbedding _).continuous.comp (continuous_apply _))
  · dsimp only
    split_ifs with h
    · show InfinitePlace.Completion.extensionEmbedding _ ((x : (InfinitePlace.mk σ).Completion)) = _
      rw [InfinitePlace.Completion.extensionEmbedding_coe, h]; rfl
    · show starRingEnd ℂ (InfinitePlace.Completion.extensionEmbedding _ ((x : (InfinitePlace.mk σ).Completion))) = _
      rw [InfinitePlace.Completion.extensionEmbedding_coe]
      exact RingHom.congr_fun ((InfinitePlace.embedding_mk_eq σ).resolve_left h) x ▸ Complex.conj_conj _

theorem infExt_unique {e e' : (K →+* ℂ) → InfiniteAdeles₂ K →+* ℂ} (h : InfExt e) (h' : InfExt e') : e = e' :=
  funext fun σ => DFunLike.coe_injective
    ((InfiniteAdeleRing.denseRange_algebraMap K).equalizer (h σ).1 (h' σ).1
      (funext fun x => ((h σ).2 x).trans ((h' σ).2 x).symm))

theorem rat_split (x : Kˣ) : Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom x =
    ofInf (Units.map (algebraMap K (InfiniteAdeles₂ K)).toMonoidHom x) * ofFin (prF x) :=
  Units.ext (Prod.ext (mul_one _).symm (one_mul _).symm)

theorem ofFin_mul (a b : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : ofFin (a * b) = ofFin a * ofFin b :=
  map_mul (Units.map (MonoidHom.inr (InfiniteAdeles₂ K) (FiniteAdeles₇ K))) a b
theorem ofFin_one : ofFin (1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) = (1 : (RamanujanSelberg.Ad K)ˣ) := map_one (Units.map (MonoidHom.inr (InfiniteAdeles₂ K) (FiniteAdeles₇ K)))

def muF (χ : HeckeCharacter₂ K) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ →* ℂˣ where
  toFun y := χ.χ (ofFin y)
  map_one' := by rw [ofFin_one, map_one]
  map_mul' a b := by rw [ofFin_mul, map_mul]

theorem alg_rat (χ : HeckeCharacter₂ K) (wt : (K →+* ℂ) → ℤ) (h : χ.Alg wt) (x : Kˣ) :
    (∏ σ : K →+* ℂ, σ (x : K) ^ wt σ) * (χ.χ (ofFin (prF x)) : ℂ) = 1 := by
  obtain ⟨e, he⟩ := infExt_exists (K := K)
  have h2 := χ.triv x
  rw [rat_split, map_mul] at h2
  have h3 := congrArg Units.val h2
  rw [Units.val_mul, h e he] at h3
  simpa [(he _).2] using h3

theorem ofFin_cont : Continuous (ofFin (K := K)) := Continuous.units_map _ (continuous_const.prodMk continuous_id)
theorem finPart_cont : Continuous (finPart (K := K)) := Continuous.units_map _ continuous_snd

theorem locId_eq (w : RamanujanSelberg.Pl K) (y : (Fv K w)ˣ) : locId w y = ofFin (finId w y) := by
  refine Units.ext (Prod.ext ?_ rfl)
  show ((RamanujanSelberg.finitePlaceEmbedding (n := 1) w (RamanujanSelberg.blockScalarDiagonal 1 y)).val.det).1 = 1
  rw [Matrix.det_fin_one]
  show (1 : InfiniteAdeles₂ K) + 0 = 1
  rw [add_zero]

def finitePartHom : (RamanujanSelberg.Ad K)ˣ →* (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ where
  toFun := finPart
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

theorem finiteIdeleAbs_localIdele (w : RamanujanSelberg.Pl K) (y : (Fv K w)ˣ) : abF (finId w y) = ‖(y : Fv K w)‖ := by
  rw [abF, finprod_eq_single _ w fun u hu => by rw [ev_finId_ne hu, norm_one], ev_finId_self]

theorem continuous_finiteIdeleAbs : Continuous (abF (K := K)) := AutomorphicRepresentationsGL.isLocallyConstant_finiteIdeleNorm.continuous

theorem isNu_fin (ν : HeckeCharacter₂ K) (h : IsNu ν) (y : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : (ν.χ (ofFin y) : ℂ) = (abF y : ℝ) := by
  let H : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ :=
    { carrier := {y | (ν.χ (ofFin y) : ℂ) = (abF y : ℝ)}
      one_mem' := by
        show (muF ν 1 : ℂ) = _
        simp [AutomorphicRepresentationsGL.finiteIdelicNorm_one]
      mul_mem' := fun {a b} (ha : (muF ν a : ℂ) = _) (hb : (muF ν b : ℂ) = _) => by
        show (muF ν (a * b) : ℂ) = _
        simp [AutomorphicRepresentationsGL.finiteIdelicNorm_mul, ha, hb]
      inv_mem' := fun {a} (ha : (muF ν a : ℂ) = _) => by
        have e : abF a⁻¹ = (abF a)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← AutomorphicRepresentationsGL.finiteIdelicNorm_mul, inv_mul_cancel, AutomorphicRepresentationsGL.finiteIdelicNorm_one])
        show (muF ν a⁻¹ : ℂ) = _
        simp [e, ha] }
  refine mem_of_local H ?_ y fun v => ?_
  · exact isClosed_eq (Units.continuous_val.comp (ν.cont.comp ofFin_cont)) (Complex.continuous_ofReal.comp continuous_finiteIdeleAbs)
  · show (ν.χ (ofFin (finId v (evU v y))) : ℂ) = _
    rw [← locId_eq, h.2, finiteIdeleAbs_localIdele]

theorem prod_infinite_mul_finiteIdeleAbs_principal (x : Kˣ) : (∏ w : InfinitePlace K, w (x : K) ^ w.mult) * abF (prF x) = 1 := by
  rw [← prod_abs_eq_one (K := K) x.ne_zero, ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  rfl

theorem prod_norm_emb (x : K) : ∏ σ : K →+* ℂ, ‖σ x‖ = ∏ w : InfinitePlace K, w x ^ w.mult := by
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun σ : K →+* ℂ => ‖σ x‖)]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => w x) fun σ hσ => by rw [← (Finset.mem_filter.1 hσ).2]; rfl,
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem isNu_nu (hpos : ∀ x : K, ∏ σ : K →+* ℂ, σ x = ((∏ σ : K →+* ℂ, ‖σ x‖ : ℝ) : ℂ)) : IsNu (nu K) := by
  refine Classical.epsilon_spec (p := IsNu (K := K)) ?_
  obtain ⟨e, he⟩ := infExt_exists (K := K)
  let F : (RamanujanSelberg.Ad K) →* ℂ :=
    { toFun := fun z => ∏ σ : K →+* ℂ, e σ z.1
      map_one' := by
        show ∏ σ : K →+* ℂ, e σ (1 : InfiniteAdeles₂ K) = 1
        simp
      map_mul' := fun a b => by
        show ∏ σ : K →+* ℂ, e σ (a.1 * b.1 : InfiniteAdeles₂ K) = _
        simp [Finset.prod_mul_distrib] }
  let A : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ →* ℂˣ :=
    { toFun := fun y => Units.mk0 ((abF y : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 (AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ y).ne')
      map_one' := Units.ext (by simp [AutomorphicRepresentationsGL.finiteIdelicNorm_one])
      map_mul' := fun a b => Units.ext (by simp [AutomorphicRepresentationsGL.finiteIdelicNorm_mul]) }
  let χ : (RamanujanSelberg.Ad K)ˣ →* ℂˣ := Units.map F * A.comp finitePartHom
  have hv : ∀ z, (χ z : ℂ) = (∏ σ : K →+* ℂ, e σ z.val.1) * (abF (finPart z) : ℝ) := fun z => rfl
  have hc : Continuous χ := by
    have h1 : Continuous fun z : (RamanujanSelberg.Ad K)ˣ => (χ z : ℂ) := by
      simp only [hv]
      exact (continuous_finset_prod _ fun σ _ => (he σ).1.comp (continuous_fst.comp Units.continuous_val)).mul
        (Complex.continuous_ofReal.comp (continuous_finiteIdeleAbs.comp finPart_cont))
    exact Units.continuous_iff.2 ⟨h1, (h1.inv₀ fun z => (χ z).ne_zero).congr fun z => (Units.val_inv_eq_inv_val _).symm⟩
  refine ⟨⟨χ, hc, fun x => Units.ext ?_⟩, ?_, fun w y => ?_⟩
  · rw [hv]
    show (∏ σ : K →+* ℂ, e σ (algebraMap K (InfiniteAdeles₂ K) (x : K))) * (abF (prF x) : ℝ) = 1
    simp only [(he _).2]
    rw [hpos, prod_norm_emb, ← Complex.ofReal_mul, prod_infinite_mul_finiteIdeleAbs_principal, Complex.ofReal_one]
  · intro e' he' u
    obtain rfl := infExt_unique he he'
    rw [hv]
    have e1 : finPart (ofInf u) = (1 : (FiniteAdeles₇ K)ˣ) := Units.ext rfl
    rw [e1, AutomorphicRepresentationsGL.finiteIdelicNorm_one]
    simp [ofInf]
  · rw [hv, locId_eq]
    have e1 : finPart (ofFin (finId w y)) = finId w y := Units.ext rfl
    have e2 : (ofFin (finId w y)).val.1 = (1 : InfiniteAdeles₂ K) := rfl
    rw [e1, e2, finiteIdeleAbs_localIdele]
    simp [-Complex.ofReal_mul]

theorem pow_mem_open (H : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (hH : IsOpen (H : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ)) (hK : ∀ x, prF x ∈ H)
    (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : ∃ n : ℕ, 0 < n ∧ z ^ n ∈ H := by
  obtain ⟨C, hC, h⟩ := AutomorphicRepresentationsGL.idele_cpt (K := K)
  haveI : DiscreteTopology ((AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ ⧸ H) := QuotientGroup.discreteTopology hH
  have hc : Continuous fun x : AutomorphicRepresentationsGL.IdeleGroup₃ K => ((x.2 : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ ⧸ H) :=
    continuous_quotient_mk'.comp continuous_snd
  haveI : Finite ((AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ ⧸ H) := by
    refine Set.finite_univ_iff.1 (((hC.image hc).finite_of_discrete).subset ?_)
    intro a _
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨q, τ, e⟩ := h (1, y)
    refine ⟨_, e, (QuotientGroup.eq).2 ?_⟩
    have e2 : (AutomorphicRepresentationsGL.principalIdele₂ K q * AutomorphicRepresentationsGL.aI τ * ((1, y) : AutomorphicRepresentationsGL.IdeleGroup₃ K)).2 = prF q * y := by
      refine Units.ext ?_
      simp [AutomorphicRepresentationsGL.principalIdele₂, AutomorphicRepresentationsGL.aI, prF]
    rw [e2]; simpa [mul_inv_rev, mul_comm, mul_left_comm] using H.inv_mem (hK q)
  exact ⟨H.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, H.pow_index_mem z⟩

theorem no_small' {z : ℂ} (h : ∀ k : ℕ, ‖z ^ k - 1‖ < 1 / 2) : z = 1 := by
  have b : ∀ k : ℕ, 1 / 2 < ‖z‖ ^ k ∧ ‖z‖ ^ k < 2 := fun k => by
    have h1 := abs_norm_sub_norm_le (z ^ k) 1
    rw [norm_pow, norm_one] at h1
    have := abs_le.1 h1
    constructor <;> linarith [h k]
  have hz : ‖z‖ = 1 := by
    rcases lt_trichotomy ‖z‖ 1 with h1 | h1 | h1
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) h1
      linarith [(b n).1]
    · exact h1
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt 2 h1
      linarith [(b n).2]
  exact AdelicSymplecticBasics.no_small hz fun k => (h k).trans (by norm_num)

theorem hc_open (μ : HeckeCharacter₂ K) : IsOpen ((muF μ).ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) := by
  have hcs : CompactSpace (AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K) := isCompact_iff_compactSpace.1 AutomorphicRepresentationsGL.isCompact_UO
  have td : TotallyDisconnectedSpace (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := ⟨fun s _ hs a ha b hb => AutomorphicRepresentationsGL.ext_ev fun v =>
    (hs.image _ (AutomorphicRepresentationsGL.ev_cont v).continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩⟩
  have td' : TotallyDisconnectedSpace (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := ⟨fun s _ hs a ha b hb => Units.ext
    ((hs.image _ Units.continuous_val.continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)⟩
  have c : Continuous fun y : AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K => (μ.χ (ofFin y.1) : ℂ) :=
    Units.continuous_val.comp (μ.cont.comp (ofFin_cont.comp continuous_subtype_val))
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K) (U := {y | ‖(μ.χ (ofFin y.1) : ℂ) - 1‖ < 1 / 2})
    (isOpen_lt (c.sub continuous_const).norm continuous_const) (by
      show ‖(muF μ 1 : ℂ) - 1‖ < 1 / 2
      simp)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset
    ((AutomorphicRepresentationsGL.isOpen_integralFiniteAdeleUnits.isOpenMap_subtype_val _ U.isOpen).mem_nhds ⟨1, one_mem U, rfl⟩) ?_)
  rintro _ ⟨y, hy, rfl⟩
  refine Units.ext (no_small' fun k => ?_)
  have := hU (pow_mem hy k)
  change ‖(muF μ (((y ^ k : AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K)) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : ℂ) - 1‖ < 1 / 2 at this
  simpa using this

end ArtinGaloisProofs.LocalIdeleConjugation
