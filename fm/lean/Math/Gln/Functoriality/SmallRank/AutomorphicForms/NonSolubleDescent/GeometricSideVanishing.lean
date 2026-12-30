import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.NonvanishingTestFunction
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.RegularElements
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.TraceFunctionsOnWeilElements
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.CyclicBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.CyclicDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.HeckeCharacterRestriction
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.PadicGroups.Characters.TraceFactorisation
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.TwistedClasses
section
open scoped NumberField Topology ENNReal Classical
open MeasureTheory Filter Matrix NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI cjE)
theorem gV : GeometricSideVanishes₂ := by
  intro H _ _ _ _ _ _ _ _ Γ _ μ _ _ D 𝒩 hD hv hfin θ m φ hθ hm cφ sφ hC hT
  exact GeometricSideOrbits.integral_multiplier_mul_kernel_eq_zero hD hv hfin hθ hm cφ sφ hC hT
namespace GeometricSideOrbits
theorem cen_aux {G : Type} [Group G] (R Δ B a d : G) (ha : ∀ g, Commute a g) (hd : ∀ g, Commute d g) :
    (R * a)⁻¹ * (Δ * d) * (B * a) = R⁻¹ * Δ * B * d := by
  calc (R * a)⁻¹ * (Δ * d) * (B * a) = a⁻¹ * (R⁻¹ * Δ * (d * B)) * a := by group
    _ = a⁻¹ * (R⁻¹ * Δ * B * d) * a := by rw [(hd B).eq]; group
    _ = a⁻¹ * (a * (R⁻¹ * Δ * B * d)) := by rw [mul_assoc, ← (ha _).eq]
    _ = _ := by group
end GeometricSideOrbits
theorem geometricSideVanishes_of_inputs (hV : GeometricSideVanishes₂) (hA : AdelicTestFunctionStatement) (hT : IrreducibleNormCentraliser) (hM : DeterminantMultiplierProperties) : GeometricSideVanishes := by
  intro K L _ _ p s₀ σ κ hCy hU hN hne n c s w φ hn hc cφ sφ hE
  obtain ⟨hσ, hM'⟩ := hM K L p s₀ σ κ hCy hU hN
  obtain ⟨hm, ml, -, -⟩ := hM' n c hn hc
  have hp : 0 < p := hCy.2.1.pos
  have so : Soft L n := soft L n
  have hau := so.aut hn c hc s.μ inferInstance σ
  have A := hA L n c σ p w φ hn hc hp hσ sφ hE
  have cen : ∀ (k : ℤ) (g : GA L (Fin n)), Commute ((scA (aI c) : GA L (Fin n)) ^ k) g := GeometricComparison.a_cen c
  refine hV (GA L (Fin n)) (Gam L n c) s.μ s.D (AdelicUnipotentRadicals L n) s.hD ((so.fd hn c hc s.μ inferInstance).2 _ s.hD)
    (so.disc hn c hc) (cjE σ) (mK n κ) φ (fun γ h => (hau.lat γ).2 h)
    ⟨ml.cont, ml.nm, ml.lat, fun U h => h.elim⟩ cφ sφ A.1 ?_
  intro δ hδ hx
  obtain ⟨x, hx⟩ := hx
  obtain ⟨⟨δ₀, k⟩, rfl, -⟩ := (so.mem hn c hc δ).1 hδ
  obtain ⟨t, ht, hκ, hcom⟩ := hT K L p s₀ σ κ hCy hU hN hne n δ₀ hn (A.2 x δ₀ k hx)
  refine ⟨t, ?_, fun h => hκ ?_, fun b hb e => ?_⟩
  · show (cjE σ t)⁻¹ * (rationalToAdelicGL₄ L _ δ₀ * scA (aI c) ^ k) * t = rationalToAdelicGL₄ L _ δ₀ * scA (aI c) ^ k
    calc (cjE σ t)⁻¹ * (rationalToAdelicGL₄ L _ δ₀ * scA (aI c) ^ k) * t
        = (cjE σ t)⁻¹ * rationalToAdelicGL₄ L _ δ₀ * (scA (aI c) ^ k * t) := by group
      _ = ((cjE σ t)⁻¹ * rationalToAdelicGL₄ L _ δ₀ * t) * scA (aI c) ^ k := by rw [(cen k t).eq]; group
      _ = _ := by rw [ht]
  · rw [hm t] at h
    exact inv_eq_one.1 (Units.val_eq_one.1 h)
  obtain ⟨⟨b₀, j⟩, rfl, -⟩ := (so.mem hn c hc b).1 hb
  have e1 : cjE σ (rationalToAdelicGL₄ L _ b₀ * scA (aI c) ^ j) = rationalToAdelicGL₄ L _ (sG σ b₀) * scA (aI c) ^ j := by
    rw [map_mul, map_zpow, GeometricComparison.galoisConj_rationalPoint, GeometricComparison.galoisConj_scalarIdele]
  rw [e1, GeometricSideOrbits.cen_aux _ _ _ _ _ (cen j) (cen k)] at e
  have e2 : (sG σ b₀)⁻¹ * δ₀ * b₀ = δ₀ := Soft.rationalEmbeddingGL_injective (by
    simpa only [map_mul, map_inv] using mul_right_cancel e)
  exact (hcom b₀ e2).mul_right (cen j t).symm
end NonSolubleDescent
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace LocalEmbeddingCasts
open SimpleTraceFormula
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL cjE plE completionTransportEquiv over_placeTransport Over)
section loc
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
def placeCastEquiv {u v : Pl L} (h : u = v) : GLv (Fin n) u ≃ₜ* GLv (Fin n) v := h ▸ ContinuousMulEquiv.refl _
theorem jF_castE {u v : Pl L} (h : u = v) (a : GLv (Fin n) u) : finitePlaceEmbeddingGL v (placeCastEquiv h a) = finitePlaceEmbeddingGL u a := by subst h; rfl
theorem cp_eq_castE_cp {u v : Pl L} (h : u = v) (x : GF L n) : cp v x = placeCastEquiv h (cp u x) := by subst h; rfl
theorem cp_jF_self (v : Pl L) (g : GLv (Fin n) v) : cp v (finitePlaceEmbeddingGL v g).2 = g := AutomorphicRepresentationsGL.Loc.cp_jF_snd v g
theorem cp_jF_eq_one_of_ne {v w : Pl L} (h : w ≠ v) (g : GLv (Fin n) v) : cp w (finitePlaceEmbeddingGL v g).2 = 1 := AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h g
theorem continuous_localEquiv_symm (σ : L ≃+* L) (u : Pl L) : Continuous (completionTransportEquiv σ u).symm :=
  (AddMonoidHomClass.isometry_of_norm (completionTransportEquiv σ u).symm fun x => by
    have := AutomorphicRepresentationsGL.norm_completionTransportEquiv (σ := σ) u ((completionTransportEquiv σ u).symm x)
    simpa using this.symm).continuous
def aL (σ : L ≃+* L) (u : Pl L) : GLv (Fin n) (plE σ u) ≃ₜ* GLv (Fin n) u where
  toFun := GeneralLinearGroup.map (completionTransportEquiv σ u).toRingHom
  invFun := GeneralLinearGroup.map (completionTransportEquiv σ u).symm.toRingHom
  left_inv g := Units.ext (Matrix.ext fun _ _ => (completionTransportEquiv σ u).symm_apply_apply _)
  right_inv g := Units.ext (Matrix.ext fun _ _ => (completionTransportEquiv σ u).apply_symm_apply _)
  map_mul' := map_mul _
  continuous_toFun := AutomorphicRepresentationsGL.glmap_cont (f := (completionTransportEquiv σ u).toRingHom) (AutomorphicRepresentationsGL.continuous_completionTransportEquiv u)
  continuous_invFun := AutomorphicRepresentationsGL.glmap_cont (f := (completionTransportEquiv σ u).symm.toRingHom) (continuous_localEquiv_symm σ u)
theorem component_conjEquiv (σ : L ≃+* L) (u : Pl L) (y : GA L (Fin n)) : cp u (cjE σ y).2 = aL σ u (cp (plE σ u) y.2) :=
  Units.ext (Matrix.ext fun _ _ => rfl)
theorem conjEquiv_localEmbedding (σ : L ≃+* L) (u : Pl L) (g : GLv (Fin n) (plE σ u)) :
    cjE σ (finitePlaceEmbeddingGL (plE σ u) g) = finitePlaceEmbeddingGL u (aL σ u g) := by
  refine Prod.ext ?_ (AutomorphicRepresentationsGL.Loc.gl_ext fun v => ?_)
  · have h1 := congrArg Prod.fst (AutomorphicRepresentationsGL.adelicTransport_finite σ (finitePlaceEmbeddingGL (plE σ u) g).2)
    exact h1
  · change cp v _ = cp v _
    rw [component_conjEquiv]
    by_cases h : v = u
    · subst h; rw [cp_jF_self, cp_jF_self]
    · rw [cp_jF_eq_one_of_ne h, cp_jF_eq_one_of_ne fun e => h ((plE σ).injective e), map_one]
def bS (σ : L ≃+* L) (x : Pl L) : GLv (Fin n) x ≃ₜ* GLv (Fin n) ((plE σ).symm x) :=
  (placeCastEquiv ((plE σ).apply_symm_apply x).symm).trans (aL σ _)
theorem conjEquiv_localEmbedding_placeCast (σ : L ≃+* L) (u x : Pl L) (h : plE σ u = x) (g : GLv (Fin n) x) :
    cjE σ (finitePlaceEmbeddingGL x g) = finitePlaceEmbeddingGL u (aL σ u (placeCastEquiv h.symm g)) := by subst h; exact conjEquiv_localEmbedding σ u g
theorem cp_cjE_eq_aL_castE (σ : L ≃+* L) (u x : Pl L) (h : plE σ u = x) (y : GA L (Fin n)) :
    cp u (cjE σ y).2 = aL σ u (placeCastEquiv h.symm (cp x y.2)) := by subst h; exact component_conjEquiv σ u y
theorem cjE_jF_eq_jF_bS (σ : L ≃+* L) (x : Pl L) (g : GLv (Fin n) x) : cjE σ (finitePlaceEmbeddingGL x g) = finitePlaceEmbeddingGL ((plE σ).symm x) (bS σ x g) :=
  conjEquiv_localEmbedding_placeCast σ _ x ((plE σ).apply_symm_apply x) g
theorem cp_cjE_eq_bS_cp (σ : L ≃+* L) (x : Pl L) (y : GA L (Fin n)) :
    cp ((plE σ).symm x) (cjE σ y).2 = bS σ x (cp x y.2) := cp_cjE_eq_aL_castE σ _ x ((plE σ).apply_symm_apply x) y
def W (σ : L ≃+* L) (w₀ : Pl L) : ℕ → Pl L
  | 0 => w₀
  | k + 1 => (plE σ).symm (W σ w₀ k)
def E (σ : L ≃+* L) (w₀ : Pl L) : ∀ k, GLv (Fin n) w₀ ≃ₜ* GLv (Fin n) (W σ w₀ k)
  | 0 => ContinuousMulEquiv.refl _
  | k + 1 => (E σ w₀ k).trans (bS σ _)
theorem iterate_conjEquiv_localEmbedding (σ : L ≃+* L) (w₀ : Pl L) (k : ℕ) (a : GLv (Fin n) w₀) :
    (⇑(cjE σ : GA L (Fin n) ≃ₜ* GA L (Fin n)))^[k] (finitePlaceEmbeddingGL w₀ a) = finitePlaceEmbeddingGL (W σ w₀ k) (E σ w₀ k a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, cjE_jF_eq_jF_bS]; rfl
theorem W_iter (σ : L ≃+* L) (w₀ : Pl L) (k : ℕ) : W σ w₀ k = (⇑(plE σ).symm)^[k] w₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl
theorem Q_step (σ : L ≃+* L) (w₀ : Pl L) (k : ℕ) (y : GA L (Fin n)) :
    (E σ w₀ (k + 1)).symm (cp (W σ w₀ (k + 1)) (cjE σ y).2) = (E σ w₀ k).symm (cp (W σ w₀ k) y.2) := by
  change (E σ w₀ k).symm ((bS σ _).symm (cp ((plE σ).symm (W σ w₀ k)) (cjE σ y).2)) = _
  rw [cp_cjE_eq_bS_cp, ContinuousMulEquiv.symm_apply_apply]
theorem iterate_conjEquiv_eq_pow (σ : L ≃+* L) (k : ℕ) (x : GA L (Fin n)) :
    (⇑(cjE σ : GA L (Fin n) ≃ₜ* GA L (Fin n)))^[k] x = cjE (σ ^ k) x := by
  induction k with
  | zero => exact (GeometricComparison.galoisConj_refl x).symm
  | succ k ih => rw [Function.iterate_succ_apply', ih, GeometricComparison.galoisConj_galoisConj, pow_succ']; rfl
theorem over_comp {a b c : Pl L} {σ τ : L ≃+* L} (h : Over σ a b) (h' : Over τ b c) : Over (σ.trans τ) a c :=
  fun x => (h x).trans (h' _)
theorem over_pow (σ : L ≃+* L) (w₀ : Pl L) (k : ℕ) : Over (σ ^ k) w₀ (W σ w₀ k) := by
  induction k with
  | zero => exact fun x => Iff.rfl
  | succ k ih =>
    have h : Over σ (W σ w₀ k) ((plE σ).symm (W σ w₀ k)) := by
      have := over_placeTransport σ ((plE σ).symm (W σ w₀ k))
      rwa [Equiv.apply_symm_apply] at this
    rw [pow_succ']
    exact over_comp ih h
theorem W_period {σ : L ≃+* L} {p : ℕ} (h : σ ^ p = 1) (w₀ : Pl L) : W σ w₀ p = w₀ := by
  have := over_pow σ w₀ p
  rw [h] at this
  exact (HeightOneSpectrum.ext (Ideal.ext this)).symm
theorem E_period {σ : L ≃+* L} {p : ℕ} (h : σ ^ p = 1) (w₀ : Pl L) (a : GLv (Fin n) w₀) :
    E σ w₀ p a = placeCastEquiv (W_period h w₀).symm a := by
  have e := iterate_conjEquiv_localEmbedding σ w₀ p a
  rw [iterate_conjEquiv_eq_pow, h, show cjE (1 : L ≃+* L) (finitePlaceEmbeddingGL w₀ a) = finitePlaceEmbeddingGL w₀ a from GeometricComparison.galoisConj_refl _,
    ← jF_castE (W_period h w₀).symm a] at e
  have := congrArg (fun x : GA L (Fin n) => cp (W σ w₀ p) x.2) e
  simpa only [cp_jF_self] using this.symm
theorem Q_period {σ : L ≃+* L} {p : ℕ} (h : σ ^ p = 1) (w₀ : Pl L) (y : GA L (Fin n)) :
    (E σ w₀ p).symm (cp (W σ w₀ p) y.2) = cp w₀ y.2 := by
  rw [cp_eq_castE_cp (W_period h w₀).symm, ← E_period h, ContinuousMulEquiv.symm_apply_apply]
theorem W_inj {σ : L ≃+* L} {m : ℕ} (hp : (m + 1).Prime) (h : σ ^ (m + 1) = 1) (w₀ : Pl L) (hne : plE σ w₀ ≠ w₀) :
    Function.Injective fun k : Fin (m + 1) => W σ w₀ k := by
  have key : ∀ i j : ℕ, i < j → j < m + 1 → W σ w₀ i ≠ W σ w₀ j := fun i j hij hj e => by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt hij
    set f : Pl L → Pl L := ⇑(plE σ).symm with hf
    have finj : Function.Injective f := (plE σ).symm.injective
    rw [W_iter, W_iter, show i + a + 1 = i + (a + 1) by ring, Function.iterate_add_apply] at e
    have h1 : Function.IsPeriodicPt f (a + 1) w₀ := (finj.iterate i e).symm
    have h2 : Function.IsPeriodicPt f (m + 1) w₀ := by
      have := W_period h w₀
      rwa [W_iter] at this
    have c : Nat.gcd (a + 1) (m + 1) = 1 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    have h3 := h1.gcd h2
    rw [c] at h3
    have h4 : f w₀ = w₀ := h3
    exact hne ((Equiv.symm_apply_eq _).1 h4).symm
  intro i j e
  rcases lt_trichotomy i.val j.val with l | l | l
  · exact absurd e (key _ _ l j.2)
  · exact Fin.ext l
  · exact absurd e.symm (key _ _ l i.2)
end loc
end LocalEmbeddingCasts
end NonSolubleDescent
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace LocalEmbeddingCasts
open SimpleTraceFormula CharactersWithLocalConditions
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL cjE plE completionTransportEquiv over_placeTransport Over)
open Fin.NatCast Fin.CommRing in
theorem nrm_comp {G H : Type} [Group G] [Group H] (θ : G → G) (f : G →* H) (m : ℕ) (C : Fin (m + 1) → G → H)
    (h0 : ∀ y, C 0 y = f y) (hC : ∀ k y, C (k + 1) (θ y) = C k y) (y : G) :
    f (nrm θ (m + 1) y) = (List.ofFn fun k : Fin m => C k.succ y).prod * C 0 y := by
  have step : ∀ (i : ℕ) (a : Fin (m + 1)), C (a + (i : Fin (m + 1))) (θ^[i] y) = C a y := fun i a => by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc, hC, ih]
  have key : ∀ j : Fin m, f (θ^[m - j.val] y) = C j.succ y := fun j => by
    rw [← h0, ← step (m - j.val) j.succ]
    congr 1
    have e : (j.succ : Fin (m + 1)) = ((j.val + 1 : ℕ) : Fin (m + 1)) := by
      apply Fin.ext
      simp
    rw [e, ← Nat.cast_add, show j.val + 1 + (m - j.val) = m + 1 by have := j.2; omega]
    simp
  rw [nrm, List.ofFn_succ, List.reverse_cons, List.prod_append, map_mul]
  simp only [List.prod_singleton, Function.iterate_zero, id_eq, Fin.val_zero, h0]
  congr 1
  rw [map_list_prod]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < m := by simpa using h2
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Fin.val_succ]
  rw [← key ⟨j, hj⟩]
  congr 2
  simp only []
  omega
theorem pow_eq {K L : Fld} [NumberField K] [NumberField L] {p : ℕ} {s : G} {σ : L ≃+* L}
    (hc : IsCyclicPrimeDegree K L p s σ) : σ ^ p = 1 := by
  obtain ⟨⟨_, hn⟩, hp, hi, hs, _, hσ⟩ := hc
  have hN : ((Gal L).subgroupOf (Gal K)).Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact hn g g.2 x hx⟩
  have h1 : (⟨s, hs⟩ : Gal K) ^ p ∈ (Gal L).subgroupOf (Gal K) := by
    rw [← hi]; exact Subgroup.pow_index_mem _ _
  have h2 : s ^ p ∈ Gal L := by simpa [Subgroup.mem_subgroupOf] using h1
  have h3 : ∀ (k : ℕ) (a : L), (((σ ^ k) a : L) : Qb) = (s ^ k) a := fun k a => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change ((σ ((σ ^ k) a) : L) : Qb) = s ((s ^ k) a)
      rw [hσ, ih]
  refine RingEquiv.ext fun a => Subtype.ext ?_
  rw [h3]
  exact (IntermediateField.mem_fixingSubgroup_iff L _).1 h2 a a.2
theorem below_eq {L : Fld} [NumberField L] (σ : L ≃+* L) (w : Pl L) : AutomorphicTensorProduct.below σ.toRingHom w = plE σ w :=
  Over.eq (σ := σ) (w := w) (Classical.epsilon_spec (p := fun v : Pl L => ∀ x : 𝓞 L, x ∈ v.asIdeal ↔
    RingOfIntegers.mapRingHom σ.toRingHom x ∈ w.asIdeal) ⟨plE σ w, over_placeTransport σ w⟩)
theorem und_plE_eq_und {K L : Fld} [NumberField K] [NumberField L] {s : G} {σ : L ≃+* L} (h : K ≤ L) (hs : s ∈ Gal K)
    (hσ : ∀ a : L, (σ a : Qb) = s a) (u : Pl L) : AutomorphicTensorProduct.und h (plE σ u) = AutomorphicTensorProduct.und h u := by
  have e : ∀ x : 𝓞 K, RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x) =
      RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x := fun x => by
    apply RingOfIntegers.ext
    apply Subtype.ext
    change ((σ (AutomorphicRepresentationsGL.incl h (x : K)) : L) : Qb) = ((AutomorphicRepresentationsGL.incl h (x : K) : L) : Qb)
    rw [hσ]
    exact (IntermediateField.mem_fixingSubgroup_iff K _).1 hs _ (x : K).2
  have key : ∀ x : 𝓞 K, RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x ∈ (plE σ u).asIdeal ↔
      RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x ∈ u.asIdeal := fun x => by
    rw [over_placeTransport σ u _, e]
  unfold AutomorphicTensorProduct.und AutomorphicTensorProduct.below
  simp only [key]
theorem und_W_eq_und {K L : Fld} [NumberField K] [NumberField L] {s : G} {σ : L ≃+* L} (h : K ≤ L) (hs : s ∈ Gal K)
    (hσ : ∀ a : L, (σ a : Qb) = s a) (w₀ : Pl L) (k : ℕ) : AutomorphicTensorProduct.und h (W σ w₀ k) = AutomorphicTensorProduct.und h w₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : plE σ (W σ w₀ (k + 1)) = W σ w₀ k := (plE σ).apply_symm_apply _
    rw [← ih, ← und_plE_eq_und h hs hσ (W σ w₀ (k + 1)), e]
theorem fin_cases' {m : ℕ} (k : Fin (m + 1)) :
    ((k + 1 : Fin (m + 1)) : ℕ) = k.val + 1 ∨ (k.val = m ∧ ((k + 1 : Fin (m + 1)) : ℕ) = 0) := by
  rw [Fin.val_add_one]
  split_ifs with h
  · exact .inr ⟨by simp [h], rfl⟩
  · exact .inl rfl
end LocalEmbeddingCasts
section
open LocalEmbeddingCasts SimpleTraceFormula
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL cjE plE)
theorem pLC : PlacesOverSplitPlace := fun K L _ _ m s σ h n w₀ hc hne => by
  have hp1 : σ ^ (m + 1) = 1 := pow_eq hc
  have hne' : plE σ w₀ ≠ w₀ := by rwa [← below_eq]
  obtain ⟨-, hp, -, hs, -, hσ⟩ := hc
  have c5 : ∀ (k : Fin (m + 1)) (a : GLv (Fin n) w₀),
      cjE σ (finitePlaceEmbeddingGL (W σ w₀ k) (E σ w₀ k a)) = finitePlaceEmbeddingGL (W σ w₀ (k + 1 : Fin (m + 1))) (E σ w₀ (k + 1 : Fin (m + 1)) a) := fun k a => by
    simp only [← iterate_conjEquiv_localEmbedding]
    rw [← Function.iterate_succ_apply' (⇑(cjE σ : GA L (Fin n) ≃ₜ* GA L (Fin n)))]
    rcases fin_cases' k with e | ⟨e, e'⟩
    · rw [e]
    · rw [e, e', iterate_conjEquiv_eq_pow, hp1]; exact (GeometricComparison.galoisConj_refl _).trans rfl
  have c6 : ∀ (k : Fin (m + 1)) (y : GA L (Fin n)),
      (E σ w₀ (k + 1 : Fin (m + 1))).symm (cp (W σ w₀ (k + 1 : Fin (m + 1))) (cjE σ y).2) =
        (E σ w₀ k).symm (cp (W σ w₀ k) y.2) := fun k y => by
    have q := Q_step σ w₀ k.val y
    rcases fin_cases' k with e | ⟨e, e'⟩
    · have g : ∀ j, j = k.val + 1 → (E σ w₀ j).symm (cp (W σ w₀ j) (cjE σ y).2) = (E σ w₀ k).symm (cp (W σ w₀ k) y.2) := by
        rintro _ rfl; exact q
      exact g _ e
    · have g : ∀ j, j = 0 → (E σ w₀ j).symm (cp (W σ w₀ j) (cjE σ y).2) = (E σ w₀ k).symm (cp (W σ w₀ k) y.2) := by
        rintro _ rfl
        rw [← q, e, Q_period hp1]; rfl
      exact g _ e'
  refine ⟨fun k => W σ w₀ k, fun k => E σ w₀ k, rfl, W_inj hp hp1 w₀ hne', fun k => und_W_eq_und h hs hσ w₀ k,
    fun a => rfl, c5, c6, fun y => ?_⟩
  exact nrm_comp (G := GA L (Fin n)) (⇑(cjE σ : GA L (Fin n) ≃ₜ* GA L (Fin n)))
    ((cp w₀).comp (MonoidHom.snd _ _)) m (fun k y => (E σ w₀ k).symm (cp (W σ w₀ k) y.2))
    (fun y => rfl) c6 y
end
end NonSolubleDescent
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate
open Filter
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent.MatrixCoefficientSumVanishing
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.Sep
variable {G : Type} [Group G] [TopologicalSpace G]
theorem hasSum_inner_operator_zero_of_irreducible (X : URep G) (u w : ℕ → X.E) (hu : Summable fun i => ‖u i‖ ^ 2)
    (hw : Summable fun i => ‖w i‖ ^ 2) (h : ∀ g, HasSum (fun i => ⟪w i, X.ρ g (u i)⟫_ℂ) 0) (A : X.E →L[ℂ] X.E) :
    HasSum (fun i => ⟪w i, A (u i)⟫_ℂ) 0 := by
  classical
  let π : ℕ → UnitaryContinuousRep G := fun _ => ur X
  let U : lp (fun i => (π i).E) 2 := ⟨u, memℓp_gen (by simpa using hu)⟩
  let W : lp (fun i => (π i).E) 2 := ⟨w, memℓp_gen (by simpa using hw)⟩
  let L := fun g => lp.mapCLM 2 (fun i => (π i).L g) zero_le_one fun i => L_norm (π i) g
  let P : lp (fun i => (π i).E) 2 →L[ℂ] lp (fun i => (π i).E) 2 :=
    lp.mapCLM 2 (fun _ => A) (norm_nonneg A) fun i => le_rfl
  have La : ∀ g x i, L g x i = (π i).ρ g (x i) := fun _ _ _ => rfl
  have Lm : ∀ g k x, L g (L k x) = L (g * k) x := fun g k x => lp.ext (funext fun i => ((π i).mul g k _).symm)
  have Lj : ∀ g x y, ⟪L g x, y⟫_ℂ = ⟪x, L g⁻¹ y⟫_ℂ := fun g x y => by
    simp only [lp.inner_eq_tsum, La, UnitaryContinuousRep.adj]
  let C := (Submodule.span ℂ (Set.range fun g => L g U)).topologicalClosure
  have cc : IsClosed (C : Set (lp (fun i => (π i).E) 2)) := Submodule.isClosed_topologicalClosure _
  have := cc.completeSpace_coe
  have o : ∀ g, L g U ∈ C := fun g => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, rfl⟩)
  have ci : ∀ g, ∀ x ∈ C, L g x ∈ C := fun g =>
    Submodule.topologicalClosure_minimal (t := C.comap (L g).toLinearMap) _ (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩; show L g (L k U) ∈ C; rw [Lm]; exact o _)) (cc.preimage (L g).continuous)
  have QL : ∀ g y, C.starProjection (L g y) = L g (C.starProjection y) := fun g =>
    proj_comm C (L g) (ci g) fun x hx => (Submodule.mem_orthogonal' _ _).2 fun v hv => by
      rw [Lj]; exact (Submodule.mem_orthogonal' _ _).1 hx _ (ci _ v hv)
  have sg : ∀ (A : ∀ i, (π i).E →L[ℂ] (π i).E) (b : ℝ) (hb : 0 ≤ b) (hA : ∀ i, ‖A i‖ ≤ b) j x,
      lp.mapCLM 2 A hb hA (lp.single (E := fun i => (π i).E) 2 j x) =
      lp.single (E := fun i => (π i).E) 2 j (A j x) := fun A b hb hA j x => lp.ext (funext fun i => by
    show A i (lp.single (E := fun i => (π i).E) 2 j x i) = _
    by_cases e : i = j
    · subst e; simp
    · simp [Pi.single_eq_of_ne e])
  have QP : C.starProjection ∘L P = P ∘L C.starProjection :=
    lp.ext_continuousLinearMap (by simp) fun j => ContinuousLinearMap.ext fun x => lp.ext (funext fun i => by
      obtain ⟨c, hc⟩ := WhittakerFunctionals.schur_op X (lp.evalCLM ℂ _ 2 i ∘L C.starProjection ∘L
          lp.singleContinuousLinearMap ℂ (fun i => (π i).E) 2 j)
        (fun g y => by
          show C.starProjection (lp.single 2 j ((π j).L g y)) i = _
          rw [← sg (fun i => (π i).L g) 1 zero_le_one fun i => L_norm (π i) g]
          exact congrArg (fun z : lp (fun i => (π i).E) 2 => z i) (QL g _))
      have c1 : C.starProjection (lp.single 2 j (A x)) i = c • A x := hc (A x)
      have c2 : C.starProjection (lp.single 2 j x) i = c • x := hc x
      show C.starProjection (P (lp.single 2 j x)) i = A (C.starProjection (lp.single 2 j x) i)
      rw [show P (lp.single 2 j x) = lp.single 2 j (A x) from sg _ _ _ _ j x, c1, c2, map_smul])
  have UC : U ∈ C := by
    have e : L 1 U = U := lp.ext (funext fun i => (π i).one _)
    exact e ▸ o 1
  have WC : C ≤ LinearMap.ker (innerSL ℂ W).toLinearMap :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩; exact (lp.hasSum_inner W (L k U)).unique (h k))) (ContinuousLinearMap.isClosed_ker _)
  have e : C.starProjection (P U) = P U :=
    (congrArg (fun T => T U) QP).trans (congrArg P (Submodule.starProjection_eq_self_iff.2 UC))
  have z : ⟪W, P U⟫_ℂ = 0 := WC (e ▸ C.starProjection_apply_mem _)
  exact z ▸ lp.hasSum_inner W (P U)
end NonSolubleDescent.MatrixCoefficientSumVanishing
namespace NonSolubleDescent
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.Sep MatrixCoefficientSumVanishing
theorem tz : TranslateTracesDetermineOperator := by
  intro H _ _ _ π Z T hZ hT hT0 hg
  have := hZ.1.hop
  have := hZ.1.1.completeSpace_coe
  have o : π.L 1 = 1 := ContinuousLinearMap.ext π.one
  have h1 := hg 1
  rw [o, one_mul] at h1
  obtain ⟨u, w, r, -⟩ := rep_of h1
  have pT : ∀ x, T (Z.starProjection x) = T x := fun x => by
    have := hT0 _ (Z.sub_starProjection_mem_orthogonal x)
    rw [map_sub, sub_eq_zero] at this; exact this.symm
  have e : Z.starProjection ∘L T ∘L Z.starProjection = T := ContinuousLinearMap.ext fun x => by
    show Z.starProjection (T (Z.starProjection x)) = T x
    rw [pT, Submodule.starProjection_eq_self_iff.2 (hT x)]
  have r2 := r.comp Z.starProjection Z.starProjection
  rw [e, show adjoint Z.starProjection = Z.starProjection from
    (isSelfAdjoint_starProjection Z).adjoint_eq] at r2
  let k := Z.orthogonalProjectionOnto
  have key : ∀ a b : Z, ⟪(a : π.E), T b⟫_ℂ = 0 := fun a b => by
    have := hasSum_inner_operator_zero_of_irreducible hZ.irreducibleSubrep (fun i => k (u i)) (fun i => k (w i)) (s_map r.1 k) (s_map r.2.1 k)
      (fun g => by simpa only [Submodule.coe_inner] using! rep_hs r2 (hg g))
      ((innerSL ℂ a).smulRight b)
    have t := (r2.2.2 b).mapL (innerSL ℂ (a : π.E))
    have fe : (fun i => ⟪k (w i), ((innerSL ℂ a).smulRight b) (k (u i))⟫_ℂ) = fun i =>
        ⟪(a : π.E), ⟪Z.starProjection (w i), (b : π.E)⟫_ℂ • Z.starProjection (u i)⟫_ℂ := funext fun i => by
      show ⟪k (w i), ⟪a, k (u i)⟫_ℂ • b⟫_ℂ = _
      rw [inner_smul_right, inner_smul_right]
      exact mul_comm _ _
    rw [fe] at this
    exact t.unique this
  refine ContinuousLinearMap.ext fun x => ?_
  rw [← pT]
  have := key ⟨T (Z.starProjection x), hT _⟩ ⟨_, Z.starProjection_apply_mem x⟩
  exact inner_self_eq_zero.1 this
end NonSolubleDescent
end
end
section
open NumberField Filter Topology Finset
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent.CoboundaryLemmas
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions BaseChangeAndInduction.QuadraticCharacterInduction LocalCoefficients.Lift LocalCoefficients.BaseChangeRankOne
theorem conjIdele_eq {L : Type} [Field L] [NumberField L] (σ : L ≃+* L) (x : IdeleGroup₃ L) : cjA σ x = AutomorphicRepresentationsGL.cjI σ x :=
  (ideleConj_eq_det σ x).symm
theorem rat_closed {L : Type} [Field L] [NumberField L] : IsClosed ((principalIdele₂ L).range : Set (IdeleGroup₃ L)) := by
  have hc : IsClosed (I1 L : Set (IdeleGroup₃ L)) := isClosed_eq continuous_ideleNorm₃ continuous_const
  convert hc.isClosedEmbedding_subtypeVal.isClosedMap _ (Λ1closed (K := L)) using 1
  ext x
  exact ⟨fun ⟨a, e⟩ => ⟨⟨x, e ▸ ideleNorm_principal_eq_one a⟩, ⟨a, e⟩, rfl⟩, fun ⟨y, h, e⟩ => e ▸ h⟩
theorem cob (hx : SolubleTowers.IdeleClassUnitaryCharacterExtension) {L : Fld} [NumberField L] (σ : L ≃+* L) (κ : Hecke L) (u : BaseChangeAndInduction.UH κ)
    (H : ∀ x a, AutomorphicRepresentationsGL.cjI σ x = principalIdele₂ L a * x → κ.χ x = 1) : Cob σ κ := by
  let d : IdeleGroup₃ L →* IdeleGroup₃ L := ideleConjHom σ / MonoidHom.id _
  have dc : Continuous d := (continuous_ideleConj σ).div' continuous_id
  let f : IdeleGroup₃ L × (L)ˣ →* IdeleGroup₃ L := d.coprod (principalIdele₂ L)
  let g : IdeleGroup₃ L × (L)ˣ →* ℂˣ := (κ.χ⁻¹).coprod 1
  have fk : f.rangeRestrict.ker ≤ g.ker := fun ⟨x, a⟩ h => by
    have h : AutomorphicRepresentationsGL.cjI σ x / x * principalIdele₂ L a = 1 := congrArg Subtype.val h
    have := H x a⁻¹ (by rw [map_inv, ← div_eq_iff_eq_mul]; exact eq_inv_of_mul_eq_one_left h)
    simp [g, this]
  let μ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g, fk⟩
  have hμ : ∀ s, μ (f.rangeRestrict s) = (κ.χ s.1)⁻¹ := fun s =>
    (f.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv f.rangeRestrict_surjective)
      ⟨g, fk⟩ s).trans (by simp [g])
  obtain ⟨C, hC, hx'⟩ := idele_cpt (K := L)
  have red : ∀ s, ∃ c ∈ C, ∃ a, f s = d c * principalIdele₂ L a ∧ κ.χ c = κ.χ s.1 := fun ⟨x, a⟩ => by
    obtain ⟨q, t, h⟩ := hx' x
    refine ⟨_, h, a * q / Units.map σ.toMonoidHom q, ?_, ?_⟩
    · have e : d (aI t) = 1 := div_eq_one.2 (ideleTransport_archIdele σ t)
      have e' : d (principalIdele₂ L q) = principalIdele₂ L (Units.map σ.toMonoidHom q) / principalIdele₂ L q := congrArg (· / _) (ideleConj_principal σ q)
      show d x * principalIdele₂ L a = _
      rw [map_mul, map_mul, e, e', map_div, map_mul, mul_one, mul_comm _ (d x), mul_assoc, mul_comm (_ / _),
        div_mul_div_cancel, mul_div_cancel_right]
    · rw [map_mul, map_mul, κ.triv, H (aI t) 1 (by rw [ideleTransport_archIdele, map_one, one_mul]), one_mul, one_mul]
  have cl : ∀ Z : Set ℂˣ, IsClosed Z → IsClosed (Subtype.val '' (μ ⁻¹' Z)) := fun Z hZ => by
    convert rat_closed.mul_left_of_isCompact ((hC.inter_right (hZ.preimage κ.cont.inv)).image dc) using 1
    ext y
    constructor
    · rintro ⟨⟨_, s, rfl⟩, h, rfl⟩
      obtain ⟨c, hc, a, e, e'⟩ := red s
      exact ⟨_, ⟨c, ⟨hc, show (κ.χ c)⁻¹ ∈ Z by rw [e', ← hμ]; exact h⟩, rfl⟩, _, ⟨a, rfl⟩, e.symm⟩
    · rintro ⟨_, ⟨c, ⟨-, h⟩, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
      exact ⟨f.rangeRestrict (c, a), show μ _ ∈ Z by rw [hμ]; exact h, rfl⟩
  obtain ⟨l, lu, hl⟩ := hx L f.range μ (by have := cl _ isClosed_univ; rwa [Set.preimage_univ, Set.image_univ, Subtype.range_val] at this)
    (continuous_iff_isClosed.2 fun Z hZ => by
      simpa [Set.preimage_image_eq _ Subtype.val_injective] using (cl Z hZ).preimage (continuous_subtype_val (p := (· ∈ f.range))))
    (by rintro ⟨_, s, rfl⟩
        show ‖(μ (f.rangeRestrict s) : ℂ)‖ = 1
        rw [hμ s, Units.val_inv_eq_inv_val, norm_inv, u, inv_one])
    fun a => by
      have e : f (1, a) = principalIdele₂ L a := by simp [f]
      exact ⟨⟨_, e⟩, (congrArg μ (Subtype.ext e.symm)).trans ((hμ (1, a)).trans (by simp))⟩
  refine ⟨l, lu, fun x => ?_⟩
  have := (hl _).trans (hμ (x, 1))
  change l.χ (AutomorphicRepresentationsGL.cjI σ x / x * principalIdele₂ L 1) = _ at this
  rw [map_one, mul_one, map_div, div_eq_iff_eq_mul] at this
  rw [conjIdele_eq, this]; simp
theorem pol {R : Type} [CommRing R] [Algebra ℚ R] (S : Submodule ℚ R) {x : R} {p : ℕ} (hp : 0 < p)
    (h : ∀ n : ℕ, (x + n) ^ p ∈ S) : x ∈ S := by
  by_contra hx
  obtain ⟨φ, h1, h2⟩ := S.exists_dual_map_eq_bot_of_notMem hx inferInstance
  let Q : Polynomial ℚ := ∑ m ∈ range (p + 1), Polynomial.monomial (p - m) (p.choose m * φ (x ^ m))
  have : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective Nat.cast_injective).mono (by
    rintro _ ⟨n, rfl⟩
    have : φ ((x + n) ^ p) = 0 := (Submodule.mem_bot ℚ).1 (h2 ▸ Submodule.mem_map_of_mem (h n))
    rw [add_pow, map_sum] at this
    show Q.eval (n : ℚ) = 0
    rw [← this, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun m _ => ?_
    rw [show x ^ m * (n : R) ^ (p - m) * p.choose m = (n ^ (p - m) * p.choose m) • x ^ m by simp; ring, map_nsmul]
    simp; ring))
  have := congrArg (·.coeff (p - 1)) this
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at this
  rw [sum_eq_single 1 (fun m hm e => if_neg (by have := mem_range.1 hm; omega)) (by simp; omega)] at this
  simp [hp.ne', h1] at this
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  {g : L ≃ₐ[K] L} (hg : ∀ x, x ∈ Subgroup.zpowers g)
theorem finiteAdeleIncl_add (x y : FiniteAdeles₄ K) : finiteAdeleInclusion K L (x + y) = finiteAdeleInclusion K L x + finiteAdeleInclusion K L y := ext_ev fun w => by
  simp only [map_add, eval_finiteAdeleInclusion]
theorem eq_one_of_finiteAdeleIncl_eq_one {x : FiniteAdeles₄ K} (h : finiteAdeleInclusion K L x = 1) : x = 1 := ext_ev fun v => by
  have := v.isMaximal
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]; exact bot_le)
  let w : AdelicSymplecticBasics.Pl L := ⟨Q, hQ.isPrime, fun z => v.ne_bot (by
    rw [← e, z]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _))⟩
  rw [← show w.under (𝓞 K) = v from IsDedekindDomain.HeightOneSpectrum.ext e]
  exact (iL w).injective (by rw [← eval_finiteAdeleInclusion, h]; simp)
include hg
theorem cc_inc (X : FiniteAdeles₄ L) : LocalCoefficients.Lift.cc (afH g.toRingEquiv) X (orderOf g) = finiteAdeleInclusion K L (finiteAdeleNorm₂ K X) := ext_ev fun w => by
  refine congrFun (ring_ext (f := fun X => ev w (LocalCoefficients.Lift.cc (afH g.toRingEquiv) X (orderOf g)))
    ((ev_cont w).comp (continuous_finsetProd _ fun j _ => continuous_finiteAdeleTransport.iterate j))
    ((continuous_iL₃ w).comp (continuous_ev_finiteAdeleNorm (w.under (𝓞 K)))) fun a => ?_) X
  show _ = ev w (finiteAdeleInclusion K L (finiteAdeleNorm₂ K _))
  rw [← cc_map (s := (g : L →+* L)) (algebraMap L (FiniteAdeles₄ L)) fun y => (finiteAdeleTransport_algebraMap (σ := g.toRingEquiv) y).symm, finiteAdeleNorm_algebraMap, finiteAdeleInclusion_algebraMap]
  simp only [LocalCoefficients.Lift.cc, iterate_ringHom_eq_pow_apply]
  rw [prod_g hg fun h => h a, Algebra.norm_eq_prod_automorphisms]
theorem ideleIncl_norm_eq_prod_conj (x : IdeleGroup₃ L) : iI K L (nmI K x) = ∏ j ∈ range (orderOf g), (AutomorphicRepresentationsGL.cjI g.toRingEquiv)^[j] x := by
  refine idele_ext_embeddingComponent (fun φ => Units.ext ?_) (Units.ext ?_)
  · let e : IdeleGroup₃ L →* ℂˣ := MonoidHom.mk' (embeddingComponent · φ) fun a b => embeddingComponent_mul a b φ
    rw [ecp_iI_eq_ecp_comp, ← cc_inf hg, show embeddingComponent _ φ = e _ from rfl, map_prod, Units.coe_prod, LocalCoefficients.Lift.cc, Finset.prod_apply]
    refine prod_congr rfl fun j _ => (congrFun (Function.Semiconj.iterate_right
      (f := fun (y : IdeleGroup₃ L) φ => (embeddingComponent y φ : ℂ)) (fun y => funext fun φ => ?_) j x) φ).symm
    exact congrArg Units.val (ecp_cjI_eq_ecp_comp _ y φ)
  · rw [iI_snd_eq_map_incF, relativeIdeleNorm_finite, Prod.snd_prod, Units.coe_prod]
    refine (cc_inc hg _).symm.trans (prod_congr rfl fun j _ => (Function.Semiconj.iterate_right
      (f := fun y : IdeleGroup₃ L => y.2.val) (fun y => rfl) j x).symm)
theorem fix_fin {X : FiniteAdeles₄ L} (h : afH g.toRingEquiv X = X) : ∃ y, finiteAdeleInclusion K L y = X := by
  let _ : Algebra ℚ (FiniteAdeles₄ L) := ((algebraMap L (FiniteAdeles₄ L)).comp (algebraMap ℚ L)).toAlgebra
  let S : Submodule ℚ (FiniteAdeles₄ L) :=
    { carrier := Set.range (finiteAdeleInclusion K L)
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, finiteAdeleIncl_add a b⟩
      zero_mem' := ⟨0, by simpa using finiteAdeleInclusion_algebraMap (L := L) (0 : K)⟩
      smul_mem' := by
        rintro q _ ⟨a, rfl⟩
        refine ⟨algebraMap K _ (q : K) * a, ?_⟩
        rw [map_mul, finiteAdeleInclusion_algebraMap, map_ratCast, Algebra.smul_def]; rfl }
  refine pol S (orderOf_pos g) fun n => ⟨finiteAdeleNorm₂ K (X + (n : FiniteAdeles₄ L)), ?_⟩
  rw [← cc_inc hg, LocalCoefficients.Lift.cc, prod_congr rfl fun j _ => Function.iterate_fixed (by rw [map_add, h, map_natCast]) j,
    prod_const, card_range]
theorem exists_iI_eq_of_cjI_fixed {x : IdeleGroup₃ L} (h : AutomorphicRepresentationsGL.cjI g.toRingEquiv x = x) : ∃ y, iI K L y = x := by
  have h2 : Units.map (afH g.toRingEquiv).toMonoidHom x.2 = x.2 := congrArg Prod.snd h
  obtain ⟨a, ha⟩ := fix_fin hg (congrArg Units.val h2)
  obtain ⟨b, hb⟩ := fix_fin hg (X := (x.2⁻¹).val) (congrArg Units.val ((map_inv _ _).trans (congrArg _ h2)))
  have ab : a * b = 1 := eq_one_of_finiteAdeleIncl_eq_one (L := L) (by rw [map_mul, ha, hb, Units.mul_inv])
  have e : ∀ φ ψ : L →+* ℂ, φ.comp (algebraMap K L) = ψ.comp (algebraMap K L) → embeddingComponent x φ = embeddingComponent x ψ := fun φ ψ e => by
    obtain ⟨σ, rfl⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ ψ e
    obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers).2 (hg σ.symm)
    have := iterate_sI_apply (g := g) j (fun φ => (embeddingComponent x φ : ℂ)) φ
    rw [Function.iterate_fixed (funext fun φ => congrArg Units.val
      ((ecp_cjI_eq_ecp_comp g.toRingEquiv x φ).symm.trans (congrArg (embeddingComponent · φ) h)))] at this
    exact Units.ext (this.trans (by rw [show g ^ j = _ from hj]))
  obtain ⟨y, y1, y2⟩ := exists_idele_embeddingComponent_eq (fun τ : K →+* ℂ => embeddingComponent x (ComplexEmbedding.lift L τ)) (fun τ => by
    rw [← embeddingComponent_conj]
    refine e _ _ ?_
    rw [ComplexEmbedding.lift_comp_algebraMap]
    exact congrArg conjugation₂ (ComplexEmbedding.lift_comp_algebraMap L τ).symm) (Units.mkOfMulEqOne a b ab)
  refine ⟨y, idele_ext_embeddingComponent (fun φ => ?_) (Units.ext ?_)⟩
  · rw [ecp_iI_eq_ecp_comp, y1]; exact e _ _ (ComplexEmbedding.lift_comp_algebraMap L _)
  · rw [iI_snd_eq_map_incF, y2]; exact ha
end NonSolubleDescent.CoboundaryLemmas
end
end
section
open NumberField Filter Topology Finset
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent
namespace CoboundaryLemmas
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions BaseChangeAndInduction.QuadraticCharacterInduction LocalCoefficients.Lift LocalCoefficients.BaseChangeRankOne
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  {g : L ≃ₐ[K] L} (hg : ∀ x, x ∈ Subgroup.zpowers g)
include hg
theorem h90 {x : IdeleGroup₃ L} {a : Lˣ} (h : AutomorphicRepresentationsGL.cjI g.toRingEquiv x = principalIdele₂ L a * x) :
    ∃ (y : IdeleGroup₃ K) (b : Lˣ), iI K L y = principalIdele₂ L b * x := by
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have : IsCyclic (L ≃ₐ[K] L) := ⟨g, hg⟩
  have e := ideleNorm_conj g x
  rw [h, map_mul, mul_eq_right, relativeIdeleNorm_principal] at e
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have n : Algebra.norm K (a : L) = 1 := φ.injective (by
    have := embeddingComponent_ratI (Units.map (Algebra.norm K : L →* K) a) φ
    rw [e, embeddingComponent_eq_one_of_fst_eq_one rfl] at this
    exact this.symm.trans (map_one φ).symm)
  obtain ⟨b, hb⟩ := groupCohomology.exists_div_of_norm_eq_one hg n
  obtain ⟨y, hy⟩ := exists_iI_eq_of_cjI_fixed hg (x := principalIdele₂ L b * x) (by
    rw [show AutomorphicRepresentationsGL.cjI g.toRingEquiv (principalIdele₂ L b * x) = _ from map_mul (ideleConjHom g.toRingEquiv) _ _]
    show AutomorphicRepresentationsGL.cjI _ _ * AutomorphicRepresentationsGL.cjI _ _ = _
    rw [h, ideleConj_principal, ← mul_assoc, ← map_mul]
    congr 2
    refine Units.ext ?_
    show g b * a = b
    rw [← hb, mul_div_cancel₀ _ ((map_ne_zero g).2 b.ne_zero)])
  exact ⟨y, b, hy⟩
theorem inert {w w' : AdelicSymplecticBasics.Pl L} (h : ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ g • x ∈ w.asIdeal)
    (e : w'.under (𝓞 K) = w.under (𝓞 K)) : w' = w := by
  have := w.isPrime; have := w'.isPrime
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have : w'.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal e.symm⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (w.under (𝓞 K)).asIdeal w.asIdeal w'.asIdeal (L ≃ₐ[K] L)
  have s : g ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal := Ideal.ext fun x => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, h, smul_inv_smul]
  exact IsDedekindDomain.HeightOneSpectrum.ext (hτ.symm.trans (Subgroup.zpowers_le.2 s (hg τ)))
end
end CoboundaryLemmas
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions BaseChangeAndInduction.QuadraticCharacterInduction LocalCoefficients.Lift LocalCoefficients.BaseChangeRankOne CoboundaryLemmas
theorem hilbertNinetyDichotomy_of_extC (hx : SolubleTowers.IdeleClassUnitaryCharacterExtension) : HilbertNinetyDichotomy := fun K L _ _ p s σ κ ⟨hG, hp, hi, hs, hs', hσ⟩ u N => by
  by_cases H : ∀ x a, AutomorphicRepresentationsGL.cjI σ x = principalIdele₂ L a * x → κ.χ x = 1
  · exact .inr (cob hx σ κ u H)
  left
  let _ := (incl hG.1).toAlgebra
  obtain ⟨ga, r, rs, rv, rk⟩ := ClassFieldsTheory.I.gal_res hG
  have : IsGalois K L := ga
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain rfl : σ = (r ⟨s, hs⟩).toRingEquiv := RingEquiv.ext fun a => Subtype.ext ((hσ a).trans (rv ⟨s, hs⟩ a).symm)
  have cd : Nat.card (L ≃ₐ[K] L) = p := (IsGalois.card_aut_eq_finrank _ _).trans ((WeilDeligneTheory.F.index_Gal hG.1).symm.trans hi)
  have := Fact.mk hp
  have hg : ∀ x, x ∈ Subgroup.zpowers (r ⟨s, hs⟩) := fun x =>
    mem_zpowers_of_prime_card cd (mt (rk _).1 hs')
  have o : orderOf (r ⟨s, hs⟩) = p := (orderOf_eq_card_of_forall_mem_zpowers hg).trans cd
  have cy : IsCyclic (L ≃ₐ[K] L) := ⟨_, hg⟩
  have ab : WeilDeligneTheory.AbG K L := ⟨hG.1, inferInstance, fun a ha b hb => by
    have := (rk (⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : Gal K)⁻¹ * (⟨b, hb⟩ : Gal K)⁻¹)).1 (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]; exact ClassFieldsTheory.I.cyc_comm _ _)
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv] at this⟩
  have cq : ClassFieldsTheory.IsCyclicQuotient₂ (Gal K) (Gal L) := ⟨s, hs, fun g hg' => by
    obtain ⟨n, hn⟩ := hg (r ⟨g, hg'⟩)
    have := (rk (((⟨s, hs⟩ : Gal K) ^ n)⁻¹ * ⟨g, hg'⟩)).1 (by rw [map_mul, map_inv, map_zpow, inv_mul_eq_one]; exact hn)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] at this
    exact ⟨n, this⟩⟩
  let ω : Hecke K := res κ
  have le : ClassFieldsTheory.IdeleNormGroup K L ≤ ω.χ.ker := fun a ha => by
    obtain ⟨c, _, hb, rfl⟩ := ((ClassFieldsTheory.S.ng K L inferInstance hG).2 a).1 ha
    obtain ⟨x, rfl⟩ := (nN_range hG _).1 hb
    rw [MonoidHom.mem_ker, map_mul, show ω.χ (WeilDeligneTheory.principalIdele₄ K c) = 1 from ω.triv c, one_mul]
    refine (congrArg κ.χ (ideleIncl_norm_eq_prod_conj hg x)).trans ?_
    rw [map_prod, o, ← funext (conjIdele_eq _)]
    exact N x
  have ne : ω.χ.ker.index ≠ 1 := fun e => H fun x a h => by
    obtain ⟨y, b, hy⟩ := h90 hg h
    have : y ∈ ω.χ.ker := Subgroup.index_eq_one.1 e ▸ Subgroup.mem_top y
    have : κ.χ (iI K L y) = 1 := this
    rwa [hy, map_mul, κ.triv, one_mul] at this
  have ge : ω.χ.ker ≤ ClassFieldsTheory.IdeleNormGroup K L := by
    have e := (Subgroup.relIndex_mul_index le).trans
      ((le_antisymm (ClassFieldsTheory.secondInequality_holds K L inferInstance hG) (ClassFieldsTheory.firstInequality_holds K L ab cq)).trans hi)
    exact Subgroup.relIndex_eq_one.1 ((Nat.prime_mul_iff.1 (e ▸ hp)).elim (fun h => (ne h.2).elim) (·.2))
  filter_upwards [unr_ae κ] with w ur hw hv
  have hw' : ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ r ⟨s, hs⟩ • x ∈ w.asIdeal := fun x => by
    conv_lhs => rw [← hw]
    exact AutomorphicTensorProduct.mem_below _ w x
  have l1 : κ.loc w = 1 := ur.ext (fun _ _ => rfl) ((κ.loc_apply _ _).trans (Units.ext hv))
  have sp := (ClassFieldsTheory.split ClassFieldsTheory.recip' ClassFieldsTheory.wa ClassFieldsTheory.openSub ClassFieldsTheory.existsIdeleNorm_holds ClassFieldsTheory.S.ng ClassFieldsTheory.locGal (ClassFieldsTheory.locPow ClassFieldsTheory.herbrandQuotientProperties_holds) (ClassFieldsTheory.sUnit ClassFieldsTheory.herbrandQuotientProperties_holds)
    K L ab).1 (w.under (𝓞 K)) (WeilDeligneTheory.ptV L w).P (WeilDeligneTheory.ptV L w).max
    (ClassFieldsTheory.B.over_of (h := hG.1) ((WeilDeligneTheory.mem_plOver hG.1 _).2 rfl)) fun b => ge (by
      rw [MonoidHom.mem_ker, atI_eq_jI, ← Hecke.loc_apply, res_loc]
      refine prod_eq_one fun ⟨w', h'⟩ _ => ?_
      obtain rfl := inert hg hw' (under_iff.2 (WeilDeligneTheory.F.mem_placesOverHom.1 h'))
      rw [l1]; rfl)
  have := (WeilDeligneTheory.ptV L w).max
  have ov : (WeilDeligneTheory.ptV L w).P.under (𝓞 L) = w.asIdeal := (WeilDeligneTheory.ptV L w).ov
  obtain ⟨t, ht, e⟩ := trans_primes L (s⁻¹ • (WeilDeligneTheory.ptV L w).P) (WeilDeligneTheory.ptV L w).P (Ideal.ext fun x => by
    rw [ov, hw', ← ov, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
    exact iff_of_eq (congrArg (· ∈ _) (RingOfIntegers.ext (hσ x).symm)))
  have := sp (show t * s⁻¹ ∈ AutomorphyLiftingStatement.loc K _ from
    Subgroup.mem_inf.2 ⟨(mul_smul _ _ _).trans e.symm, mul_mem (Gal_anti hG.1 ht) ((Gal K).inv_mem hs)⟩)
  exact hs' (inv_mem_iff.1 ((mul_mem_cancel_left ht).1 this))
end NonSolubleDescent
end
end
section
open scoped Topology ENNReal Classical
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent.MatrixCoefficientSumVanishing
open SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {ν : Measure G} [IsTwoSidedHaarMeasure ν]
  {ρ : AutomorphicComparison.Rp G} {U : Subgroup G}
theorem convolution_biInvariant (h h' : G → ℂ) (hb : BiInv U h) (hb' : BiInv U h') : BiInv U (cv ν h h') := fun k hk x => by
  refine ⟨?_, ?_⟩
  · show ∫ y, h y * h' (y⁻¹ * (k * x)) ∂ν = ∫ y, h y * h' (y⁻¹ * x) ∂ν
    rw [← integral_mul_left_eq_self _ k]
    simp only [(hb k hk _).1, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · show ∫ y, h y * h' (y⁻¹ * (x * k)) ∂ν = ∫ y, h y * h' (y⁻¹ * x) ∂ν
    simp only [← mul_assoc, (hb' k hk _).2]
end NonSolubleDescent.MatrixCoefficientSumVanishing
namespace NonSolubleDescent
open SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer MatrixCoefficientSumVanishing
theorem bur : HeckeTraceFactorsBurnside := by
  intro G _ _ _ _ ν _ lg ρ U l hρ ha hU hl hz
  obtain ⟨ho, hc⟩ := hU
  have := SymplecticTransfer.LB.fd_adm ha ho
  obtain ⟨e, e1, e2, e3⟩ := ex_e ha ho hc ν
  have v := vol_ne (μ := ν) ho hc
  let R : (G → ℂ) → Module.End ℂ (SymplecticTransfer.LB.fx ρ.π U) → Prop := fun h A =>
    IsLocallyConstantCompactSupport₂ h ∧ BiInv U h ∧ ∀ y, opR ν ρ h y = (A (e y)).1
  have ex : ∀ A, ∃ h, R h A := fun A => by
    obtain ⟨h, h1, h2, h3⟩ := burnside (μ := ν) lg hρ ha ho hc
      (((ν.real U : ℂ)⁻¹ * (ν.real U : ℂ)⁻¹) • ((SymplecticTransfer.LB.fx ρ.π U).subtype ∘ₗ A ∘ₗ e))
    refine ⟨h, h1, h2, fun y => ?_⟩
    rw [h3]
    simp only [Module.End.mul_apply, e2, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, Submodule.subtype_apply,
      e1, smul_smul, Submodule.coe_smul]
    field_simp
    simp
  have bl : ∀ (h h' : G → ℂ) (a : ℂ), BiInv U h → BiInv U h' → BiInv U (a • h + h') := fun h h' a b b' k hk x =>
    ⟨by simp [(b k hk x).1, (b' k hk x).1], by simp [(b k hk x).2, (b' k hk x).2]⟩
  have wd : ∀ h h' A, R h A → R h' A → l h = l h' := fun h h' A a b => by
    have z : opR ν ρ ((-1 : ℂ) • h + h') = 0 := by
      rw [op_lin hρ.1 a.1 b.1]
      refine LinearMap.ext fun y => ?_
      simp [a.2.2 y, b.2.2 y]
    have t := hz _ (IsLocallyConstantCompactSupport.lin a.1 b.1 (-1)) (bl _ _ _ a.2.1 b.2.1) z
    have q := (hl h h' (-1) a.1 a.2.1 b.1 b.2.1).1
    rw [t] at q
    linear_combination q
  choose H hH using ex
  have lq : ∀ (a : ℂ) A B, l (H (a • A + B)) = a * l (H A) + l (H B) := fun a A B =>
    (wd _ _ (a • A + B) (hH _) ⟨IsLocallyConstantCompactSupport.lin (hH A).1 (hH B).1 a, bl _ _ _ (hH A).2.1 (hH B).2.1, fun y => by
      rw [op_lin hρ.1 (hH A).1 (hH B).1]
      simp [(hH A).2.2 y, (hH B).2.2 y]⟩).trans (hl _ _ a (hH A).1 (hH A).2.1 (hH B).1 (hH B).2.1).1
  have l0 : l (H 0) = 0 := hz _ (hH 0).1 (hH 0).2.1 (LinearMap.ext fun y => by simp [(hH 0).2.2 y])
  let τ : Module.End ℂ (SymplecticTransfer.LB.fx ρ.π U) →ₗ[ℂ] ℂ :=
    { toFun := fun A => l (H A)
      map_add' := fun A B => by simpa using lq 1 A B
      map_smul' := fun c A => by simpa [l0] using lq c A 0 }
  have hm : ∀ A B, R (cv ν (H A) (H B)) (A * B) := fun A B =>
    ⟨IsLocallyConstantCompactSupport.cv (μ := ν) lg (hH A).1 (hH B).1, convolution_biInvariant _ _ (hH A).2.1 (hH B).2.1, fun y => by
      show opR ν ρ (fun g => ∫ x, H A x * H B (x⁻¹ * g) ∂ν) y = _
      rw [convolutionOperator_convolution lg hρ.1 (hH A).1 (hH B).1]
      show opR ν ρ (H A) (opR ν ρ (H B) y) = _
      rw [(hH B).2.2 y, (hH A).2.2, e1]
      rfl⟩
  obtain ⟨c, hc'⟩ := tau τ fun A B => (wd _ _ _ (hH _) (hm A B)).trans
    (((hl _ _ 0 (hH A).1 (hH A).2.1 (hH B).1 (hH B).2.1).2).trans (wd _ _ _ (hm B A) (hH _)))
  refine ⟨c, fun h h1 h2 => ?_⟩
  let A : Module.End ℂ (SymplecticTransfer.LB.fx ρ.π U) := (opR ν ρ h).restrict fun y _ => op_mem hρ.1 h1 h2 y
  have RA : R h A := ⟨h1, h2, fun y => (e3 h h1 h2 y).symm⟩
  rw [trR, finiteRankTrace_eq_trace_restrict₂ _ _ (op_mem hρ.1 h1 h2)]
  exact (wd _ _ _ RA (hH A)).trans (hc' A)
end NonSolubleDescent
end
end
section
namespace NonSolubleDescent
theorem translateTracesDetermineOperator_holds : TranslateTracesDetermineOperator := tz
theorem hecke_trace_factors_burnside : HeckeTraceFactorsBurnside := bur
end NonSolubleDescent
end
section
open scoped NumberField Topology ENNReal Classical Pointwise
open MeasureTheory Filter Matrix Polynomial NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent.ConjugationDeterminantMultiplier
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI cjE)
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
theorem conjEquiv_iterate_apply (σ : L ≃+* L) (k : ℕ) (x : GA L (Fin n)) : (⇑(cjE σ))^[k] x = cjE (σ ^ k) x := by
  induction k with
  | zero => rw [Function.iterate_zero, id, pow_zero]; exact (GeometricComparison.galoisConj_refl x).symm
  | succ k ih => rw [Function.iterate_succ_apply', ih, GeometricComparison.galoisConj_galoisConj, pow_succ']; rfl
theorem conjEquiv_iterate_eq_self_of_pow_eq_one {σ : L ≃+* L} {p : ℕ} (h : σ ^ p = 1) (x : GA L (Fin n)) : (⇑(cjE σ))^[p] x = x := by
  rw [conjEquiv_iterate_apply, h]; exact GeometricComparison.galoisConj_refl x
abbrev thH (σ : L ≃+* L) (n : ℕ) : GA L (Fin n) →* GA L (Fin n) := (cjE σ).toMulEquiv.toMonoidHom
theorem nrm_eq {σ : L ≃+* L} {p : ℕ} (hp : σ ^ p = 1) (x : GA L (Fin n)) (δ : GL (Fin n) L) (c : ℝ) (k : ℤ) :
    nrm (cjE σ) p ((cjE σ x)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * x) =
      x⁻¹ * (rationalToAdelicGL₄ L _ (nrm (sG σ) p δ) * (scA (aI c) ^ k) ^ p) * x := by
  have h := GeometricComparison.nrm_conj' (thH σ n) p (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) x (conjEquiv_iterate_eq_self_of_pow_eq_one hp x)
  rw [GeometricComparison.nrm_mul_cen _ _ _ _ (by rw [map_zpow]; exact congrArg (· ^ k) (GeometricComparison.galoisConj_scalarIdele σ c)) (GeometricComparison.a_cen c k),
    ← GeometricComparison.nrm_map (sG σ) (thH σ n) (rationalToAdelicGL₄ L (Fin n)) (fun x => (GeometricComparison.galoisConj_rationalPoint σ x).symm)] at h
  exact h
theorem irr {σ : L ≃+* L} {p : ℕ} (hp : σ ^ p = 1) (w : Pl L) (x : GA L (Fin n)) (δ : GL (Fin n) L) (c : ℝ) (k : ℤ)
    (h : Ell (cp w (nrm (cjE σ) p ((cjE σ x)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * x)).2)) :
    Irreducible (nrm (sG σ) p δ).val.charpoly := by
  have ha : (((scA (aI c) : GA L (Fin n)) ^ k) ^ p).2 = 1 := by
    rw [Prod.pow_snd, GeometricComparison.snd_zpow', GeometricComparison.scalarIdele_archimedean_snd, _root_.one_zpow, one_pow]
  have e : (x⁻¹ * (rationalToAdelicGL₄ L _ (nrm (sG σ) p δ) * (scA (aI c) ^ k) ^ p) * x).2 =
      x.2⁻¹ * (rationalToAdelicGL₄ L _ (nrm (sG σ) p δ)).2 * x.2 := by
    rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, ha, mul_one]
  rw [nrm_eq hp, e, map_mul, map_mul, map_inv, GeometricComparison.component_rational_eq_map] at h
  have h' : Irreducible ((cp w x.2)⁻¹ * GeneralLinearGroup.map (algebraMap L (Fv L w)) (nrm (sG σ) p δ) *
      cp w x.2).val.charpoly := h
  rw [TwistedClassCompleteness.charpoly_units_conj_inv, GeometricComparison.charpoly_generalLinearGroup_map] at h'
  exact (charpoly_monic _).irreducible_of_irreducible_map _ _ h'
theorem cov {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (γ : G) (Γ : Subgroup G)
    (E : Set (ElementCentralizer γ)) (h : ∀ ν : Measure (ElementCentralizer γ), IsFundamentalDomain (Γ.subgroupOf (ElementCentralizer γ)) E ν) (t : ElementCentralizer γ) :
    ∃ g : Γ.subgroupOf (ElementCentralizer γ), g • t ∈ E := by
  have hcov := (h (Measure.dirac t)).ae_covers
  rw [ae_dirac_eq] at hcov
  exact Filter.eventually_pure.1 hcov
theorem one_cls (hAP : AdelicToriProperties) (hn : 0 < n) {c : ℝ} (hc : 0 < c) {Q : Set (GA L (Fin n))} (hQ : IsCompact Q)
    (γ₀ : GL (Fin n) L) (hi : Irreducible γ₀.val.charpoly) (k : ℤ) :
    ∃ C, IsCompact C ∧ ∀ (γ : GL (Fin n) L) x, γ.val.charpoly = γ₀.val.charpoly →
      x⁻¹ * (rationalToAdelicGL₄ L _ γ * scA (aI c) ^ k) * x ∈ Q → ∃ g ∈ Gam L n c, g * x ∈ C := by
  obtain ⟨hprp, -, hconj, -, E, ⟨QE, hQE, hEQ⟩, hE⟩ := (hAP L n hn).2.2.2 c hc γ₀ hi
  have hQ' : IsCompact ((fun z => z * (scA (aI c) ^ k)⁻¹) '' Q) := hQ.image (by fun_prop)
  obtain ⟨Q2, hQ2, h2⟩ := hprp _ hQ'
  refine ⟨(Subtype.val '' QE) * Q2, (hQE.image continuous_subtype_val).mul hQ2, fun γ x hγ hx => ?_⟩
  obtain ⟨b, hb⟩ := isConj_iff.1 (hconj γ hγ)
  obtain ⟨t, q, hq, e⟩ := h2 (rationalToAdelicGL₄ L _ b⁻¹ * x) ⟨_, hx, by
    have hcm : x * (scA (aI c) ^ k)⁻¹ = (scA (aI c) ^ k)⁻¹ * x := ((GeometricComparison.a_cen c k x).inv_left).eq.symm
    show x⁻¹ * (rationalToAdelicGL₄ L _ γ * scA (aI c) ^ k) * x * (scA (aI c) ^ k)⁻¹ =
      (rationalToAdelicGL₄ L _ b⁻¹ * x)⁻¹ * rationalToAdelicGL₄ L _ γ₀ * (rationalToAdelicGL₄ L _ b⁻¹ * x)
    rw [_root_.mul_assoc _ x, hcm, ← hb, map_mul, map_mul, map_inv]
    group⟩
  obtain ⟨g, hg⟩ := cov (rationalToAdelicGL₄ L (Fin n) γ₀) (Gam L n c) E hE t
  refine ⟨g.1.1 * rationalToAdelicGL₄ L _ b⁻¹, Subgroup.mul_mem _ (Subgroup.mem_subgroupOf.1 g.2)
    (Subgroup.mem_sup_left ⟨_, rfl⟩), ?_⟩
  rw [mul_assoc, e, ← mul_assoc]
  exact Set.mul_mem_mul ⟨_, hEQ hg, rfl⟩ hq
theorem cpt (hAP : AdelicToriProperties) (hn : 0 < n) {c : ℝ} (hc : 0 < c) {Q : Set (GA L (Fin n))} (hQ : IsCompact Q) :
    ∃ C, IsCompact C ∧ ∀ (γ : GL (Fin n) L) (k : ℤ) x, Irreducible γ.val.charpoly →
      x⁻¹ * (rationalToAdelicGL₄ L _ γ * scA (aI c) ^ k) * x ∈ Q → ∃ g ∈ Gam L n c, g * x ∈ C := by
  have hfin := (hAP L n hn).2.2.1 c hc Q hQ
  have hex : ∀ p ∈ {p : L[X] × ℤ | ∃ γ : GL (Fin n) L, γ.val.charpoly = p.1 ∧
      ∃ x : GA L (Fin n), x⁻¹ * (rationalToAdelicGL₄ L _ γ * scA (aI c) ^ p.2) * x ∈ Q}, ∃ C : Set (GA L (Fin n)), IsCompact C ∧
      ∀ (γ : GL (Fin n) L) x, γ.val.charpoly = p.1 → Irreducible p.1 →
        x⁻¹ * (rationalToAdelicGL₄ L _ γ * scA (aI c) ^ p.2) * x ∈ Q → ∃ g ∈ Gam L n c, g * x ∈ C := by
    rintro p ⟨γ₁, h1, -⟩
    by_cases hi : Irreducible p.1
    · obtain ⟨C, hC, h⟩ := one_cls hAP hn hc hQ γ₁ (h1 ▸ hi) p.2
      exact ⟨C, hC, fun γ x hγ _ hx => h γ x (hγ.trans h1.symm) hx⟩
    · exact ⟨∅, isCompact_empty, fun γ x _ h => absurd h hi⟩
  choose! C hC1 hC2 using hex
  refine ⟨⋃ p ∈ _, C p, hfin.isCompact_biUnion hC1, fun γ k x hi hx => ?_⟩
  have hm : (γ.val.charpoly, k) ∈ {p : L[X] × ℤ | ∃ γ : GL (Fin n) L, γ.val.charpoly = p.1 ∧
      ∃ x : GA L (Fin n), x⁻¹ * (rationalToAdelicGL₄ L _ γ * scA (aI c) ^ p.2) * x ∈ Q} := ⟨γ, rfl, x, hx⟩
  obtain ⟨g, hg, h⟩ := hC2 _ hm γ x rfl hi hx
  exact ⟨g, hg, Set.mem_biUnion hm h⟩
theorem ga1 (hAP : AdelicToriProperties) : AdelicTestFunctionStatement := by
  intro L _ _ n c σ p w φ hn hc hp hσ hφ hE
  have hI : ∀ x (δ : GL (Fin n) L) (k : ℤ), φ ((cjE σ x)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * x) ≠ 0 →
      Irreducible (nrm (sG σ) p δ).val.charpoly := fun x δ k h => irr hσ w x δ c k (hE _ h)
  refine ⟨?_, hI⟩
  have hQ : IsCompact (nrm (cjE σ) p '' tsupport φ) :=
    hφ.isCompact.image (GeometricComparison.nrm_cont (thH σ n) (cjE σ).continuous p)
  obtain ⟨C, hC, h⟩ := cpt hAP hn hc hQ
  refine ⟨C, hC, fun x δ hδ hne => ?_⟩
  obtain ⟨⟨δ₀, k⟩, rfl⟩ := Soft.mem_Gam.1 hδ
  refine h (nrm (sG σ) p δ₀) (k * p) x (hI x δ₀ k hne) ⟨_, subset_tsupport _ hne, ?_⟩
  rw [nrm_eq hσ, _root_.zpow_mul, zpow_natCast]
end NonSolubleDescent.ConjugationDeterminantMultiplier
end
end
section
open scoped NumberField Topology ENNReal Classical
open MeasureTheory Filter Matrix NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent.ConjugationDeterminantMultiplier
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI cjE adelicDet Hecke IdeleGroup₃)
theorem pow_eq_one_of_isCyclicPrimeDegree {K L : CharactersWithLocalConditions.Fld} {p : ℕ} {s : CharactersWithLocalConditions.G} {σ : L ≃+* L} (h : IsCyclicPrimeDegree K L p s σ) : σ ^ p = 1 := by
  obtain ⟨hg, hp, hi, hs, -, ha⟩ := h
  have : ((CharactersWithLocalConditions.Gal L).subgroupOf (CharactersWithLocalConditions.Gal K)).Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact hg.2 _ g.2 _ hx⟩
  have h1 : s ^ p ∈ CharactersWithLocalConditions.Gal L := by
    have := Subgroup.pow_index_mem ((CharactersWithLocalConditions.Gal L).subgroupOf (CharactersWithLocalConditions.Gal K)) (⟨s, hs⟩ : CharactersWithLocalConditions.Gal K)
    rw [show ((CharactersWithLocalConditions.Gal L).subgroupOf (CharactersWithLocalConditions.Gal K)).index = p from hi, Subgroup.mem_subgroupOf] at this
    exact this
  have h2 : ∀ (k : ℕ) (a : L), (((σ ^ k) a : L) : CharactersWithLocalConditions.Qb) = (s ^ k) (a : CharactersWithLocalConditions.Qb) := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih =>
      intro a
      rw [pow_succ, pow_succ]
      exact (ih (σ a)).trans (congrArg (s ^ k) (ha a))
  refine RingEquiv.ext fun a => Subtype.ext ?_
  exact (h2 p a).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 h1 _ a.2)
variable {L : Type} [Field L] [NumberField L]
theorem conjIdele_apply_eq (σ : L ≃+* L) (x : IdeleGroup₃ L) : cjA σ x = AutomorphicRepresentationsGL.cjI σ x := by
  change adelicDet (AutomorphicRepresentationsGL.cjG σ (scA x)) = _
  rw [AutomorphicRepresentationsGL.adelicTransport_adelicScalar, AutomorphicRepresentationsGL.adelicDet_adelicScalar_fin_one]
theorem det_iter {n : ℕ} (σ : L ≃+* L) (j : ℕ) (x : GA L (Fin n)) :
    adelicDet ((⇑(cjE σ))^[j] x) = (cjA σ)^[j] (adelicDet x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, conjIdele_apply_eq]
    exact AutomorphicRepresentationsGL.adelicDet_adelicTransport σ _
theorem heckeChar_realIdele_eq_one_of_hasTrivialNorm {σ : L ≃+* L} {p : ℕ} {κ : Hecke L} (hp : 0 < p) (h : HasTrivialNorm σ p κ) (t : ℝ) : κ.χ (aI t) = 1 := by
  have h1 : ∀ t : ℝ, κ.χ (aI t) ^ p = 1 := fun t => by
    have := h (aI t)
    rw [Finset.prod_congr rfl (fun j _ => by
      rw [Function.iterate_fixed (by rw [conjIdele_apply_eq, AutomorphicRepresentationsGL.ideleTransport_archIdele]) j]), Finset.prod_const, Finset.card_range] at this
    exact this
  have h2 : (aI t : IdeleGroup₃ L) = aI (t / p) ^ p := by
    rw [← AutomorphicRepresentationsGL.aI_nat_mul_eq_pow]; congr 1; field_simp
  rw [h2, map_pow, h1]
theorem multiplier_eq_heckeChar_det_inv {n : ℕ} (κ : Hecke L) (x : GA L (Fin n)) : mK n κ x = ((κ.χ (adelicDet x))⁻¹ : ℂˣ) := by
  have hex : ∃ m : GA L (Fin n) →* ℂ, ∀ x, m x = ((κ.χ (adelicDet x))⁻¹ : ℂˣ) :=
    ⟨(Units.coeHom ℂ).comp ((κ.χ.comp AutomorphicRepresentationsGL.adelicDetHom)⁻¹), fun x => rfl⟩
  exact Classical.epsilon_spec hex x
theorem mk : DeterminantMultiplierProperties := by
  intro K L _ _ p s σ κ hCy hU hN
  have hσ := pow_eq_one_of_isCyclicPrimeDegree hCy
  have hp : 0 < p := hCy.2.1.pos
  refine ⟨hσ, fun n c hn hc => ⟨multiplier_eq_heckeChar_det_inv κ, ⟨?_, fun x => ?_, fun γ hγ => ?_, fun U hU' u hu => ?_⟩, fun x => ?_,
    fun x => conjEquiv_iterate_eq_self_of_pow_eq_one hσ x⟩⟩
  · have : (⇑(mK n κ) : GA L (Fin n) → ℂ) = fun x => (((κ.χ (adelicDet x))⁻¹ : ℂˣ) : ℂ) := funext fun x => multiplier_eq_heckeChar_det_inv κ x
    rw [this]
    exact Units.continuous_val.comp ((κ.cont.comp AutomorphicRepresentationsGL.continuous_adelicDet).inv)
  · rw [multiplier_eq_heckeChar_det_inv, ← map_inv]; exact hU _
  · obtain ⟨⟨δ, k⟩, rfl⟩ := Soft.mem_Gam.1 hγ
    have e : adelicDet (scA (aI c) ^ k : GA L (Fin n)) = (adelicDet (scA (aI c) : GA L (Fin n))) ^ k := map_zpow AutomorphicRepresentationsGL.adelicDetHom _ k
    rw [multiplier_eq_heckeChar_det_inv, AutomorphicRepresentationsGL.adelicDet_mul, e, AutomorphicRepresentationsGL.adelicDet_rational, AutomorphicRepresentationsGL.adelicDet_adelicScalar, map_mul, map_zpow, map_pow, heckeChar_realIdele_eq_one_of_hasTrivialNorm hp hN, κ.triv]
    simp
  · obtain ⟨b, hb, rfl⟩ := hU'
    rw [multiplier_eq_heckeChar_det_inv, AutomorphicRepresentationsGL.adelicDet_eq_one_of_mem_unipotentRadical hu]; simp
  · have h1 : ∀ j, mK n κ ((⇑(cjE σ))^[j] x) = ((κ.χ ((cjA σ)^[j] (adelicDet x)))⁻¹ : ℂˣ) := fun j => by
      rw [multiplier_eq_heckeChar_det_inv, det_iter]
    rw [Finset.prod_congr rfl fun j _ => h1 j, ← Units.coe_prod, Finset.prod_inv_distrib, hN (adelicDet x)]
    simp
end NonSolubleDescent.ConjugationDeterminantMultiplier
end
end
