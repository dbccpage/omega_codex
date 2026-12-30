import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
open NumberField MeasureTheory Filter Topology
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.X.A12.P3.OneExponent

open CellEstimates.MirabolicSeriesAndConstantTerms CellEstimates.ExpPolynomialsAndLatticeHeights in
theorem mid {r : ℕ} (α β : Fin r → ℝ) (Q Q' : Fin r → Polynomial ℂ)
    (hi : ∀ i, Irrational (α i / β i)) (hQ : ∀ i, (Q i).eval 0 ≠ 0) (hQ' : ∀ i, (Q' i).eval 0 ≠ 0)
    {G Gf X B Y : Type} [Group G] [AddCommGroup X] [Module ℂ X] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [CompleteSpace B] (A : Multiplicative (Fin r → ℝ) →* G) (InQ : Y → G → Prop)
    (ρ : Y → B →ₗ[ℂ] B) (j : Gf → G) (R : Gf → X → X) (P : Submodule ℂ X) (H : X →ₗ[ℂ] G → B)
    (Sph : Set X) (K : Set Gf) (G0 : Set G)
    (hA : ∀ t y p, InQ y p → InQ y (A t * p * (A t)⁻¹))
    (cH : ∀ ξ ∈ P, ∀ g, Continuous fun z => H ξ (A (.ofAdd z) * g))
    (eH : ∀ ξ ∈ P, ∀ y p g, InQ y p → H ξ (p * g) = ρ y (H ξ g))
    (rH : ∀ ξ ∈ P, ∀ g h, H (R h ξ) g = H ξ (g * j h)) (H0 : ∃ ξ ∈ P, H ξ ≠ 0)
    (hS : ∀ ξ ∈ Sph, ξ ∈ P) (hK : ∀ ξ ∈ Sph, ∀ κ ∈ K, R κ ξ = ξ)
    (hgen : P ≤ Submodule.span ℂ {x | ∃ h, ∃ ξ ∈ Sph, x = R h ξ})
    (hIw : ∀ g, ∃ y p t, ∃ g₀ ∈ G0, ∃ κ ∈ K, InQ y p ∧ g = p * A t * g₀ * j κ)
    (hHe : ∀ ξ ∈ Sph, ∀ g ∈ G0, ∀ i, Kills (Q i) i (α i) (fun z => H ξ (A (.ofAdd z) * g)) ∧
      Kills (Q' i) i (β i) (fun z => H ξ (A (.ofAdd z) * g))) :
    ∃ (s : Fin r → ℂ) (H' : X →ₗ[ℂ] G → B), (∃ ξ ∈ P, H' ξ ≠ 0) ∧
      (∀ ξ ∈ P, ∀ y p g t, InQ y p → H' ξ (p * A (.ofAdd t) * g) =
        Complex.exp (∑ i, s i * t i) • ρ y (H' ξ g)) ∧
      ∃ D : (Fin r → ℝ) →₀ ℂ, ∀ ξ g, H' ξ g = ∑ t ∈ D.support, D t • H ξ (A (.ofAdd t) * g) := by
  obtain ⟨E, fd, dE, st, hE⟩ := multi r α β Q Q' hi hQ hQ'
  have mv : ∀ ξ ∈ P, ∀ g y p, InQ y p → ∀ z t : Fin r → ℝ,
      H ξ (A (.ofAdd z) * (p * A (.ofAdd t) * g)) = ρ y (H ξ (A (.ofAdd (z + t)) * g)) :=
    fun ξ hξ g y p hp z t => by
    rw [← eH ξ hξ y _ _ (hA (.ofAdd z) y p hp), ofAdd_add, map_mul]
    group
  have all : ∀ ξ ∈ P, ∀ g, InTensor E fun z => H ξ (A (.ofAdd z) * g) := by
    have h1 : ∀ ξ ∈ Sph, ∀ g, InTensor E fun z => H ξ (A (.ofAdd z) * g) := by
      intro ξ hξ g
      obtain ⟨y, p, t, g₀, hg₀, κ, hκ, hp, rfl⟩ := hIw g
      have := ((hE B _ (cH ξ (hS ξ hξ) g₀) (fun i => (hHe ξ hξ g₀ hg₀ i).1)
        (fun i => (hHe ξ hξ g₀ hg₀ i).2)).shift st t.toAdd).map (ρ y)
      convert this using 2 with z
      rw [← mul_assoc, ← rH ξ (hS ξ hξ), hK ξ hξ κ hκ]
      exact mv ξ (hS ξ hξ) g₀ y p hp z t.toAdd
    intro ξ hξ
    have hξ' := hgen hξ
    clear hξ
    induction hξ' using Submodule.span_induction with
    | mem x h =>
      obtain ⟨h, ξ, hξ, rfl⟩ := h
      intro g; simpa only [rH ξ (hS ξ hξ), mul_assoc] using h1 ξ hξ (g * j h)
    | zero => exact fun g => ⟨0, 0, 0, by simp, by simp⟩
    | add x y _ _ h1 h2 => intro g; rw [map_add]; exact (h1 g).add (h2 g)
    | smul c x _ h => intro g; rw [map_smul]; exact (h g).map (c • LinearMap.id)
  obtain ⟨D, s, ⟨⟨ξ₀, g₀⟩, z₀, h0⟩, hD⟩ := exists_D dE st
    (fun (i : P × G) z => H i.1.1 (A (.ofAdd z) * i.2)) (fun i => all i.1.1 i.1.2 i.2) (by
      obtain ⟨ξ, hξ, h⟩ := H0
      obtain ⟨g, hg⟩ := Function.ne_iff.1 h
      exact ⟨(⟨ξ, hξ⟩, g), 0, by simpa using hg⟩)
  let H' : X →ₗ[ℂ] G → B := D.sum fun t c => c • (LinearMap.funLeft ℂ B (A (.ofAdd t) * ·)).comp H
  have eH' : ∀ ξ g, H' ξ g = D.sum fun t c => c • H ξ (A (.ofAdd t) * g) := fun ξ g => by
    simp [H', Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply]
  refine ⟨s, H', ⟨ξ₀.1, ξ₀.2, fun h => h0 ?_⟩, fun ξ hξ y p g t hp => ?_, D, eH'⟩
  · have := eH' ξ₀ (A (.ofAdd z₀) * g₀)
    rw [h] at this
    simpa only [← mul_assoc, ← map_mul, ← ofAdd_add, add_comm z₀, Pi.zero_apply] using this.symm
  · have := congrArg (ρ y) (hD (⟨ξ, hξ⟩, g) 0 t)
    simp only [zero_add, map_smul] at this
    rw [eH', eH', ← this]
    simp only [mv ξ hξ g y p hp, Finsupp.sum, map_sum, map_smul, add_comm t]

open MulAction in
theorem orbit_sums {G X : Type} [Group G] [MulAction G X] (m : X →₀ ℂ) (inv : ∀ (g : G) x, m (g • x) = m x) (l : X → ℂ) :
    ∃ c : ℂ, ∀ (u : X → ℂ) (a : ℂ), (∀ x, ∑ᶠ y ∈ orbit G x, u y = l x * a) → Finsupp.linearCombination ℂ u m = c * a := by
  classical
  refine ⟨∑ o ∈ m.support.image (Quotient.mk (orbitRel G X)), m o.out * l o.out, fun u a h => ?_⟩
  rw [Finset.sum_mul, eq_comm]
  refine Finset.sum_image' (fun x => m x * u x) fun x hx => ?_
  have mem y : Quotient.mk (orbitRel G X) y = ⟦x⟧ ↔ y ∈ orbit G (Quotient.mk (orbitRel G X) x).out := Quotient.mk_eq_iff_out
  generalize (Quotient.mk (orbitRel G X) x).out = o at mem
  have e y (h : y ∈ orbit G o) : m y = m o := by obtain ⟨g, rfl⟩ := h; exact inv g o
  have s : orbit G o = ({y ∈ m.support | Quotient.mk (orbitRel G X) y = ⟦x⟧} : Finset X) := by
    ext y; simp only [Finset.coe_filter, Set.mem_setOf, mem, iff_and_self, Finsupp.mem_support_iff] at hx ⊢
    intro h; rwa [e y h, ← e x ((mem x).1 rfl)]
  rw [mul_assoc, ← h, s, finsum_mem_coe_finset, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y h => by rw [e y (s ▸ h)]

open UnitaryConverseTheorem UnitaryConverseTheorem.B
open ArtinGalois.AdelicMeasuresSpectralDensities (EigU IsModerateGrowthHeckeModule IsEquivariantMapToSections)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (IntegralGLSubgroup zBlk qv rt URep)
open LocalHarmonicAnalysis.NumberFieldFlath (cA)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL dK)
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ} {l : Lev n} {t : Pl K → Fin n → ℂ} {v : Pl K}

theorem integralPoints_eq_integralGL : RamanujanSelberg.KO v n = IntegralGLSubgroup v (Fin n) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]

theorem rightTranslate_eq_of_eigenfunction {φ} (h : EigU S t φ) (hv : v ∉ S) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : rt (finitePlaceEmbeddingGL v k) φ = φ :=
  funext ((h v hv).1 k (integralPoints_eq_integralGL.ge hk))

variable (t) in
theorem eigen' (hv : v ∉ S) {f : GL (Fin n) (Fv K v) → ℂ} (hf : SymplecticTransfer.IsHecke v f) : ∃ c : ℂ, ∀ φ, EigU S t φ →
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (M : (GLAdeles K n → ℂ) →ₗ[ℂ] B),
      ∫ g, f g • M (rt (finitePlaceEmbeddingGL v g) φ) ∂SymplecticTransfer.normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv K v))) = c • M φ := by
  classical
  obtain ⟨T, hT⟩ := SymplecticTransfer.HeckeIntegralRelation.int_fin SymplecticTransfer.integralGLSubgroup_open _ SymplecticTransfer.haarGL_K (fun g k hk => (hf.2 k hk g).2) hf.1
  let m : GL (Fin n) (Fv K v) ⧸ RamanujanSelberg.KO v n →₀ ℂ := ∑ g ∈ T, .single g (f g)
  have val q : m q = ∫ g, f g • (if QuotientGroup.mk g = q then (1 : ℂ) else 0) ∂SymplecticTransfer.normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv K v))) := by
    rw [hT ℂ _ fun g k hk => by rw [QuotientGroup.mk_mul_of_mem g (integralPoints_eq_integralGL.ge hk)]]
    simp [m, Finsupp.single_apply]
  obtain ⟨c, hc⟩ := orbit_sums (G := RamanujanSelberg.KO v n) m (fun k q => by
    rw [val, val, ← integral_mul_left_eq_self _ k.1]
    refine congrArg _ (funext fun g => congrArg₂ _ (hf.2 k (integralPoints_eq_integralGL.le k.2) g).1 (if_congr ?_ rfl rfl))
    exact smul_left_cancel_iff k (x := (g : _ ⧸ RamanujanSelberg.KO v n))) fun q => ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ v (t v) q.out
  refine ⟨c, fun φ h B _ _ _ M => ?_⟩
  rw [hT B _ fun g k hk => by rw [map_mul, SymplecticTransfer.rightTranslate_mul₂, rightTranslate_eq_of_eigenfunction h hv hk]]
  simp only [← map_smul, ← map_sum]
  refine congrArg M (funext fun a => .trans ?_ (hc (fun q => φ (a * finitePlaceEmbeddingGL v q.out)) (φ a) fun q => ?_))
  · simp only [m, map_sum, Finsupp.linearCombination_single, Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) g
    rw [e, map_mul, ← mul_assoc, (h v hv).1 k k.2]; rfl
  · simpa only [QuotientGroup.out_eq'] using (h v hv).2 q.out a

variable (t) in
theorem kills' {V : Submodule ℂ (GLAdeles K n → ℂ)} {B : URep (L1 K l)}
    (schur : ∀ y ∈ Subgroup.center (L1 K l), ∃ c : ℂ, ∀ x, B.ρ y x = c • x) {H} (hH : IsEquivariantMapToSections V B H) (hv : v ∉ S) :
    ∃ Q : Fin l.β.r → Polynomial ℂ, (∀ i, (Q i).eval 0 ≠ 0) ∧ ∀ φ ∈ V, EigU S t φ → ∀ g₀ : GLAdeles K n, cA v g₀ = 1 →
      ∀ i, CellEstimates.MirabolicSeriesAndConstantTerms.Kills (Q i) i (Real.log (qv v) / dK K) fun z => H φ (SplitCentreHom K l (.ofAdd z) * g₀) := by
  choose N f κ c c0 hf rel using sat_loc (LocalHarmonicAnalysis.Sph.e6Satake K n) l.β v
  choose lam hlam using fun i j => eigen' t hv (hf i j)
  choose s y p s0 hs hp e using z_act B schur v
  choose Q hQ kQ using fun i => SymplecticTransfer.HeckeIntegralRelation.polyShift_rev (fun j => κ i j * lam i j * s i j) (mul_ne_zero (c0 i) (s0 i (N i)))
  refine ⟨Q, hQ, fun φ m hφ g₀ hg i z => kQ i _ _ _ fun x => ?_⟩
  obtain ⟨-, eH, rH, -⟩ := hH.2 φ m
  set w := SplitCentreHom K l (.ofAdd (Function.update z i x)) * g₀ with hw
  have cm := mul_localEmbedding_comm_of_component_eq_one (show cA v w = 1 by rw [hw, map_mul, cA_splitCentre_eq_one, hg, one_mul])
  have ex g a : H (rt (finitePlaceEmbeddingGL v g) φ) a = H φ (a * finitePlaceEmbeddingGL v g) := congrFun (rH _) a
  have zz (k : ℕ) : H φ (finitePlaceEmbeddingGL v (zBlk l.β v i ^ k) * w) =
      s i k • H φ (SplitCentreHom K l (.ofAdd (Function.update z i (x - k * (Real.log (qv v) / dK K)))) * g₀) := by
    rw [e, mul_assoc, eH _ _ _ (hp i k), hs, hw, ← mul_assoc, ← map_mul, ← ofAdd_add]
    refine congrArg (fun t => s i k • H φ (SplitCentreHom K l (.ofAdd t) * g₀)) (funext fun j => ?_)
    by_cases h : j = i
    · subst h; simp; ring
    · simp [h]
  have := rel i B.E (fun g => H φ (finitePlaceEmbeddingGL v g * w)) (fun g k hk => by
      simp only [← cm, ← ex]; rw [map_mul, SymplecticTransfer.rightTranslate_mul₂, rightTranslate_eq_of_eigenfunction hφ hv hk]) fun g u hu => by
    have := eH 1 _ (finitePlaceEmbeddingGL v g * w) (hasLeviComponent_one_of_mem_radical hu)
    rw [map_one] at this
    simp only [map_mul, mul_assoc]; exact this
  refine Eq.trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)) this
  · rw [zz, mul_smul]
  have h3 := hlam i j φ hφ B.E (LinearMap.proj (finitePlaceEmbeddingGL v (zBlk l.β v i ^ (j : ℕ)) * w) ∘ₗ H)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, ex, mul_assoc, cm] at h3
  simp only [map_mul (finitePlaceEmbeddingGL v), mul_assoc]
  rw [h3, zz, mul_smul, mul_smul]

theorem _root_.ArtinSoluble.X.A12.single_exponent_of_module : ArtinGalois.AdelicMeasuresSpectralDensities.CuspidalExponentExists := by
  intro K _ _ n S t V l ρ R H _ _ hV hH
  obtain ⟨v, v', -, -, p, p', a, b, hp, hp', hne, ha, hb, e, e'⟩ := SymplecticTransfer.exists_two_places_distinct_residue_char (S0 := S) (eventually_true _)
  have irr := CellEstimates.MirabolicSeriesAndConstantTerms.logIrr p p' a b hp hp' hne ha hb
  rw [← e, ← e'] at irr
  have vne : v.1 ≠ v'.1 := fun e => by
    rw [e, div_self (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ _)).ne'] at irr
    exact not_irrational_one irr
  obtain ⟨Q, hQ, kQ⟩ := kills' t R.schur hH v.2
  obtain ⟨Q', hQ', kQ'⟩ := kills' t R.schur hH v'.2
  obtain ⟨s, H', ne, eq, D, hD⟩ := mid (fun _ => Real.log (qv v.1) / dK K) (fun _ => Real.log (qv v'.1) / dK K) Q Q'
    (fun i => by rwa [div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 AutomorphicRepresentationsGL.dK_pos.ne')]) hQ hQ'
    (SplitCentreHom K l) (HasLeviComponent₂ l) (fun y => (R.B.ρ y).toLinearEquiv.toLinearMap) id (fun h => rt h) V H {φ ∈ V | EigU S t φ}
    {h | ∀ φ, EigU S t φ → rt h φ = φ} {g | cA v.1 g = 1 ∧ cA v'.1 g = 1} hasLeviComponent_conj_splitCentre
    (fun φ m g => (hH.2 φ m).1.comp (continuous_leviSplitCentre.mul continuous_const)) (fun φ m => (hH.2 φ m).2.1)
    (fun φ m g h => congrFun ((hH.2 φ m).2.2.1 h) g) hH.1 (fun _ h => h.1) (fun φ h _ k => k φ h.2)
    (hV.2.2.trans (Submodule.span_mono fun _ ⟨φ, m, h, g, e⟩ => ⟨g, φ, ⟨m, h⟩, e⟩))
    (fun g => by
      obtain ⟨y, p, t, g₀, hg, k, hk, k', hk', hp, e⟩ := iwasawa_decomposition_two_places l vne g
      exact ⟨y, p, t, g₀, hg, finitePlaceEmbeddingGL v.1 k * finitePlaceEmbeddingGL v'.1 k', fun φ h => by rw [SymplecticTransfer.rightTranslate_mul₂, rightTranslate_eq_of_eigenfunction h v'.2 hk', rightTranslate_eq_of_eigenfunction h v.2 hk], hp, e⟩)
    fun φ h g hg i => ⟨kQ φ h.1 h.2 g hg.1 i, kQ' φ h.1 h.2 g hg.2 i⟩
  refine ⟨s, H', ⟨ne, fun φ m => ?_⟩, fun φ m x g => ?_⟩; swap
  · have := eq φ m 1 _ g x (hasLeviComponent_one_of_mem_radical (v := v.1) (one_mem _))
    rwa [map_one, one_mul, map_one] at this
  obtain ⟨c, -, r, int⟩ := hH.2 φ m
  refine ⟨?_, fun y p g h => ?_, fun h => funext fun g => ?_, fun μ β hμ cβ sβ mem => funext fun g => ?_⟩
  · rw [funext (hD φ)]
    exact continuous_finsetSum _ fun t _ => (c.comp (continuous_const.mul continuous_id)).const_smul (D t)
  · simpa using eq φ m y p g 0 h
  · simp only [SymplecticTransfer.rightTranslate_apply₂, hD, r, mul_assoc]
  simp only [hD, int μ β hμ cβ sβ mem, Finset.smul_sum, ← integral_smul, ← mul_assoc, smul_comm (D _) (β _)]
  exact (integral_finsetSum _ fun t _ =>
    (cβ.smul ((c.comp (continuous_const.mul continuous_id)).const_smul (D t))).integrable_of_hasCompactSupport sβ.smul_right).symm

theorem _root_.ArtinSoluble.X.A12.oneExponent_holds : ArtinGalois.BaseChangeLemmaOfInputs.AutomorphicFormClaimBOfSatake := fun _ => single_exponent_of_module

end ArtinSoluble.X.A12.P3.OneExponent
