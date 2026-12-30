import Gln.Functoriality.SmallRank.PadicGroups.UnitaryUniqueness.LocallyFiniteAction
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EmbeddingInGeneralLinear
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
open Classical
def KAc (ι : Type) [Fintype ι] [DecidableEq ι] (v : V E) (m : ℕ) : Subgroup (GL ι (SemilocalCompletion v)) :=
  ⨅ w, (PrincipalCongruenceSubgroupGL w.1 ι m).comap (gw w)
theorem mem_semilocalCongruenceSubgroup₂ {m : ℕ} {g : GL ι (SemilocalCompletion v)} : g ∈ KAc ι v m ↔ ∀ w, gw w g ∈ PrincipalCongruenceSubgroupGL w.1 ι m := by
  simp [KAc, Subgroup.mem_iInf]
theorem isOpen_semilocalCongruenceSubgroup₂ (m : ℕ) : IsOpen (KAc ι v m : Set (GL ι (SemilocalCompletion v))) := by
  rw [KAc, Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun w => (principalCongruenceSubgroupGL_open m).preimage (continuous_semilocalGLComponent w)
theorem semilocalCongruenceSubgroup_le_integral (m : ℕ) : KAc ι v m ≤ SemilocalIntegralGL ι v := fun g h => mem_semilocalIntegralGL_iff.2 fun w => principalCongruenceSubgroupGL_le₄ m (mem_semilocalCongruenceSubgroup₂.1 h w)
theorem isCompact_semilocalCongruenceSubgroup₂ (m : ℕ) : IsCompact (KAc ι v m : Set (GL ι (SemilocalCompletion v))) :=
  isCompact_semilocalIntegralGL.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_semilocalCongruenceSubgroup₂ m)) (semilocalCongruenceSubgroup_le_integral m)
theorem semilocalCongruenceSubgroup_antitone₂ {m m' : ℕ} (h : m ≤ m') : KAc ι v m' ≤ KAc ι v m := fun g hg =>
  mem_semilocalCongruenceSubgroup₂.2 fun w => principalCongruenceSubgroupGL_anti h (mem_semilocalCongruenceSubgroup₂.1 hg w)
theorem exists_semilocalCongruenceSubgroup_subset₂ {N : Set (GL ι (SemilocalCompletion v))} (hN : N ∈ 𝓝 1) : ∃ m, ∀ g ∈ KAc ι v m, g ∈ N := by
  have h : (glE ι v).symm ⁻¹' N ∈ 𝓝 (1 : ∀ w : Ov v, GL ι (Fv E w.1)) :=
    (glE ι v).symm.continuous.continuousAt.preimage_mem_nhds (by
      convert hN using 2; exact semilocalGL_ext fun w => by
        show gw w ((glE ι v).symm 1) = gw w 1; rw [semilocalGLEquivPi_symm_apply, placeComponent_mkGL, map_one, Pi.one_apply])
  rw [nhds_pi, Filter.mem_pi] at h
  obtain ⟨I, -, t, ht, hs⟩ := h
  choose m hm using fun w => exists_principalCongruenceSubgroupGL (ht w)
  refine ⟨∑ w, m w, fun g hg => ?_⟩
  have := hs (a := glE ι v g) fun w _ => hm w _ (principalCongruenceSubgroupGL_anti (Finset.single_le_sum (f := m)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)) (mem_semilocalCongruenceSubgroup₂.1 hg w))
  simpa using this
def semilocalUnipotentRadical (μ : Ov v → ι → ℤ) : Subgroup (GL ι (SemilocalCompletion v)) := ⨅ w, (unipotentRadicalGL (μ w) (Fv E w.1)).comap (gw w)
def semilocalParabolic (μ : Ov v → ι → ℤ) : Subgroup (GL ι (SemilocalCompletion v)) := ⨅ w, (weightParabolicGL w.1 (μ w)).comap (gw w)
theorem mem_semilocalUnipotentRadical {μ : Ov v → ι → ℤ} {g : GL ι (SemilocalCompletion v)} : g ∈ semilocalUnipotentRadical μ ↔ ∀ w, gw w g ∈ unipotentRadicalGL (μ w) (Fv E w.1) := by
  simp [semilocalUnipotentRadical, Subgroup.mem_iInf]
theorem mem_semilocalParabolic {μ : Ov v → ι → ℤ} {g : GL ι (SemilocalCompletion v)} : g ∈ semilocalParabolic μ ↔ ∀ w, gw w g ∈ weightParabolicGL w.1 (μ w) := by
  simp [semilocalParabolic, Subgroup.mem_iInf]
theorem rad_par_opp {μ : Ov v → ι → ℤ} {g : GL ι (SemilocalCompletion v)} (h : g ∈ semilocalUnipotentRadical μ) (h' : g ∈ semilocalParabolic (-μ)) : g = 1 :=
  semilocalGL_ext fun w => by rw [map_one]; exact rad_opp (mem_semilocalUnipotentRadical.1 h w) (mem_semilocalParabolic.1 h' w)
theorem iwA {m : ℕ} (hm : 0 < m) (μ : Ov v → ι → ℤ) {j : GL ι (SemilocalCompletion v)} (hj : j ∈ KAc ι v m) :
    ∃ u ∈ semilocalUnipotentRadical μ, u ∈ KAc ι v m ∧ u * j ∈ semilocalParabolic (-μ) := by
  choose u hu hu' hp using fun w => Jac.iwahori hm (μ w) (mem_semilocalCongruenceSubgroup₂.1 hj w)
  exact ⟨semilocalGLOfComponents u, mem_semilocalUnipotentRadical.2 fun w => by simpa using hu w, mem_semilocalCongruenceSubgroup₂.2 fun w => by simpa using hu' w,
    mem_semilocalParabolic.2 fun w => by simpa using hp w⟩
theorem torusElement_eq_torusElementGL (μ : Fin n → ℤ) (w : Pl E) : tμ n w μ = tG w μ := (LocalHarmonicAnalysis.MirabolicRankinSelberg.glDatum_torus_eq₂ μ).symm.trans ((glD w _).φ_t trivial)
theorem conj_par {μ : Ov v → ι → ℤ} {t : GL ι (SemilocalCompletion v)}
    (ht : ∀ w, ∃ d : GL ι (Fv E w.1), d ∈ IntegralGLSubgroup w.1 ι ∧ d ∈ weightLeviGL w.1 (μ w) ∧ gw w t = tG w.1 (μ w) * d)
    {m : ℕ} {p : GL ι (SemilocalCompletion v)} (hp : p ∈ semilocalParabolic (-μ)) (pK : p ∈ KAc ι v (m + 1)) : t⁻¹ * p * t ∈ KAc ι v (m + 1) :=
  mem_semilocalCongruenceSubgroup₂.2 fun w => by
    obtain ⟨d, hd, hl, e⟩ := ht w
    have c : tG w.1 (-μ w) * gw w p * (tG w.1 (-μ w))⁻¹ ∈ PrincipalCongruenceSubgroupGL w.1 ι (m + 1) :=
      (mem_principalCongruenceSubgroupGL_pos (Nat.succ_pos m)).2 (by
        rw [uniformizerTorus_conj_val]; exact cong_torusConj_of_eq_zero ((mem_principalCongruenceSubgroupGL_pos (Nat.succ_pos m)).1 (mem_semilocalCongruenceSubgroup₂.1 pK w))
          fun a b l => mem_semilocalParabolic.1 hp w a b l)
    have := principalCongruenceSubgroupGL_conj (inv_mem hd) c
    rw [tG_map_neg, inv_inv, inv_inv] at this
    have e2 : gw w (t⁻¹ * p * t) = d⁻¹ * ((tG w.1 (μ w))⁻¹ * gw w p * tG w.1 (μ w)) * d := by
      rw [map_mul, map_mul, map_inv, e, _root_.mul_inv_rev]; group
    rw [e2]; exact this
theorem conj_mem_radA {μ : Ov v → ι → ℤ} {t : GL ι (SemilocalCompletion v)}
    (ht : ∀ w, ∃ d : GL ι (Fv E w.1), d ∈ IntegralGLSubgroup w.1 ι ∧ d ∈ weightLeviGL w.1 (μ w) ∧ gw w t = tG w.1 (μ w) * d)
    {u : GL ι (SemilocalCompletion v)} (hu : u ∈ semilocalUnipotentRadical μ) : t * u * t⁻¹ ∈ semilocalUnipotentRadical μ := mem_semilocalUnipotentRadical.2 fun w => by
  obtain ⟨d, hd, hl, e⟩ := ht w
  rw [map_mul, map_mul, map_inv, e, _root_.mul_inv_rev,
    show tG w.1 (μ w) * d * gw w u * (d⁻¹ * (tG w.1 (μ w))⁻¹) =
      tG w.1 (μ w) * (d * gw w u * d⁻¹) * (tG w.1 (μ w))⁻¹ by group]
  exact par_norm tG_mem_levGL.1 (par_norm hl.1 (mem_semilocalUnipotentRadical.1 hu w))
theorem iwahoriFactorisationBasis_semilocalGL (μ : Ov v → ι → ℤ) (t : GL ι (SemilocalCompletion v))
    (ht : ∀ w, ∃ d : GL ι (Fv E w.1), d ∈ IntegralGLSubgroup w.1 ι ∧ d ∈ weightLeviGL w.1 (μ w) ∧ gw w t = tG w.1 (μ w) * d) :
    IwahoriFactorisationBasis (semilocalUnipotentRadical μ) t (fun m => KAc ι v (m + 1)) where
  op m := isOpen_semilocalCongruenceSubgroup₂ _
  cp m := isCompact_semilocalCongruenceSubgroup₂ _
  bas N hN := let ⟨m, h⟩ := exists_semilocalCongruenceSubgroup_subset₂ hN; ⟨m, fun g hg => h g (semilocalCongruenceSubgroup_antitone₂ (Nat.le_succ m) hg)⟩
  iw m j hj := by
    obtain ⟨u, hu, hu', hp⟩ := iwA (Nat.succ_pos m) μ hj
    refine ⟨u⁻¹, inv_mem hu, inv_mem hu', ?_⟩
    rw [inv_inv]; exact conj_par ht hp ((KAc ι v (m + 1)).mul_mem hu' hj)
  nor u hu := conj_mem_radA ht hu
theorem iwahoriFactorisationBasis_levi (μ : LocalCocharacter n v) : IwahoriFactorisationBasis (semilocalUnipotentRadical μ) (tA μ) (fun m => KAc (Fin n) v (m + 1)) :=
  iwahoriFactorisationBasis_semilocalGL μ _ fun w => ⟨1, one_mem _, one_mem _, by rw [mul_one, placeComponent_tA, torusElement_eq_torusElementGL]⟩
def factorGLEmbedding (w : Ov v) : GL ι (Fv E w.1) →* GL ι (SemilocalCompletion v) :=
  (glE ι v).symm.toMulEquiv.toMonoidHom.comp (MonoidHom.mulSingle (fun w : Ov v => GL ι (Fv E w.1)) w)
theorem gw_iw_eq_mulSingle (w u : Ov v) (g : GL ι (Fv E w.1)) :
    gw u (factorGLEmbedding w g) = Pi.mulSingle (M := fun w : Ov v => GL ι (Fv E w.1)) w g u := placeComponent_mkGL _ u
theorem gw_iw_same (w : Ov v) (g : GL ι (Fv E w.1)) : gw w (factorGLEmbedding w g) = g := by rw [gw_iw_eq_mulSingle]; simp
theorem gw_iw_of_ne {w u : Ov v} (h : u ≠ w) (g : GL ι (Fv E w.1)) : gw u (factorGLEmbedding w g) = 1 := by rw [gw_iw_eq_mulSingle]; simp [h]
theorem continuous_placeInclusion₂ (w : Ov v) : Continuous (factorGLEmbedding (ι := ι) w) := by
  refine continuous_of_continuous_placeComponent fun u => ?_
  by_cases e : u = w
  · subst e; simp only [gw_iw_same]; exact continuous_id
  · simp only [gw_iw_of_ne e]; exact continuous_const
theorem placeInclusion_comm_of_ne {w u : Ov v} (h : u ≠ w) (g : GL ι (Fv E w.1)) (g' : GL ι (Fv E u.1)) :
    factorGLEmbedding w g * factorGLEmbedding u g' = factorGLEmbedding u g' * factorGLEmbedding w g := semilocalGL_ext fun t => by
  simp only [map_mul, gw_iw_eq_mulSingle]
  by_cases a : t = w
  · subst a; simp [h.symm]
  · by_cases b : t = u
    · subst b; simp [a]
    · simp [a, b]
def omV' (w : Ov v) (j : ℕ) : LocalCocharacter n v := fun u => if u = w then om n j else 0
theorem eq_placeInclusion_of_mem_radical {w : Ov v} {j : ℕ} {g : LocalSiegelLevi n v} (h : g ∈ semilocalUnipotentRadical (omV' w j)) :
    gw w g ∈ unipotentRadicalGL (om n j) (Fv E w.1) ∧ g = factorGLEmbedding w (gw w g) := by
  refine ⟨by simpa [omV'] using mem_semilocalUnipotentRadical.1 h w, semilocalGL_ext fun u => ?_⟩
  by_cases e : u = w
  · subst e; rw [gw_iw_same]
  · rw [gw_iw_of_ne e]
    have := mem_semilocalUnipotentRadical.1 h u
    simp only [omV', if_neg e] at this
    exact rad_opp this fun a b l => by simp at l
theorem tA_omV_eq (w : Ov v) (j : ℕ) : tA (omV' (n := n) w j) = factorGLEmbedding w (tμ n w.1 (om n j)) := semilocalGL_ext fun u => by
  rw [placeComponent_tA]
  by_cases e : u = w
  · subst e; simp [omV', gw_iw_same]
  · rw [gw_iw_of_ne e]; simp [omV', e, tμ, dg]; rfl
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem iwahoriFactorisationBasis_subgroupOf {G' : Subgroup (GL ι (SemilocalCompletion v))} (hc : IsClosed (G' : Set (GL ι (SemilocalCompletion v)))) (μ : Ov v → ι → ℤ) {t : G'}
    (ht : ∀ w, ∃ d : GL ι (Fv E w.1), d ∈ IntegralGLSubgroup w.1 ι ∧ d ∈ weightLeviGL w.1 (μ w) ∧ gw w t.1 = tG w.1 (μ w) * d)
    (cell : ∀ j ∈ G', ∀ u ∈ semilocalUnipotentRadical μ, u * j ∈ semilocalParabolic (-μ) → u ∈ G') :
    IwahoriFactorisationBasis ((semilocalUnipotentRadical μ).subgroupOf G') t (fun m => (KAc ι v (m + 1)).subgroupOf G') where
  op m := (isOpen_semilocalCongruenceSubgroup₂ _).preimage continuous_subtype_val
  cp m := hc.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_semilocalCongruenceSubgroup₂ _)
  bas N hN := by
    rw [nhds_subtype] at hN
    obtain ⟨N', hN', hs⟩ := Filter.mem_comap.1 hN
    obtain ⟨m, h⟩ := exists_semilocalCongruenceSubgroup_subset₂ hN'
    exact ⟨m, fun j hj => hs (h _ (semilocalCongruenceSubgroup_antitone₂ (Nat.le_succ m) hj))⟩
  iw m j hj := by
    obtain ⟨u, hu, hu', hp⟩ := iwA (Nat.succ_pos m) μ hj
    have uG := cell j.1 j.2 u hu hp
    refine ⟨(⟨u, uG⟩ : G')⁻¹, inv_mem (show u ∈ semilocalUnipotentRadical μ from hu), inv_mem (show u ∈ KAc ι v (m + 1) from hu'), ?_⟩
    show t.1⁻¹ * (u⁻¹⁻¹ * j.1) * t.1 ∈ KAc ι v (m + 1)
    rw [inv_inv]; exact conj_par ht hp ((KAc ι v (m + 1)).mul_mem hu' hj)
  nor u hu := show t.1 * u.1 * t.1⁻¹ ∈ semilocalUnipotentRadical μ from conj_mem_radA ht hu
theorem diag_split {w : Pl E} {κ : ι → ℤ} {t : GL ι (Fv E w)} (h0 : ∀ a b, a ≠ b → t.val a b = 0)
    (h1 : ∀ a, ‖t.val a a‖ = qv w ^ (-κ a)) : ∃ d : GL ι (Fv E w), d ∈ IntegralGLSubgroup w ι ∧ d ∈ weightLeviGL w κ ∧ t = tG w κ * d := by
  have e : ∀ a b, ((tG w κ)⁻¹ * t).val a b = (unif w ^ (-κ a)).val * t.val a b := fun a b => by
    rw [← tG_map_neg, Units.val_mul, uniformizerTorus_val, diagonal_mul]; rfl
  have dg0 : ∀ a b, a ≠ b → ((tG w κ)⁻¹ * t).val a b = 0 := fun a b h => by rw [e, h0 a b h, mul_zero]
  refine ⟨(tG w κ)⁻¹ * t, mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩, mem_weightLeviGL.2 fun a b h => dg0 a b fun e => h (e ▸ rfl),
    by group⟩
  · by_cases hab : a = b
    · subst hab; rw [e, norm_mul, h1, norm_unif_zpow]
      rw [← zpow_add₀ (residueCard_ne_zero₄ w)]; simp
    · rw [dg0 a b hab, norm_zero]; exact zero_le_one
  · have hd : ((tG w κ)⁻¹ * t).val = diagonal fun a => ((tG w κ)⁻¹ * t).val a a := Matrix.ext fun a b => by
      by_cases h : a = b
      · subst h; simp
      · rw [dg0 a b h, diagonal_apply_ne _ h]
    rw [hd, det_diagonal, norm_prod]
    refine Finset.prod_eq_one fun a _ => ?_
    rw [e, norm_mul, h1, norm_unif_zpow, ← zpow_add₀ (residueCard_ne_zero₄ w)]; simp
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
section gen
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
def tau (n : ℕ) (A : Type) [CommRing A] [StarRing A] : GL (OddUnitaryIndex n) A →* GL (OddUnitaryIndex n) A where
  toFun g := ⟨OddFormMatrix n A * (g⁻¹).valᴴ * OddFormMatrix n A, OddFormMatrix n A * g.valᴴ * OddFormMatrix n A, by
      rw [show OddFormMatrix n A * (g⁻¹).valᴴ * OddFormMatrix n A * (OddFormMatrix n A * g.valᴴ * OddFormMatrix n A) = OddFormMatrix n A * (g.val * (g⁻¹).val)ᴴ * OddFormMatrix n A by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (OddFormMatrix n A) (OddFormMatrix n A), oddFormMatrix_mul_self,
          Matrix.one_mul], Units.mul_inv, conjTranspose_one, Matrix.mul_one, oddFormMatrix_mul_self], by
      rw [show OddFormMatrix n A * g.valᴴ * OddFormMatrix n A * (OddFormMatrix n A * (g⁻¹).valᴴ * OddFormMatrix n A) = OddFormMatrix n A * ((g⁻¹).val * g.val)ᴴ * OddFormMatrix n A by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (OddFormMatrix n A) (OddFormMatrix n A), oddFormMatrix_mul_self,
          Matrix.one_mul], Units.inv_mul, conjTranspose_one, Matrix.mul_one, oddFormMatrix_mul_self]⟩
  map_one' := Units.ext (by simp [oddFormMatrix_mul_self])
  map_mul' a b := Units.ext (by
    show OddFormMatrix n A * ((a * b)⁻¹).valᴴ * OddFormMatrix n A = OddFormMatrix n A * (a⁻¹).valᴴ * OddFormMatrix n A * (OddFormMatrix n A * (b⁻¹).valᴴ * OddFormMatrix n A)
    rw [_root_.mul_inv_rev, Units.val_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (OddFormMatrix n A) (OddFormMatrix n A), oddFormMatrix_mul_self, Matrix.one_mul])
theorem tau_apply (g : GL (OddUnitaryIndex n) A) (a b) : (tau n A g).val a b = star ((g⁻¹).val (sw b) (sw a)) := by
  show (OddFormMatrix n A * (g⁻¹).valᴴ * OddFormMatrix n A) a b = _
  rw [oddFormMatrix_mul_mul_apply, conjTranspose_apply]
theorem tau_mem {j : GL (OddUnitaryIndex n) A} (h : j ∈ UG (OddFormMatrix n A)) : tau n A j = j := Units.ext (Matrix.ext fun a b => by
  rw [tau_apply]
  have := mat_inv_apply (⟨j, h⟩ : GG n A) (sw b) (sw a)
  rw [oddIndexSwap_oddIndexSwap, oddIndexSwap_oddIndexSwap] at this
  rw [show (j⁻¹).val (sw b) (sw a) = mat ((⟨j, h⟩ : GG n A)⁻¹) (sw b) (sw a) from rfl, this, star_star])
theorem mem_of_tau {u : GL (OddUnitaryIndex n) A} (h : tau n A u = u) : u ∈ UG (OddFormMatrix n A) := by
  have hi : (u⁻¹).val = OddFormMatrix n A * u.valᴴ * OddFormMatrix n A := by
    have := congrArg (fun x => (x⁻¹).val) h
    exact this.symm
  show u.val * OddFormMatrix n A * u.valᴴ = OddFormMatrix n A
  calc u.val * OddFormMatrix n A * u.valᴴ = u.val * (OddFormMatrix n A * u.valᴴ * OddFormMatrix n A) * OddFormMatrix n A := by
        simp only [Matrix.mul_assoc, oddFormMatrix_mul_self, Matrix.mul_one]
    _ = OddFormMatrix n A := by rw [← hi, Units.mul_inv, Matrix.one_mul]
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def Sym (κ : Ov v → OddUnitaryIndex n → ℤ) : Prop := ∀ w a, κ (cO w) (sw a) = -κ w a
theorem swap_index_injective {a b : OddUnitaryIndex n} (h : sw a = sw b) : a = b := by simpa using congrArg sw h
theorem tau_rad {κ : Ov v → OddUnitaryIndex n → ℤ} (hκ : Sym κ) {g : GL (OddUnitaryIndex n) (SemilocalCompletion v)} (h : g ∈ semilocalUnipotentRadical κ) :
    tau n (SemilocalCompletion v) g ∈ semilocalUnipotentRadical κ := mem_semilocalUnipotentRadical.2 fun w => mem_unipotentRadicalGL.2 fun a b l => by
  have hi := mem_unipotentRadicalGL.1 (mem_semilocalUnipotentRadical.1 (inv_mem h) (cO w)) (sw b) (sw a) (by rw [hκ, hκ]; omega)
  rw [placeComponent_val_apply, tau_apply, semilocalEval_star, ← placeComponent_val_apply, hi]
  by_cases e : a = b
  · subst e; simp only [one_apply_eq]; exact RingHom.map_one _
  · rw [one_apply_ne (fun h => e (swap_index_injective h).symm), one_apply_ne e]; exact RingHom.map_zero _
theorem tau_par {κ : Ov v → OddUnitaryIndex n → ℤ} (hκ : Sym κ) {g : GL (OddUnitaryIndex n) (SemilocalCompletion v)} (h : g ∈ semilocalParabolic κ) :
    tau n (SemilocalCompletion v) g ∈ semilocalParabolic κ := mem_semilocalParabolic.2 fun w => (mem_weightParabolicGL (v := w.1)).2 fun a b l => by
  have hi := (mem_weightParabolicGL (v := (cO w).1)).1 (mem_semilocalParabolic.1 (inv_mem h) (cO w)) (sw b) (sw a) (by rw [hκ, hκ]; omega)
  rw [placeComponent_val_apply, tau_apply, semilocalEval_star, ← placeComponent_val_apply, hi]; exact RingHom.map_zero _
theorem Sym.neg {κ : Ov v → OddUnitaryIndex n → ℤ} (h : Sym κ) : Sym (-κ) := fun w a => by simp [h w a]
theorem cell_G {κ : Ov v → OddUnitaryIndex n → ℤ} (hκ : Sym κ) {j : GL (OddUnitaryIndex n) (SemilocalCompletion v)} (hj : j ∈ UG (OddFormMatrix n (SemilocalCompletion v)))
    {u : GL (OddUnitaryIndex n) (SemilocalCompletion v)} (hu : u ∈ semilocalUnipotentRadical κ) (hp : u * j ∈ semilocalParabolic (-κ)) : u ∈ UG (OddFormMatrix n (SemilocalCompletion v)) := by
  have e : tau n (SemilocalCompletion v) u * u⁻¹ = tau n (SemilocalCompletion v) (u * j) * (u * j)⁻¹ := by
    rw [map_mul, tau_mem hj, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  have r : tau n (SemilocalCompletion v) u * u⁻¹ ∈ semilocalUnipotentRadical κ := mul_mem (tau_rad hκ hu) (inv_mem hu)
  have p : tau n (SemilocalCompletion v) u * u⁻¹ ∈ semilocalParabolic (-κ) := by rw [e]; exact mul_mem (tau_par hκ.neg hp) (inv_mem hp)
  exact mem_of_tau (mul_inv_eq_one.1 (rad_par_opp r p))
theorem cocharacterWeight_symmetric (μ : LocalCocharacter n v) : Sym (fun w => wtM μ w) := fun w a => by
  rcases a with (i | i) | i <;> simp [wtM, wG, sw]
def dgE (μ : LocalCocharacter n v) : OddUnitaryIndex n → SemilocalCompletion v :=
  Sum.elim (Sum.elim (fun i => (tU μ i).val) fun i => star ((tU μ i)⁻¹).val) 1
theorem mat_mG_tA_apply (μ : LocalCocharacter n v) (a b : OddUnitaryIndex n) : mat (mG (tA μ)) a b = if a = b then dgE μ a else 0 := by
  rw [mat_oddLevi, cocharacterTorusElement_eq_diagonal, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, diagonal_conjTranspose]
  rcases a with (i | i) | i <;> rcases b with (j | j) | j <;> simp [dgE, diagonal_apply, one_apply, eq_comm]
theorem norm_eval_diagonalEntry (μ : LocalCocharacter n v) (w : Ov v) (a : OddUnitaryIndex n) : ‖evO w (dgE μ a)‖ = qv w.1 ^ (-wtM μ w a) := by
  rcases a with (i | i) | i
  · show ‖evO w (tU μ i).val‖ = _
    rw [semilocalEval_cocharacterUnit, norm_unif_zpow]; simp [wtM, wG]
  · simp only [dgE, Sum.elim_inl, Sum.elim_inr, norm_semilocalEval_star, semilocalEval_cocharacterUnit_inv, wtM, wG, Pi.neg_apply, neg_neg]
    rw [← _root_.zpow_neg, norm_unif_zpow, neg_neg, residueCard_conjPlaceOver]
  · simp [dgE, wtM, wG]
theorem exists_gw_mG_tA_eq_tG_mul (μ : LocalCocharacter n v) (w : Ov v) : ∃ d : GL (OddUnitaryIndex n) (Fv E w.1), d ∈ IntegralGLSubgroup w.1 (OddUnitaryIndex n) ∧
    d ∈ weightLeviGL w.1 (wtM μ w) ∧ gw w (mG (tA μ)).1 = tG w.1 (wtM μ w) * d :=
  diag_split (fun a b h => by rw [placeComponent_val_apply]; show evO w (mat (mG (tA μ)) a b) = 0; rw [mat_mG_tA_apply, if_neg h, map_zero])
    fun a => by rw [placeComponent_val_apply]; show ‖evO w (mat (mG (tA μ)) a a)‖ = _; rw [mat_mG_tA_apply, if_pos rfl, norm_eval_diagonalEntry]
theorem iwahoriFactorisationBasis_oddUnitary (μ : LocalCocharacter n v) : IwahoriFactorisationBasis ((semilocalUnipotentRadical (fun w => wtM μ w)).subgroupOf (UG (OddFormMatrix n (SemilocalCompletion v)))) (mG (tA μ))
    (fun m => (KAc (OddUnitaryIndex n) v (m + 1)).subgroupOf (UG (OddFormMatrix n (SemilocalCompletion v)))) :=
  iwahoriFactorisationBasis_subgroupOf isClosed_unitaryGroupOfForm _ (exists_gw_mG_tA_eq_tG_mul μ) fun j hj u hu hp => cell_G (cocharacterWeight_symmetric μ) hj hu hp
theorem unitaryRadical_eq_subgroupOf (μ : LocalCocharacter n v) : contractedUnipotentRadical μ = (semilocalUnipotentRadical (fun w => wtM μ w)).subgroupOf (UG (OddFormMatrix n (SemilocalCompletion v))) := by
  ext g; simp [contractedUnipotentRadical, semilocalUnipotentRadical, Subgroup.mem_iInf, Subgroup.mem_subgroupOf]
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
