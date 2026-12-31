import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.BiinvariantBlockIdempotent
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MiddleDegreeIrreducibility.IntegralHeckeFunctions
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix ArtinGalois.Fam Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinLocalCosetScaling
open DworkFamily.St (Ql)

theorem sum_reps {G M : Type} [Group G] [AddCommMonoid M] (U : Set G)
    (hinv : ∀ a, a ∈ U → a⁻¹ ∈ U)
    (S : G → Prop) (F : G → M) (hF : ∀ x u, u ∈ U → F (x * u) = F x)
    (R R' : Finset G) (hR : ∀ x ∈ R, S x) (hR' : ∀ x ∈ R', S x)
    (uR : ∀ y, S y → ∃! x, x ∈ R ∧ x⁻¹ * y ∈ U) (uR' : ∀ y, S y → ∃! x, x ∈ R' ∧ x⁻¹ * y ∈ U) :
    ∑ x ∈ R, F x = ∑ x ∈ R', F x := by
  have eR' : ∀ x ∈ R, ∃ x', x' ∈ R' ∧ x'⁻¹ * x ∈ U := fun x hx => (uR' x (hR x hx)).exists
  have eR : ∀ x ∈ R', ∃ x', x' ∈ R ∧ x'⁻¹ * x ∈ U := fun x hx => (uR x (hR' x hx)).exists
  have hflip : ∀ a b : G, a⁻¹ * b ∈ U → b⁻¹ * a ∈ U := fun a b h => by
    simpa [_root_.mul_inv_rev, inv_inv] using hinv _ h
  refine Finset.sum_bij' (fun x hx => (eR' x hx).choose) (fun x hx => (eR x hx).choose)
    (fun x hx => (eR' x hx).choose_spec.1) (fun x hx => (eR x hx).choose_spec.1) ?_ ?_ ?_
  · intro x hx
    have hs := (eR' x hx).choose_spec
    have hs2 := (eR _ hs.1).choose_spec
    exact (uR _ (hR' _ hs.1)).unique hs2 ⟨hx, hflip _ _ hs.2⟩
  · intro x hx
    have hs := (eR x hx).choose_spec
    have hs2 := (eR' _ hs.1).choose_spec
    exact (uR' _ (hR _ hs.1)).unique hs2 ⟨hx, hflip _ _ hs.2⟩
  · intro x hx
    have hs := (eR' x hx).choose_spec
    calc F x = F ((eR' x hx).choose * ((eR' x hx).choose⁻¹ * x)) := by rw [mul_inv_cancel_left]
      _ = F (eR' x hx).choose := hF _ _ hs.2

theorem exists_pow_int {p : ℕ} [Fact p.Prime] {ι : Type} (R : Finset ι) (a : ι → Ql p) :
    ∃ m : ℕ, ∀ x ∈ R, Valued.v ((p : Ql p) ^ m * a x) ≤ 1 := by
  have hp : (1 / (p : NNReal)) < 1 := by
    have : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [div_lt_one (by positivity)]; exact this
  have h1 : ∀ x, ∀ᶠ n in atTop, Valued.v ((p : Ql p) ^ n * a x) ≤ 1 := by
    intro x
    have ht : Tendsto (fun n : ℕ => (1 / (p : NNReal)) ^ n * Valued.v (a x)) atTop (𝓝 0) := by
      simpa using (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp).mul_const (Valued.v (a x))
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
    rw [map_mul, map_pow, PadicAlgCl.valuation_p]
    exact hn.le
  exact ((Filter.eventually_all_finset R).2 fun x _ => h1 x).exists

variable {B : Base} {D : Datum B}

theorem pow_scale (c : Coef B) (W0 : BasicWeightData D) (g : PadicGeneralLinearProduct D) :
    ∃ k : ℕ, ∀ m, k ≤ m → ∀ x ∈ DescendedBasicLattice c W0, (B.p : c.O) ^ m • WeylModulePadicRepresentation (WFb W0) g x ∈ DescendedBasicLattice c W0 := by
  obtain ⟨T, hT⟩ := ArtinGaloisProofs.CoefficientLatticeFiniteness.descendedBasicLattice_fg (c := c) (W0 := W0)
  have hTm : ∀ x ∈ T, x ∈ DescendedBasicLattice c W0 := fun x hx => hT ▸ Submodule.subset_span hx
  have hk : ∀ x : T, ∃ k, ∀ m, k ≤ m → (B.p : Ql B.p) ^ m • WeylModulePadicRepresentation (WFb W0) g x.1 ∈ WeylModuleLattice (Zbp B) (WFb W0) :=
    fun x => ArtinGaloisProofs.TensorFactorIrreducibility.exists_pow_smul_mem_Vlam c (ArtinGaloisProofs.TensorFactorIrreducibility.VRep_mem_VS g (ArtinGaloisProofs.CoefficientLatticeFiniteness.descendedBasicLattice_le_restrictScalars (hTm x x.2)))
  choose k hk using hk
  refine ⟨Finset.univ.sup k, fun m hm x hx => ?_⟩
  rw [← hT] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    refine Submodule.subset_span ⟨?_, fun s f hf => ?_⟩
    · rw [Subring.smul_def, SubmonoidClass.coe_pow, SubringClass.coe_natCast]
      exact hk ⟨x, hx⟩ _ ((Finset.le_sup (Finset.mem_univ _)).trans hm)
    · rw [Subring.smul_def, SubmonoidClass.coe_pow, SubringClass.coe_natCast, hf.1, map_pow, map_natCast,
        ArtinGaloisProofs.LatticeIntegralStability.gal_comm s f hf g, ArtinGaloisProofs.TensorFactorIrreducibility.descendedBasicLattice_galois_fixed (hTm x hx) s f hf]
  | zero => rw [map_zero, smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ r hx

theorem coset_scale (c : Coef B) (W0 : BasicWeightData D) (w : RamanujanSelberg.Pl D.K) (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w)
    (R : Finset (GL (Fin D.N) (w.adicCompletion D.K))) :
    ∃ m : ℕ, ∀ g : FiniteAdelicGL₁₁ D, (∀ w', ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g = 1) →
      (∀ w', w' ≠ w → D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g ∈ Ucg (D := D) w') →
      (∃ x ∈ R, x⁻¹ * atW D w g ∈ Ucg (D := D) w) →
      ∀ v ∈ DescendedBasicLattice c W0, (B.p : c.O) ^ m • WeylModulePadicRepresentation (WFb W0) (pPart D g) v ∈ DescendedBasicLattice c W0 := by
  let Ok : FiniteAdelicGL₁₁ D → Prop := fun g => (∀ w', ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g = 1) ∧
      (∀ w', w' ≠ w → D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g ∈ Ucg (D := D) w')
  let rep : GL (Fin D.N) (w.adicCompletion D.K) → FiniteAdelicGL₁₁ D := fun x =>
    if h : ∃ t, Ok t ∧ x⁻¹ * atW D w t ∈ Ucg (D := D) w then h.choose else 1
  choose k hk using fun x => pow_scale c W0 (pPart D (rep x))
  refine ⟨R.sup k, fun g hout hin ⟨x, hx, hxg⟩ v hv => ?_⟩
  have hex : ∃ t, Ok t ∧ x⁻¹ * atW D w t ∈ Ucg (D := D) w := ⟨g, ⟨hout, hin⟩, hxg⟩
  obtain ⟨⟨tout, tin⟩, tx⟩ : Ok (rep x) ∧ x⁻¹ * atW D w (rep x) ∈ Ucg (D := D) w := by
    simp only [rep, dif_pos hex]
    exact hex.choose_spec
  have hu : (rep x)⁻¹ * g ∈ LocalLevelProductSet D := by
    intro w'
    refine ⟨fun h => ?_, fun h => by rw [map_mul, map_inv, tout w' h, hout w' h, inv_one, one_mul]⟩
    rw [map_mul, map_inv]
    by_cases e : w' = w
    · subst e
      have := ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_mul_mem₂ (ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_inv_mem₂ tx) hxg
      simpa [_root_.mul_inv_rev, mul_assoc] using this
    · exact ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_mul_mem₂ (ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_inv_mem₂ (tin w' e h)) (hin w' e h)
  have e : pPart D g = pPart D (rep x) * pPart D ((rep x)⁻¹ * g) := funext fun v => by
    show atW D v.1 g = atW D v.1 (rep x) * atW D v.1 ((rep x)⁻¹ * g)
    rw [← map_mul, mul_inv_cancel_left]
  rw [e, map_mul, Module.End.mul_apply]
  exact hk x _ (Finset.le_sup hx) _ (descendedLatticeIntegralStable_holds D c W0 _ (ArtinGaloisProofs.TensorFactorIrreducibility.pPart_int hu) _ hv)

end ArtinGaloisProofs.BernsteinLocalCosetScaling
