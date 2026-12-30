import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PowerSumData
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.i6
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs

theorem unr_of_sat {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (hs : Sph f.φ) (v : RamanujanSelberg.Pl F)
    (a : Multiset ℂ) (h : RamanujanSelberg.Sat v f.φ a) : Unr v f.φ :=
  ⟨hs, f.φ, Submodule.subset_span ⟨hs, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, a, h⟩

theorem ram_finite {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (hs : Sph f.φ) :
    {w : RamanujanSelberg.Pl F | ¬ Unr w f.φ}.Finite := by
  have h : ∀ᶠ v in Filter.cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a := hs
  refine (Filter.eventually_cofinite.1 h).subset ?_
  intro w hw ⟨a, ha⟩
  exact hw (unr_of_sat f hs w a ha)

theorem small_finite {F : Type} [Field F] [NumberField F] (N : ℕ) :
    {v : RamanujanSelberg.Pl F | Ideal.absNorm v.asIdeal ≤ N}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) N).preimage
    (fun _ _ _ _ h => HeightOneSpectrum.ext h)

theorem q_one_le {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) : (1 : ℝ) ≤ RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  have : Ideal.absNorm v.asIdeal ≠ 0 := by rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

theorem main {F : Type} [Field F] [NumberField F] (hD : ConductorInfCharCompat) (M : ℝ) (hM : 1 ≤ M) (e : ℝ) (he : 0 < e) :
    ∃ K : ℝ, ∀ f : RamanujanSelberg.Form F, IsNormalizedForm f → {w : RamanujanSelberg.Pl F | ¬ Unr w f.φ}.Finite ∧
      M ^ {w : RamanujanSelberg.Pl F | ¬ Unr w f.φ}.ncard ≤ K * cond f ^ e := by
  set N : ℕ := ⌈M ^ e⁻¹⌉₊ with hNdef
  set Tf := (small_finite (F := F) N).toFinset with hTf
  refine ⟨M ^ Tf.card, fun f hf => ?_⟩
  have hs : Sph f.φ := hf.1
  have hfin := ram_finite f hs
  refine ⟨hfin, ?_⟩
  set Rf := hfin.toFinset with hRf
  have hcard : {w : RamanujanSelberg.Pl F | ¬ Unr w f.φ}.ncard = Rf.card := Set.ncard_eq_toFinset_card _ hfin
  have hD' : ∀ v, aExp f v = 0 ↔ Unr v f.φ := (hD F f hs).1
  have hfp : (∏ᶠ v, RamanujanSelberg.q v ^ aExp f v) = ∏ v ∈ Rf, RamanujanSelberg.q v ^ aExp f v := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    rw [hRf, Set.Finite.coe_toFinset]
    intro hu
    exact hv (by rw [(hD' v).2 hu, pow_zero])
  have harch : 1 ≤ ∏ τ : F →+* ℂ, ((formInfinitesimalCharacter f τ).map fun z => 1 + ‖z‖).prod := by
    apply Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    intro τ _
    apply Multiset.prod_induction (fun x : ℝ => 1 ≤ x) _
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    intro x hx
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hx
    linarith [norm_nonneg z]
  have hqa : ∀ v, 1 ≤ RamanujanSelberg.q v ^ aExp f v := fun v => one_le_pow₀ (q_one_le v)
  have hP1 : ∀ s : Finset (RamanujanSelberg.Pl F), 1 ≤ ∏ v ∈ s, RamanujanSelberg.q v ^ aExp f v := fun s =>
    Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl (fun v _ => hqa v)
  have hcond : ∏ v ∈ Rf, RamanujanSelberg.q v ^ aExp f v ≤ cond f := by
    unfold ArtinGalois.AutomorphicAnalyticInputs.cond; rw [hfp]
    exact le_mul_of_one_le_right (by linarith [hP1 Rf]) harch
  have hc0 : 0 ≤ cond f := le_trans (by linarith [hP1 Rf]) hcond
  rw [hcard, ← Finset.prod_const, ← Finset.prod_filter_mul_prod_filter_not Rf (fun v => v ∈ Tf)]
  have h1 : ∏ v ∈ Rf.filter (fun v => v ∈ Tf), M ≤ M ^ Tf.card := by
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hM (Finset.card_le_card (fun v hv => (Finset.mem_filter.1 hv).2))
  have h2 : ∏ v ∈ Rf.filter (fun v => v ∉ Tf), M ≤ cond f ^ e := by
    calc ∏ v ∈ Rf.filter (fun v => v ∉ Tf), M
        ≤ ∏ v ∈ Rf.filter (fun v => v ∉ Tf), (RamanujanSelberg.q v ^ aExp f v) ^ e := by
          apply Finset.prod_le_prod₀ (fun _ _ => by linarith)
          intro v hv
          obtain ⟨hvR, hvT⟩ := Finset.mem_filter.1 hv
          have hvT' : ¬ Ideal.absNorm v.asIdeal ≤ N := by
            intro h; exact hvT (by rw [hTf, Set.Finite.mem_toFinset]; exact h)
          have hvR' : ¬ Unr v f.φ := by rw [hRf, Set.Finite.mem_toFinset] at hvR; exact hvR
          have ha : aExp f v ≠ 0 := fun h => hvR' ((hD' v).1 h)
          have hNq : (N : ℝ) < RamanujanSelberg.q v := by unfold RamanujanSelberg.q; exact_mod_cast not_le.1 hvT'
          have hN : M ^ e⁻¹ < RamanujanSelberg.q v := lt_of_le_of_lt (Nat.le_ceil _) hNq
          calc M = (M ^ e⁻¹) ^ e := (Real.rpow_inv_rpow (by linarith) he.ne').symm
            _ ≤ RamanujanSelberg.q v ^ e := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hN.le he.le
            _ ≤ (RamanujanSelberg.q v ^ aExp f v) ^ e :=
              Real.rpow_le_rpow (by linarith [q_one_le v]) (le_self_pow₀ (q_one_le v) ha) he.le
      _ = (∏ v ∈ Rf.filter (fun v => v ∉ Tf), RamanujanSelberg.q v ^ aExp f v) ^ e :=
          Real.finsetProd_rpow _ _ (fun v _ => by linarith [hqa v]) e
      _ ≤ (∏ v ∈ Rf, RamanujanSelberg.q v ^ aExp f v) ^ e := by
          apply Real.rpow_le_rpow (by linarith [hP1 (Rf.filter (fun v => v ∉ Tf))]) _ he.le
          rw [← Finset.prod_filter_mul_prod_filter_not Rf (fun v => v ∈ Tf)]
          exact le_mul_of_one_le_left (by linarith [hP1 (Rf.filter (fun v => v ∉ Tf))]) (hP1 _)
      _ ≤ cond f ^ e := Real.rpow_le_rpow (by linarith [hP1 Rf]) hcond he.le
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => by linarith) (by positivity)

end ArtinGaloisProofs.i6

theorem ArtinGalois.EulerProductComparison.unramified_from_satake : ArtinGalois.EulerProductComparison.I6N := by
  unfold ArtinGalois.EulerProductComparison.I6N ArtinGalois.EulerProductComparison.I6
  intro _ hD k _ _ M hM e he
  exact ArtinGaloisProofs.i6.main hD M hM e he
