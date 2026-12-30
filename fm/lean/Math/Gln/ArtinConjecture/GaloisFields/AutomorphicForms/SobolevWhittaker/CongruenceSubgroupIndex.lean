import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.CongruenceSubgroupCompact
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicAnalyticInputs AdelicSymplecticBasics
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

theorem approx_int (a : AutomorphicRepresentationsGL.FiniteAdeles₄ k) (ha : a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k) (L : ℕ) (hL : 0 < L) :
    ∃ q : 𝓞 k, ∀ v : Pl k, ‖AutomorphicRepresentationsGL.ev v a - toV v ((q : 𝓞 k) : k)‖ ≤ ‖toV v ((L : 𝓞 k) : k)‖ := by
  have hL0 : (L : 𝓞 k) ≠ 0 := by exact_mod_cast hL.ne'
  have hfin : {v : Pl k | v.asIdeal ∣ Ideal.span {(L : 𝓞 k)}}.Finite :=
    Ideal.finite_factors (by simpa using hL0)
  set T := hfin.toFinset
  have hLv : ∀ v : Pl k, 0 < ‖toV v ((L : 𝓞 k) : k)‖ := fun v =>
    norm_pos_iff.2 ((map_ne_zero _).2 (by exact_mod_cast hL0))
  have hL1 : ∀ v : Pl k, ‖toV v ((L : 𝓞 k) : k)‖ ≤ 1 := fun v => SymplecticTransfer.norm_toCompletion_integer_le_one _
  set ε := ∏ v ∈ T, ‖toV v ((L : 𝓞 k) : k)‖
  have hε : 0 < ε := Finset.prod_pos fun v _ => hLv v
  obtain ⟨q, h1, h2⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (fun v => AutomorphicRepresentationsGL.ev v a) (AutomorphicRepresentationsGL.ev_int a) T hε
  have hq : ∀ v, ‖toV v q‖ ≤ 1 := fun v => by
    have e : toV v q = AutomorphicRepresentationsGL.ev v a - (AutomorphicRepresentationsGL.ev v a - toV v q) := by ring
    rw [e]
    refine SymplecticTransfer.norm_sub_le_of_le_local (AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 ha v) ?_
    by_cases hv : v ∈ T
    · exact (h1 v hv).trans ((Finset.prod_le_one₀ fun w _ => norm_nonneg _) fun w _ => hL1 w |>.trans le_rfl)
    · exact h2 v hv
  obtain ⟨b, rfl⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of hq
  refine ⟨b, fun v => ?_⟩
  by_cases hv : v ∈ T
  · refine (h1 v hv).trans ?_
    rw [show ε = ‖toV v ((L : 𝓞 k) : k)‖ * ∏ w ∈ T.erase v, ‖toV w ((L : 𝓞 k) : k)‖ from
      (Finset.mul_prod_erase T (fun w => ‖toV w ((L : 𝓞 k) : k)‖) hv).symm]
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun w _ => norm_nonneg _) fun w _ => hL1 w)
  · have : ¬ ‖toV v ((L : 𝓞 k) : k)‖ < 1 := by
      intro h
      exact hv (hfin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ _).1 h)))
    exact (h2 v hv).trans (not_lt.1 this)

def aq (L : ℕ) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ k) : 𝓞 k :=
  if h : a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k ∧ 0 < L then (approx_int a h.1 L h.2).choose else 0

theorem norm_ev_sub_toV_aq_le (L : ℕ) (hL : 0 < L) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ k) (ha : a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k) (v : Pl k) :
    ‖AutomorphicRepresentationsGL.ev v a - toV v ((aq L a : 𝓞 k) : k)‖ ≤ ‖toV v ((L : 𝓞 k) : k)‖ := by
  unfold aq; rw [dif_pos ⟨ha, hL⟩]; exact (approx_int a ha L hL).choose_spec v

def red (L : ℕ) (u : RamanujanSelberg.G k r) : Fin r → Fin r → 𝓞 k ⧸ Ideal.span {(L : 𝓞 k)} :=
  fun i j => Ideal.Quotient.mk _ (aq L (u.val i j).2)

theorem norm_apply_le_one_of_mem_integralGL (v : Pl k) (g : GL (Fin r) (v.adicCompletion k)) (hg : g ∈ RamanujanSelberg.KO v r) (i j : Fin r) :
    ‖g.val i j‖ ≤ 1 := by
  obtain ⟨g', rfl⟩ := hg
  exact (SymplecticTransfer.mem_int_iff _).1 (g'.val i j).2

theorem entry_mem_Ohat_of_mem_KL (u : RamanujanSelberg.G k r) (hu : u ∈ LevelCongruenceSet (k := k) (r := r) 1) (i j : Fin r) : (u.val i j).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k :=
  AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun v => norm_apply_le_one_of_mem_integralGL v (cpt v u) (hu.2 v).1 i j

theorem red_cong (L : ℕ) (hL : 0 < L) (u x : RamanujanSelberg.G k r) (hu : u ∈ LevelCongruenceSet (k := k) (r := r) 1)
    (hx : x ∈ LevelCongruenceSet (k := k) (r := r) 1) (h : red L u = red L x) (v : Pl k) (i j : Fin r) :
    ‖(cpt v u).val i j - (cpt v x).val i j‖ ≤ ‖toV v ((L : 𝓞 k) : k)‖ := by
  have hij := congrFun (congrFun h i) j
  simp only [red] at hij
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hij)
  have e1 := norm_ev_sub_toV_aq_le L hL _ (entry_mem_Ohat_of_mem_KL u hu i j) v
  have e2 := norm_ev_sub_toV_aq_le L hL _ (entry_mem_Ohat_of_mem_KL x hx i j) v
  have e3 : ‖toV v (((aq L (u.val i j).2 : 𝓞 k) : k) - ((aq L (x.val i j).2 : 𝓞 k) : k))‖ ≤
      ‖toV v ((L : 𝓞 k) : k)‖ := by
    have : ((aq L (u.val i j).2 : 𝓞 k) : k) - ((aq L (x.val i j).2 : 𝓞 k) : k) = ((c : 𝓞 k) : k) * ((L : 𝓞 k) : k) := by
      rw [← map_sub, ← hc]; push_cast; ring
    rw [this, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one c)
  have e4 : (cpt v u).val i j - (cpt v x).val i j =
      (AutomorphicRepresentationsGL.ev v (u.val i j).2 - toV v ((aq L (u.val i j).2 : 𝓞 k) : k)) +
      toV v (((aq L (u.val i j).2 : 𝓞 k) : k) - ((aq L (x.val i j).2 : 𝓞 k) : k)) -
      (AutomorphicRepresentationsGL.ev v (x.val i j).2 - toV v ((aq L (x.val i j).2 : 𝓞 k) : k)) := by
    rw [map_sub]
    show (u.val i j).2 v - (x.val i j).2 v = _
    show _ = ((u.val i j).2 v - _) + (_ - _) - ((x.val i j).2 v - _)
    ring
  rw [e4]
  exact SymplecticTransfer.norm_sub_le_of_le_local (SymplecticTransfer.norm_add_le_of_le_local e1 e3) e2

theorem congruenceSubgroup_index_bound_holds : CongruenceIndexPolynomialBound := by
  intro k _ _ _ r
  refine ⟨(Module.finrank ℤ (𝓞 k) * (r * r) : ℕ), fun L hL => ?_⟩
  set Q := 𝓞 k ⧸ Ideal.span {(L : 𝓞 k)}
  have hcard : Nat.card Q = L ^ Module.finrank ℤ (𝓞 k) := by
    have e0 : (L : 𝓞 k) = algebraMap ℤ (𝓞 k) (L : ℤ) := by simp
    have h1 := Ideal.absNorm_span_singleton (algebraMap ℤ (𝓞 k) (L : ℤ))
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Algebra.norm_algebraMap, ← e0] at h1
    show Nat.card (𝓞 k ⧸ Ideal.span {(L : 𝓞 k)}) = _
    rw [h1, Int.natAbs_pow, Int.natAbs_natCast]
  have hfinQ : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hL.ne')
  have : Fintype Q := Fintype.ofFinite Q
  let f : (Fin r → Fin r → Q) → RamanujanSelberg.G k r := fun ρ =>
    if h : ∃ u ∈ LevelCongruenceSet (k := k) (r := r) 1, red L u = ρ then h.choose else 1
  refine ⟨Finset.univ.image f, ?_, fun u hu => ?_⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
    rw [Real.rpow_natCast]
    push_cast
    rw [← pow_mul, ← pow_mul]
  · have hex : ∃ u' ∈ LevelCongruenceSet (k := k) (r := r) 1, red L u' = red L u := ⟨u, hu, rfl⟩
    have hf : f (red L u) = hex.choose := by simp only [f, dif_pos hex]
    obtain ⟨hx1, hxr⟩ := hex.choose_spec
    set x := hex.choose
    refine ⟨x, Finset.mem_image.2 ⟨red L u, Finset.mem_univ _, hf⟩, hx1, ?_, fun v => ⟨?_, fun i j => ?_⟩⟩
    · exact entry_fst_eq_one_of_infinitePart_eq_one _ (by rw [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, eG_fst_eq_one_of_infinitePart_eq_one u hu.1, eG_fst_eq_one_of_infinitePart_eq_one x hx1.1,
        inv_one, one_mul])
    · rw [map_mul, map_inv]; exact mul_mem (inv_mem (hx1.2 v).1) (hu.2 v).1
    · rw [← Valued.toNormedField.norm_le_iff]
      have hL' : ((L : ℕ) : v.adicCompletion k) = toV v ((L : 𝓞 k) : k) := by simp
      rw [hL']
      have e1 : (cpt v (x⁻¹ * u)).val - 1 = (cpt v x)⁻¹.val * ((cpt v u).val - (cpt v x).val) := by
        have hX : (cpt v x)⁻¹.val * (cpt v x).val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [map_mul, map_inv, Units.val_mul, Matrix.mul_sub, hX]
      rw [e1, Matrix.mul_apply]
      refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (norm_nonneg _) fun l _ => ?_
      rw [norm_mul, Matrix.sub_apply]
      exact (mul_le_mul (norm_apply_le_one_of_mem_integralGL v _ (inv_mem (hx1.2 v).1) i l) (red_cong L hL u x hu hx1 hxr.symm v l j)
        (norm_nonneg _) zero_le_one).trans (one_mul _).le

end ArtinGaloisProofs.WhittakerSobolevBound
