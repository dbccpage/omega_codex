import Gln.Functoriality.SmallRank.LFunctions.Asai.IdeleInclusion
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
section
open NumberField Filter Topology Set
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.HeckeCharacterExtension
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange RankinSelbergTheory.AsC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (E : Emb K L)

def M : Lˣ × IdeleGroup₃ K →* IdeleGroup₃ L := ((principalIdele₂ L).comp (MonoidHom.fst _ _)) * ((iA E).comp (MonoidHom.snd _ _))
theorem M_ap (p : Lˣ × IdeleGroup₃ K) : M E p = principalIdele₂ L p.1 * iA E p.2 := rfl
def mu (χ : Hecke K) : (M E).range →* ℂˣ :=
  (M E).rangeRestrict.liftOfSurjective (M E).rangeRestrict_surjective ⟨χ.χ.comp (MonoidHom.snd _ _), fun p hp => by
    have e : M E p = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hp)
    rw [M_ap] at e
    obtain ⟨a, ha⟩ := exists_eq_ratI_of_iA_eq_ratI E (x := p.2) (y := p.1⁻¹) (by
      rw [map_inv]; exact eq_inv_of_mul_eq_one_right e)
    simp [MonoidHom.mem_ker, ha, χ.triv]⟩
theorem mu_ap (χ : Hecke K) (p : Lˣ × IdeleGroup₃ K) (h) : mu E χ ⟨M E p, h⟩ = χ.χ p.2 :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ p
theorem mu_ap' (χ : Hecke K) {p : Lˣ × IdeleGroup₃ K} {x : IdeleGroup₃ L} (e : M E p = x) (h) : mu E χ ⟨x, h⟩ = χ.χ p.2 := by
  subst e; exact mu_ap E χ p h
def sL (h : IdeleGroup₃ L) : ℝ := Real.log (abI h) / dK L
theorem sL_cont : Continuous (sL (L := L)) := (continuous_ideleNorm₃.log fun _ => (ideleNorm_pos₂ _).ne').div_const _
def rho (h : IdeleGroup₃ L) : IdeleGroup₃ L := aI (-sL h) * h
theorem rho_cont : Continuous (rho (L := L)) := (continuous_archimedeanScalarIdele.comp sL_cont.neg).mul continuous_id
theorem sL_a (t : ℝ) {h : IdeleGroup₃ L} (e : abI h = 1) : sL (h * aI t) = t := by
  have d : (dK L : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := L)).ne'
  rw [sL, ideleNorm_mul₃, e, one_mul, ideleNorm_archimedeanScalar, Real.log_exp, mul_div_cancel_left₀ _ d]
theorem rho_a (t : ℝ) {h : IdeleGroup₃ L} (e : abI h = 1) : rho (h * aI t) = h := by
  rw [rho, sL_a t e, aI_neg_eq_inv, mul_comm h, inv_mul_cancel_left]
theorem rho_mul (h : IdeleGroup₃ L) : h = rho h * aI (sL h) := by
  rw [rho, aI_neg_eq_inv, mul_comm _ h, mul_assoc, inv_mul_cancel, mul_one]
def RationalMulCharacterPreimage (χ : Hecke K) (C : Set (IdeleGroup₃ K)) (Z : Set ℂˣ) : Set (IdeleGroup₃ L) :=
  ((principalIdele₂ L).range : Set (IdeleGroup₃ L)) * (iA E '' (C ∩ χ.χ ⁻¹' Z))
theorem rationalMulCharacterPreimage_mono (χ : Hecke K) {C : Set (IdeleGroup₃ K)} {Z Z' : Set ℂˣ} (s : Z ⊆ Z') : RationalMulCharacterPreimage (L := L) E χ C Z ⊆ RationalMulCharacterPreimage E χ C Z' :=
  Set.mul_subset_mul_left (image_mono (inter_subset_inter_right _ (preimage_mono s)))
theorem isClosed_rationalMulCharacterPreimage (χ : Hecke K) {C : Set (IdeleGroup₃ K)} (hC : IsCompact C) {Z : Set ℂˣ} (hZ : IsClosed Z) :
    IsClosed (RationalMulCharacterPreimage E χ C Z) := by
  have c : IsCompact (iA E '' (C ∩ χ.χ ⁻¹' Z)) := (hC.inter_right (hZ.preimage χ.cont)).image (continuous_ideleBaseChange E)
  rw [RationalMulCharacterPreimage, mul_comm]
  exact (isClosed_range_principalIdele (L := L)).mul_left_of_isCompact c
theorem dec (χ : Hecke K) {C : Set (IdeleGroup₃ K)} (h1 : ∀ x ∈ C, abI x = 1) (h2 : ∀ x, abI x = 1 → ∃ q : Kˣ, principalIdele₂ K q * x ∈ C)
    (p : Lˣ × IdeleGroup₃ K) : ∃ (y : Lˣ) (c : IdeleGroup₃ K) (t : ℝ), c ∈ C ∧ χ.χ p.2 = χ.χ c * χ.χ (aI t) ∧ M E p = principalIdele₂ L y * iA E c * aI t := by
  obtain ⟨y, x⟩ := p
  have d : (dK K : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := K)).ne'
  set t := Real.log (abI x) / dK K with ht
  have n : abI (x * aI (-t)) = 1 := by
    rw [ideleNorm_mul₃, ideleNorm_archimedeanScalar, mul_neg, ht, mul_div_cancel₀ _ d, Real.exp_neg, Real.exp_log (ideleNorm_pos₂ _),
      mul_inv_cancel₀ (ideleNorm_pos₂ _).ne']
  obtain ⟨q, hq⟩ := h2 _ n
  have ex : x = (principalIdele₂ K q)⁻¹ * (principalIdele₂ K q * (x * aI (-t))) * aI t := by
    rw [aI_neg_eq_inv]; simp [mul_assoc]
  refine ⟨y * (Units.map (algebraMap K L).toMonoidHom q)⁻¹, _, t, hq, ?_, ?_⟩
  · conv_lhs => rw [ex]
    simp only [map_mul, map_inv, χ.triv, inv_one, one_mul]
  · conv_lhs => rw [M_ap]; simp only []; rw [ex]
    simp only [map_mul, map_inv, iA_aI, ideleBaseChange_rational]
    simp only [map_mul, map_inv, iA_aI, ideleBaseChange_rational, mul_assoc]
theorem mem_of (χ : Hecke K) {C : Set (IdeleGroup₃ K)} {Z : Set ℂˣ} {h : IdeleGroup₃ L} (e : rho h ∈ RationalMulCharacterPreimage E χ C Z) :
    ∃ (p : Lˣ × IdeleGroup₃ K) (c : IdeleGroup₃ K), M E p = h ∧ c ∈ C ∧ χ.χ c ∈ Z ∧ p.2 = c * aI (sL h) := by
  obtain ⟨_, ⟨y, rfl⟩, _, ⟨c, ⟨hc, hz⟩, rfl⟩, e⟩ := e
  refine ⟨(y, c * aI (sL h)), c, ?_, hc, hz, rfl⟩
  rw [M_ap, map_mul, iA_aI]
  simp only []
  rw [← mul_assoc]
  have e' : principalIdele₂ L y * iA E c = rho h := e
  rw [e']; exact (rho_mul h).symm
theorem main (χ : Hecke K) (hU : ∀ x, ‖(χ.χ x : ℂ)‖ = 1)
    (hX : ∀ (H : Subgroup (IdeleGroup₃ L)) (μ : H →* ℂˣ), IsClosed (H : Set (IdeleGroup₃ L)) → Continuous μ →
      (∀ h, ‖(μ h : ℂ)‖ = 1) → (∀ a, ∃ h : principalIdele₂ L a ∈ H, μ ⟨_, h⟩ = 1) → ∃ χ' : Hecke L, (∀ a, ‖(χ'.χ a : ℂ)‖ = 1) ∧ ∀ h : H, χ'.χ h = μ h) :
    ∃ χ' : Hecke L, (∀ a, ‖(χ'.χ a : ℂ)‖ = 1) ∧ ∀ x, χ'.χ (iA E x) = χ.χ x := by
  obtain ⟨C, hC, h1, h2⟩ := idele1_cpt (K := K)
  have n1 : ∀ (y : Lˣ) c, c ∈ C → abI (principalIdele₂ L y * iA E c) = 1 := fun y c hc => by
    rw [ideleNorm_mul₃, ideleNorm_principal_eq_one, ideleNorm_ideleBaseChange, h1 c hc]; norm_num
  have fw : ∀ h : (M E).range, ∃ c ∈ C, rho h.1 ∈ RationalMulCharacterPreimage E χ C {χ.χ c} ∧ mu E χ h = χ.χ c * χ.χ (aI (sL h.1)) := by
    rintro ⟨h, hh⟩
    obtain ⟨p, e0⟩ := id hh
    obtain ⟨y, c, t, hc, e1, e2⟩ := dec E χ h1 h2 p
    rw [e0] at e2
    have e3 : sL h = t := by rw [e2]; exact sL_a t (n1 y c hc)
    refine ⟨c, hc, ?_, ?_⟩
    · show rho h ∈ _
      rw [e2, rho_a t (n1 y c hc)]
      exact ⟨_, ⟨y, rfl⟩, _, ⟨c, ⟨hc, rfl⟩, rfl⟩, rfl⟩
    · rw [mu_ap' E χ e0, e1]
      show _ = _ * χ.χ (aI (sL h))
      rw [e3]
  have bw : ∀ {Z : Set ℂˣ} (h : (M E).range), rho h.1 ∈ RationalMulCharacterPreimage E χ C Z → mu E χ h * (χ.χ (aI (sL h.1)))⁻¹ ∈ Z := by
    rintro Z ⟨h, hh⟩ e
    obtain ⟨p, c, e0, hc, hz, e2⟩ := mem_of E χ e
    rw [mu_ap' E χ e0, e2, map_mul, mul_inv_cancel_right]
    exact hz
  have cl : IsClosed ((M E).range : Set (IdeleGroup₃ L)) := by
    have : ((M E).range : Set (IdeleGroup₃ L)) = rho ⁻¹' RationalMulCharacterPreimage E χ C univ := by
      ext h
      constructor
      · intro hh
        obtain ⟨c, hc, m, -⟩ := fw ⟨h, hh⟩
        exact rationalMulCharacterPreimage_mono E χ (subset_univ _) m
      · intro e
        obtain ⟨p, c, r, -⟩ := mem_of E χ e
        exact ⟨p, r⟩
    rw [this]
    exact (isClosed_rationalMulCharacterPreimage E χ hC isClosed_univ).preimage rho_cont
  have ct : Continuous (mu E χ) := by
    have c1 : Continuous fun h : (M E).range => mu E χ h * (χ.χ (aI (sL h.1)))⁻¹ := by
      refine continuous_iff_isClosed.2 fun Z hZ => ?_
      have : (fun h : (M E).range => mu E χ h * (χ.χ (aI (sL h.1)))⁻¹) ⁻¹' Z = (fun h : (M E).range => rho h.1) ⁻¹' RationalMulCharacterPreimage E χ C Z := by
        ext h
        constructor
        · intro e
          obtain ⟨c, hc, m, f⟩ := fw h
          have : χ.χ c ∈ Z := by
            have e' : mu E χ h * (χ.χ (aI (sL h.1)))⁻¹ ∈ Z := e
            rwa [f, mul_inv_cancel_right] at e'
          exact rationalMulCharacterPreimage_mono E χ (singleton_subset_iff.2 this) m
        · exact bw h
      rw [this]
      exact (isClosed_rationalMulCharacterPreimage E χ hC hZ).preimage (rho_cont.comp continuous_subtype_val)
    have c2 : Continuous fun h : (M E).range => χ.χ (aI (sL h.1)) :=
      χ.cont.comp (continuous_archimedeanScalarIdele.comp (sL_cont.comp continuous_subtype_val))
    exact (c1.mul c2).congr fun h => inv_mul_cancel_right _ _
  obtain ⟨χ', u, e⟩ := hX (M E).range (mu E χ) cl ct (by
    rintro ⟨_, p, rfl⟩
    exact (congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (mu_ap E χ p _)).trans (hU _)) (fun a => ⟨⟨(a, 1), by simp [M_ap]⟩, by
      have e1 : M E (a, 1) = principalIdele₂ L a := by simp [M_ap]
      exact (mu_ap' E χ e1 _).trans (map_one _)⟩)
  refine ⟨χ', u, fun x => ?_⟩
  have m : iA E x = M E ((1 : Lˣ), x) := by simp [M_ap]
  exact (e ⟨iA E x, ⟨_, m.symm⟩⟩).trans (mu_ap' E χ m.symm _)
end CyclicBaseChange.A.HeckeCharacterExtension
end
end
section
open NumberField Filter Topology Set
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.HeckeCharacterExtension
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange RankinSelbergTheory.AsC
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (E : Emb K L)

theorem ex_below (u : AdelicSymplecticBasics.Pl L) : ∃ v : AdelicSymplecticBasics.Pl K, u ∈ placesOver₃ L v := ⟨u.under (𝓞 K), CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.2 rfl⟩
theorem vI_jI_eq_upd (v : AdelicSymplecticBasics.Pl K) (x : (Fv K v)ˣ) : ideleToAdele (localIdeleEmbedding₂ v x) = (1, upd v 1 x.val) := rfl
theorem eval_update_one_of_ne {v u : AdelicSymplecticBasics.Pl K} (h : u ≠ v) (x : Fv K v) : ev u (upd v 1 x) = 1 := by
  rw [ev_update_ne h, map_one]
theorem iA_jI_eq_prod (v : AdelicSymplecticBasics.Pl K) (x : (Fv K v)ˣ) :
    iA E (localIdeleEmbedding₂ v x) = ∏ w : placesOver₃ L v, localIdeleEmbedding₂ w.1 (Units.map (lcm w).toMonoidHom x) := by
  refine LocalHarmonicAnalysis.FlathNumberField.injective_vI ?_
  rw [vI_iA_eq, vI_jI_eq_upd, map_prod, A_ap]
  simp only [vI_jI_eq_upd]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_prod, Finset.prod_const_one]
    exact map_one E.R
  · simp only [Prod.snd_prod]
    refine ext_ev fun u => ?_
    obtain ⟨v', hv'⟩ := ex_below (K := K) u
    rw [E.F_ev v' ⟨u, hv'⟩, map_prod]
    by_cases c : v' = v
    · subst c
      rw [ev_update_self, Finset.prod_eq_single (⟨u, hv'⟩ : placesOver₃ L v')]
      · rw [ev_update_self]; rfl
      · intro w _ hw
        exact eval_update_one_of_ne (fun e => hw (Subtype.ext e.symm)) _
      · simp
    · rw [eval_update_one_of_ne (Ne.symm (Ne.symm c)), map_one, Finset.prod_eq_one]
      intro w _
      refine eval_update_one_of_ne (fun e => c ?_) _
      have a := CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.1 hv'
      have b := CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.1 w.2
      rw [← a, ← b, e]
theorem prod_loc {χ : Hecke K} {χ' : Hecke L} (e : ∀ x, χ'.χ (iA E x) = χ.χ x) (v : AdelicSymplecticBasics.Pl K) (x : (Fv K v)ˣ) :
    χ.loc v x = ∏ w : placesOver₃ L v, χ'.loc w.1 (Units.map (lcm w).toMonoidHom x) := by
  rw [Hecke.loc_apply, ← e, iA_jI_eq_prod, map_prod]
  exact Finset.prod_congr rfl fun w _ => (Hecke.loc_apply _ _ _).symm
theorem loc_unif (χ' : Hecke L) (w : AdelicSymplecticBasics.Pl L) (hu : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ'.loc w)) (y : (Fv L w)ˣ) (hy : ‖y.val‖ = (SymplecticTransfer.qv w)⁻¹) :
    χ'.loc w y = χ'.loc w (SymplecticTransfer.unif w) := by
  have q : (SymplecticTransfer.qv w)⁻¹ ≠ 0 := by rw [← SymplecticTransfer.norm_unif]; exact norm_ne_zero_iff.2 (SymplecticTransfer.unif w).ne_zero
  have n : ‖((SymplecticTransfer.unif w)⁻¹ * y).val‖ = 1 := by
    rw [Units.val_mul, norm_mul, hy, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif]
    exact inv_mul_cancel₀ q
  have e : y = SymplecticTransfer.unif w * ((SymplecticTransfer.unif w)⁻¹ * y) := by simp
  conv_lhs => rw [e, map_mul, hu _ n, mul_one]
theorem norm_lcm {v : AdelicSymplecticBasics.Pl K} (hv : Spl L v ∨ Ine L v) (w : placesOver₃ L v) :
    ‖(Units.map (lcm w).toMonoidHom (SymplecticTransfer.unif v)).val‖ = (SymplecticTransfer.qv w.1)⁻¹ := by
  show ‖lcm w (SymplecticTransfer.unif v).val‖ = _
  rcases hv with h | h
  · rw [(h.2 w).2, (h.2 w).1, SymplecticTransfer.norm_unif]
  · rw [(h.2 w).2, (h.2 w).1, SymplecticTransfer.norm_unif, inv_pow]
theorem prod_loc_unif_over_eq_loc_unif {χ : Hecke K} {χ' : Hecke L} (e : ∀ x, χ'.χ (iA E x) = χ.χ x) {v : AdelicSymplecticBasics.Pl K} (hv : Spl L v ∨ Ine L v)
    (hu : ∀ w ∈ placesOver₃ L v, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ'.loc w)) :
    ∏ w ∈ placesOver₃ L v, ((χ'.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = ((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) := by
  rw [prod_loc E e v, Units.coe_prod, ← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun w _ => congrArg Units.val (loc_unif χ' w.1 (hu _ w.2) _ (norm_lcm hv w)).symm
end CyclicBaseChange.A.HeckeCharacterExtension
end
end
