import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.AnnihilatorWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.RankOne
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.UnipotentLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.F (lm)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection t0_op t0_le t0_mp le_tower_of_le_open t0_one preserves_of_map_eq t1_mk preservesSubgroupFamily_pow preserves_conj_of_mem t1_cc isOpen_frattini_of_isOpen)
open MulAut (conj)
theorem noUniversalNorm_towerTop_of_rootTowerProperties (fr : AffineActionFrame) (tx : RootTowerProperties) (hs : HS) (w2 : W2) : NoUniversalNormOfTwoForms := by
  intro p _ Y τ s q u tp ss st hq k bk O dp
  obtain ⟨L0, ht, -, frU⟩ := fr p Y τ s q u tp ss st hq
  obtain ⟨T, -, ks, -, -⟩ := tx p Y τ s q u tp ss st hq k bk
  have hsO := hs p Y τ s q u tp ss st hq k bk O dp
  obtain ⟨k0, eM, -, bkU⟩ := bk
  obtain ⟨G, g1, pG, H, gp⟩ := gr_ad Y
  obtain ⟨I, PI⟩ : ∃ I, IsDualityPairingFamily (Y := Y) I := SO.C.intersection_numbers_exist p Y
  have o := dp.1
  have hu : HasMultiplier₂ s u := tp.2.1
  obtain ⟨X, eX⟩ : ∃ X, X = ImageRootWeightZeroSubgroup (τ (Multiplicative.ofAdd 1)) s := ⟨_, rfl⟩
  rw [← eX] at T ks hsO dp ⊢
  have fo := fun i => t0_op (X := X) o i
  have cj : ∀ v ∈ O, ∀ i, IsOpenInvariant (conj v) (FrattiniTowerStep X O i) := fun v hv i => preserves_of_map_eq (fo i) (t0_mp o (t1_cc v) (T.2 _ ⟨v, rfl⟩) (t1_mk (preserves_conj_of_mem o hv)) i)
  have Hk : ∀ κ : MulAut Y.Q, (∀ i, IsOpenInvariant κ (FrattiniTowerStep X O i)) → ∀ y, κ y ∈ FrattiniTowerIntersection X O ↔ y ∈ FrattiniTowerIntersection X O := fun κ h y => by
    simp only [Subgroup.mem_iInf]; exact forall_congr' fun i => (h i).2 y
  have cl : IsClosed (FrattiniTowerIntersection X O : Set Y.Q) := by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (fo i)
  obtain ⟨K, hK⟩ := SO.V.freeProPQuotients_fq_holds p Y _ O cl o ⟨iInf_le (fun i => FrattiniTowerStep X O i) 0, fun v m z => (Hk (conj v) (cj v m) z).symm⟩
  refine noUniversalNorm_of_forms_proportional T PI dp (K := K) (fun O' le o' h' => ?_) fun i g g' h1 h2 k1 k2 y my z mz => ?_
  · obtain ⟨-, ⟨_, _, _, _, _, _, _, -, KO, -⟩, K3, K4, K5⟩ := hK O' le o' h'
    exact ⟨KO, K3, K4, fun l hl => (K5 l hl).1⟩
  obtain ⟨HK, ⟨F, _, _, _, _, _, π, Q, KO, frF⟩, K3, K4, -⟩ := hK _ (t0_le i) (fo i) (iInf_le _ i)
  obtain ⟨N, cr, leN⟩ := exists_Cr_subset_of_isOpen Y ((isOpen_frattini_of_isOpen (fo i)).inter (fo i)) ⟨fun f hf => t0_one hf, one_mem _⟩
  have := normal_of_Cr cr
  obtain ⟨b, b0, fb, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr hu.1)
  have cσ := continuous_coe_pow hu.1 b
  have eO : IsOpenInvariant (s ^ b) O := ⟨o, fun y => by rw [← mul_inv_cancel_left y ((s ^ b) y), O.mul_mem_cancel_right (t0_le i (leN (fb y)).2)]⟩
  have ef : ∀ j, IsOpenInvariant (s ^ b) (FrattiniTowerStep X O j) := fun j => preserves_of_map_eq (fo j) (t0_mp o cσ (preservesSubgroupFamily_pow hu.1 ks b) (t1_mk eO) j)
  have K3σ := K3 _ cσ (ef i) (Hk _ ef)
  have eK : ∀ y, (s ^ b) y ∈ K (FrattiniTowerStep X O i) ↔ y ∈ K (FrattiniTowerStep X O i) := fun y =>
    ⟨fun w => by simpa using K3 _ (continuous_inv_mulAut_of_t2 cσ) (ef i).inv (Hk _ fun j => (ef j).inv) _ w, K3σ y⟩
  have pp : ∀ f : Y.Q → ZMod p, IsZeroExtendedHom (FrattiniTowerStep X O i) f → f ∘ ⇑(s ^ b) = f := fun f hf => funext fun y => by
    by_cases hy : y ∈ FrattiniTowerStep X O i
    · rw [Function.comp, ← mul_inv_cancel_left y ((s ^ b) y), hf.2.2 _ hy _ (leN (fb y)).2, (leN (fb y)).1 f hf, add_zero]
    · rw [Function.comp, hf.2.1 _ hy, hf.2.1 _ fun w => hy (((ef i).2 y).1 w)]
  have kσ : ∀ y ∈ K (FrattiniTowerStep X O i), ∀ n : ℕ, ((s ^ b) ^ n) y ∈ K (FrattiniTowerStep X O i) := fun y hy n => by
    induction n with
    | zero => simpa using hy
    | succ n ih => rw [pow_succ', MulAut.mul_apply]; exact K3σ _ ih
  have bC : (b : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 b0
  have a0 : (b : ℂ_[p]) * lm p (zC p u) - b * lm p (zC p q) ≠ 0 := by
    rw [eM, show (b : ℂ_[p]) * ((k + 2) * lm p (zC p q)) - b * lm p (zC p q) = b * ((k + 1) * lm p (zC p q)) by ring]
    exact mul_ne_zero bC (mul_ne_zero (Nat.cast_add_one_ne_zero k) L0)
  have c0 : (b : ℂ_[p]) * lm p (zC p u) ≠ 0 := by
    rw [eM]
    exact mul_ne_zero bC (mul_ne_zero (by exact_mod_cast (by omega : k + 2 ≠ 0)) L0)
  refine forms_proportional_of_free_quotient w2 Q KO frF cσ (ef i) eK pp (S := [b * lm p (zC p u) - b * lm p (zC p q), b * lm p (zC p u)]) (fun h => ?_) (fun O' le' KO' ke f hf kf => ?_) h1 h2 k1 k2 my mz
  · rcases List.mem_cons.1 h with h | h
    · exact a0 h.symm
    · exact c0 (List.mem_singleton.1 h).symm
  have leO := le'.trans (t0_le i)
  have hO' : FrattiniTowerIntersection X O ≤ O' := HK.trans KO'
  exact annihilator_iterate_weight_prod_eq_zero H pG gp (g1 _ st) (g1 _ ss) ht hu ke.1 (frU O' ke.1) (fun l hl => ⟨(bkU O' ke.1 l hl).2.2.1, (bkU O' ke.1 l hl).2.2.2⟩) PI (K := K (FrattiniTowerStep X O i))
    (fun l hl kl => hsO O' leO ke.1 hO' l hl fun y hy => kl y (HK hy))
    (fun g₀ a₀ k₀ => by
      obtain ⟨y, yH, e, -⟩ := universal_norm_eq_pairing_isotropic T PI o leO ke.1 hO' (((hK O' leO ke.1 hO').2.2.2.2 g₀ a₀).2 fun y hy => k₀ y (K4 O' le' ke.1 hO' hy))
      exact ⟨y, eX ▸ le_tower_of_le_open T o ke.1 hO' yH, e⟩) kσ hf kf
end ProPGrothendieck.SO.A.B
