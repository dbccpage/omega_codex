import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.OneForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.StageValue
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.GaloisCriticalValue
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.Sign.Twist
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.Source
open Op Op.SingleFormEigenvalue Loc Filter
open ArtinGalois.Z (FiniteAdeles₈ Under)
variable {p : ℕ} [Fact p.Prime] {B : Base p} (𝔰 : Source B) {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {ν : Ch L}

section
variable {𝔰} {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {st : Stage B ν S} {π : Z.Form} (hπ : IsBasic B W π) (hG : π.G = st.G)
  (hν : HasWt B π.G st.ν' 0)
include hπ hG hν

theorem one_central {X : Frame 𝔰.Q st.K fun v : B.PrimesAboveP L => v.K} (hX : X.Along st.g) : ∃ z, IsCentral B.ι (twist B π st.ν') z ∧ ∀ v u,
    (z (X.inc v u) : ℂ_[p]) = (st.cen π v * B.comp v.emb ν ^ W.N) u *
      ((∏ σ, embIn ℂ_[p] σ u.val) * (p : ℂ_[p]) ^ (-(Algebra.norm ℚ_[p] u.val).valuation)) ^ W.N.choose 2 := by
  obtain ⟨ω, cc, -⟩ := hπ.exists_cc
  have fG := (Aut.isTwist hν).field.trans hG
  have c := isCentralCharacter_twist hπ hν cc
  have a : Z.IsChar st.G .univ ω := hG ▸ cc.1
  have b : Z.IsChar st.G .univ (ω * st.ν' ^ W.N) := fG ▸ c.1
  refine ⟨_, isCentral_of_isCentralCharacter (isBasic_twist hπ hν) fG c, fun v u => ?_⟩
  rw [Stage.cen_eq hX hG cc, ← Stage.ν_inc hX, ← hX.eps_inc]
  simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, ContinuousMonoidHom.comp_toFun]
  rw [hX.idelic_inc a, hX.idelic_inc b, hX.idelic_inc st.isChar']; rfl

theorem one_aux (χ) : ∏ t, ((twist B π st.ν').H B.ι (st.q t)).eval (((st.q t).char : ℂ_[p]) ^ t.toNat * st.tw₀ χ (st.φ t)) = st.aux π χ :=
  Finset.prod_congr rfl fun t _ => by
    rw [twist_H hπ.le_E hν (st.q_char t) (fun i _ m => ((st.q_good t _ rfl).2 i m).2) (hG ▸ st.isFrob t), Polynomial.eval_comp,
      Polynomial.eval_C_mul, Polynomial.eval_X, mul_left_comm]; rfl

theorem one_stage (hW : 0 < W.κ) (s) {e J} (hJ : Fine (𝒦 := fun v : B.PrimesAboveP L => v.K) 𝔰.Q (𝔰.𝒱 W) e J)
    {M} (lat : IsLat (𝒦 := fun v : B.PrimesAboveP L => v.K) (𝒱 := 𝔰.𝒱 W) M) {C : Coef p} (top : ∀ v : QPlace, v.char = p → ToralAt (twist B π st.ν') v e)
    {e'} (toral : ∀ v, ToralAt (twist B π st.ν') v e') (hq : π.Unr (st.q true))
    (ae : ∀ᶠ v in Z.almostAll, (twist B π st.ν').Unr v ∧ ∀ i, ((twist B π st.ν').H B.ι v).coeff i ∈ C.Br) :
    ∃ (I : Type) (_ : Fintype I) (j : I → _ × _) (g : I → Cl L.toSubgroup S) (x : I → _ → C.Br), ∀ χ, st.Adm W s χ → ∀ w : ∀ v : B.PrimesAboveP L, v.Kˣ →₀ ℂ_[p],
      ∑ i, (χ (g i)).val * ∑' α, (x i α).1 * (M.val * Op.tprod (F := fun v : B.PrimesAboveP L => 𝔰.F v.K)
        (fun v => (𝔰.F v.K).t s (𝔰.𝒱 W) (B.comp v.emb (χ.comp (toCl _ S))) (spread (w v) (nebentypusIndicator (J v) 1))) α * M⁻¹.val) (j i).1 (j i).2 =
      st.aux π χ * NormalizedLValue B (𝔰.per s) (twist B π (st.tw χ)) st.T * ∏ v, mass W.N (w v) (st.cen π v * B.comp v.emb ν ^ W.N) := by
  have fG := (Aut.isTwist hν).field.trans hG
  have hf := isBasic_twist hπ hν
  replace hq := unr_twist hπ hν (st.q_char _) (fun i _ m => ((st.q_good true _ rfl).2 i m).2) hq
  have all {v w} (u : Under st.K v w) (h : (twist B π st.ν').Unr v) v' (u' : Under st.K v' w) : (twist B π st.ν').Unr v' := by
    obtain ⟨g, m, k⟩ := CentralCharacterReciprocity.exists_smul u u'
    have : (twist B π st.ν').pl v = (twist B π st.ν').pl v' := (ArtinSoluble.C.Zeta.place_eq_iff_exists_smul _).2 ⟨g, fG.ge m, k⟩
    unfold Z.Form.Unr; rwa [← this]
  obtain ⟨X, hX⟩ := st.exists_frame 𝔰
  obtain ⟨Z⟩ := nonempty_zeta (F := fun v : B.PrimesAboveP L => 𝔰.F v.K) (N := W.N) (Nat.succ_pos _) 𝔰.𝔭 X
  obtain ⟨A, hA, u⟩ := st.exists_aux
  obtain ⟨V, ray⟩ := st.exists_ray A
  obtain ⟨ϖ, hϖ⟩ := Op.Cl.exists_unif A.q'
  obtain ⟨z, hz, hω⟩ := one_central hπ hG hν hX
  obtain ⟨int, G, ⟨I, _, j, g, x, hG'⟩, val⟩ := hJ.exists_isInt (C := C) (sum_wt (𝔰.basic W hW)) lat Z A V (hasWts_of_isBasic hW hf fG) top toral (all u hq)
    ((CentralCharacterReciprocity.of_ae st.K ae).mono fun w ⟨v, u, a, b⟩ => ⟨all u a, fun i => by rw [eulerAt_eq fG u, 𝔰.ι_eq, ← Polynomial.coeff_map]; exact b i⟩)
    (z := z) (by rwa [𝔰.ι_eq]) hω
  obtain ⟨y, hy⟩ : ∃ y, up st.K (𝔰.𝔭.b s) / idele A.q' ϖ = y := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : C.Br, c.1 = -(Z.sign s : ℤ) * (z y⁻¹).val * (st.q true).char ^ (W.N + 1).choose 2 :=
    ⟨⟨_, mul_mem (mul_mem (neg_mem (intCast_mem _ _)) (int _)) (pow_mem (natCast_mem _ _) _)⟩, rfl⟩
  refine ⟨I, ‹_›, j, fun i => st.ρ (recip st.K (y⁻¹ ^ W.N * g i)), fun i α => c * x i α, fun χ ⟨hχ, k, h, hk⟩ w => ?_⟩
  have h₀ : HasWt B π.G (st.tw₀ χ) k := hasWt_cancel hπ hν (hG ▸ h)
  have h₁ : HasWt B (twist B π st.ν').G (st.tw₀ χ) k := by rwa [fG, ← hG]
  have unr := Stage.isChar_mono (st.isChar_tw₀ hχ) (Set.subset_union_left.trans hA.ge)
  have key := val s _ _ (isTwist_idelic A.finite A.sub unr) (hX.isCrit hW hf fG h₁ hk) (by rw [𝔰.ι_eq]; exact euler_twist hf fG h₁ unr) w
  rw [hG' _ _ (fun u m y => congrArg Units.val ((map_mul _ _ _).trans (mul_eq_left.2 (ray χ hχ u m).1))) ZetaEigenvalues.null_t,
    Stage.value_eq hX hA u hf fG hq hz hϖ (hG ▸ h₀) hk (st.isChar_tw₀ hχ), one_aux hπ hG hν, twist_twist_eq hπ hν h₀, ← st.tw_eq, hy] at key
  simp only [← st.idelic_tw₀ hχ, ← Stage.tw₀_inc hX hχ, map_mul, Units.val_mul, Subring.coe_mul, mul_assoc c.1, tsum_mul_left,
    mul_mul_mul_comm _ _ c.1, ← Finset.mul_sum]
  refine (congrArg _ key).trans ?_
  have q0 : ((st.q true).char : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (st.q true).char_prime.ne_zero
  simp only [hc, map_pow, map_inv, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply]
  exact cancel _ _ _ (pow_ne_zero _ q0) _ _ _

end

theorem one_core (hW : 0 < W.κ) (s) (fix : IsFix ν) (S) [Fact (IsLevel L.toSubgroup S)] {e : ℕ} (he : 0 < e) (O : ∀ v : B.PrimesAboveP L, OpenSubgroup v.Kˣ)
    (C₀ : Coef p) (hC : ∀ g, (ν g : ℂ_[p]) ∈ C₀.Br) :
    ∃ (J A : Type) (_ : Finite J) (c : ℕ) (a : J → A → (edge B L S).𝔸 C₀.Br) (P : ℕ → Chars (Cl L.toSubgroup S) ℂ_[p] → Prop),
      (∀ j, Bdry.Null c (a j)) ∧ (edge B L S).Far P ∧ ∀ C ≥ C₀, ∀ (st : Stage B ν S) (π : Z.Form) (S₁ : Set QPlace) (e' : ℕ), π.G = st.G → IsBasic B W π →
      (∀ v, ∀ u ∈ O v, st.cen π v u = 1) → (∀ v : QPlace, v.char = p → ToralAt π v e) → (∀ v, ToralAt π v e') → IsLev p st.G S₁ → st.q true ∉ S₁ →
      (∀ v ∉ S₁, π.Unr v ∧ ∀ i, (π.H B.ι v).coeff i ∈ C.IntegersInComplexPadic) →
      ∃ (I : Type) (_ : Fintype I) (j : I → J) (g : I → Cl L.toSubgroup S) (x : I → A → C.Br), ∀ n δ, P n δ → ∀ (z : Roots p ℂ_[p]) χ,
        (edge B L S).θ z n * δ = χ → st.Adm W s χ →
        ∑ i, (χ (g i)).val * ∑' α, (x i α).1 * (edge B L S).val C₀.Br.subtype (a (j i) α) χ = st.target (𝔰.values W) s π n χ := by
  obtain ⟨d, d0, hd⟩ := fix.fin.exists_pow_eq_one
  obtain ⟨J, hJ⟩ := exists_fine 𝔰.Q (fun v : B.PrimesAboveP L => v.K) (𝔰.𝒱 W) (Nat.mul_pos he d0)
  obtain ⟨M, lat⟩ := exists_isLat (fun v : B.PrimesAboveP L => v.K) (𝔰.𝒱 W)
  obtain ⟨c, a, null, far⟩ := exists_vector 𝔰 hW S s fix O C₀ hC hJ.cc hJ.le lat
  refine ⟨_, _, inferInstance, c, a, _, null, far, fun C le st π S₁ e' hG hπ cen top toral lev hq rat => ?_⟩
  have pow g (m : g ∈ π.G) : st.ν' g ^ d = 1 := by
    obtain ⟨y, e⟩ := st.ν_range g (hG.le m)
    rw [e]; simpa using congrArg (fun ψ : Ch L => (ψ y).val) hd
  have hν : HasWt B π.G st.ν' 0 := (hasWt_zero_iff hπ.le_E π.K.fixingSubgroup_isOpen).2 ⟨hG ▸ st.isChar', d, d0, pow⟩
  have tor {v e} (h : ToralAt π v e) : ToralAt (twist B π st.ν') v (e * d) :=
    toralAt_twist hπ.le_E (h.imp fun V h => ⟨h.1, h.2.1, h.2.2.1, fun w k => by rw [pow_mul, h.2.2.2 w k, one_pow]⟩) hν
      fun i m _ => by rw [pow_mul', pow i m, one_pow]
  obtain ⟨I, _, j, g, x, h⟩ := one_stage hπ hG hν hW s hJ lat (C := C) (fun v h => tor (top v h)) (fun v => tor (toral v)) (rat _ hq).1
    (ae_twist hπ hν (fun g m => (st.ν_range g (hG.le m)).elim fun y e => e ▸ Coef.Br_le_Br_of_le le (hC y)) lev.1.2
      fun v n => (rat v n).imp_right fun h i => Coef.Oc_le_Br (h i))
  refine ⟨I, ‹_›, j, g, x, fun n δ hP z χ e adm => ?_⟩
  obtain ⟨X, hX⟩ := st.exists_frame 𝔰
  obtain ⟨w, hw, ha⟩ := hP z _ e (Stage.posOn hX hW adm)
  simp only [ha]
  rw [h _ adm w, Stage.target, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun v _ => hw v _ (cen v))

theorem oneForm (hW : 0 < W.κ) (bnd s) (fix : IsFix ν) (S) [Fact (IsLevel L.toSubgroup S)] : (𝔰.values W).One bnd s ν S := by
  intro ϰ e C hϰ hC
  obtain ⟨J, A, _, c, a, P, null, far, h⟩ := 𝔰.one_core hW s fix S (pow_pos (Fact.out : p.Prime).pos e)
    (fun v => ⟨(B.comp v.emb ϰ).toMonoidHom.ker, (SingleFormEigenvalue.lc hϰ.fin v).isOpen_fiber 1⟩) C hC
  obtain ⟨c', m, U, near, pair⟩ := exists_pairing _ C null
  refine ⟨c', m, _, far.and (far_of_near near), fun st π S₁ _ hG hπ cen toral lev hq rat => ?_⟩
  obtain ⟨I, _, j, g, x, h⟩ := h C le_rfl st π S₁ _ hG hπ (fun v u m => by rw [cen]; exact m) (fun v _ => toral v) toral lev (hq _) rat
  obtain ⟨Θ, bd, val⟩ := pair I j g x
  exact ⟨Θ, bd, fun n δ hP z adm => (val _ (hP.2 z)).trans (h n δ hP.1 z _ rfl adm)⟩

end ArtinSoluble.L.Fam.Source
