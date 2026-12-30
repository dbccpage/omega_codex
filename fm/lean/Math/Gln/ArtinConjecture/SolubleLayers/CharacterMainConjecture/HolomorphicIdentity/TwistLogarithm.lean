import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Sequences
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity

noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.Dn
open Filter Topology
open PadicHodge (Qp Γ)
open P (padicLogarithm)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {L : LimitField p} {T : Set (Place p)} {F : Z.Flip B} {τ g h : GQ}
  {χ ψ η : Z.Twist L} {σ : Type} [Fintype σ] {γ : Z.Coords L σ} {u : σ → Qp p} {t : Qp p}

def lg (χ : Z.Twist L) (g : L.toSubgroup) : Qp p := padicLogarithm (χ g : Qp p)

theorem twistLog_mul (χ η : Z.Twist L) (g) : lg (χ * η) g = lg χ g + lg η g := P.padicLogarithm_mul₂ (P.Log.norm_char χ g) (P.Log.norm_char η g)

theorem hasWt (χ : Z.Twist L) (g s) : P.HasWt (P.logOf (B.locChar χ g)) s (P.wt (B.locChar χ g) s) :=
  (B.isChar_locChar χ g).hasWt (B.isOpen_locSub g L) s

theorem wt_lin (e : ∀ g, lg ψ g = lg χ g + t * lg η g) (g) : B.wt ψ g = B.wt χ g + t * B.wt η g := by
  simp only [B.wt_def]
  exact P.HasWt.wt_eq (((hasWt χ g 1).add ((hasWt η g 1).const_mul t)).congr ((B.ev_dec_mem L g).mono fun s m => by
    simp only [P.logOf, B.locChar_eq _ m]; exact (e _).symm))

theorem near_one (ξ : P.Chars p σ) (x) : ‖(ξ x : Qp p) - 1‖ < 1 := by
  have c : Continuous fun a : ℤ_[p] => Multiplicative.ofAdd (a • x.toAdd) := continuous_ofAdd.comp (by fun_prop)
  obtain ⟨κ, e⟩ : ∃ κ : AddChar ℤ_[p] (Qp p), ∀ a, (ξ (.ofAdd (a • x.toAdd)) : Qp p) = κ a :=
    ⟨⟨fun a => ξ (.ofAdd (a • x.toAdd)), by simp, by simp [add_smul]⟩, fun _ => rfl⟩
  have := P.Disc.norm_addChar_lt κ ((Units.continuous_val.comp ((map_continuous ξ).comp c)).congr e)
  rwa [← e, one_smul] at this

structure IsTorus (η : Z.Twist L) (γ : Z.Coords L σ) (u : σ → Qp p) : Prop where
  indep : LinearIndependent ℚ_[p] u
  eq : ∀ g, lg η g = ∑ i, ((γ g).toAdd i : ℚ_[p]) • u i

theorem exists_torus (η : Z.Twist L) : ∃ (n : ℕ) (γ : Z.Coords L (Fin n)) (u : _), IsTorus η γ u := by
  obtain ⟨N, fg, mem, -⟩ := P.isCont_cocycle (p := p) (fun _ => 1) (c := lg η) (P.padicLog_char_mul η) fun φ =>
    ((P.continuous_padicLog_char₂ η).mul_const (φ 1)).congr fun g => by simpa [lg] using (φ.map_smul (lg η g) 1).symm
  have := Module.Finite.iff_fg.2 fg
  have : Module.IsTorsionFree ℤ_[p] (Qp p) := .trans_faithfulSMul ℤ_[p] ℚ_[p] _
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[p]) (M := N)
  let f (x : Fin n → ℤ_[p]) : Qp p := b.equivFun.symm x
  have hf (x) : ∑ i, (x i : ℤ_[p]).1 • (b i : Qp p) = f x := by
    simp only [f, b.equivFun_symm_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => algebraMap_smul ℚ_[p] (x i) (b i : Qp p)
  have emb : IsClosedEmbedding f := ((continuous_finsetSum _ fun i _ => (continuous_apply i).subtype_val.smul continuous_const).congr
    hf).isClosedEmbedding (Subtype.val_injective.comp b.equivFun.symm.injective)
  have (g : L.toSubgroup) : ∃ x, lg η g = f x := ⟨_, congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨_, mem g⟩).symm⟩
  choose x hx using this
  refine ⟨n, ⟨.mk' (fun g => .ofAdd (x g)) fun g h => @emb.injective (x (g * h)) (x g + x h) ?_,
    continuous_ofAdd.comp (emb.continuous_iff.2 ((P.continuous_padicLog_char₂ η).congr hx))⟩, fun i => b i,
    (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 (b.linearIndependent.map' N.subtype N.ker_subtype), fun g => (hx g).trans (hf _).symm⟩
  rw [show f (x g + x h) = f (x g) + f (x h) by simp only [f, map_add]; rfl, ← hx, ← hx, ← hx]
  exact P.padicLog_char_mul η g h

theorem artin {k K : Type} [Field k] [Field K] [Algebra k K] [IsGalois k K] {u : σ → K} (hu : LinearIndependent k u) (S : Finset σ)
    (a : σ → K) (supp : ∀ i ∉ S, a i = 0) (h : ∀ s : Gal(K/k), ∑ i, u i * s (a i) = 0) : ∀ i, a i = 0 := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty => simpa using supp
  | insert j S _ ih =>
    suffices a j = 0 from ih a (by grind) h
    by_contra ne
    choose c hc using fun i => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (a i / a j)).2 fun t => sub_eq_zero.1 <|
      ih (fun i => t (a i / a j) - a i / a j) (fun i m => by by_cases e : i = j <;> [simp [e, ne]; simp [supp i (by simp [e, m])]])
        (fun s => by simp [mul_sub, ← mul_div_assoc, ← Finset.sum_div, h, show ∑ i, u i * s (t (a i)) = 0 from h (s * t)]) i
    have := Fintype.linearIndependent_iff.1 hu c (by
      simp [Algebra.smul_def, hc, mul_comm _ (u _), ← mul_div_assoc, ← Finset.sum_div, show ∑ i, u i * a i = 0 from h 1]) j
    simpa [this, ne] using hc j

namespace IsTorus
variable (H : IsTorus η γ u)
include H

theorem unr (h : Z.UnrOut T η) : Z.UnrOut T γ := fun w hw g hg => funext fun i =>
  Subtype.ext (Fintype.linearIndependent_iff.1 H.indep _ ((H.eq g).symm.trans (by simp [lg, h w hw g hg])) i)

theorem lg_eq {ξ : P.Chars p σ} (h : ∀ i, padicLogarithm (P.coord ξ i + 1) = t * u i) (χ : Z.Twist L) (g) :
    lg (χ * ξ.comp γ) g = lg χ g + t * lg η g := by
  classical
  simp only [P.coord, sub_add_cancel] at h
  rw [twistLog_mul, H.eq, Finset.mul_sum]
  exact congrArg _ ((P.padicLog_char_eq_sum ξ (γ g).toAdd).trans (Finset.sum_congr rfl fun i _ => by rw [h, Algebra.smul_def]; ring))

theorem sen (z : ∀ h, B.inducedPlace h = B.inducedPlace g → B.wt η h = 0) (x : L.toSubgroup) (hx : ↑x ∈ (B.place g).I) : γ x = 1 := by
  classical
  have o := B.isOpen_locSub g L
  obtain ⟨l, hl⟩ : ∃ l : σ → Γ p → ℚ_[p], ∀ i s (m : s ∈ B.locSub g L), l i s = (γ ⟨B.dec g s, m⟩).toAdd i :=
    ⟨fun i s => if m : s ∈ B.locSub g L then (γ ⟨B.dec g s, m⟩).toAdd i else 0, fun _ _ m => dif_pos m⟩
  have hom (i) : P.IsHom (B.locSub g L) (l i) := by
    refine ⟨fun a ha b hb => ?_, continuousOn_iff_continuous_restrict.2 (.congr ?_ fun s => (hl i s s.2).symm)⟩
    · rw [hl i a ha, hl i b hb, hl i _ (mul_mem ha hb), ← PadicInt.coe_add, ← Pi.add_apply, ← toAdd_mul, ← map_mul γ]
      simp only [map_mul (B.dec g)]; rfl
    · exact ((continuous_apply i).comp (continuous_toAdd.comp (γ.continuous.comp
        (((B.dec g).continuous.comp continuous_subtype_val).subtype_mk _)))).subtype_val
  choose a ha using fun i => Exists.intro _ ((hom i).isHom_algebraMap_comp.hasWt o 1)
  have := artin H.indep .univ a (by simp) fun s => by
    rw [← z (g * B.loc g s) ((B.inducedPlace_eq_iff _ _).2 ⟨s, rfl⟩), B.wt_def]
    have := (P.HasWt.sum .univ fun i => ((ha i).gal s).const_mul (u i)).conj s
    rw [mul_one, mul_inv_cancel] at this
    refine (P.HasWt.wt_eq (this.congr ((B.ev_dec_mem L (g * B.loc g s)).mono fun x m => ?_))).symm
    rw [P.logOf, B.locChar_eq _ m, ← lg, H.eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [s.commutes, hl i _ (by rwa [B.dec_mul_loc] at m), mul_comm (u i), Algebra.smul_def]
    simp only [B.dec_mul_loc]
  obtain ⟨x, m⟩ := x
  obtain ⟨s, rfl⟩ := B.exists_dec g (x := x) (Place.I_le_D _ hx)
  exact funext fun i => Subtype.ext ((hl i s m).symm.trans ((hom i).unram_of_hasWt o (this i ▸ ha i) m ((B.dec_mem_I g s).1 hx)))

end IsTorus

open MixedFunctionalEquation Z Ultra in
theorem isAlgPt (fixed : IsFixedField L.toSubgroup) (hT : IsLevel L T) {k X} (h : MixedFunctionalEquation.Alg B k χ X) (l : HasLevelEventually L T X) (u : Z.UnrOut T ψ)
    (e : ∀ g, lg ψ g = lg χ g) : IsAlgPt B T ψ k := by
  obtain ⟨θ, rfl⟩ : ∃ θ, χ * θ = ψ := ⟨_, mul_div_cancel χ ψ⟩
  obtain ⟨op, N, N0, hN⟩ := P.isOpen_ker_and_finite_order_of_padicLog θ fun g => add_eq_left.1 ((twistLog_mul χ θ g).symm.trans (e g))
  have hN (g) : cc θ g ^ N = 1 := by rw [← map_pow, cc_eq_one, map_pow, hN]
  have : DiscreteTopology (Polynomial.nthRootsFinset N (1 : ℂ_[p])) := @Finite.instDiscreteTopology _ _ _ (Finite.of_fintype _)
  have lc : IsLocallyConstant (cc θ) := ((IsLocallyConstant.iff_continuous _).2 ((continuous_cc θ).subtype_mk
    (p := (· ∈ Polynomial.nthRootsFinset N 1)) fun g => (Polynomial.mem_nthRootsFinset N0 _).2 (hN g))).comp Subtype.val
  obtain ⟨ν, ν1, ν2⟩ := Z.exists_charSeq (S := T) _ lc (fun w hw g hg => cc_eq_one.2 (by
    simpa [(h.isPt fixed hT l).unr w hw g hg] using u w hw g hg)) (fieldSeq fixed) (sq_spec hT.1)
  have ν3 : ∀ᶠ m in NatHyperfilter, ∀ g ∈ fixedGrp L, ν m g ^ N = 1 :=
    los_eventually_forall fun s hs => (ν2 s ⟨_, (fieldSeq fixed s).2 hs⟩ rfl).mono fun _ e => e ▸ hN _
  obtain ⟨n, n0, χ₀, c⟩ := h.const
  refine ⟨_, X * ν, sq_spec hT.1, fun s m => hasLim_const_iff.2 ?_, ?_, n * N, by positivity, χ₀ ^ N, ?_⟩
  · have := (h.lim s m).mul (tendsto_const_nhds.congr' (EventuallyEq.symm (ν2 s ⟨_, m⟩ rfl)))
    rwa [cc_apply, cc_apply, ← map_mul] at this
  · filter_upwards [h.alg, ν1, ν3, l] with m a b c l
    exact ⟨l.mul' b, by simpa using a.mul (.of_finite (isOpen_fixed fixed) ⟨b.cont, b.one, b.mul, by simp⟩ N0 c)⟩
  · filter_upwards [c, ν3] with m a b g hg
    rw [Pi.mul_apply, Pi.mul_apply, mul_pow, pow_mul, pow_mul', a g hg, b g hg]; simp

variable (B) in
theorem exists_alg (fixed : IsFixedField L.toSubgroup) (hT : IsLevel L T) {M : OpenSubgroup GQ} (le : M ≤ B.E) (LM : ∀ g ∈ L, toAbsoluteGalois p g ∈ M)
    (cm : ∀ g : GQ, Qb.conj⁻¹ * (g * Qb.conj * g⁻¹) ∈ M) (f : GQ ⧸ M.toSubgroup → ℤ) (c : ℤ) : ∃ (η : Z.Twist L) (k : GQ → ℤ),
    Z.UnrOut T η ∧ (∀ g, B.wt η g = k g) ∧ (∀ g ∈ B.E, k g = f g ∧ k (Qb.conj * g) = c - f g) ∧
      ∀ ψ : Z.Twist L, Z.UnrOut T ψ → (∀ g, lg ψ g = lg η g) → IsAlgPt B T ψ k := by
  classical
  let k (g : GQ) := if g ∈ B.E then f g else c - f (Qb.conj * g : GQ)
  obtain ⟨ν, ch, wt, pro⟩ := Z.PadicHeckeCharacter.exists_alg (B := B) (G := M) (k := k) (w := c) M.isOpen cm
    (fun g a m => by simp only [k, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ m, mul_mem_cancel_right (show a ∈ B.E from le m)])
    fun g => by by_cases m : g ∈ B.E <;> simp [k, Zeta.conj_mem_E, Zeta.conj_conj, m]
  obtain ⟨η, e⟩ : ∃ η : Z.Twist L, ∀ g, (η g : Qp p) = ν (toAbsoluteGalois p g) := by
    let φ : L.toSubgroup →* Qp p := ⟨⟨fun g => ν (toAbsoluteGalois p g), by simp [ch.one]⟩, fun a b => by simp [ch.mul _ (LM _ a.2) _ (LM _ b.2)]⟩
    exact ⟨⟨φ.toHomUnits, Continuous.of_coeHom_comp (f := φ.toHomUnits)
      (ch.cont.comp_continuous ((toAbsoluteGalois p).continuous.comp continuous_subtype_val) fun g => LM _ g.2)⟩, fun _ => rfl⟩
  have sub : fixedGrp L ≤ M := fun g m => by simpa using LM _ m
  have res {S : Set QPlace} (h : ∀ v : QPlace, v.char = p → v ∈ S) : Z.IsChar (fixedGrp L) S ν :=
    ⟨ch.cont.mono sub, ch.one, fun a x b y => ch.mul a (sub x) b (sub y), fun v m i x => ch.unr v (m ∘ h v) i (sub x)⟩
  have al : MixedFunctionalEquation.Alg B k η fun _ g => P.toPadicComplex₂ (ν g) := by
    refine ⟨fun s m => ?_, fun g => e g ▸ pro _, .of_forall fun _ => Z.PadicHeckeCharacter.isAlg_iff.2 ⟨MixedFunctionalEquation.isOpen_fixed fixed, ν, res (by simp), wt, fun _ _ => rfl⟩,
      1, one_pos, fun g => P.toPadicComplex₂ (ν g), by simp⟩
    rw [MixedFunctionalEquation.cc_apply, e]
    exact ((Z.PadicHeckeCharacter.char_coe.2 ch).cont.continuousAt (M.isOpen.mem_nhds (LM _ m))).tendsto.comp (by rw [toAbsGaloisRat_ofSeq]; exact tendsto_ultralimit s)
  have lv : MixedFunctionalEquation.HasLevelEventually L T fun _ g => P.toPadicComplex₂ (ν g) := (MixedFunctionalEquation.sq_lev fixed hT).mono fun _ h => Z.PadicHeckeCharacter.char_coe.2 (res h.above)
  refine ⟨η, k, (al.isPt fixed hT lv).unr, fun g => ?_, fun g m => by simp [k, Zeta.conj_mem_E, Zeta.conj_conj, m], fun _ => isAlgPt fixed hT al lv⟩
  rw [B.wt_def]
  exact P.HasWt.wt_eq ((wt g).congr ((B.ev_dec_mem L g).mono fun s m => by simp [P.logOf, B.locChar_eq _ m, e]))

theorem induces_iff : F.Induces g ↔ ∃ a ∈ F.k, a • B.inducedPlace F.τ₀ = B.inducedPlace g := by
  simp [Z.Flip.Induces, B.placesOf_eq, show F.v = B.inducedPlace F.τ₀ by simpa [B.placesOf_eq] using F.v_mem]

theorem induces_of_inv_mul_mem (i : F.Induces τ) (m : τ⁻¹ * g ∈ F.k) : F.Induces g := by
  obtain ⟨a, ha, e⟩ := induces_iff.1 i
  exact induces_iff.2 ⟨_, mul_mem (inv_mem m) ha, by rw [mul_smul, e, ← B.inducedPlace_mul, mul_inv_cancel_left]⟩

theorem mem_E (i : F.Induces g) : g ∈ B.E := by
  obtain ⟨a, ha, e⟩ := induces_iff.1 i
  rw [← inv_inv a, ← B.inducedPlace_mul] at e
  obtain ⟨s, rfl⟩ := (B.inducedPlace_eq_iff _ _).1 e.symm
  exact mul_mem (mul_mem F.τ₀_mem (F.le_E (inv_mem ha))) (B.split _ (B.char_inducedPlace _) ((B.mem_D_inducedPlace _).2 ⟨s, rfl⟩))

theorem mem_embs_conj_mul_iff_conj_mul_mem : g ∈ F.embeddingsOver₂ (Qb.conj * τ) ↔ Qb.conj * g ∈ F.embeddingsOver₂ τ := by
  conv_lhs => rw [← Zeta.conj_conj g]
  simp [Z.Flip.embeddingsOver₂, mul_assoc]

theorem IsTorus.unr_mix (H : IsTorus η γ u) (fixed : IsFixedField L.toSubgroup) (un : Z.UnrOut T η)
    (z : ∀ g, F.Induces g → B.wt η g = 0 ∧ B.wt η (Qb.conj * g) = 0) : Z.UnrOut (T \ F.mix) γ := fun w hw x hx => by
  by_cases m : w ∈ F.mix
  swap; · exact H.unr un w (fun h => hw ⟨h, m⟩) x hx
  obtain ⟨v, hv, a, ha, rfl⟩ := m
  obtain ⟨g, hg, rfl⟩ := (B.placesOf_eq _).le hv
  have i₀ : F.Induces F.τ₀ := induces_iff.2 ⟨1, one_mem _, one_smul _ _⟩
  lift a to L.toSubgroup using fixed a ha
  refine Eq.trans (by simp) (H.sen (B := B) (g := g) (fun h e => ?_) (a⁻¹ * x * a) (Place.mem_I_smul.1 hx))
  obtain hg | hg := hg
  · exact (z h (by rw [induces_iff, e, ← induces_iff]; exact induces_of_inv_mul_mem i₀ hg)).1
  rw [← Zeta.conj_conj h]
  refine (z _ (induces_of_inv_mul_mem (τ := h * Qb.conj) ?_ (by simpa [mul_assoc] using F.cm h⁻¹))).2
  rw [induces_iff, B.inducedPlace_mul, e, ← B.inducedPlace_mul, ← induces_iff]
  exact induces_of_inv_mul_mem (induces_of_inv_mul_mem i₀ (mem_embs_conj_mul_iff_conj_mul_mem.1 hg)) (by simpa only [mul_assoc, mul_inv_rev, inv_inv] using inv_mem (F.cm g⁻¹))

end ArtinSoluble.C.Mix.HolomorphicIdentity.Dn
