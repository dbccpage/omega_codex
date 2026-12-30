import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.Chart
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.BlochKatoMultivector
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Places
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.TateTwists
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Padic
noncomputable section
namespace ArtinSoluble.C.Mix
open Iwasawa System Lines Filter Topology Loc
open PadicHodge (Qp Γ epsL)
open Spread (Slot Van ann rows)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)} {f : ℕ} [NeZero f]

variable (t K f) in
structure CanSpread : Prop where
  AuxiliaryProposition₂ : P.PadicPeriodTheoremForCharacter p
  P92 : P.P9_2 p
  seven : 7 ≤ p
  good : t.Good
  le : t.Over K
  mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1
  deg : ∀ g, B.inducedPlace g ∈ t.mixed → ∀ s, B.loc g s ∈ t.k ↔ P.Over f s 0

namespace SpreadingBranches
open MvPolynomial

theorem exists_generic {Λ R α : Type} {N r : α → Type} [CommRing Λ] [CommRing R] [IsDomain R] [Infinite R] [∀ a, Fintype (r a)]
    (φ : Λ →+* R) (m : ∀ a, r a → N a → R) : ∃ (𝔽 : Type) (_ : Field 𝔽) (tw : Λ →+* 𝔽) (x : ∀ a, N a → 𝔽),
      ∀ Φ, Van Φ φ (fun a => rows (m a)) ↔ Φ.eval₂ tw (fun j => x j.1 j.2) = 0 := by
  obtain ⟨𝔽, _, e, inj⟩ : ∃ (𝔽 : Type) (_ : Field 𝔽) (e : MvPolynomial (Σ a, r a) R →+* 𝔽), Function.Injective e :=
    ⟨FractionRing (MvPolynomial (Σ a, r a) R), inferInstance, _, IsFractionRing.injective _ _⟩
  exact ⟨𝔽, inferInstance, e.comp (MvPolynomial.C.comp φ), fun a j => e (∑ i, X ⟨a, i⟩ * .C (m a i j)), fun Φ => by
    rw [Spread.van_iff, ← map_eq_zero_iff e inj, Spread.generic, eval₂_comp_left]; rfl⟩

theorem exists_eval {Λ R X N : Type} [CommRing Λ] [CommRing R] (O : Subalgebra R (X → R)) (E : X → Λ →+* R) (h : ∀ c, (E · c) ∈ O)
    (Φ : MvPolynomial N Λ) (Z : N → O) : ∃ G : O, ∀ ξ, G.1 ξ = Φ.eval₂ (E ξ) fun j => (Z j).1 ξ :=
  ⟨∑ d ∈ Φ.support, ⟨_, h (Φ.coeff d)⟩ * ∏ i ∈ d.support, Z i ^ d i, by simp [eval₂_eq]⟩

theorem of_slots {σ R Λ α : Type} [Fintype σ] [CommRing R] [CommRing Λ] [Finite α] {ℓ} {y : α → P.Chars p σ → R →+* Qp p} (S : ∀ a, Slot f ℓ (y a))
    (P101 : P.PadicPeriodTheoremForCharacter p) (h7 : 7 ≤ p) (𝒞 : Z.Coeffs B) (Y : P.Chars p σ → Λ →+* 𝒞.C) (E : P.Chars p σ → Λ →+* 𝕌 p) (hE : ∀ ξ x, 𝒞.emb (Y ξ x) = E ξ x)
    (tw : ∀ x, ∃ a, 𝒞.bd.IsTw ℓ (Y · x) a) (hol : ∀ X x, (E · x) ∈ Spread.hol (𝕌 p) X) (sub : ∀ a c, ∃ x, ∀ ξ, emb (y a ξ c) = E ξ x) :
    ∃ (𝔽 : Type) (_ : Field 𝔽) (tw : Λ →+* 𝔽) (x : ∀ a, Fin (S a).m → 𝔽), ∀ (k : α → Bool) χ, (∀ a, (S a).BranchWeightCondition (k a) χ) → ∀ Φ,
      letI V ξ := (∀ a, (S a).Reg (k a) ξ) → Van Φ (E ξ) fun a => ann (𝕌 p) ((S a).vals (k a) ξ)
      ((∀ ξ, IsOfFinOrder ξ → V (ξ * χ)) → Φ.eval₂ tw (fun j => x j.1 j.2) = 0) ∧ (Φ.eval₂ tw (fun j => x j.1 j.2) = 0 →
        Spread.Irred (𝕌 p) {ξ | ∀ a s, (s ∉ (S a).typ ↔ k a) → P.wt ((S a).ch ξ) s = P.wt ((S a).ch χ) s} → V χ) := by
  choose r _ 𝔟 hb using fun a => (S a).exists_hasBoundaryValue_ann P101 h7 𝒞.bd fun c => (sub a c).elim fun x e => by
    simpa only [fun ξ => 𝒞.emb.injective (((𝒞.emb_alg (y a ξ c)).trans (e ξ)).trans (hE ξ x).symm)] using tw x
  obtain ⟨φ, ht⟩ := Spread.exists_twHom 𝒞.bd ℓ Y tw
  have : IsDomain (MvPowerSeries σ 𝒞.bd.F) := NoZeroDivisors.to_isDomain _
  have := Infinite.of_injective _ (algebraMap (Qp p) (MvPowerSeries σ 𝒞.bd.F)).injective
  obtain ⟨𝔽, _, tw, x, H⟩ := exists_generic φ 𝔟
  refine ⟨𝔽, inferInstance, tw, x, fun k χ w Φ => ?_⟩
  have le := P.ofType_le f 0 0
  have up (ξ) : (Van Φ (E ξ) fun a => ann _ ((S a).vals (k a) ξ)) ↔ Van Φ (Y ξ) fun a => ann _ ((S a).vals (k a) ξ) := by
    rw [← show 𝒞.emb.comp (Y ξ) = E ξ from RingHom.ext (hE ξ)]; exact Spread.van_ann _ ⟨𝒞.emb, 𝒞.emb_alg⟩ Φ _
  rw [← H]
  refine ⟨fun h => ?_, fun h irr reg v hv => ?_⟩
  · obtain ⟨s, h1, h2⟩ := Spread.exists_coeffs Φ le ht (fun a ξ => ann _ ((S a).vals (k a) ξ)) fun a => (hb a _ _ (w a)).1
    refine h1.2 fun c hc => P.P1_1b c.2 χ fun ξ o => ?_
    rw [mul_comm]
    refine (h2 _ fun a => hb a _ _ ((S a).branchWeightCondition_mul (w a) o)).1 ?_ c hc
    filter_upwards [(eventually_all.2 fun a => (S a).eventually_reg 𝒞.bd.toRoots (k := k a) (ξ := ξ * χ)).filter_mono le] with n
    rw [← up, ← mul_assoc]; exact h _ ((𝒞.bd.isOfFinOrder_θ ℓ n).mul o)
  generalize hX : {ξ | ∀ a s, (s ∉ (S a).typ ↔ k a) → P.wt ((S a).ch ξ) s = P.wt ((S a).ch χ) s} = X at irr
  have m : χ ∈ X := hX.le fun _ _ _ => rfl
  have se (a) : ann _ ((S a).vals (k a) χ) ≤ Spread.sect X (fun ξ => ann (𝕌 p) ((S a).vals (k a) ξ)) χ := by
    have x (ξ) (h : ξ ∈ X) := hX.ge h a
    specialize w a; specialize reg a
    generalize k a = k at w reg x
    cases k
    · exact (S a).sect_false 𝒞.bd.toRoots ⟨algebraMap ℂ_[p] (𝕌 p), fun _ => rfl⟩ (norm_algebraMap' (𝕌 p)) m w reg (by simpa using x)
    · exact (S a).sect_true 𝒞.bd.toRoots ⟨algebraMap ℂ_[p] (𝕌 p), fun _ => rfl⟩ (norm_algebraMap' (𝕌 p)) m w reg (by simpa using x)
  choose Z Z1 Z2 using fun a => se a (hv a)
  obtain ⟨G, hG⟩ : ∃ G : Spread.hol (𝕌 p) X, ∀ ξ, G.1 ξ = Φ.eval₂ (E ξ) fun j => (Z j.1 j.2).1 ξ :=
    exists_eval (Spread.hol (𝕌 p) X) E (hol X) Φ fun j => Z j.1 j.2
  simp only [← Z2, ← hG]
  refine irr _ G.2 (fun ξ x => ?_) χ m
  obtain ⟨n, hn⟩ := (Spread.C3_1b le ht (fun a => hb a (k a) ξ fun s => ⟨fun b c => hX.ge x a s (iff_of_true c b) ▸ (w a s).1 b c,
    fun b c => hX.ge x a s (iff_of_false (· c) b) ▸ (w a s).2 b c⟩) h).exists
  have o := 𝒞.bd.isOfFinOrder_θ ℓ n
  refine ⟨_, o, (hG _).trans ((up _).2 hn (fun a j => (Z a j).1 (𝒞.bd.θ ℓ n * ξ)) fun a => Z1 a _ (hX.le fun a => ?_))⟩
  rw [Slot.ch, Spread.along_mul, Spread.wt_finite (S a).ext.1 ((S a).isChar_ch ξ) (S a).isHom o]; exact hX.ge x a

variable {fr : Frame t K} {R W : Type} [CommRing R] [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W]
  [PComplete p W] [Coef p W] {χ : Z.Twist K} {I : Set QPlace}

theorem dec_mem (h : CanSpread t K f) (i s) : toAbsoluteGalois p (dec fr i s) ∈ t.k ↔ P.Over f s 0 := by
  rw [← h.deg _ (base_mem_above.1 (fr.place_mem h.good h.le i)), ← one_mul (toAbsoluteGalois p (fr.base i)), B.loc_mul_left]
  simp [dec, decAt]

theorem isExt (h : CanSpread t K f) (i) : P.IsExt f (fr.H i) := ⟨isOpen_H fr i, fun s m => (dec_mem h i s).1 (h.le _ ((H_eq fr i).le m))⟩

open IsLocalRing in
theorem exists_slot (h : CanSpread t K f) (A : Chart K T) (a : ℤ_[p]ˣ) (i) {ℓ : Fin A.n → ℚ_[p]}
    (hℓ : ∀ s ∈ fr.H i, ∑ j, ℓ j * A.π B (fr.base i) s j = P.logEps s) :
    ∃ (y : _ → Iwasawa ℤ_[p] (Cl K.toSubgroup T) →+* Qp p) (S : Slot f ℓ y), (∀ ξ x, emb (y ξ x) = ev T ℤ_[p] (A.pt a ξ) x) ∧
      S.H = fr.H i ∧ S.typ = fr.typ i ∧ (∀ ξ, S.ch ξ = fr.loc (A.pt a ξ) i) ∧
      ∃ c, ∀ ξ s, P.wt (S.ch ξ) s = P.wt S.μ s + c * P.wt (P.along (A.π B (fr.base i)) ξ) s := by
  classical
  have := zpFinite A.level
  have ho := isOpen_H fr i
  have := P.PadicPeriodWeights.compactSpace ho
  obtain ⟨y, hy, iw⟩ : ∃ y : _ → Iwasawa ℤ_[p] (Cl K.toSubgroup T) →+* Qp p, (∀ ξ x, emb (y ξ x) = ev T ℤ_[p] (A.pt a ξ) x) ∧ ∀ x, P.IsIwasawa (y · x) :=
    A.exists_isIwasawa_ringHom.elim fun y k => ⟨fun ξ => (y ξ).comp (push _ (pw _ a.1)).toRingHom, fun ξ x => (k.1 ξ _).trans (A.ev_push_padicPow ..), fun _ => k.2 _⟩
  have : Finite (ResidueField (Iwasawa ℤ_[p] (Cl K.toSubgroup T))) := .of_injective _ ((PadicInt.residueField (p := p)).injective.comp
    (ResidueField.map (Iwasawa.aug ℤ_[p] (Cl K.toSubgroup T) : Iwasawa ℤ_[p] (Cl K.toSubgroup T) →+* ℤ_[p])).injective)
  obtain ⟨γ, ε, E, hε, yγ, yε⟩ : ∃ γ ε : fr.H i → Iwasawa ℤ_[p] (Cl K.toSubgroup T), Demushkin.Euler γ ε (fr.H i).index ∧
      (∀ g, γ g - ε g ∈ maximalIdeal _) ∧ (∀ ξ g, y ξ (γ g) = fr.loc (A.pt a ξ) i g) ∧ ∀ ξ g, y ξ (ε g) = epsL g.1 := by
    let κ : fr.H i →ₜ* Cl K.toSubgroup T := (toCl _ T).comp ⟨(Subgroup.inclusion inf_le_right).comp (toLoc fr i), (toLoc_cont fr i).subtype_val.subtype_mk _⟩
    have pm := PComplete.mem_maximalIdeal p (Iwasawa ℤ_[p] (Cl K.toSubgroup T))
    refine ⟨_, _, LocEuler.euler_char pm ho ((of ℤ_[p]).comp κ.toMonoidHom) fun j => ?_, fun g => ?_,
      fun ξ g => emb.injective ?_, fun ξ g => emb.injective ((hy ξ _).trans (AlgHom.commutes ..))⟩
    · obtain ⟨U, hU⟩ := adicCont_univChar (Cl K.toSubgroup T) _ (PComplete.mem_maximalIdeal p ℤ_[p]) j
      rw [Iwasawa.maximalIdeal_eq]
      exact (((map_continuous κ).tendsto' 1 1 (map_one _)).eventually_mem U.mem_nhds_one).mono fun g => hU _
    · rw [← sub_sub_sub_cancel_right _ _ 1]
      refine sub_mem (of_sub_one_mem (p := p) _) (Ideal.mem_of_dvd _ ?_ pm)
      simpa [dec, decAt, B.eps_dec] using map_dvd (algebraMap _ (Iwasawa ℤ_[p] (Cl K.toSubgroup T))) (h.mu _ ((H_eq fr i).le g.2))
    · rw [hy, loc_eq]; exact (A.isPt _ _).ev_of A.level _
  obtain ⟨x, r, u, hu, hr, H⟩ := Demushkin.exists_pres_field E hε
  obtain ⟨u, rfl⟩ := Subtype.val_injective.surjective_comp_right u
  have hπ : P.IsHom (fr.H i) (A.π B (fr.base i)) := H_eq fr i ▸ A.isHom_π _
  have hπ' : P.IsHom (fr.H i) (a.1 • A.π B (fr.base i)) := ⟨fun x hx y hy => by simp [hπ.1 x hx y hy], hπ.2.const_smul a.1⟩
  have ch (ξ) : fr.loc (A.pt a 1) i * P.along (a.1 • A.π B (fr.base i)) ξ = fr.loc (A.pt a ξ) i := funext fun s => by
    have e (z : Multiplicative (Fin A.n → ℤ_[p])) : pw _ a.1 z = .ofAdd (a.1 • z.toAdd) := funext fun j =>
      (map_padicPow₂ (a := a.1) (g := z) (Aux.mulHom (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) j) (continuous_apply j))).trans (padicPower_ofAdd _)
    simp [Frame.loc, A.pt_apply, map_padicPow₂ A.q, e]; rfl
  refine ⟨y, ⟨by have := h.seven; omega, iw, _, isExt h i, _, isChar fr (A.pt a 1) i, _, hπ',
    ⟨a.1, PadicInt.norm_units a, fun g hg => by simp [← hℓ g hg, Finset.mul_sum, mul_left_comm]⟩, fr.typ i, (lists fr i h.good h.le).2.ne,
    fun s s' τ o o' m => ?_, _, x, r, u, hu, fun g => ⟨γ g - 1, fun ξ => by rw [ch, map_sub, yγ, map_one]⟩, fun g hg => ?_, fun ξ c => ?_⟩,
    hy, rfl, rfl, ch, algebraMap ℚ_[p] _ a.1, fun ξ s => ?_⟩
  · obtain ⟨d, -, hd⟩ := P.exists_overHom p f
    simpa [Frame.typ, dec, decAt, mul_assoc] using (h.good.mul_mem _ _ (mul_mem (inv_mem (one_mem _))
      (show toAbsoluteGalois p ((dec fr i s)⁻¹ * dec fr i s') ∈ t.k by rw [← map_inv, ← map_mul, dec_mem h, hd]; simp [(hd _ _).1 o, (hd _ _).1 o']))).2 m
  · exact (Ideal.mem_span_range_iff_exists_fun.1 (hr.ge (Ideal.subset_span ⟨⟨g, hg⟩, rfl⟩))).imp fun c e ξ => by
      rw [dotProduct, e, ch, map_sub, yγ, yε]
  · refine Iff.trans ?_ ((H _ (y ξ) (fun c => by rw [← PointsOnArcs.norm_emb, hy]; exact (A.isPt _ _).norm_le A.level c)
      (fun c n => by rw [← PointsOnArcs.norm_emb, hy]; exact (A.isPt _ _).norm_lt A.level n) fun g => c g).trans (and_congr .rfl Subtype.forall))
    simp only [ch, P.DeRhamPeriods₂.mem_cocycles_ofChar_iff, yγ, Subtype.forall, continuousOn_iff_continuous_restrict]; rfl
  refine (P.wt_mul ho (isChar fr _ i) (by simpa using Spread.isChar_along P.DeRhamPeriods₂.char_triv hπ' ξ)).trans (congrArg _ ?_)
  rw [P.wt_along ho hπ, P.wt_along ho hπ', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have co : Continuous fun z : Fin A.n → ℤ_[p] => (z j : ℚ_[p]) := continuous_subtype_val.comp (continuous_apply j)
  replace co := (continuous_algebraMap ℚ_[p] (Qp p)).comp_continuousOn' (co.comp_continuousOn' hπ.2)
  have : P.IsHom (fr.H i) fun g => algebraMap ℚ_[p] (Qp p) (A.π B (fr.base i) g j) := ⟨fun x hx y hy => by simp [hπ.1 x hx y hy], co⟩
  rw [mul_left_comm, ← ((this.hasWt ho s).const_mul _).wtHom_eq]; simp

section
variable {σ Λ : Type} [Fintype σ] [CommRing Λ] {ℓ : σ → ℚ_[p]} {y : Fin fr.n → P.Chars p σ → Λ →+* Qp p} (S : ∀ i, Slot f ℓ (y i))

def chain (v : ∀ i, Fin (S i).m → R) : fr.Vec R := fun i => ∑ k, v i k • .single (decAt B (fr.base i) ((S i).x k)) 1

theorem val_chain (v : ∀ i, Fin (S i).m → R) (i h) : Gal.val (chain S v i) h = v i ⬝ᵥ fun k => h (decAt B (fr.base i) ((S i).x k)) := by
  simp [chain, dotProduct]

open Classical in
def kind (I : Set QPlace) (i : Fin fr.n) : Bool := fr.place i ∈ above p I

variable {ξ : P.Chars p σ} (eH : ∀ i, (S i).H = fr.H i) (et : ∀ i, (S i).typ = fr.typ i) (ec : ∀ i, (S i).ch ξ = fr.loc χ i)
include eH

theorem chain_mem (v : ∀ i, Fin (S i).m → R) (i) : chain S v i ∈ Finsupp.supported R R ((fr.place i).D ⊓ K.toSubgroup : Subgroup _) :=
  sum_mem fun k _ => Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ (toLoc fr i ⟨_, (eH i).le ((S i).x k).2⟩).2)

include et ec

theorem hyp_iff : fr.Hyp I χ ↔ ∀ i, (S i).BranchWeightCondition (kind I i) ξ := by simp only [Slot.BranchWeightCondition, kind, decide_eq_true_eq, et, ec, Frame.Hyp]

theorem mem_sub (w : fr.Hyp I χ) {i h} : h ∈ fr.sub I χ i ↔ h ∈ (S i).U (kind I i) ξ := by
  obtain ⟨z⟩ := P.Roots.nonempty (p := p)
  replace w := (hyp_iff S eH et ec).1 w i
  rw [Frame.sub, ← eH, ← et, ← ec]
  split_ifs with k <;> simp only [kind, k, decide_true, decide_false] at w ⊢
  · exact ⟨fun a => ((S i).mem_true z w).2 ⟨a.1, a.2 z⟩, fun a => ⟨(S i).U_le a, fun z => (((S i).mem_true z w).1 a).2⟩⟩
  · exact SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 (by exact fun c ⟨z, e⟩ => ((S i).U_false z w).ge (Submodule.subset_span e)))
      (((S i).U_false z w).trans_le (Submodule.span_mono (by exact fun c e => ⟨z, e⟩)))) h

theorem bk_chain_of_mem_ann (w : fr.Hyp I χ) (reg : ∀ i, (S i).Reg (kind I i) ξ) {v : ∀ i, _} (hv : ∀ i, v i ∈ ann (𝕌 p) ((S i).vals (kind I i) ξ)) :
    fr.BK I χ (chain S v) :=
  ⟨w, fun i => eH i ▸ ec i ▸ (reg i).1, fun i => by rw [← eH, ← et, ← ec]; simpa only [kind, decide_eq_true_eq] using (reg i).2,
    fun i _ m => chain_mem S eH v i m, fun i h m => (val_chain ..).trans (hv i _ ⟨_, (mem_sub S eH et ec w).1 m, rfl⟩)⟩

variable (W) in
theorem exists_chain_val_eq_of_blochKato (hT : IsLevel K T) (pt : IsPt T χ) {c} (b : fr.BK I χ c) : (∀ i, (S i).Reg (kind I i) ξ) ∧
    ∃ v : ∀ i, _, (∀ i, v i ∈ ann (𝕌 p) ((S i).vals (kind I i) ξ)) ∧ ∀ F : fr.Form T W, fr.IsForm F → val F χ c = val F χ (chain S v) := by
  obtain ⟨v, hv⟩ : ∃ v : ∀ i, Fin (S i).m → 𝕌 p, ∀ i, ∀ h ∈ (S i).Z ξ, Gal.val (c i) (emb ∘ h ∘ Loc.inv fr i) = v i ⬝ᵥ fun k => emb (h ((S i).x k)) := by
    refine ⟨fun i => ∑ g ∈ (c i).support, c i g • (emb ∘ y i ξ ∘ (S i).u (Loc.inv fr i g)), fun i h m => ?_⟩
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨s, e⟩ := toLoc_surj fr i ⟨g, b.mem i g hg⟩
    rw [smul_dotProduct]
    exact congrArg (c i g * ·) ((congrArg emb ((((S i).iff ξ h).1 m).2 (Loc.inv fr i g)
      (by rw [← show (toLoc fr i s).1 = g from congrArg Subtype.val e, inv_toLoc, eH]; exact s.2))).trans (emb.map_dotProduct _ _))
  refine ⟨fun i => ?_, v, fun i => Set.forall_mem_image.2 fun h m => (hv i h ((S i).U_le m)).symm.trans
    (b.kill i _ (by rwa [inv_comp, mem_sub S eH et ec b.hyp])), fun F hF => ?_⟩
  · rw [Slot.Reg, eH, et, ec]; exact ⟨b.ne_eps i, by simpa only [kind, decide_eq_true_eq] using b.gen i⟩
  have := zpFinite hT
  have good : Good fr.base (fun g => (g⁻¹ • B.place 1).D ⊓ K.toSubgroup) (fun i => {e | ∀ h ∈ Z1 fr χ i, Gal.val e (emb ∘ h ∘ Loc.inv fr i) = 0})
      (ev T W χ ∘ F) :=
    ⟨fun x hx i e m z => val_family (b.ne_eps i) ((algebraMap W _).comp (algebraMap ℤ_[p] W)) (ev T W χ).toRingHom emb (PComplete.mem_maximalIdeal p _)
      (fun a => ((ev T W χ).commutes _).trans (Coef.zp a)) (θ := universalChar W K.toSubgroup T) (pt.ev_of hT) (fun _ k => m k) z (fun g => F (Function.update x i g)) (hF.cocycleInEachVariable x hx i),
      fun x hx i j n e => (congrArg (ev T W χ) (hF.alt x hx i j n e)).trans (map_neg ..)⟩
  obtain ⟨L, hL, -⟩ := Gal.exists_multilinear (ev T W χ ∘ F)
  have := L.map_sub_map_piecewise c (chain S v) .univ
  rw [Finset.piecewise_univ, ← hL] at this
  refine sub_eq_zero.1 (this.trans (Finset.sum_eq_zero fun i _ => good.app_null (fun j => ?_) i fun h m => ?_))
  · dsimp only; split_ifs
    exacts [b.mem j, sub_mem (b.mem j) (chain_mem S eH v j), chain_mem S eH v j]
  · rw [if_neg (by simp), if_pos rfl]
    refine (map_sub ..).trans (sub_eq_zero.2 ((hv i h (by rwa [Slot.Z, eH, ec])).trans (.trans ?_ (val_chain S v i _).symm)))
    simp

end

variable (fr) in
theorem main (h : CanSpread t K f) {𝒞 : Z.Coeffs B} (ins : Inside W 𝒞) (wide : Wide t K T) (A : Chart K T) {β : Type} [Finite β] (a : β → ℤ_[p]ˣ) :
    ∃ (𝔽 : Type) (_ : Field 𝔽) (tw : Iwasawa W (Cl K.toSubgroup T) →+* 𝔽) (cc : β → fr.Vec 𝔽),
      (∀ b, a b = 1 → ∀ i, Gal.IsCycle ((MatRep.ofChar (universalChar W K.toSubgroup T)).map tw) (fr.place i).D (cc b i)) ∧
      ∀ I (N : Type) (b : N → β) (F : N → fr.Form T W) (Φ : MvPolynomial N _), (∀ j, fr.IsForm (F j)) →
        letI V ξ := ∀ c : β → _, (∀ b, fr.BK I (A.pt (a b) ξ) (c b)) →
          Φ.eval₂ (ev T W (A.pt 1 ξ)).toRingHom (fun j => val (F j) (A.pt (a (b j)) ξ) (c (b j))) = 0
        letI G := Φ.eval₂ tw (fun j => Gal.app (fun g => tw (push W (pw _ (a (b j)).1) (F j g))) (cc (b j))) = 0
        (G → ∀ ξ, V ξ) ∧ ∀ χ, (∀ b, fr.Hyp I (A.pt (a b) χ)) → (∀ ξ, IsOfFinOrder ξ → V (ξ * χ)) → G := by
  obtain ⟨ℓ, hℓ⟩ := A.exists_log B
  choose y S hy eH et ec _ wt using fun b i => exists_slot (fr := fr) h A (a b) i fun s m => hℓ _ s ((H_eq fr i).le m)
  obtain ⟨Y, hY, tw⟩ := A.exists_tw ins ℓ
  obtain ⟨𝔽, _, tw, x, H⟩ := of_slots (fun j : β × _ => S j.1 j.2) h.AuxiliaryProposition₂ h.seven 𝒞 Y (fun ξ => (ev T W (A.pt 1 ξ)).toRingHom) hY tw
    (fun X x => (A.exists_series x).elim fun c e => by
      convert Spread.ev_mem_hol (X := X) (a := fun m => ev T W (A.pt 1 1) (c m)) ⟨1, fun _ => (A.isPt _ _).norm_le A.level _⟩
      exact ((P.Disc.ev_eq ..).trans (e _)).symm)
    fun j c => ⟨push W (pw _ (a j.1).1) (mapCoeff _ (algebraMap ℤ_[p] W) c), fun ξ => by
      rw [hy, ← (A.isPt _ ξ).eq_ev A.level ⟨(ev T W (A.pt (a j.1) ξ)).toRingHom.comp (mapCoeff _ (algebraMap ℤ_[p] W)),
        fun r => .trans (by simp) (Coef.zp (W := W) r)⟩ fun g => .trans (by simp) ((A.isPt _ ξ).ev_of (W := W) A.level g)]
      exact (A.ev_push_padicPow ..).symm⟩
  have hyp {I} (b ξ) := hyp_iff (I := I) (S b) (eH b) (et b) (ec b · ξ)
  refine ⟨𝔽, inferInstance, tw, fun b => chain (S b) fun i => x (b, i), fun b one i => ⟨fun _ m => chain_mem (S b) (eH b) _ i m, ?_⟩, fun I N b F Φ hF => ?_⟩
  · have w (j : β × _) : (S j.1 j.2).BranchWeightCondition true 1 := fun s => ⟨fun _ _ => ⟨0, by rw [ec, wt_fin (A.pt_fin _ .one)]; simp⟩, by simp⟩
    refine (val_chain ..).trans (.trans ?_ ((H _ 1 w
      (∑ k, X ⟨(b, i), k⟩ * .C (of W (toCl _ T (inK _ (decAt B (fr.base i) ((S b i).x k)))) - 1))).1 fun ξ o _ v hv => .trans ?_
        (hv (b, i) _ ⟨_, (S b i).B_le ((S b i).branchWeightCondition_mul (w (b, i)) o) ⟨1, fun _ _ => rfl⟩, rfl⟩)))
    · simp [dotProduct, Matrix.mulVec]
    · simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, ofChar_eq, ec, one]
      simp [dotProduct, (A.isPt _ _).ev_of A.level]; rfl
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : MvPolynomial (Σ j : β × _, Fin (S j.1 j.2).m) _, ∀ (R : Type) [CommRing R] (φ : _ →+* R) (v : ∀ j : β × _, Fin (S j.1 j.2).m → R),
      Ψ.eval₂ φ (fun j => v j.1 j.2) = Φ.eval₂ φ fun j => Gal.app (fun g => φ (push W (pw _ (a (b j)).1) (F j g))) (chain (S (b j)) fun i => v (b j, i)) := by
    refine ⟨bind₁ (fun j => ∑ k : ∀ i, Fin (S (b j) i).m, (∏ i, X ⟨(b j, i), k i⟩) *
      .C (push W (pw _ (a (b j)).1) (F j fun i => decAt B (fr.base i) ((S (b j) i).x (k i))))) Φ, fun R _ φ v => (eval₂Hom_bind₁ ..).trans ?_⟩
    unfold chain
    simp only [Gal.app_sum, Gal.app_single]; simp
  rw [← hΨ _ tw x]
  refine ⟨fun G ξ c bk => ?_, fun χ w V => (H (fun j => kind I j.2) χ (fun j => (hyp _ _).1 (w _) _) Ψ).1 fun ξ o reg v hv => ?_⟩
  swap
  · refine .trans ?_ (V ξ o _ fun b => bk_chain_of_mem_ann (S b) (eH b) (et b) (ec b · _) ((hyp _ _).2 fun i => (S b i).branchWeightCondition_mul ((hyp _ _).1 (w b) i) o)
      (fun i => reg (b, i)) fun i => hv (b, i))
    rw [hΨ]; simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, A.ev_push_padicPow]; rfl
  choose reg v hv e using fun b => exists_chain_val_eq_of_blochKato W (S b) (eH b) (et b) (ec b · ξ) A.level (A.isPt _ _) (bk b)
  have key := (H (fun j => kind I j.2) ξ (fun j => (hyp j.1 ξ).1 (bk j.1).hyp j.2) Ψ).2 G
  have eq := hΨ _ (ev T W (A.pt 1 ξ)).toRingHom fun j => v j.1 j.2
  refine .trans ?_ (eq.symm.trans (key ?_ (fun j => reg j.1 j.2) (fun j => v j.1 j.2) fun j => hv j.1 j.2))
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, A.ev_push_padicPow, e _ _ (hF _)]; rfl
  have ex (g : Set.range fr.base) : ∃ τ s, P.Over f s τ ∧ ∀ i, fr.base i = g → (s ∈ fr.typ i ↔ kind I i) := by
    obtain ⟨_, i, rfl⟩ := g
    obtain ⟨s, hs⟩ : ∃ s, s ∈ fr.typ i ↔ kind I i := by
      have l := (lists fr i h.good h.le).2
      by_cases k : kind I i
      exacts [l.ne.imp fun _ m => iff_of_true m k, ⟨_, iff_of_false (l.off ⟨i, rfl⟩) k⟩]
    exact (Slot.exists_over f s).imp fun τ o => ⟨s, o, fun j e => by 
      simp only [kind, decide_eq_true_eq] at hs ⊢; simpa only [Frame.typ, Frame.place, e] using hs⟩
  choose ν s o hs using ex
  refine A.irred h.P92 wide (Subtype.val : Set.range fr.base → _) f ?_ ?_ ν fun χ m ψ e j u k => ?_
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ k hk e; exact Subtype.ext (fr.same i j ⟨k, hk, e⟩).symm
  · rintro ⟨_, i, rfl⟩; exact (congrArg (P.IsExt f) (H_eq fr i)).mp (isExt h i)
  rw [← m j u k, wt, wt, e ⟨_, j.2, rfl⟩ u fun c => not_iff_self (k.trans ((hs ⟨_, j.2, rfl⟩ j.2 rfl).symm.trans ?_))]
  rw [← et j.1]; exact ⟨(S _ _).same _ _ _ (o _) c, (S _ _).same _ _ _ c (o _)⟩

variable (fr) in
theorem _root_.ArtinSoluble.C.Mix.CanSpread.spreads (h : CanSpread t K f) {𝒞 : Z.Coeffs B} (ins : Inside W 𝒞) : Spreads W fr := by
  refine ⟨fun T χ₀ wide pt => ?_, fun T a F G F' G' wide f1 f2 f3 f4 fin χ pt _ ψ c d pt' e b1 b2 => ?_⟩ <;>
    obtain ⟨A, hA⟩ := Chart.exists_of_pt wide.level pt
  · have := zpFinite A.level
    obtain ⟨𝔽, _, tw, cc, cy, H⟩ := main fr h ins wide A fun _ : Unit => 1
    refine ⟨𝔽, inferInstance, tw, cc (), cy () rfl, fun I χ br w n F Φ hF => ?_⟩
    specialize H I _ (fun _ => ()) F Φ hF
    simp only [Units.val_one, endo_eq (p := p) (push W (pw (Cl K.toSubgroup T) (1 : ℤ_[p]))) (by simp [padicPow_one₂])] at H
    obtain ⟨χ, rfl⟩ := (hA χ).1 br
    refine ⟨fun G ψ c br _ b => ?_, fun V => H.2 χ (fun _ => w) fun ξ o c b => V _ _ ((hA _).2 ⟨_, rfl⟩) ?_ (b ())⟩
    · obtain ⟨ξ, rfl⟩ := (hA ψ).1 br
      exact H.1 G ξ (fun _ => c) fun _ => b
    · exact PointsOnArcs.fin_iff.2 ((PointsOnArcs.fin_iff.1 o).imp fun n k => ⟨k.1, fun g => show (A.pt 1 (ξ * χ) g / A.pt 1 χ g) ^ n = 1 by simp [A.pt_one, k.2]⟩)
  obtain ⟨ξ, rfl⟩ := (hA χ).1 ⟨pt, fun _ _ => rfl⟩
  obtain rfl : ψ = A.pt a ξ := ContinuousMonoidHom.ext fun g => Units.ext (emb.injective (by
    have := e (of W (toCl _ T g))
    rwa [A.ev_push_padicPow, pt'.ev_of A.level, (A.isPt _ _).ev_of A.level] at this))
  obtain ⟨𝔽, _, tw, cc, -, H⟩ := main fr h ins wide A ![1, a]
  obtain ⟨H1, H2⟩ := H .univ _ ![0, 1, 0, 1] ![F, G, F', G'] (X 0 * X 1 - X 2 * X 3) fun j => by fin_cases j <;> assumption
  simp only [eval₂_sub, eval₂_mul, eval₂_X, sub_eq_zero, mul_one] at H1 H2
  exact H1 (H2 1 (fun b i s => ⟨fun _ _ => ⟨0, by rw [wt_fin (A.pt_fin _ .one)]; simp⟩, fun n => (n (base_mem_above.2 trivial)).elim⟩)
    fun ξ o c b => fin _ (A.isPt _ _) (A.pt_fin _ (o.mul .one)) _ _ _ (A.isPt _ _) (fun _ => (A.ev_push_padicPow ..).symm) (b 0) (b 1)) ξ ![c, d] (Fin.forall_fin_two.2 ⟨b1, b2⟩)

end SpreadingBranches
end ArtinSoluble.C.Mix
