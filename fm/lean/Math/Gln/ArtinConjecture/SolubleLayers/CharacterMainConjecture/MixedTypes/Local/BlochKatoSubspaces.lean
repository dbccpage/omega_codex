import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local.LinearAlgebra
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Exponential
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DualExponential
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.KummerPeriod
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscCharacters
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights

noncomputable section
namespace ArtinSoluble.C.Mix.Loc
open PadicHodge (Qp Γ epsL)
variable {p : ℕ} [Fact p.Prime] {z : P.Roots p} (z' : P.Roots p) {H : Subgroup (Γ p)} {μ : Γ p → (Qp p)ˣ} {Φ : Set (Γ p)}
  {J : Type} [Fintype J] {s : J → Γ p}

theorem lead_indep {k x Ω} (h : C.ExponentialPeriods.Lead z k x Ω) (n : Ω ≠ 0) : ∃ Ω', C.ExponentialPeriods.Lead z' k x Ω' ∧ Ω' ≠ 0 := by
  obtain ⟨u, e⟩ := (Rec.Kummer.mu_associated z).trans (Rec.Kummer.mu_associated z').symm
  obtain ⟨y, h, rfl⟩ := h
  refine ⟨_, ⟨u.1 ^ k * y, ?_, map_mul _ _ _⟩, mul_ne_zero ((u.isUnit.pow k).map _).ne_zero n⟩
  simp only [map_mul, map_pow, ← h, C.ExponentialPeriods.mu, ← e]; ring

theorem exp_indep {s c Ω} (h : IsExpAt z H μ s c Ω) : ∃ Ω', IsExpAt z' H μ s c Ω' := by
  obtain ⟨k, n, a, b, h1, h2, h3, l, ne, r⟩ := h
  exact (lead_indep z' l ne).imp fun _ l => ⟨k, n, a, b, h1, h2, h3, l.1, l.2, r⟩

theorem star_indep {s j c} (h : IsExpStar z μ s j c 0) : IsExpStar z' μ s j c 0 := by
  obtain ⟨x, u, Ω, a, l, ne, e, r⟩ := h
  obtain ⟨Ω', l, ne⟩ := lead_indep z' l ne
  exact ⟨x, u, Ω', a, l, ne, by rwa [zero_mul] at e ⊢, by simpa only [C.ExponentialPeriods.Lead, pow_zero] using r⟩

theorem ofChar_eq (g x) : P.ofChar μ g x = μ g * x := rfl

theorem B1_le (hμ : P.IsChar H μ) : P.B1 H (P.ofChar μ) ≤ P.Z1 H (P.ofChar μ) := fun c ⟨u, e⟩ =>
  ⟨fun a ha b hb => by simp only [e _ ha, e _ hb, e _ (mul_mem ha hb), ofChar_eq, hμ.1 a ha b hb, Units.val_mul]; ring,
    fun φ => (IsModuleTopology.continuous_of_linearMap φ).comp_continuousOn
      (((hμ.2.mul continuousOn_const).sub continuousOn_const).congr e)⟩

theorem mem_B1 {h : Γ p → Qp p} (e : ∀ g ∈ H, h g = 0) : h ∈ P.B1 H (P.ofChar μ) := ⟨0, by simpa⟩

variable (H Φ s) in
structure Lists : Prop where
  isOpen : IsOpen (H : Set (Γ p))
  ne : Φ.Nonempty
  stable : ∀ t, ∀ h ∈ H, t * h ∈ Φ ↔ t ∈ Φ
  off : ∀ j, s j ∉ Φ
  inj : ∀ i j, (s i)⁻¹ * s j ∈ H → i = j
  surj : ∀ t ∉ Φ, ∃ j, ∃ h ∈ H, t = s j * h

omit [Fintype J] in
theorem exceptional_subtype_val (m : ∀ j, s j ∈ Φ) (h : Exceptional H μ s) : Exceptional H μ (Subtype.val : Φ → _) :=
  ⟨h.1, fun t k => h.2 t fun j => k ⟨_, m j⟩⟩

variable (l : Lists H Φ s) (hp : p ≠ 2) (hμ : P.IsChar H μ)
include l hp hμ

theorem Lists.cut_ker (w : ∀ t ∉ Φ, ∃ j : ℕ, P.wt μ t = -j) (gen : ¬ Exceptional H (epsL / μ) (Subtype.val : ↥Φᶜ → _)) {S}
    (hS : S = {h ∈ P.Z1 H (P.ofChar μ) | ∀ z, ∀ t ∉ Φ, expStar z μ t h = 0}) : Cut J (P.Z1 H (P.ofChar μ)) S ∧ ↑(P.B1 H (P.ofChar μ)) ⊆ S := by
  classical
  obtain ⟨z⟩ := P.Disc.nonempty_roots (p := p)
  choose k hk using fun j => w _ (l.off j)
  choose Λ Ω ne b e using fun j => expStar_linear z hp l.isOpen hμ (hk j)
  have z0 : ∀ j, ∀ h ∈ P.Z1 H (P.ofChar μ), expStar z μ (s j) h = 0 ↔ Λ j h = 0 := fun j h m => by
    rw [e j h m, div_eq_zero_iff, or_iff_left (ne j)]; exact map_eq_zero (algebraMap (Qp p) ℂ_[p])
  have key : ∀ h, h ∈ S ↔ h ∈ P.Z1 H (P.ofChar μ) ∧ LinearMap.pi Λ h = 0 := fun h => by
    rw [hS]
    refine and_congr_right fun m => ⟨fun a => funext fun j => (z0 j h m).1 (a z _ (l.off j)), fun a z' t n => ?_⟩
    obtain ⟨j, g, hg, rfl⟩ := l.surj t n
    rw [expStar_mul z' hp l.isOpen hμ (hk j) m hg, (isExpStar_iff z' hp l.isOpen hμ (hk j) m).1
      (star_indep z' ((isExpStar_iff z hp l.isOpen hμ (hk j) m).2 ((z0 j h m).2 (congrFun a j)))), zero_div]
  refine ⟨⟨_, fun a => ?_, key⟩, fun h m => (key h).2 ⟨B1_le hμ m, funext fun j => b j h m⟩⟩
  choose y m hy using expStar_independent z hp l.isOpen hμ l.inj (mt (exceptional_subtype_val (Φ := Φᶜ) l.off) gen) fun j => ⟨_, hk j⟩
  simp only [z0 _ _ (m _)] at hy
  refine ⟨∑ i, (a i / Λ i (y i)) • y i, sum_mem fun i _ => Submodule.smul_mem _ _ (m i), funext fun j => ?_⟩
  rw [LinearMap.pi_apply, map_sum, Fintype.sum_eq_single j fun i n => by simp [(hy i j).2 n.symm], map_smul]
  exact div_mul_cancel₀ _ fun a => (hy j j).1 a rfl

set_option maxHeartbeats 600000 in
theorem Lists.cut_im (w : ∀ t ∈ Φ, ∃ j : ℕ, P.wt μ t = j + 1) (gen : ¬ Exceptional H μ (Subtype.val : Φ → _))
    (eu : Cut (Fin (1 + H.index)) (P.Z1 H (P.ofChar μ)) {h | ∀ g ∈ H, h g = 0}) {S}
    (hS : S = Submodule.span (Qp p) {h | ∃ z Ω, ∃ t ∈ Φ, IsExpAt z H μ t h Ω}) : Cut J (P.Z1 H (P.ofChar μ)) S ∧ P.B1 H (P.ofChar μ) ≤ S := by
  classical
  obtain ⟨z⟩ := P.Disc.nonempty_roots (p := p)
  have o := l.isOpen
  have := H.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (Γ p ⧸ H)
  have out : ∀ t : Γ p, (t : Γ p ⧸ H).out ∈ Φ ↔ t ∈ Φ := fun t => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H t; rw [e, l.stable t h h.2]
  let E := {q : Γ p ⧸ H // q.out ∈ Φ}
  choose c Ω e using fun q : E => exists_isExpAt z hp o hμ (w _ q.2).choose_spec
  obtain ⟨t₀, m₀⟩ := l.ne
  have inS : ∀ {q : E} {c Ω}, IsExpAt z H μ q.1.out c Ω → c ∈ S := fun {q _ _} e => hS ▸ Submodule.subset_span ⟨z, _, _, q.2, e⟩
  have le : P.B1 H (P.ofChar μ) ≤ S := fun b m =>
    let q : E := ⟨t₀, (out _).2 m₀⟩
    (S.add_mem_iff_left (inS (e q))).1 (inS (((e q).iff z hp o hμ).2 ⟨1, one_ne_zero, rfl, by rwa [one_smul, add_sub_cancel_right]⟩))
  have cob : ∀ a : Qp p, (a • fun g => (μ g : Qp p) - 1) ∈ P.B1 H (P.ofChar μ) := fun a => ⟨a, fun g _ => by simp [ofChar_eq]; ring⟩
  obtain ⟨X, hX⟩ : ∃ X : (Option E → Qp p) →ₗ[Qp p] Γ p → Qp p, ∀ a, X a = (a none • fun g => (μ g : Qp p) - 1) + ∑ q, a (some q) • c q :=
    ⟨Fintype.linearCombination _ (·.elim (fun g => μ g - 1) c), fun a => Fintype.sum_option _⟩
  obtain ⟨N, hN⟩ : ∃ N : Submodule (Qp p) (Γ p → Qp p), ∀ {h}, h ∈ N ↔ ∀ g ∈ H, h g = 0 := ⟨.pi H fun _ => ⊥, .rfl⟩
  have eq : S = N ⊔ LinearMap.range X := by
    refine le_antisymm (hS.trans_le (Submodule.span_le.2 ?_)) (sup_le (fun h a => le (mem_B1 (hN.1 a))) ?_)
    · rintro h ⟨_, _, t, m, k⟩
      obtain ⟨_, k⟩ := exp_indep z k
      obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul H t
      obtain ⟨q, hq⟩ : ∃ q : E, q.1.out = t * g := ⟨⟨t, (out t).2 m⟩, hg⟩
      obtain ⟨a, -, -, u, b⟩ := ((e q).iff z hp o hμ).1 (hq ▸ k.mul z hp o hμ g.2)
      refine (Submodule.smul_mem_iff _ (μ g).ne_zero).1 (Submodule.mem_sup.2
        ⟨_, hN.2 fun x m => ?_, _, ⟨(·.elim u (Pi.single q a)), rfl⟩, sub_add_cancel _ _⟩)
      have := b x m
      simp [hX, ofChar_eq, Pi.single_apply, ite_apply] at this ⊢
      rw [Fintype.sum_eq_single q fun _ n => if_neg n, if_pos rfl]
      linear_combination this
    · rintro _ ⟨a, rfl⟩; rw [hX]; exact add_mem (le (cob _)) (sum_mem fun q _ => S.smul_mem _ (inS (e q)))
  rw [and_iff_left le, eq]
  refine Cut.sup (n := 1 + H.index) (by convert eu; exact Set.ext fun _ => hN) X (fun a => ?_) (fun a m => ?_) ?_
  · rw [hX]; exact add_mem (B1_le hμ (cob _)) (sum_mem fun q _ => Submodule.smul_mem _ _ ((e q).mem z hp o hμ))
  · rw [hX, hN] at m
    have a0 : ∀ q, a (some q) = 0 := congrFun (exp_independent z hp o hμ (s := fun q : E => q.1.out)
      (fun i j h => Subtype.ext (by simpa using QuotientGroup.eq.2 h)) (mt (exceptional_subtype_val fun q : E => q.2) gen) e
      ((Submodule.add_mem_iff_right _ (cob _)).1 (mem_B1 m)))
    refine funext (Option.forall.2 ⟨by_contra fun n : a none ≠ 0 => ?_, a0⟩)
    obtain ⟨j, hj⟩ := w t₀ m₀
    refine Nat.cast_add_one_ne_zero j (hj.symm.trans (P.wt_of_finOrder o fun g hg => ?_))
    rw [show μ g = 1 by simpa [a0, n, sub_eq_zero] using m g hg]; exact .one
  · have : Fintype.card J = Fintype.card {q : Γ p ⧸ H // q.out ∉ Φ} := Fintype.card_of_bijective
      (f := fun j => ⟨s j, (out _).not.2 (l.off j)⟩) ⟨fun i j h => l.inj i j (QuotientGroup.eq.1 (congrArg Subtype.val h)), fun q =>
        (l.surj _ q.2).imp fun j ⟨h, m, e⟩ => Subtype.ext (by rw [← QuotientGroup.out_eq' q.1, e, QuotientGroup.mk_mul_of_mem _ m])⟩
    rw [this, H.index_eq_card, Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sumCompl fun q : Γ p ⧸ H => q.out ∈ Φ),
      Fintype.card_sum, Fintype.card_option, add_comm _ 1, add_assoc]

end ArtinSoluble.C.Mix.Loc
