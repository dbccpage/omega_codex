import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.FamilyPoles
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DualExponential
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.KatoFormula
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.TatePairingCycle
open PadicHodge
namespace ArtinSoluble.C
open P
open scoped P.DeRhamPeriods₂

variable {p : ℕ} [Fact p.Prime] (z : Roots p) {H : Subgroup (Γ p)} {χ χ' : Γ p → (Qp p)ˣ} {s g : Γ p} {j : ℕ}
  {h h' c c' : Γ p → Qp p} {Ω Ω' : ℂ_[p]} {ι σ : Type} [Fintype ι] [Fintype σ] {π : Γ p → σ → ℤ_[p]}
  (hp : p ≠ 2) (hH : IsOpen (H : Set (Γ p)))
include hp hH

theorem pair_exp {K : LimitField p} {w : Place p} (hw : w ∈ pPlaces p) (e : LocalPair.LG K w ≃ₜ* H)
    (he : ∀ g, (epsL (e g : Γ p) : Qp p) = algebraMap ℚ_[p] _ (ArtinSoluble.eps p g : ℤ_[p])) (s : Γ p) :
    ∃ u : ℤ_[p]ˣ, ∀ χ c Ω, P.IsChar H χ → IsExpAt z H (epsL / χ) s c Ω → ∀ h ∈ P.Z1 H (P.ofChar χ),
      ((u.1 • LocalPair.pair ℤ_[p] (fun g (_ : Unit) => c (e g)) fun g _ => h (e g) : Qp p) : ℂ_[p]) / Ω =
        expStar z χ s h := by
  let E : DeRhamPeriods₂.Chart H := ⟨hH, K, w, e, he⟩
  refine (E.pair_exp z hp s).imp fun u k χ c Ω hχ X h hh => ?_
  obtain ⟨_, _, -, Q⟩ := (DeRhamPeriods₂.isExpAt_iff z).1 X
  have m := DeRhamPeriods₂.cup_mem hH hχ (Q.ex.z1 hH (DeRhamPeriods₂.char_div PadicPeriodWeights.isChar_eps hχ)) hh
  rw [k χ c Ω hχ X h hh, E.inv_eq m, (E.isC2_of_mem_two m).localInvariantCoeff_eq_inv, Algebra.smul_def, LocalPair.pair]
  simp only [dotProduct, Fintype.sum_unique, Pi.sub_apply, mul_comm (c _), map_mul e]; rfl

variable (hχ : P.IsChar H χ)
include hχ

theorem exists_isExpAt (hw : P.wt χ s = j + 1) : ∃ c Ω, IsExpAt z H χ s c Ω :=
  let ⟨_, c, _, Q⟩ := DeRhamPeriods₂.exists_pole (s := s) (n := -(j + 1)) hH hχ (by omega) (by simp [hw])
  ⟨c, Q.isExpAt z hH hχ⟩

theorem IsExpAt.mem (e : IsExpAt z H χ s c Ω) : c ∈ P.Z1 H (P.ofChar χ) :=
  let ⟨_, _, _, Q⟩ := (DeRhamPeriods₂.isExpAt_iff z).1 e
  Q.ex.z1 hH hχ

theorem IsExpAt.iff (e : IsExpAt z H χ s c Ω) :
    IsExpAt z H χ s c' Ω' ↔ ∃ a : Qp p, a ≠ 0 ∧ Ω' = a * Ω ∧ c' - a • c ∈ P.B1 H (P.ofChar χ) := by
  rw [DeRhamPeriods₂.isExpAt_iff] at e ⊢
  obtain ⟨k, b, w, Q⟩ := e
  refine ⟨fun ⟨k', b', w', Q'⟩ => ?_, fun ⟨a, n, e, h⟩ => ⟨k, (Q.change n h).imp fun _ R => ⟨w, by rw [e, mul_div_assoc]; exact R⟩⟩⟩
  obtain rfl : k = k' := Nat.cast_injective (w.symm.trans w')
  obtain ⟨a, e, h⟩ := Q.unique hH hχ Q'
  exact ⟨a, ne_zero_of_map (left_ne_zero_of_mul (e.symm.trans_ne Q'.ne)),
    (div_left_inj' (pow_ne_zero k (DeRhamPeriods₂.omC_ne_zero z))).1 (e.trans (mul_div_assoc' ..)), h⟩

theorem IsExpAt.mul (e : IsExpAt z H χ s c Ω) (hg : g ∈ H) : IsExpAt z H χ (s * g) ((χ g : Qp p) • c) Ω :=
  let ⟨k, _, w, Q⟩ := (DeRhamPeriods₂.isExpAt_iff z).1 e
  (DeRhamPeriods₂.isExpAt_iff z).2 ⟨k, _, (hχ.wt_mul_right hH hg).trans w, Q.mul hg⟩

theorem IsExpAt.expStar (e : IsExpAt z H χ s c Ω) (hw : P.wt χ g = -j) : expStar z χ g c = 0 :=
  let ⟨_, _, _, Q⟩ := (DeRhamPeriods₂.isExpAt_iff z).1 e
  (DeRhamPeriods₂.star_eq_zero z hH hχ hw (Q.ex.z1 hH hχ)).2 ⟨_, Q.ex.germ hH g⟩

theorem exp_independent {s : ι → Γ p} (hs : ∀ i j, (s i)⁻¹ * s j ∈ H → i = j) (hx : ¬ Exceptional H χ s)
    {c : ι → Γ p → Qp p} {Ω : ι → ℂ_[p]} (e : ∀ i, IsExpAt z H χ (s i) (c i) (Ω i)) {a : ι → Qp p}
    (ha : ∑ i, a i • c i ∈ P.B1 H (P.ofChar χ)) : a = 0 := by
  choose k b _ Q using fun i => (DeRhamPeriods₂.isExpAt_iff z).1 (e i)
  exact by_contra fun n => hx (DeRhamPeriods₂.poles_independent hH hχ hs Q ha n)

theorem expStar_independent {s : ι → Γ p} (hs : ∀ i j, (s i)⁻¹ * s j ∈ H → i = j) (hx : ¬ Exceptional H (epsL / χ) s)
    (hw : ∀ i, ∃ j : ℕ, P.wt χ (s i) = -j) (i : ι) :
    ∃ h ∈ P.Z1 H (P.ofChar χ), ∀ k, expStar z χ (s k) h = 0 ↔ k ≠ i := by
  classical
  have d := DeRhamPeriods₂.char_div PadicPeriodWeights.isChar_eps hχ
  obtain ⟨E⟩ := DeRhamPeriods₂.nonempty_chart hH
  choose j hw using hw
  choose c Ω X using fun k => exists_isExpAt (s := s k) (j := j k) z hp hH d (by rw [DeRhamPeriods₂.wt_epsL_div hH hχ, hw]; ring)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Γ p → Qp p) →ₗ[Qp p] ι → Qp p, ∀ h k, E.inv (DeRhamPeriods₂.cupRight h (c k)) = Φ h k :=
    ⟨.pi fun k => E.inv ∘ₗ .pi fun a => .pi fun b => (.proj (a * b) - .proj a : (Γ p → Qp p) →ₗ[Qp p] Qp p).smulRight (c k a), fun _ _ => rfl⟩
  obtain ⟨h, hh, e⟩ : (fun k => if i = k then 1 else 0) ∈ (P.Z1 H (P.ofChar χ)).map Φ :=
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun f hf =>
      congrFun (exp_independent z hp hH d hs hx X (a := fun i => f fun k => if i = k then 1 else 0) <|
        E.dual hχ (sum_mem fun k _ => Submodule.smul_mem _ _ ((X k).mem z hp hH d)) fun h hh =>
          Eq.trans (by rw [f.pi_apply_eq_sum_univ (Φ h)]; simp [hΦ, mul_comm]) ((Submodule.mem_dualAnnihilator f).1 hf _ ⟨h, hh, rfl⟩)) i
  refine ⟨h, hh, fun k => ?_⟩
  obtain ⟨u, R⟩ := E.pair_exp z hp (s k)
  obtain ⟨_, _, -, Q⟩ := (DeRhamPeriods₂.isExpAt_iff z).1 (X k)
  rw [R _ _ _ hχ (X k) h hh, div_eq_iff (left_ne_zero_of_mul Q.ne), zero_mul, map_eq_zero, (u.isUnit.map _).mul_right_eq_zero, hΦ, e, ne_comm]; simp

theorem eqOn_of_bePeriod (hχ' : P.IsChar H χ') (e : P.wt χ = P.wt χ') (b : HasBePeriod H (P.ofChar χ))
    (b' : HasBePeriod H (P.ofChar χ')) : Set.EqOn χ χ' H := DeRhamPeriods₂.eqOn_of_le hH hχ hχ' (fun s => ⟨0, by simp [e]⟩) b b'

theorem not_bePeriod (hw : P.wt χ = 0) : ¬ HasBePeriod H (P.ofChar (epsL / χ)) := fun b => by
  have w : ∀ s : Γ p, P.wt 1 s = 0 := fun s => wt_of_finOrder hH (by simp)
  have := wt_congr (s := 1) hH <| DeRhamPeriods₂.eqOn_of_le hH (DeRhamPeriods₂.char_div PadicPeriodWeights.isChar_eps hχ) DeRhamPeriods₂.char_triv (fun s => ⟨1, by simp [DeRhamPeriods₂.wt_epsL_div hH hχ, hw, w]⟩) b
    (DeRhamPeriods₂.hasBePeriod_iff_exists_isBeCoboundary.2 ⟨1, fun e => by simpa using congrArg (DeRhamPeriods₂.cp 1) e, one_mem _, by simp⟩)
  simp [DeRhamPeriods₂.wt_epsL_div hH hχ, hw, w] at this

theorem imExp_iff {f : ℕ} (f0 : 0 < f) (hf : P.IsExt f H) {τ : ZMod f} (hw : ∀ s, P.Over f s τ → ∃ j : ℕ, P.wt χ s = j + 1) :
    ImExp H (P.ofChar χ) (P.idem p f τ) h ↔
      h ∈ Submodule.span (Qp p) {c | ∃ s Ω, P.Over f s τ ∧ IsExpAt z H χ s c Ω} := by
  rw [DeRhamPeriods₂.im_iff_ex f0]
  refine ⟨fun ⟨b, e, o⟩ => e.mem_of_poles hH hχ (fun d hd => ?_) fun s n _ _ c _ Q =>
    Submodule.subset_span ⟨s, (Q.isExpAt z hH hχ).imp fun _ X => ⟨not_not.1 (mt (o s) n), X⟩⟩, fun m => ?_⟩
  · have := NeZero.of_pos f0
    obtain ⟨D, sur, k⟩ := exists_overHom p f
    obtain ⟨s, o⟩ := (sur (.ofAdd τ)).imp fun s => (k s τ).2
    obtain ⟨c, Ω, X⟩ := exists_isExpAt z hp hH hχ (hw s o).choose_spec
    rw [← add_sub_cancel_right d c]
    exact sub_mem (Submodule.subset_span ⟨s, _, o, (X.iff z hp hH hχ).2 ⟨1, one_ne_zero, rfl, by simpa⟩⟩) (Submodule.subset_span ⟨s, Ω, o, X⟩)
  induction m using Submodule.span_induction with
  | mem c X =>
    obtain ⟨s, Ω, o, X⟩ := X
    obtain ⟨_, b, -, Q⟩ := (DeRhamPeriods₂.isExpAt_iff z).1 X
    exact ⟨b, Q.ex, fun t n => Q.only t fun m => n (by simpa using (DeRhamPeriods₂.over_mul (hf.2 _ m)).2 o)⟩
  | zero => exact ⟨0, ⟨zero_mem _, by simp⟩, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨a, e, h⟩, b, e', k⟩ := And.intro a b
    exact ⟨_, e.add e', fun s n => by rw [map_add]; exact add_mem (h s n) (k s n)⟩
  | smul r _ _ a =>
    obtain ⟨a, e, h⟩ := a
    exact ⟨_, e.smul r, fun s n => by rw [DeRhamPeriods₂.component_smul]; exact DeRhamPeriods₂.fil_smul r (h s n)⟩

theorem holOn_exp (hπ : P.IsHom H π) (γ : ι → H) {a : ι → Chars p σ → Qp p} (ha : ∀ i, IsIwasawa (a i))
    (cyc : ∀ ξ, ∑ i, a i ξ * ((χ * along π ξ) (γ i) - 1) = 0) :
    ∃ y : Chars p σ → ℂ_[p], HolOn {ξ | P.wt (χ * along π ξ) s = j + 1} y ∧
      ∀ ξ c Ω, IsExpAt z H (χ * along π ξ) s c Ω → y ξ = (∑ i, a i ξ * c (γ i) : Qp p) / Ω := by
  have : ∀ ξ, ∃ y : ℂ_[p], ∀ c Ω, IsExpAt z H (χ * along π ξ) s c Ω → y = toPadicComplex₂ (∑ i, a i ξ * c (γ i)) / Ω := fun ξ => by
    by_cases ex : ∃ c Ω, IsExpAt z H (χ * along π ξ) s c Ω
    swap; exact ⟨0, fun c Ω e => (ex ⟨c, Ω, e⟩).elim⟩
    obtain ⟨c, Ω, e⟩ := ex
    refine ⟨toPadicComplex₂ (∑ i, a i ξ * c (γ i)) / Ω, fun c' Ω' e' => ?_⟩
    obtain ⟨r, r0, rfl, u, b⟩ := (e.iff z hp hH (DeRhamPeriods₂.HolExp.char_mul hχ (DeRhamPeriods₂.HolExp.char_along hπ ξ))).1 e'
    rw [← mul_div_mul_left _ Ω ((map_ne_zero toPadicComplex₂).2 r0), ← map_mul, ← add_zero (r * _), ← mul_zero u, ← cyc ξ, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg (toPadicComplex₂ · / _) (Finset.sum_congr rfl fun i _ => ?_)
    have b : c' (γ i) - r * c (γ i) = (χ * along π ξ) (γ i) * u - u := b _ (γ i).2
    linear_combination -a i ξ * b
  choose y hy using this
  refine ⟨y, DeRhamPeriods₂.HolExp.holOn_of_inner fun η h res => ?_, hy⟩
  obtain ⟨f, m, e⟩ := DeRhamPeriods₂.HolExp.exists_poles hH hχ hπ h s j
  refine ⟨_, DeRhamPeriods₂.HolExp.bd_mul (DeRhamPeriods₂.HolExp.bd_sum (s := .univ) fun i => DeRhamPeriods₂.HolExp.bd_mul (res _ (DeRhamPeriods₂.HolExp.holOn_of_isIwasawa (ha i))) (m (γ i)))
    (DeRhamPeriods₂.HolExp.bd_const (DeRhamPeriods₂.omC z ^ (j + 1))⁻¹), fun ξ w => ?_⟩
  obtain ⟨b, c, Ω, Q, v⟩ := e ξ w
  rw [hy _ c (Ω * DeRhamPeriods₂.omC z ^ (j + 1)) ((DeRhamPeriods₂.isExpAt_iff z).2 ⟨j + 1, b, Eq.trans w (Nat.cast_succ j).symm,
    by rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ (DeRhamPeriods₂.omC_ne_zero z))]⟩), ← div_div, div_eq_mul_inv]
  simp only [map_sum, map_mul, Finset.sum_div, mul_div_assoc, v _ (γ _).2]

theorem holOn_expStar (hπ : P.IsHom H π) {c : Chars p σ → Γ p → Qp p} (hc : IsFamily H π (P.ofChar χ) c) :
    HolOn {ξ | P.wt (χ * along π ξ) s = -j} fun ξ => expStar z (χ * along π ξ) s (c ξ) := by
  obtain ⟨E⟩ := DeRhamPeriods₂.nonempty_chart hH
  obtain ⟨u, pair⟩ := E.pair_exp z hp s
  obtain ⟨n, γ, a, iw, e⟩ := TatePairingIwasawaCycle.exists_cycle E hχ hπ hc u
  have ch := fun ξ => DeRhamPeriods₂.char_mul hχ (TatePairingIwasawaCycle.char_along hπ ξ)
  obtain ⟨y, hol, val⟩ := holOn_exp (s := s) (j := j) z hp hH (DeRhamPeriods₂.char_div PadicPeriodWeights.isChar_eps hχ) (TatePairingIwasawaCycle.hom_neg hπ) γ iw fun ξ => by
    obtain ⟨m, h⟩ := TatePairingIwasawaCycle.cobd_pair E (ch ξ) (TatePairingIwasawaCycle.family_mem hc ξ)
    rw [TatePairingIwasawaCycle.cyclotomic_div_mul_along_neg, e ξ _ m, h, mul_zero]
  refine fun r r0 r1 => (hol r r0 r1).imp fun b h => ⟨h.1, fun ξ (w : _ = _) l => ?_⟩
  simp only [TatePairingIwasawaCycle.cyclotomic_div_mul_along_neg] at h val
  have w : P.wt (epsL / (χ * along π ξ)) s = j + 1 := by rw [DeRhamPeriods₂.wt_epsL_div hH (ch ξ), w]; ring
  have dag := DeRhamPeriods₂.char_div PadicPeriodWeights.isChar_eps (ch ξ)
  obtain ⟨k, Ω, x⟩ := exists_isExpAt z hp hH dag w
  rw [← h.2 ξ w l, val ξ k Ω x, e ξ k (x.mem z hp hH dag)]
  exact pair _ k Ω (ch ξ) x _ (TatePairingIwasawaCycle.family_mem hc ξ)

end ArtinSoluble.C
