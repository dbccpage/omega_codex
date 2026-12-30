import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Main

open NumberField Filter RamanujanSelberg
open Automorphic (IsChar)
open LanglandsGroupTheory.Statement (symmetric exterior)
open GeneralLinearForms.Link.ST (Scalar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.GoodField₂.Powers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Cuspidal
open GeneralLinearForms.Cuspidal.Pow (sym_one exterior_top alt_top rankOneSystem_eventuallyEq_iff)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

section
variable {K : Type} [Field K] [NumberField K] {M : GoodFieldModel.Model} {φ ψ : C(M.H K, ℂ)} {γ δ : Sys K}

theorem dim {f : Form K} (h : HasSatakeSystem f γ) (t : M.Tr φ γ) : IsChar f.n φ := by
  simpa [RealIsobaricSum.rank] using ((GoodFieldModel.s_rules M K).2.2.1.dim φ γ ⟨1, fun _ => f, 0⟩ t ⟨fun _ => rfl, h.mono fun v a => ⟨fun _ => γ v, fun _ => a, by simp⟩⟩).1

theorem aut (g : Good K) (γ : Sys K) : IsWeaklyAutomorphic γ ↔ ∃ φ, M.Tr φ γ := (and_iff_left (.inl g)).symm.trans (M.aut K γ)

theorem add (g : Good K) (a : M.Tr φ γ) (b : M.Tr ψ δ) : M.Tr (φ + ψ) (γ + δ) :=
  ⟨a.1.elim fun _ x => b.1.elim fun _ y => ⟨_, x.add y⟩, (a.2.1.and b.2.1).mono fun v h u f j => by
    rw [ContinuousMap.add_apply, h.1 u f, h.2 u f, Pi.add_apply, FunctorialLifts₂.ps_add], .inl g⟩

theorem zero (g : Good K) : M.Tr (K := K) 0 0 :=
  ⟨⟨0, 1, continuous_const, fun _ => one_mem _, fun _ => by simp⟩, .of_forall fun _ _ _ _ => by simp [FunctorialLifts₂.ps], .inl g⟩

theorem card {d : ℕ} (t : M.Tr φ γ) (h : IsChar d φ) : ∀ᶠ v in cofinite, (γ v).card = d := by
  filter_upwards [t.2.1, M.ex K] with v a ⟨u, f⟩
  have := a u f 0
  rw [pow_zero, h.map_one] at this
  simpa [FunctorialLifts₂.ps] using this.symm

theorem sys (g : Good K) {φ : M.H K → ℂ} (h : Eff φ) : ∃ (ψ : C(M.H K, ℂ)) (γ : Sys K), M.Tr ψ γ ∧ ⇑ψ = φ :=
  have ⟨d, h⟩ := h
  have ⟨γ, t⟩ := M.sys K ⟨φ, h.continuous⟩ d h (.inl g)
  ⟨_, γ, t, rfl⟩

theorem dict {P} (x : Extra M P) (g : Good K) (m : CuspidalMembershipRules K) : GoodFieldCharacterCorrespondence K M := by
  have T := (GoodFieldModel.s_rules M K).2.2.1
  have c := s_char (M.H K)
  have eq (φ ψ) (γ δ : Sys K) (a : M.Tr φ γ) (b : M.Tr ψ δ) : φ = ψ ↔ γ =ᶠ[cofinite] δ := by
    refine ⟨fun e => (T.congr _ _ _ a).1 (e ▸ b), fun e => ?_⟩
    obtain ⟨⟨d, hd⟩, a, -⟩ := (T.congr _ _ _ a).2 e
    obtain ⟨⟨d', hd'⟩, b, -⟩ := b
    exact DFunLike.coe_injective (x.dense K _ _ _ _ hd hd' ((a.and b).mono fun v h u f => by simpa using (h.1 u f 1).trans (h.2 u f 1).symm))
  have ne (φ) (γ : Sys K) (t : M.Tr φ γ) (h : IsCuspidalSystem γ) : ⇑φ ≠ 0 := fun e => by
    obtain ⟨f, h⟩ := h
    have := (dim h t).map_one
    rw [e] at this
    exact f.2.ne' (Nat.cast_eq_zero.1 this.symm)
  have mem (φ) (γ : Sys K) (t : M.Tr φ γ) (h : ⇑φ ≠ 0) : ∃ α, Member α γ := by
    obtain ⟨s, -, e, h'⟩ := m.split γ ((aut g γ).2 ⟨φ, t⟩)
    rcases s.empty_or_exists_mem with rfl | ⟨α, a⟩
    · exact absurd (by rw [(eq _ _ _ _ t (zero g)).2 e.symm]; rfl) h
    · exact ⟨α, (h' α).2 ⟨α, a, .rfl⟩⟩
  have cu (φ) (γ : Sys K) (t : M.Tr φ γ) : IsCuspidalSystem γ ↔ Irred ⇑φ := by
    rw [c.atom φ t.1]
    refine ⟨fun h => ⟨ne φ γ t h, fun ψ a b => or_iff_not_imp_left.2 fun z => ?_⟩, fun ⟨z, h⟩ => ?_⟩
    · obtain ⟨ψ, α, ta, rfl⟩ := sys g a
      obtain ⟨χ, ε, te, e⟩ := sys g b
      obtain rfl : φ = ψ + χ := DFunLike.coe_injective (by simp [e])
      have e := (eq _ _ _ _ t (add g ta te)).1 rfl
      obtain ⟨β, cb, ε', w, e'⟩ := mem ψ α ta z
      obtain ⟨χ', te'⟩ := (aut (M := M) g ε').1 w
      have e2 : γ =ᶠ[cofinite] β + (ε' + ε) := by
        filter_upwards [e, e'] with v a b
        simp only [Pi.add_apply] at a b ⊢
        rw [a, b, add_assoc]
      obtain ⟨n, -, -, p, q⟩ := m.pair β γ ((m.cu β).1.1 cb).1 ((m.cu γ).1.1 h).1
      have := p.2 ⟨β, ⟨cb, 0, (aut g 0).2 ⟨0, zero (M := M) g⟩, by simp⟩, cb, _, (aut g _).2 ⟨_, add g te' te⟩, e2⟩
      rw [q cb h] at this
      have e3 : β =ᶠ[cofinite] γ := by by_contra n; simp [n] at this
      rw [(eq _ _ _ _ te (zero g)).2, add_zero]
      filter_upwards [e2, e3] with v a b
      rw [← b] at a
      have : ε' v + ε v = 0 := by simpa using a
      simpa using (add_eq_zero.1 this).2
    · obtain ⟨α, ca, ε, w, e⟩ := mem φ γ t z
      obtain ⟨ψ, ta⟩ := (aut (M := M) g α).1 ((m.cu α).1.1 ca).1
      obtain ⟨χ, te⟩ := (aut (M := M) g ε).1 w
      have e' := (eq _ _ _ _ t (add g ta te)).2 e
      exact CharactersAndSystems.isCuspidalSystem_of_eventuallyEq ca ((eq _ _ _ _ ta t).1 (DFunLike.coe_injective ((h ψ ta.1 (by simpa [e', Eff] using te.1)).resolve_left (ne ψ α ta ca))))
  refine ⟨fun φ ψ γ δ a b => ⟨eq _ _ _ _ a b, add g a b⟩, cu, fun n ρ γ => ⟨fun h => ⟨⟨trc ρ, (ModelCorollaries.Statement.isChar_mat ρ).continuous⟩, ⟨⟨n, ModelCorollaries.Statement.isChar_mat ρ⟩,
    h.mono fun v h u f j => ?_, .inl g⟩, rfl⟩, fun ⟨φ, t, e⟩ => t.2.1.mono fun v h u f => Rules.ps_inj fun j => ?_⟩, fun ξ h => ?_, fun e h => ?_⟩
  · rw [← h u f, FunctorialLifts₂.ps, uni_pow, ← map_pow]; rfl
  · rw [← h u f, FunctorialLifts₂.ps, uni_pow, ← map_pow, e]; rfl
  · obtain ⟨γ, t⟩ := M.sys K ξ 1 h (.inl g)
    have t' : M.Tr ξ (ch fun v => (γ v).sum) := (T.congr _ _ _ t).2 <| (card t h).mono fun v a => by
      obtain ⟨z, e⟩ := Multiset.card_eq_one.1 a
      simp [ch, e]
    refine ⟨_, t', (cu _ _ t').2 ⟨⟨1, h⟩, Unit, Finset.univ, 1, 1, by simp, fun x y => ?_⟩⟩
    simp [Complex.mul_conj', h.norm_eq]
  · obtain ⟨ξ, t⟩ := (aut (M := M) g _).1 ((m.cu _).1.1 h).1
    obtain ⟨d, hd⟩ := t.1
    obtain ⟨v, -, a⟩ := ((s_deg (dirichletMeanRulesImplication_holds s_chr) K).inf.and_eventually (card t hd)).exists
    exact ⟨ξ, t, (show 1 = d by simpa [ch] using a) ▸ hd⟩
end

open Matrix
variable {K : Type} [Field K] [NumberField K] {M : GoodFieldModel.Model} {φ ψ ξ : M.H K → ℂ} {γ δ : Sys K} {e : Pl K → ℂ} {n : ℕ} {ρ : Param (M.H K) n}

def IsTraceOfSystemGoodField (φ : M.H K → ℂ) (γ : Sys K) : Prop := ∃ ψ, M.Tr ψ γ ∧ ⇑ψ = φ

theorem IsTraceOfSystemGoodField.mul : IsTraceOfSystemGoodField φ γ → IsTraceOfSystemGoodField ψ δ → IsTraceOfSystemGoodField (φ * ψ) fun v => ten (γ v) (δ v) := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, (GoodFieldModel.s_rules M K).2.2.1.mul _ _ _ _ a b, rfl⟩
theorem IsTraceOfSystemGoodField.add (g : Good K) : IsTraceOfSystemGoodField φ γ → IsTraceOfSystemGoodField ψ δ → IsTraceOfSystemGoodField (φ + ψ) (γ + δ) := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, Powers.add g a b, rfl⟩
theorem IsTraceOfSystemGoodField.star : IsTraceOfSystemGoodField φ γ → IsTraceOfSystemGoodField (star φ) (cj γ) := by
  rintro ⟨_, a, rfl⟩; exact ⟨_, (GoodFieldModel.s_rules M K).2.2.1.star _ _ a, rfl⟩
theorem is_one : IsTraceOfSystemGoodField (1 : M.H K → ℂ) (ch 1) := ⟨_, (GoodFieldModel.s_rules M K).2.2.1.one, rfl⟩
theorem IsTraceOfSystemGoodField.tw (a : IsTraceOfSystemGoodField φ γ) (b : IsTraceOfSystemGoodField ξ (ch e)) : IsTraceOfSystemGoodField (φ * ξ) (tw γ e) := by
  convert a.mul b using 1
  funext v
  simp [SatakeSystemBackground.tw, ten, ch, Multiset.bind_singleton]
theorem IsTraceOfSystemGoodField.pow (b : IsTraceOfSystemGoodField ξ (ch e)) (k : ℕ) : IsTraceOfSystemGoodField (ξ ^ k) (ch (e ^ k)) := by
  induction k with
  | zero => simpa using is_one
  | succ k i =>
    convert i.tw b using 1
    · exact pow_succ ..
    · funext v; simp [SatakeSystemBackground.tw, ch, pow_succ]

variable (D : GoodFieldCharacterCorrespondence K M)
include D

theorem IsTraceOfSystemGoodField.cu : IsTraceOfSystemGoodField φ γ → (IsCuspidalSystem γ ↔ Irred φ) := by rintro ⟨_, a, rfl⟩; exact D.cu _ _ a
theorem IsTraceOfSystemGoodField.eq : IsTraceOfSystemGoodField φ γ → IsTraceOfSystemGoodField ψ δ → (γ =ᶠ[cofinite] δ ↔ φ = ψ) := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; rw [← (D.eq _ _ _ _ a b).1, DFunLike.coe_fn_eq]

theorem of_char (h : IsChar 1 ξ) : ∃ e, IsTraceOfSystemGoodField ξ (ch e) ∧ IsCuspidalSystem (ch e) := (D.line.1 ⟨ξ, h.continuous⟩ h).imp fun _ a => ⟨⟨_, a.1, rfl⟩, a.2⟩
theorem exists_isChar_trace_of_cuspidal (h : IsCuspidalSystem (ch e)) : ∃ ξ : M.H K → ℂ, IsTraceOfSystemGoodField ξ (ch e) ∧ IsChar 1 ξ := have ⟨ξ, a, b⟩ := D.line.2 e h; ⟨ξ, ⟨_, a, rfl⟩, b⟩

theorem IsTraceOfSystemGoodField.selfTw (a : IsTraceOfSystemGoodField φ γ) : SelfTw γ ↔ Twists φ := by
  have key (ξ : M.H K → ℂ) (e) (b : IsTraceOfSystemGoodField ξ (ch e)) : ¬ e =ᶠ[cofinite] 1 ∧ SatakeSystemBackground.tw γ e =ᶠ[cofinite] γ ↔ ξ ≠ 1 ∧ φ * ξ = φ := by
    rw [← rankOneSystem_eventuallyEq_iff, b.eq D is_one, (a.tw b).eq D a]
  exact ⟨fun ⟨e, c, h⟩ => have ⟨ξ, b, x⟩ := exists_isChar_trace_of_cuspidal D c; ⟨ξ, x, (key ξ e b).1 h⟩, fun ⟨ξ, x, h⟩ => have ⟨e, b, c⟩ := of_char D x; ⟨e, c, (key ξ e b).2 h⟩⟩

theorem IsTraceOfSystemGoodField.isAdjointLiftCuspidal_iff_irred₂ (g : Good K) (m : CuspidalMembershipRules K) (a : IsTraceOfSystemGoodField φ γ) : IsAdjointLiftCuspidal γ ↔ Irred (φ * Star.star φ - 1) := by
  refine ⟨fun ⟨α, c, h⟩ => ?_, fun h => ?_⟩
  · obtain ⟨ψ, t⟩ := (aut (M := M) g α).1 ((m.cu α).1.1 c).1
    have b : IsTraceOfSystemGoodField ψ α := ⟨_, t, rfl⟩
    rw [((a.mul a.star).eq D (is_one.add g b)).1 h, add_sub_cancel_left]
    exact (b.cu D).1 c
  · obtain ⟨ψ, α, t⟩ := sys g h.1
    have b : IsTraceOfSystemGoodField _ α := ⟨ψ, t⟩
    exact ⟨α, (b.cu D).2 h, ((a.mul a.star).eq D (is_one.add g b)).2 (by simp)⟩

theorem is_via (c : CharacterProperties (M.H K)) (h : HasEig (M.Fr K) ρ γ) {Φ} (f : LanglandsGroupTheory.Forms.IsFunctor Φ) : IsTraceOfSystemGoodField (via Φ ρ) fun v => Φ (γ v) := by
  obtain ⟨m, σ, e⟩ := c.functor n ρ Φ f
  convert (D.eig m σ _).1 (h.mono fun v a u f => (e u).trans (congrArg Φ (a u f))) using 1
  rw [IsTraceOfSystemGoodField, show trc σ = via Φ ρ from funext fun g => by rw [trc, trace_eq_sum_roots_charpoly, e, via]]

theorem detIs (c : CharacterProperties (M.H K)) (h : HasEig (M.Fr K) ρ γ) (b : IsTraceOfSystemGoodField ξ (ch e)) (k : ℕ) : DetIs γ e k ↔ DetEq ρ ξ k := by
  obtain ⟨φ, t, x⟩ := (D.eig n ρ γ).1 h
  refine Iff.trans ?_ (((is_via D c h (LanglandsGroupTheory.Forms.isFunctor_exterior n)).eq D (b.pow k)).trans (funext_iff.trans (forall_congr' fun g => by rw [← alt_top]; rfl)))
  exact eventually_congr ((card t ((ModelCorollaries.Statement.isChar_mat ρ).of_eq rfl fun g => (congrFun x g).symm)).mono fun v a => by simp [exterior_top a, ch])

omit D
variable (P : GoodFieldModel.RealPlace M) (K) in
def u (x : M.Z) (ζ : ℂ) : M.H K := ⟨x⁻¹ * P.ι (eW ζ) * x, by simpa using FiniteCoverTheory.Join.conj_mem (M.isOpen K) (P.ι.comp FiniteCoverTheory.toWeil) x⁻¹ (expUnit₃ ζ)⟩
variable {P : GoodFieldModel.RealPlace M}

theorem u_add (x : M.Z) (s t : ℂ) : u K P x (s + t) = u K P x s * u K P x t := Subtype.ext <| by
  have : expUnit₃ (s + t) = expUnit₃ s * expUnit₃ t := Units.ext (Complex.exp_add s t)
  simp [u, eW, this, mul_assoc]
theorem u_pow (x : M.Z) (s : ℂ) (j : ℕ) : u K P x (j * s) = u K P x s ^ j := by
  induction j with
  | zero => simpa using u_add (K := K) (P := P) x 0 0
  | succ j i => rw [pow_succ, ← i, ← u_add]; congr 1; push_cast; ring
theorem u_cont (x : M.Z) : Continuous (u K P x) := by
  have : Continuous expUnit₃ := Units.continuous_iff.2 ⟨Complex.continuous_exp, Complex.continuous_exp.inv₀ Complex.exp_ne_zero⟩
  exact Continuous.subtype_mk (by unfold eW; fun_prop) _

theorem u_roots {l} (a : IsTraceOfSystemGoodField (trc ρ) γ) (h : HasIsobaricInfinitesimalCharacter₂ γ l) (x : M.Z) (ζ : ℂ) : (ρ (u K P x ζ)).val.charpoly.roots = (l (P.b K x)).map (ex · ζ) := Rules.ps_inj fun j => by
  obtain ⟨φ, t, e⟩ := a
  have := P.named K φ γ l t h x (j * ζ)
  rw [Automorphic.Curve.extend, dite_eq_left (show _ * _ * x ∈ _ from (u K P x _).2), e] at this
  rw [FunctorialLifts₂.ps, uni_pow, ← map_pow, ← u_pow]
  refine this.trans ?_
  simp [tx, FunctorialLifts₂.ps, s_ex.pow]

variable (P) in
include P in
theorem moves {l} (a : IsTraceOfSystemGoodField (trc ρ) γ) (h : HasIsobaricInfinitesimalCharacter₂ γ l) (s : IsNonscalarInfinitesimalCharacter l) : Moves ρ := by
  obtain ⟨τ, z, hz, w, hw, ne⟩ := s
  obtain ⟨⟨x⟩, rfl⟩ := (P.b K).surjective τ
  obtain ⟨ζ, ne⟩ := Function.ne_iff.1 (s_ex.inj.ne ne)
  refine ⟨fun t => u K P x (t * ζ), (u_cont x).comp (by fun_prop), fun s t => by simp only [← u_add, Complex.ofReal_add, add_mul], fun s => ne ?_⟩
  rw [Link.ST.scalar_iff_roots, u_roots a h] at s
  simpa using s _ (Multiset.mem_map_of_mem _ hz) _ (Multiset.mem_map_of_mem _ hw)

theorem finite {l} (x : Extra M P) (a : IsTraceOfSystemGoodField (trc ρ) γ) (h : HasIsobaricInfinitesimalCharacter₂ γ l) (s : ¬ IsNonscalarInfinitesimalCharacter l) : ∃ Δ : Subgroup _, Δ.FiniteIndex ∧ ∀ g ∈ Δ, Scalar (ρ g).val := by
  obtain ⟨σ, e⟩ := Link.ST.exists_rep (Link.ST.isChar_traceNormSq ρ)
  have := x.finite K _ σ fun y ζ v hv => Link.ST.eq_one_of_trace _ <| by
    obtain rfl : v = u K P y ζ := Subtype.ext hv
    rw [e, (Link.ST.scalar_iff_traceNormSq_eq _).1, Nat.cast_mul, sq]
    rw [Link.ST.scalar_iff_roots, u_roots a h]
    simp only [Multiset.forall_mem_map_iff]
    intro z hz w hw
    rw [show z = w by by_contra ne; exact s ⟨_, z, hz, w, hw, ne⟩]
  have : Finite σ.toMonoidHom.range := this
  refine ⟨σ.toMonoidHom.ker, inferInstance, fun g (hg : σ g = 1) => (Link.ST.scalar_iff_traceNormSq_eq _).2 ?_⟩
  rw [← e, hg]
  simp [sq]

end GeneralLinearForms.MainStatements₂.GoodField₂.Powers
