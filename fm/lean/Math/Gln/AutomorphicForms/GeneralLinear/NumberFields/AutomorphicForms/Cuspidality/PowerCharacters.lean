import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CharactersAndSystems
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Exponents

open NumberField Filter RamanujanSelberg Matrix
open Automorphic (IsChar)
open LanglandsGroupTheory.Statement (symmetric exterior)
open GeneralLinearForms.Link.ST (Scalar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Cuspidal.Pow
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ} (ρ : Param Γ n)

theorem sym_one : pw true 1 ρ = trc ρ := funext fun g => by
  rw [trc, trace_eq_sum_roots_charpoly, pw, via, ite_eq_left rfl, symmetric, ← Finset.sum_eq_multiset_sum, Multiset.sum_eq_sum_coe]
  exact (Fintype.sum_equiv Sym.oneEquiv _ _ fun z => by simp).symm

theorem exterior_top {a : Multiset ℂ} (h : a.card = n) : exterior n a = {a.prod} := by
  rw [exterior, ← h, Multiset.powersetCard_self, Multiset.map_singleton]

theorem alt_top (g : Γ) : pw false n ρ g = (ρ g).val.det := by
  obtain ⟨V, l, v, -, e⟩ := uni_diag (ρ g)
  rw [det_eq_prod_roots_charpoly, pw, via, ite_eq_right (by simp), exterior_top (by simp [e, roots_conj v]), Multiset.sum_singleton]
end

variable {K : Type} [Field K] [NumberField K] {M : Model} {φ ψ ξ : M.H K → ℂ} {γ δ : Sys K} {e : Pl K → ℂ} {n : ℕ} {ρ : Param (M.H K) n}

def IsTraceOfSystem (φ : M.H K → ℂ) (γ : Sys K) : Prop := ∃ ψ, M.Tr ψ γ ∧ ⇑ψ = φ

theorem IsTraceOfSystem.mul : IsTraceOfSystem φ γ → IsTraceOfSystem ψ δ → IsTraceOfSystem (φ * ψ) fun v => ten (γ v) (δ v) := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, (s_rules M K).2.2.1.mul _ _ _ _ a b, rfl⟩
theorem IsTraceOfSystem.add : IsTraceOfSystem φ γ → IsTraceOfSystem ψ δ → IsTraceOfSystem (φ + ψ) (γ + δ) := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, CharactersAndSystems.add a b, rfl⟩
theorem IsTraceOfSystem.star : IsTraceOfSystem φ γ → IsTraceOfSystem (star φ) (cj γ) := by
  rintro ⟨_, a, rfl⟩; exact ⟨_, (s_rules M K).2.2.1.star _ _ a, rfl⟩
theorem is_one : IsTraceOfSystem (1 : M.H K → ℂ) (ch 1) := ⟨_, (s_rules M K).2.2.1.one, rfl⟩
theorem IsTraceOfSystem.tw (a : IsTraceOfSystem φ γ) (b : IsTraceOfSystem ξ (ch e)) : IsTraceOfSystem (φ * ξ) (tw γ e) := by
  convert a.mul b using 1
  funext v
  simp [SatakeSystemBackground.tw, ten, ch, Multiset.bind_singleton]
theorem IsTraceOfSystem.pow (b : IsTraceOfSystem ξ (ch e)) (k : ℕ) : IsTraceOfSystem (ξ ^ k) (ch (e ^ k)) := by
  induction k with
  | zero => simpa using is_one
  | succ k i =>
    convert i.tw b using 1
    · exact pow_succ ..
    · funext v; simp [SatakeSystemBackground.tw, ch, pow_succ]
theorem rankOneSystem_eventuallyEq_iff {e' : Pl K → ℂ} : ch e =ᶠ[cofinite] ch e' ↔ e =ᶠ[cofinite] e' := by simp [EventuallyEq, ch]

variable (D : CharacterSystemCorrespondence K M)
include D

theorem IsTraceOfSystem.cu : IsTraceOfSystem φ γ → (IsCuspidalSystem γ ↔ Irred φ) := by rintro ⟨_, a, rfl⟩; exact D.cu _ _ a
theorem IsTraceOfSystem.eq : IsTraceOfSystem φ γ → IsTraceOfSystem ψ δ → (γ =ᶠ[cofinite] δ ↔ φ = ψ) := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; rw [← (D.eq _ _ _ _ a b).1, DFunLike.coe_fn_eq]

theorem of_char (h : IsChar 1 ξ) : ∃ e, IsTraceOfSystem ξ (ch e) ∧ IsCuspidalSystem (ch e) := (D.line.1 ⟨ξ, h.continuous⟩ h).imp fun _ a => ⟨⟨_, a.1, rfl⟩, a.2⟩
theorem exists_isChar_one_of_isCuspidalSystem (h : IsCuspidalSystem (ch e)) : ∃ ξ : M.H K → ℂ, IsTraceOfSystem ξ (ch e) ∧ IsChar 1 ξ := have ⟨ξ, a, b⟩ := D.line.2 e h; ⟨ξ, ⟨_, a, rfl⟩, b⟩

theorem IsTraceOfSystem.selfTw (a : IsTraceOfSystem φ γ) : SelfTw γ ↔ Twists φ := by
  have key (ξ : M.H K → ℂ) (e) (b : IsTraceOfSystem ξ (ch e)) : ¬ e =ᶠ[cofinite] 1 ∧ SatakeSystemBackground.tw γ e =ᶠ[cofinite] γ ↔ ξ ≠ 1 ∧ φ * ξ = φ := by
    rw [← rankOneSystem_eventuallyEq_iff, b.eq D is_one, (a.tw b).eq D a]
  exact ⟨fun ⟨e, c, h⟩ => have ⟨ξ, b, x⟩ := exists_isChar_one_of_isCuspidalSystem D c; ⟨ξ, x, (key ξ e b).1 h⟩, fun ⟨ξ, x, h⟩ => have ⟨e, b, c⟩ := of_char D x; ⟨e, c, (key ξ e b).2 h⟩⟩

theorem IsTraceOfSystem.isAdjointLiftCuspidal_iff_irred (m : CuspidalMembershipRules K) (a : IsTraceOfSystem φ γ) : IsAdjointLiftCuspidal γ ↔ Irred (φ * Star.star φ - 1) := by
  refine ⟨fun ⟨α, c, h⟩ => ?_, fun h => ?_⟩
  · obtain ⟨ψ, t⟩ := (M.aut K α).1 ((m.cu α).1.1 c).1
    have b : IsTraceOfSystem ψ α := ⟨_, t, rfl⟩
    rw [((a.mul a.star).eq D (is_one.add b)).1 h, add_sub_cancel_left]
    exact (b.cu D).1 c
  · obtain ⟨ψ, α, t⟩ := CharactersAndSystems.sys h.1
    have b : IsTraceOfSystem _ α := ⟨ψ, t⟩
    exact ⟨α, (b.cu D).2 h, ((a.mul a.star).eq D (is_one.add b)).2 (by simp)⟩

theorem is_via (c : CharacterProperties (M.H K)) (h : HasEig (M.Fr K) ρ γ) {Φ} (f : LanglandsGroupTheory.Forms.IsFunctor Φ) : IsTraceOfSystem (via Φ ρ) fun v => Φ (γ v) := by
  obtain ⟨m, σ, e⟩ := c.functor n ρ Φ f
  convert (D.eig m σ _).1 (h.mono fun v a u f => (e u).trans (congrArg Φ (a u f))) using 1
  rw [IsTraceOfSystem, show trc σ = via Φ ρ from funext fun g => by rw [trc, trace_eq_sum_roots_charpoly, e, via]]

theorem detIs (c : CharacterProperties (M.H K)) (h : HasEig (M.Fr K) ρ γ) (b : IsTraceOfSystem ξ (ch e)) (k : ℕ) : DetIs γ e k ↔ DetEq ρ ξ k := by
  obtain ⟨φ, t, x⟩ := (D.eig n ρ γ).1 h
  refine Iff.trans ?_ (((is_via D c h (LanglandsGroupTheory.Forms.isFunctor_exterior n)).eq D (b.pow k)).trans (funext_iff.trans (forall_congr' fun g => by rw [← alt_top]; rfl)))
  exact eventually_congr ((CharactersAndSystems.card t ((ModelCorollaries.Statement.isChar_mat ρ).of_eq rfl fun g => (congrFun x g).symm)).mono fun v a => by simp [exterior_top a, ch])

omit D
variable (P : RealPlace M) (K) in
def u (x : M.Z) (ζ : ℂ) : M.H K := ⟨x⁻¹ * P.ι (eW ζ) * x, by simpa using FiniteCoverTheory.Join.conj_mem (M.isOpen K) (P.ι.comp FiniteCoverTheory.toWeil) x⁻¹ (expUnit₃ ζ)⟩
variable {P : RealPlace M}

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

theorem u_roots {l} (a : IsTraceOfSystem (trc ρ) γ) (h : HasIsobaricInfinitesimalCharacter₂ γ l) (x : M.Z) (ζ : ℂ) : (ρ (u K P x ζ)).val.charpoly.roots = (l (P.b K x)).map (ex · ζ) := Rules.ps_inj fun j => by
  obtain ⟨φ, t, e⟩ := a
  have := P.named K φ γ l t h x (j * ζ)
  rw [Automorphic.Curve.extend, dite_eq_left (show _ * _ * x ∈ _ from (u K P x _).2), e] at this
  rw [FunctorialLifts₂.ps, uni_pow, ← map_pow, ← u_pow]
  refine this.trans ?_
  simp [tx, FunctorialLifts₂.ps, s_ex.pow]

variable (P) in
include P in
theorem moves {l} (a : IsTraceOfSystem (trc ρ) γ) (h : HasIsobaricInfinitesimalCharacter₂ γ l) (s : IsNonscalarInfinitesimalCharacter l) : Moves ρ := by
  obtain ⟨τ, z, hz, w, hw, ne⟩ := s
  obtain ⟨⟨x⟩, rfl⟩ := (P.b K).surjective τ
  obtain ⟨ζ, ne⟩ := Function.ne_iff.1 (s_ex.inj.ne ne)
  refine ⟨fun t => u K P x (t * ζ), (u_cont x).comp (by fun_prop), fun s t => by simp only [← u_add, Complex.ofReal_add, add_mul], fun s => ne ?_⟩
  rw [Link.ST.scalar_iff_roots, u_roots a h] at s
  simpa using s _ (Multiset.mem_map_of_mem _ hz) _ (Multiset.mem_map_of_mem _ hw)

theorem finite {l} (x : Extra M P) (a : IsTraceOfSystem (trc ρ) γ) (h : HasIsobaricInfinitesimalCharacter₂ γ l) (s : ¬ IsNonscalarInfinitesimalCharacter l) : ∃ Δ : Subgroup _, Δ.FiniteIndex ∧ ∀ g ∈ Δ, Scalar (ρ g).val := by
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

end GeneralLinearForms.Cuspidal.Pow
