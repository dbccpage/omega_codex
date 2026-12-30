import Gln.GaussianModel.ArthurParameters.Trace.Limit.Frame
import Gln.GaussianModel.ArthurParameters.Trace.Limit.ArcFromLimit

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArthurParameters.Limit
open Cartan Chevalley Word Function IsLocalRing RamanujanBound Variety Cut.Jet
open Cut (Chart Sec sec toSec van)
open scoped MatrixGroups LaurentSeries
variable {ι n k K R : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CommRing R]
  [Algebra k R] {C : Cartan ι} {G : Chevalley C n} {w w' : List C.Node} {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {Z : Variety k}
  [Z.Projective] [Z.Integral] [IsDomain Z.A] [Fact (ringChar k).Prime]

namespace Pair
variable (P : Pair k G w w') (ψ : Chart Z P.F.cone) (ψ' : Chart Z P.F'.cone)

structure Overlap (N : ℕ) : Prop where
  meets {s : Gal k} : G.last w' (P.F'.gal s) ∈ G.I (loop k) → ψ'.pt (P.F'.model.coords s).pt ∈ ψ.core → Same G 1 (P.back s 0)
  agree {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra k R] {s m : Gal R} {h ρ} {e : Z.A →ₐ[k] R} : P.Placed s m h → Near ρ h →
    Matches ψ' (evalAt P.F'.model s) e → Matches ψ (Ideal.Quotient.mk (.span {ρ ^ N}) ∘ evalAt P.F.model m) (Ideal.Quotient.mk _ ∘ e)

structure _root_.ArthurParameters.Limit.Precise (F : G.ConeData w k) (N : ℕ) : Prop where
  two : 2 ≤ N
  radius : IsRadius (action F.cone) (F.q * N)
  wt (l) : F.cone.π l ≠ 0 → F.cone.wt l ≤ F.q * N

namespace Overlap
variable {P ψ ψ'} {N : ℕ} (O : P.Overlap ψ ψ' N) (pr : Precise P.F N) {S : Set Z.Point} (site : IsSite ψ S) {τ : V} (ne : τ.1 ≠ 0) (zero : residue V τ = 0)
  {u : Kˣ} (hu : τ.1 ^ P.F.q = u) {s a' : Gal V} (core : G.last w' (P.F'.gal s) ∈ G.I (loop V)) {a : Gal K} (sp : P.Spliced (s.map V.subtype) a)
  (fl : ∀ j ≤ (w ++ w).length, Same G (turn G P.F.ξ u (along V.subtype (G.chamber (w ++ w) a' j))) (G.chamber (w ++ w) a j)) {v : Sec Z →ₐ[k] K}
  {e : Z.A →ₐ[k] V} (he : Z.irr.map e = ⊤) (mat : Matches ψ' (evalAt P.F'.model s) e) {χ : AddChar Z.G K} (hv : ∀ s : Z.Form, e s.val = χ s.deg * v (toSec Z s.val))
include O pr site ne zero hu core sp fl he mat hv

theorem forward {p} (b : G.Birkhoff (G.last (w ++ w) a') p) : ∃ y : Gal V,
    (∀ j ≤ w.length, Same G (along (residue V) (G.chamber w (P.F.gal y) j)) (along (residue V) (G.chamber (w ++ w) a' (w.length + j)))) ∧
      ∃ z : P.F.cone.Sec →+* _, (∀ a, z (P.F.cone.toSec a) = residue V (evalAt P.F.model y a)) ∧ Converges ψ τ.1 v V z := by
  obtain ⟨h, near, eq⟩ := near_minus P.F.contracts V.subtype_injective (τ := τ ^ P.F.q) hu b.1 one_pos
  rw [pow_one] at near eq
  obtain ⟨l, small, -, frob⟩ := limit_frobenius P.F.contracts V.subtype_injective (τ := τ ^ P.F.q) hu b (σ := P.σ) (σ' := P.σ) rfl P.lt (P.σ_apply _)
    ((((fl _ le_rfl).map _).trans sp.over).trans (fl _ (by simp)).symm)
  obtain ⟨m, pl⟩ := P.exists_placed (h := h) core ⟨minus_of_along V.subtype_injective (eq ▸ turn_minus (G.map_mem_negativeUnipotentIwahori _ b.1) u), Same.of_map V.subtype_injective <| by
    rw [eq, show along V.subtype _ = _ from P.along_out (IsScalarTower.toAlgHom k V K) s _]; exact (((Same.map b.2 _).turn u).trans (fl _ le_rfl)).trans sp.last⟩
  obtain ⟨y, c, flows, turns⟩ := exists_same_turn_chamber P.F m ne hu
  have same (j) (le : j ≤ w.length) : Same G (along (residue V) (G.chamber w (P.F.gal y) j)) (along (residue V) (G.chamber (w ++ w) a' (w.length + j))) := by
    have : Same G (along V.subtype _) _ := (sp.placed (f := IsScalarTower.toAlgHom k V K) pl le).trans (fl _ (by simpa)).symm
    rw [map_mul, show along V.subtype (along P.σ h) = along P.σ (along V.subtype h) from rfl, eq, ← frob] at this
    simpa only [map_mul, small.eq_one (f := residue V) (by simp [zero, P.F.q_ne_zero, (Nat.sub_pos_of_lt P.lt).ne']), one_mul] using
      (Same.of_map (g := l * G.chamber w (P.F.gal y) j) V.subtype_injective (by
        simpa only [map_mul, turn_turn, inv_mul_cancel, turn_one] using (((turns j le).mul _).trans this).turn (ξ := P.F.ξ) u⁻¹)).map (residue V)
  refine ⟨y, same, converges (T := P.F.cone) (fun _ _ _ _ => exists_lift P.F.model) (ringChar k) site.smooth (mul_ne_zero P.F.q_ne_zero (by linarith [pr.two])) pr.radius ne zero (relevant_evalAt P.F.model m)
    (relevant_evalAt P.F.model y) he ((isUnit_map_iff (residue V) _).1 ?_) flows (pow_mul τ _ N ▸ O.agree pl near mat) hv⟩
  refine cast (congrArg IsUnit (eval_map P.F.model (IsScalarTower.toAlgHom k V (ResidueField V)) y _)) (P.F.isUnit_θ.2 ⟨_, (b.map (residue V)).1, ?_⟩)
  rw [← Twist.map_gal, last, ← along_chamber]; exact (Same.map b.2 _).trans (by simpa only [last, List.length_append] using! (same _ le_rfl).symm)

theorem converse (sub : ψ'.core ⊆ S) {y} (o : Centred ψ τ.1 v V y) : ∃ p, G.Birkhoff (G.last (w ++ w) a') p := by
  let π := IsScalarTower.toAlgHom k V (ResidueField V)
  have origin : Same G 1 (along (residue V) (P.out s P.ℓ)) := by
    obtain ⟨m, eq⟩ := Matches.pt (ψ := ψ') (l := P.F'.model.coords (s.map (π : V →+* _))) (e := fibre he π) (funext (eval_map P.F'.model π s) ▸ mat.map (residue V))
    have mem := site.mem_core ne o he hv zero (sub ⟨_, m, eq⟩)
    have le := P.len' ▸ P.F'.len_le
    have := (spread (k := k) (G := G) (P.F'.gal (s.map (π : V →+* ResidueField V))) le le (fun {R} _ _ _ => (P.base R)⁻¹) (by simp) fun _ => .refl _).2 fun m' l => by
      obtain ⟨t, rfl⟩ := P.F'.gal_surjective (K := k) m'
      rw [Trace.pt, ← P.F'.map_pt, ← P.F'.map_pt] at l
      obtain ⟨x, l, e⟩ := Variety.Map.exists_ge (Y := P.F'.cone.B) P.F'.map l
      obtain rfl := P.F'.map_bijective.1 e
      simpa [back] using (O.meets (P.F'.mem_core.1 (mem_zeros_of_le m l)) (ψ.isUpperSet_core (eq.ge.trans (ψ'.pt_mono m l)) mem)).mul (P.base k)⁻¹
    refine .of_map (P.F'.frob (R := ResidueField V)).injective ?_
    rw [show along (residue V) _ = _ from P.along_out π s _, out, map_mul, ← chamber_gal _ _ P.len'.ge]; simpa using this.mul (P.base _)
  obtain ⟨h, b⟩ := P.exists_frame core origin
  have one : along (residue V) h = 1 := (b.map (residue V)).unique ⟨one_mem _, origin⟩
  obtain ⟨m, pl⟩ := P.exists_placed core b
  obtain ⟨ρ, all, small, near⟩ := pl.exists_near one
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' pr.two
  have sup := site.mem_sup ne o he hv (relevant_evalAt P.F.model m) (Ideal.span_singleton_ne_top (mt (isUnit_pow_iff (by omega)).1 small)) (O.agree pl near mat)
  have dvd : τ ^ P.F.q ∣ ρ := by
    obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 <| (all (J := .span {τ ^ P.F.q, ρ ^ (N + 2)})).2 fun l => (Ideal.span_insert ..).ge <|
      sup_le_sup_right (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow τ (P.F.cone.unit_le_wt l))) _ (sup l)
    exact ((residue_ne_zero_iff_isUnit (1 - b * ρ ^ (N + 1))).1 (by simp [(residue_eq_zero_iff ρ).2 small])).dvd_mul_right.1 ⟨a, by linear_combination -e⟩
  replace sup (l) : τ ^ P.F.cone.wt l ∣ evalAt P.F.model m (P.F.cone.π l) := (eq_or_ne (P.F.cone.π l) 0).elim (by simp +contextual) fun nz => Ideal.mem_span_singleton.1 <|
    sup_le le_rfl (Ideal.span_singleton_le_span_singleton.2 ((pow_dvd_pow τ (pr.wt l nz)).trans (pow_mul τ _ _ ▸ pow_dvd_pow_of_dvd dvd _))) (sup l)
  obtain ⟨h', mem, eq⟩ := pl.exists_minus one ne hu sup
  refine ⟨h', mem, Same.of_map V.subtype_injective ?_⟩
  have := Same.map b.2 V.subtype
  rw [show along V.subtype (P.out s _) = P.out (s.map V.subtype) _ from P.along_out (IsScalarTower.toAlgHom k V K) s _] at this
  simpa only [eq, turn_turn, inv_mul_cancel, turn_one] using (this.trans ((fl _ le_rfl).trans sp.last).symm).turn (ξ := P.F.ξ) u⁻¹

end Overlap
end Pair
end ArthurParameters.Limit
