import Gln.GaussianModel.FormsAsCovers.Cover.Model.InscribedPolytopes
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.PairSymmetries

namespace FormsAsCovers.Cover.Model
open FormsAsCovers.Graph FormsAsCovers.Period Grand Grand.Place Grand.Limit Filter Topology
open Over (Wide val extra)
open Limit.Build (HasOrder maj size)
open _root_.FormsAsCovers.Graph.Measure (orders)
open Chow (of)
variable {n m d : ℕ} [HasField n] {Y : Numbers (Wide n) m} {Q : Val (Wide n) → ℝ} {S : Set (Pair n × (ℕ → ℝ))}

structure Carries {P : Type} [Meets d P] (x : P → Pair n × (ℕ → ℝ)) (Y : Numbers (Wide n) m) (Q : Val (Wide n) → ℝ) (S : Set (Pair n × (ℕ → ℝ))) : Prop
    extends Over.Realises x Y S where
  injective : Function.Injective x
  size {H : P → ℝ} : IsConvex H → ∃ K, ∀ {D N}, Below Y d Q D N → 0 ≤ N → deg (cl (fun p => D (val (x p))) * cl H ^ d) ≤ N * K
  major : ∃ φ, IsMajorant Y d Q φ ∧ (∀ p u, HasSum (fun i => |val (x p) (φ i)|) u → weak p ≤ u) ∧
    ∀ q ∈ S, val q ≠ 0 → (Summable fun i => |val q (φ i)|) → q ∈ Set.range x
  convex_iff (u : P → ℝ) : IsConvex u ↔ Inscribed.IsLimit (val <| x ·) majorant weak u ∧ ∃ M, ∀ p, |u p| ≤ M * majorant p
  symmetry : ∃ K : ℕ, ∀ {R γ γ'} {f : Pair n → Pair n}, Stretches R γ → Stretches R γ' → Set.MapsTo (Prod.map f id) S S →
    (∀ p φ, (f p).chain.val φ = p.chain.val (γ φ)) → (∀ p φ, (f p).det.val φ = p.det.val (γ' φ)) → ∃ F : P → P,
      (∀ p, x (F p) = (x p).map f id ∧ majorant (F p) ≤ R ^ K * majorant p ∧ weak (F p) ≤ R ^ K * weak p) ∧ ∀ {u : P → ℝ}, IsConvex u → IsConvex fun p => u (F p)
  order : ∃ φ, IsMajorant Y d Q φ ∧ (∀ p u, HasSum (fun i => |val (x p) (φ i)|) u → weak p ≤ u) ∧
    Summable fun i => (φ i).1.1.val.level ^ (n + 4) * (φ i).1.1.val.sobolev (n + 6)

theorem Carries.inscribes {P : Type} [Meets d P] {x : P → _} (h : Carries x Y Q S) {u : P → ℝ} (c : IsConvex u) :
    ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, Δ (val (x p)) - ε * majorant p ≤ u p ∧ u p ≤ Δ (val (x p)) + ε * weak p := ((h.convex_iff u).1 c).1

theorem exists_carries (z : Over.Sized d Y Q) (h : LivesOn Y (val '' S)) : ∃ (P : Type) (_ : Meets d P) (x : P → _), Carries x Y Q S := by
  obtain ⟨k, C, below, A, large⟩ := Inscribed.exists_large z (n + 4) (n + 6)
  obtain ⟨dim, q, big, -, new⟩ := z
  choose b pos small using fun i => (new i ((1 / 2) ^ i) (by positivity)).exists_gt
  obtain ⟨φ, j, w⟩ := Over.exists_weak q below small
  have lives : LivesOn Y (.range fun p : Over.Place k b S => val p.q) := (h.summable j dim).mono <| by
    rintro _ ⟨⟨p, m, rfl⟩, z, u, s⟩; exact ⟨⟨p, m, (w p u s).1, (w p u s).2.1, (w p u s).2.2.1, z⟩, rfl⟩
  have : Nonempty (Over.Place k b S) := not_isEmpty_iff.1 fun _ => by
    obtain ⟨H, p, o, e⟩ := exists_nonneg q
    have := lives (D := fun _ => H) (fun _ => p.toric) (fun _ => o) antitone_const (by simp) (pow_mem (of_mem_nef q) d)
    simp [e, ← pow_succ', ← dim, big.ne'] at this
  let _ := Inscribed.total (k := k) (S := S) pos
  let M : Measure.Model (Over.Place k b S) Y d Q := ⟨(val ·.q), (·.weak), dim, .rfl, Inscribed.strong_le, (·.1.weak Inscribed.strong_le), lives, φ, j, fun p u s => (w _ u s).2.2.2⟩
  let _ : Module ℚ (Wide n) := .compHom _ (algebraMap ℚ ℝ)
  obtain ⟨Λ⟩ : Nonempty M.Limits := inferInstance
  have chains {m} [HasField m] {c : Over.Place k b S → Chain m} {s} (f : ∀ p, (c p).IsFixed) (u : ∀ ψ, ∃ φ, ∀ p, val p.q φ = (c p).val ψ)
      (b : ∀ p {φ r}, size s φ ≤ r → |(c p).val φ| ≤ r * Inscribed.strong p) : IsChains c := by
    obtain ⟨l, C, -, h⟩ := Build.exists_exponent (HasField.pos m).ne' s
    choose ψ l e using h
    exact ⟨f, fun φ => (u (ψ φ)).imp fun _ k => funext fun p => (k p).trans (e ..).symm, _, C, fun φ p => by rw [e, mul_comm C]; exact b p (l φ)⟩
  refine ⟨Over.Place k b S, Λ.meets, (·.q), @Carries.mk _ _ _ _ _ (_) _ _ _ _ (@Over.Realises.mk _ _ _ _ _ (_) _ _ _ (·.mem)
    (chains (·.q.1.fixed) (fun ψ => ⟨((ψ, 0), 0), by simp [val, Pair.val]⟩) Inscribed.abs_chain_le)
    (chains (·.q.1.det_fixed) (fun ψ => ⟨((0, ψ), 0), by simp [val, Pair.val]⟩) Inscribed.abs_det_le) (fun _ => .rfl) Λ.computes
    fun h => (Λ.livesOn h).mono (Set.image_subset_iff.2 fun _ m => ⟨_, m, rfl⟩)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl) Λ.size
    ⟨φ, j, fun p u s => (w _ u s).2.2.2, fun p m z ⟨u, s⟩ => ⟨⟨p, m, (w p u s).1, (w p u s).2.1, (w p u s).2.2.1, z⟩, rfl⟩⟩ (fun _ => .rfl)
    ⟨Inscribed.high n k + Inscribed.high (base n) k + 1, ?_⟩ <| (Inscribed.exists_series (S := S) q below small).imp fun _ h =>
      ⟨h.1, h.2.1, (h.2.2.mul_left A).of_nonneg_of_le (fun _ => mul_nonneg (by positivity) (Build.size_nonneg ..)) fun _ => large _⟩⟩
  intro R γ γ' f a c maps e e'
  have map {m s} {c c' : Chain m} {γ} (a : Stretches R γ) (e : ∀ φ, c'.val φ = c.val (γ φ)) (h : HasOrder s c) : HasOrder s c' ∧ maj s c' ≤ R ^ (s + 1) * maj s c :=
    h.map fun φ l => ⟨_, (a.le s φ).trans (mul_le_of_le_one_right (by have := a.1; positivity) l), e φ⟩
  have le {s t} (p : Pair n) {v : ℝ} (o : 0 ≤ v) (x : HasOrder s p.chain) (y : HasOrder t p.det) (l : s ≤ Inscribed.high n k) (l' : t ≤ Inscribed.high (base n) k) :
      maj s (f p).chain + maj t (f p).det + v ≤ R ^ (Inscribed.high n k + Inscribed.high (base n) k + 1) * (maj s p.chain + maj t p.det + v) := by
    have := a.1; have := x.nonneg; have := y.nonneg
    rw [mul_add]
    refine add_le_add ?_ (le_mul_of_one_le_left o (one_le_pow₀ a.1))
    grw [(map a (e p) x).2, (map c (e' p) y).2, mul_add]
    gcongr <;> first | assumption | omega
  have top (p : Over.Place k b S) := le _ p.tsum_nonneg (Inscribed.order_chain p) (Inscribed.order_det p) le_rfl le_rfl
  have eq (p : Pair n × _) : val (p.map f id) = (val p).comp ((γ.prodMap γ').prodMap (.id _)) :=
    AddMonoidHom.ext fun φ => congrArg (· + _) (congrArg₂ (· + ·) (e p.1 φ.1.1) (e' p.1 φ.1.2))
  refine ⟨fun p => ⟨p.q.map f id, maps p.mem, (map a (e _) p.chain).1, (map c (e' _) p.det).1, p.sum, fun z => p.ne_zero (AddMonoidHom.ext fun φ => ?_)⟩,
    fun p => ⟨rfl, top p, le _ (tsum_nonneg fun _ => abs_nonneg _) p.chain p.det (Inscribed.le_high ..) (Inscribed.le_high ..)⟩,
    fun {u} v => ⟨fun ε z => ?_, ?_⟩⟩
  · obtain ⟨x, i⟩ := a.onto p.q.1.chain φ.1.1
    obtain ⟨y, j⟩ := c.onto p.q.1.det φ.1.2
    exact (congrArg (· + extra p.q.2 φ.2) (congrArg₂ (· + ·) i j)).symm.trans (DFunLike.congr_fun ((eq _).symm.trans z) ((x, y), φ.2))
  · obtain ⟨δ, d, l⟩ := exists_pos_mul_lt z (R ^ (Inscribed.high n k + Inscribed.high (base n) k + 1))
    obtain ⟨Δ, r, near⟩ := v.1 δ d
    refine ⟨_, r.comp ((γ.prodMap γ').prodMap (.id _)), fun p => ?_⟩
    simp only [← eq]
    have grow {x y : ℝ} (h : x ≤ R ^ (Inscribed.high n k + Inscribed.high (base n) k + 1) * y) (o : 0 < y) : δ * x ≤ ε * y := by nlinarith
    exact ⟨le_trans' (near _).1 (sub_le_sub_left (grow (top p) (majorant_pos p)) _), (near _).2.trans
      (add_le_add_right (grow (le _ (tsum_nonneg fun _ => abs_nonneg _) p.chain p.det (Inscribed.le_high ..) (Inscribed.le_high ..)) (M.pos p)) _)⟩
  obtain ⟨B, z, l⟩ := v.isDivisor.exists_le
  exact ⟨B * _, fun p => (l _).trans ((mul_le_mul_of_nonneg_left (top p) z.le).trans_eq (mul_assoc ..).symm)⟩

end FormsAsCovers.Cover.Model
