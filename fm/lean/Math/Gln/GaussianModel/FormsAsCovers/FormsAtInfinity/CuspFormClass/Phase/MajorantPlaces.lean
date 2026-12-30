import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.JointPlaces

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Place Grand.Limit Filter Topology FormsAsCovers.Graph
open Limit.Build (HasOrder maj size)
open Chow (of)
open _root_.FormsAsCovers.Graph.Measure (orders)
variable {n : ℕ} [HasField n] {Y : Numbers (Joint n) (2 * frank n)} {S : Set (Pair n)}

def KeepsWeak (P : Type) [PairPlaces n P] : Prop := ∀ ⦃R γ γ'⦄, Stretches R γ → Stretches R γ' → ∃ C, ∀ p q : P,
  (∀ φ, (pair q).chain.val φ = (pair p).chain.val (γ φ)) → (∀ φ, (pair q).det.val φ = (pair p).det.val (γ' φ)) → weak q ≤ C * weak p

theorem exists_keepsWeak (s : Sized Y) (h : LivesOn Y (Pair.val '' S)) : ∃ (P : Type) (_ : PairPlaces n P), Realises P Y S ∧ KeepsWeak P := by
  obtain ⟨Q, q, big, ⟨k, C, below⟩, C', cheb⟩ := s
  have dim : 2 * frank n = 2 * frank n - 1 + 1 := by have := fieldRank_pos n; omega
  obtain ⟨φ, j, w⟩ : ∃ φ, IsMajorant Y (2 * frank n - 1) Q φ ∧ ∀ (p : Pair n) u, HasSum (fun i => |p.val (φ i)|) u → HasOrder (orders n k).weak p.chain ∧
      HasOrder (orders (base n) k).weak p.det ∧ maj (orders n k).weak p.chain + maj (orders (base n) k).weak p.det ≤ u := by
    obtain ⟨φ, s, a⟩ := (orders n k).major
    obtain ⟨ψ, t, b⟩ := (orders (base n) k).major
    let χ : ℕ ⊕ ℕ → Joint n := Sum.elim (φ ·, 0) (0, ψ ·)
    let e := Equiv.natSumNatEquivNat.symm
    have z (m) : (0 : Exponent m).gauge k = 0 := by simpa [Exponent.gauge] using Test.gauge_smul (0 : ℝ) (0 : Test (Fin m) ℝ) k
    refine ⟨χ ∘ e, ⟨q, _, (e.summable_iff (f := fun i => C * (χ i).gauge k)).2 (.mul_left _ (.sum _ ?_ ?_)), fun _ => below _⟩, fun p u h => ?_⟩
    · simpa [Function.comp_def, χ, Joint.gauge, z]
    · simpa [Function.comp_def, χ, Joint.gauge, z]
    replace h := (e.hasSum_iff (f := fun i => |p.val (χ i)|)).1 h
    obtain ⟨x, l⟩ := h.summable.comp_injective Sum.inl_injective
    obtain ⟨y, r⟩ := h.summable.comp_injective Sum.inr_injective
    replace a := @a p.chain x (l.congr_fun (by simp [χ, Pair.val]))
    replace b := @b p.det y (r.congr_fun (by simp [χ, Pair.val]))
    exact ⟨a.1, b.1, by linarith [a.2, b.2, h.unique (l.sum r)]⟩
  have lives : LivesOn Y (.range fun p : Measure.Place k S => p.pair.val) := (h.summable j dim).mono <| by
    rintro _ ⟨⟨p, m, rfl⟩, z, u, s⟩; exact ⟨⟨p, m, (w p u s).1, (w p u s).2.1, z⟩, rfl⟩
  have : Nonempty (Measure.Place k S) := not_isEmpty_iff.1 fun _ => by
    obtain ⟨H, p, o, e⟩ := exists_nonneg q
    have := lives (D := fun _ => H) (fun _ => p.toric) (fun _ => o) antitone_const (by simp) (pow_mem (of_mem_nef q) (2 * frank n - 1))
    simp [e, ← pow_succ', ← dim, big.ne'] at this
  let M : Measure.Model (Measure.Place k S) Y (2 * frank n - 1) Q := ⟨(·.pair.val), (·.weak), dim, .rfl,
    fun p => add_le_add (p.chain.mono (orders n k).le).2 (p.det.mono (orders _ k).le).2, (·.1), lives, φ, j, fun p u s => (w _ u s).2.2⟩
  let _ : Module ℚ (Joint n) := .compHom _ (algebraMap ℚ ℝ)
  obtain ⟨Λ⟩ : Nonempty M.Limits := inferInstance
  have chains {m} [HasField m] {c : Measure.Place k S → Chain m} {s} (f : ∀ p, (c p).IsFixed) (u : ∀ ψ, ∃ φ, ∀ p, p.pair.val φ = (c p).val ψ)
      (b : ∀ p {φ r}, size s φ ≤ r → |(c p).val φ| ≤ r * p.strong) : IsChains c := by
    obtain ⟨l, C, -, h⟩ := Build.exists_exponent (HasField.pos m).ne' s
    choose ψ l e using h
    exact ⟨f, fun φ => (u (ψ φ)).imp fun _ k => funext fun p => (k p).trans (e ..).symm, _, C, fun φ p => by rw [e, mul_comm C]; exact b p (l φ)⟩
  refine ⟨Measure.Place k S, {
    toMeets := Λ.meets
    pair := (·.pair)
    chains := chains (·.pair.fixed) (fun ψ => ⟨(ψ, 0), by simp [Pair.val]⟩) fun p => p.abs_chain_le
    dets := chains (·.pair.det_fixed) (fun ψ => ⟨(0, ψ), by simp [Pair.val]⟩) fun p => p.abs_det_le
    exists_exponent := fun ⟨φ, e⟩ => ⟨φ, congrFun e.symm⟩
    size := fun c => let ⟨K, b⟩ := Λ.size c; ⟨|C'| * K, fun φ => by
      have o := φ.val.chebNorm_nonneg
      rw [mul_right_comm, show (fun p : Measure.Place k S => |p.pair.det.val φ|) = fun p => |M.val p (0, φ)| by simp [M, Pair.val]]
      exact b ((cheb φ).mono q (by grw [← le_abs_self C'])) (by positivity)⟩ }, ?_⟩
  constructor; swap
  · intro R γ γ' a b
    have map {m s} {c c' : Chain m} {γ} (a : Stretches R γ) (e : ∀ φ, c'.val φ = c.val (γ φ)) (h : HasOrder s c) : maj s c' ≤ R ^ (s + 1) * maj s c :=
      (h.map fun φ l => ⟨_, (a.le s φ).trans (mul_le_of_le_one_right (by have := a.1; positivity) l), e φ⟩).2
    refine ⟨R ^ ((orders n k).weak + (orders (base n) k).weak + 1), fun p q e e' => (add_le_add (map a e p.chain) (map b e' p.det)).trans ?_⟩
    have := p.chain.nonneg; have := p.det.nonneg
    refine le_of_le_of_eq (add_le_add ?_ ?_) (mul_add ..).symm <;> exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a.1 (by omega)) ‹_›
  refine @Realises.mk _ _ _ (_) _ _ (·.mem) (fun _ _ => Measure.Place.ext) Λ.computes
    (fun h => (Λ.livesOn h).mono (Set.image_subset_iff.2 fun _ m => ⟨_, m, rfl⟩)) ⟨(orders n k).strong + (orders (base n) k).strong + 1, ?_⟩
  intro R γ γ' f a b maps e e'
  have map {m s} {c c' : Chain m} {γ} (a : Stretches R γ) (e : ∀ φ, c'.val φ = c.val (γ φ)) (h : HasOrder s c) : HasOrder s c' ∧ maj s c' ≤ R ^ (s + 1) * maj s c :=
    h.map fun φ l => ⟨_, (a.le s φ).trans (mul_le_of_le_one_right (by have := a.1; positivity) l), e φ⟩
  have le {s t} (p : Pair n) (x : HasOrder s p.chain) (y : HasOrder t p.det) (l : s ≤ (orders n k).strong) (l' : t ≤ (orders (base n) k).strong) :
      maj s (f p).chain + maj t (f p).det ≤ R ^ ((orders n k).strong + (orders (base n) k).strong + 1) * (maj s p.chain + maj t p.det) := by
    have := a.1; have := x.nonneg; have := y.nonneg
    grw [(map a (e p) x).2, (map b (e' p) y).2, mul_add]
    gcongr <;> first | assumption | omega
  have val (p) : (f p).val = p.val.comp (γ.prodMap γ') := AddMonoidHom.ext fun φ => congrArg₂ (· + ·) (e p φ.1) (e' p φ.2)
  refine ⟨fun p => ⟨f p.pair, maps p.mem, (map a (e _) p.chain).1, (map b (e' _) p.det).1, fun z => p.ne_zero (AddMonoidHom.ext fun φ => ?_)⟩,
    fun p => ⟨rfl, le _ p.chain' p.det' le_rfl le_rfl⟩, fun {u} c => ⟨fun ε z => ?_, ?_⟩⟩
  · obtain ⟨x, i⟩ := a.onto p.pair.chain φ.1
    obtain ⟨y, j⟩ := b.onto p.pair.det φ.2
    exact (congrArg₂ (· + ·) i j).symm.trans (DFunLike.congr_fun ((val _).symm.trans z) (x, y))
  · obtain ⟨δ, d, l⟩ := exists_pos_mul_lt z (R ^ ((orders n k).strong + (orders (base n) k).strong + 1))
    obtain ⟨Δ, r, near⟩ := c.1 δ d
    refine ⟨_, r.comp (γ.prodMap γ'), fun p => ?_⟩
    simp only [← val]
    exact (near _).trans ((mul_le_mul_of_nonneg_left (le _ p.chain p.det (orders n k).le (orders _ k).le) d.le).trans
      (by rw [← mul_assoc, mul_comm δ]; exact mul_le_mul_of_nonneg_right l.le (M.pos p).le))
  obtain ⟨B, z, l⟩ := c.isDivisor.exists_le
  exact ⟨B * _, fun p => (l _).trans ((mul_le_mul_of_nonneg_left (le _ p.chain' p.det' le_rfl le_rfl) z.le).trans_eq (mul_assoc ..).symm)⟩

end FormsAsCovers.Infinity.Phase
