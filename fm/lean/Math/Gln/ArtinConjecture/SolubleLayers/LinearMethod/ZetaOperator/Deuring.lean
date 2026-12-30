import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EisensteinKronecker
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.EisensteinNumbers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.FrobeniusTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.DworkCongruence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Dual
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KernelDefs
namespace ArtinSoluble.L.Op
variable {p : ℕ} [Fact p.Prime] {𝔈 : Loc.Curve p} {k : Type} [Field k] [NumberField k]

namespace EllipticFunctions.Deuring₂
open C.Rec Loc
variable {Q : Quad p k 𝔈} {s : Bool} {Ω Ω' : ℂ_[p]} {μ ν : (k → ℤ) → Pole p Unit → ℂ_[p]} {φ : k → ℤ}

theorem pair_ball (E : Q.IsEis s Ω μ) (h : IsDiv p φ) (n a) {r : ℕ} (hr : 2 ≤ r) :
    M.pair (μ φ) (univariateClassicalVector 𝔈 s (ball n a) r 0) = Ω⁻¹ ^ (r + 1) * (r.factorial * sm Q s φ n a (r + 1)) := by
  have c := Tr.isCc_ball (p := p) n a
  have e : ball n a = Q.ι ∘ ball n a := funext fun x => by simp only [Function.comp_apply, ball, apply_ite Q.ι, map_one, map_zero]
  rw [e] at c ⊢
  rw [E.val φ h _ (c.smooth.desc _ _ Q.ι.injective) ((hasCompactSupport_comp_left (map_eq_zero Q.ι)).1 c.compact), val_eq Q s h _ _ _ hr]

theorem div_scale (h : IsDiv p φ) (n : ℕ) : IsDiv p fun l => φ (p ^ n * l) := by
  have := IsThetaAdmissible.comp h (LinearEquiv.smulOfNeZero k k _ (NeZero.ne ((p : k) ^ n)))
  rwa [Set.image_empty] at this

theorem pair_scale (E : Q.IsEis s Ω μ) (h : IsDiv p φ) (t n r) : M.pair (μ φ) (univariateClassicalVector 𝔈 t (ball n 0) r 0) =
    ((p : ℂ_[p]) ^ n)⁻¹ ^ (r + 1) * M.pair (μ fun l => φ (p ^ n * l)) (univariateClassicalVector 𝔈 t (ball 0 0) r 0) := by
  obtain ⟨L, e⟩ := Ker.exists_pair (E.witt φ)
  obtain ⟨L', e'⟩ := Ker.exists_pair (E.witt fun l => φ (p ^ n * l))
  have K (t m r) : (L - L'.comp (𝔈.pull (.diagonal fun _ => Q.e (p ^ n)))) (univariateClassicalVector 𝔈 t (ball (n + m) 0) r 0) = 0 ↔
      L (univariateClassicalVector 𝔈 t (ball (n + m) 0) r 0) = ((p : ℂ_[p]) ^ n)⁻¹ ^ (r + 1) * L' (univariateClassicalVector 𝔈 t (ball m 0) r 0) := by
    refine sub_eq_zero.trans (Eq.congr_right (?_ : L' (𝔈.pull _ _) = _))
    rw [pull_univariateClassicalVector 𝔈 t (Tr.isCc_ball _ _) ((map_ne_zero _).2 (NeZero.ne _)), map_smul, funext (ball_scale Q n m), map_pow, map_pow, map_natCast, map_natCast]; rfl
  rw [e, e']
  refine (K t 0 r).1 (Tr.total (𝔈 := 𝔈) (s := s) 0 n 2 (fun m l r hr => ?_) _)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [K, ← e, ← e', pair_ball E h _ _ hr, pair_ball E (div_scale h n) _ _ hr, eisensteinSum_scale]; ring

theorem dil_one (h : IsTame p φ) : dil (1 : (Z.K.Af k)ˣ).val φ = φ := dil_self h (by simp only [Units.val_one, sub_self, mul_zero, tendsto_const_nhds])

theorem exists_dilate (E : Q.IsEis true Ω μ) (fr : ∀ ς, IsFrob ς → ∀ φ a, μ φ (scalePole 1 a) = ς (μ φ a)) (E' : Q.IsEis false Ω' ν) :
    ∃ (b : (Z.K.Af k)ˣ) (w : Q2 p), ‖w‖ = 1 ∧ ∃ u, ‖u‖ = 1 ∧ Filter.Tendsto Q.e (Tm.fl b.val) (nhds u) ∧
      ∀ φ, IsDiv p φ → ∀ α, M.pair (μ φ) (𝔈.pull (.diagonal fun _ => w) α) = M.pair (ν (dil b.val φ)) α := by
  obtain ⟨ς, g, F, hg⟩ := DworkCongruence.exists_frob p
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ ≃+* ℂ, ∀ z, ς (Q.ι z) = Q.ι (τ z) :=
    ⟨(Q.j.trans g.toRingEquiv).trans Q.j.symm, fun z => (hg _).trans (congrArg _ (Q.j.apply_symm_apply _).symm)⟩
  obtain ⟨b, u, c, u1, lim, c0, H⟩ := eisensteinSum_conj Q τ (fun x => Q.ι.injective (by
    rw [← hτ, show Q.σ = Q.emb true from rfl, ι_emb, ι_emb, frob_e2 _ F]; rfl)) hτ
  obtain ⟨v, A, v1, A0, T⟩ := frob_cls 𝔈 F
  have ne {u : Q2 p} (h : ‖u‖ = 1) : u ≠ 0 := norm_ne_zero_iff.1 (h.trans_ne one_ne_zero)
  obtain ⟨w, w1, hw⟩ : ∃ w : Q2 p, ‖w‖ = 1 ∧ ∀ a, w * (v * (u * a)) = a := ⟨(v * u)⁻¹, by rw [norm_inv, norm_mul, u1, v1, mul_one, inv_one],
    fun a => by rw [← mul_assoc v, inv_mul_cancel_left₀ (mul_ne_zero (ne v1) (ne u1))]⟩
  choose L e using fun φ => Ker.exists_pair (E.witt φ)
  choose L' e' using fun φ => Ker.exists_pair (E'.witt φ)
  have P (φ n a r) : (L φ).comp (𝔈.pull (.diagonal fun _ => w)) (univariateClassicalVector 𝔈 false (ball n a) r 0) =
      (e2 false w)⁻¹ ^ (r + 1) * L φ (univariateClassicalVector 𝔈 false (ball n (v * (u * a))) r 0) := by
    rw [ContinuousLinearMap.comp_apply, pull_univariateClassicalVector 𝔈 _ (Tr.isCc_ball _ _) (ne w1), map_smul, ← funext (ball_unit (A := ℂ_[p]) w1 n (v * (u * a))), hw]; rfl
  refine ⟨b, w, w1, u, u1, lim, fun φ h α => ?_⟩
  rw [e, e']
  refine sub_eq_zero.1 (Tr.total (𝔈 := 𝔈) (s := false) (L := (L φ).comp (𝔈.pull (.diagonal fun _ => w)) - L' (dil b.val φ)) 0 0 3 (fun n _ r hr => ?_) α)
  have d : (fun l => dil b.val φ (p ^ n * l)) = dil b.val fun l => φ (p ^ n * l) := funext fun l => by simp only [dil, smul_eq_mul, mul_left_comm]
  rw [ContinuousLinearMap.sub_apply, P, mul_zero, mul_zero, ← e, ← e', pair_scale E h, pair_scale E' (IsThetaAdmissible.dil h b), e, e', d]
  have h := div_scale h n
  generalize (fun l => φ (p ^ n * l)) = ψ at h ⊢
  rw [← eq_of_period 𝔈 false (L' (dil b.val ψ)) ((L ψ).comp (𝔈.pull (.diagonal fun _ => w))) (c := (e2 false w)⁻¹ * A * ς Ω⁻¹ * c / Ω'⁻¹)
    (by simp [ne w1, A0, c0, E.ne, E'.ne]) (fun a r hr => ?_) hr, P, mul_zero, mul_zero]
  · ring
  rw [P, T _ fun a => by simp [← e, M.pair, Symb.single_apply, fr ς F], ← e, ← e', pair_ball E h _ _ hr, pair_ball E' (IsThetaAdmissible.dil h b) _ _ hr,
    ς.map_mul, ς.map_mul, H ψ h a _ (by omega), map_natCast, map_pow, div_pow, ← mul_assoc (_ / _), div_mul_cancel₀ _ (pow_ne_zero _ (inv_ne_zero E'.ne))]
  ring

theorem isEis_of_eq (W : ∀ φ a, μ φ a ∈ Witt p) (E : Q.IsEis s Ω ν) {w : Q2 p} (w1 : ‖w‖ = 1)
    (h : ∀ φ, IsDiv p φ → ∀ α, M.pair (μ φ) (𝔈.pull (.diagonal fun _ => w) α) = M.pair (ν φ) α) :
    Q.IsEis s Ω fun φ a => M.pair (μ φ) (𝔈.pull (.diagonal fun _ => w) (.single a)) := by
  refine ⟨E.ne, fun φ a => tsum_mem (s := Witt p) (Subring.isClosed_topologicalClosure _) fun b => mul_mem (W φ b)
    (Ker.W2_le_witt ⟨_, (𝔈.mat _ a b).2, 𝔈.coe_mat (isUnit_diag (norm_ne_zero_iff.1 (w1.trans_ne one_ne_zero))) a b⟩), fun φ d => ?_⟩
  have e (a) : M.pair (ν φ) (.single a) = ν φ a := by simp [M.pair, Symb.single_apply]
  simpa only [h φ d, e] using E.val φ d

end EllipticFunctions.Deuring₂

open EllipticFunctions EllipticFunctions.Deuring₂ in
theorem exists_periods (Q : Quad p k 𝔈) : ∃ P : Periods Q, ∀ s, IsParam Q s (P.Ω s) := by
  choose Ω h using exists_param Q
  choose μ E fr using fun s => (h s).exists_eis
  obtain ⟨b, w, w1, H⟩ := exists_dilate (E true) (fr true) (E false)
  obtain ⟨G, gx, lim, ex⟩ := exists_comp Q
  obtain ⟨u, u1, l, H⟩ := H
  obtain rfl := tendsto_nhds_unique (lim b.val) l
  obtain ⟨d, gd, hd⟩ := ex (G b * w) (by rw [norm_mul, u1, w1, mul_one])
  have e : G (b⁻¹ * d).val = w := by rw [Units.val_mul, G.map_mul, gd, ← mul_assoc, ← G.map_mul, b.inv_mul, G.map_one, one_mul]
  refine ⟨⟨μ true, Ω, (cond · 1 (b⁻¹ * d)), (cond · 1 w), rfl, Bool.forall_bool.2 ⟨w1, norm_one⟩,
    Bool.forall_bool.2 ⟨e ▸ lim _, by simpa only [cond_true, Units.val_one, G.map_one] using lim 1⟩, E true, Bool.forall_bool.2 ⟨?_, ?_⟩⟩, h⟩
  · refine isEis_of_eq (fun _ => (E true).witt _) (E false) w1 fun φ h α => ?_
    rw [cond_false, cond_false, H _ (IsThetaAdmissible.dil h _), ← h.tame.dil_mul, mul_inv_cancel_left, hd φ h.tame]
  · refine isEis_of_eq (fun _ => (E true).witt _) (E true) norm_one fun φ h α => ?_
    rw [cond_true, cond_true, dil_one h.tame, Matrix.diagonal_one, 𝔈.pull_one]; rfl

theorem nonempty_periods (Q : Quad p k 𝔈) : Nonempty (Periods Q) := (exists_periods Q).nonempty

end ArtinSoluble.L.Op
