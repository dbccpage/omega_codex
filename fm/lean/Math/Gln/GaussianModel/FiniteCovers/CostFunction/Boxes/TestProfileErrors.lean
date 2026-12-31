import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.Symmetry
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.ZeroCounting
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.VanishingDepth

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Graphs MeasureTheory Set Filter Topology Lin.Sub
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
open Plane.Band Cost.Box
open Plane.Gates (vals mem_of_values)
variable {P : Plane L Z}

namespace Marking
variable (M : Marking P)

structure Sees (B : P.Band) (p : Nat.Primes) (J : L.Place → ℝ) (h ξ : ℝ) : Prop where
  free : M.Free B.w B.ψ
  bdl : Bdl (M.poly B.w)
  good : p ∈ P.good
  depth : Depth J
  coprime : Coprime (P.D.ord p) J
  le (z) : B.ψ z ≤ h
  pos (z) : 0 < B.ψ z → Z.pos z ∈ Ioo ξ (ξ + Real.log p)
  width : mass M.ψ < B.w - mass B.ψ - h * Real.log p

namespace Sees
variable {M} {B : P.Band} {p : Nat.Primes} {J : L.Place → ℝ} {h ξ : ℝ} (s : M.Sees B p J h ξ)
include s

theorem count {ι : Type} [Finite ι] {Y S : L.Sub ι} (y : Bdl Y) {X : ℝ → L.Sub ι} {q : ℝ → ℝ} {H : ℝ} (x : ∀ t, Bdl (X t) ∧ X t ≤ S ∧ ht (X t) ≤ H)
    (z : ∀ t v a, RegularPlace v → (∀ U, IsOpen U → excessUpToDepth (P.mult B.w p (B.w - mass B.ψ + t)) (B.cell U) v a = 0) → excessUpToDepth (X t) Y v a = 0)
    (mono : Monotone q) (le : ∀ t, cork (X t ⊔ Y) ≤ q t) (top : q (-mass M.ψ) ≤ 0) (m : ℕ) :
    ((B.w - mass B.ψ - h * Real.log p - mass M.ψ / (m + 1)) * Real.exp ξ + ∫ v, J v) * cork Y ≤
      ht Y + excMod J S Y + (m + 1) * H + Real.exp ξ * ∫ t in -mass M.ψ..0, q t := by
  have e : ∫ v, Real.exp ξ * P.D.ord p v = Real.exp ξ := by
    rw [integral_const_mul, integral_congr_ae (P.ord_eq p), PrimeCrossings.integral_ord, mul_one]
  have a : ∀ᵐ v, P.D.ord p v = 0 ∨ 0 < P.D.ord p v ∧ RegularPlace v ∧ P.At p v := by
    filter_upwards [Values.ae_placesOver.1 (((ae_liesOver P.D p).mono fun _ h => h.regular).and (P.ae_at s.good)), P.ord_eq p] with v h e
    exact (e ▸ PrimeCrossings.ord_nonneg (c := P.c) p v : 0 ≤ P.D.ord p v).eq_or_lt'.imp_right fun l => ⟨l, h l⟩
  have := s.depth.count (J₀ := fun v => Real.exp ξ * P.D.ord p v) ⟨.of_integral_ne_zero (by simp [e]), a.mono fun v k => k.imp (by simp)
    fun k => ⟨mul_pos (Real.exp_pos _) k.1, k.2.1⟩⟩ (s.coprime.symm.smul _).symm y (integral_nonneg M.profile.nonneg) s.width x (fun t => ?_) mono le top m
  · rwa [e] at this
  filter_upwards [a] with v k
  rcases k with k | ⟨-, r, k⟩
  · simp [k]
  refine z t v _ r fun U o => ?_
  have l : U.indicator B.ψ ≤ B.ψ := indicator_le_self' fun z _ => B.profile.nonneg z
  have u := (B.fibred.restrict o).profile.profile
  convert k.mult (s := B.w - mass B.ψ + t) u ((integral_mono u.integrable B.profile.profile.integrable l).trans_lt B.lt)
    ((B.profile.nonneg 1).trans (s.le 1)) (fun z => (l z).trans (s.le z)) (fun z k => s.pos z (k.trans_le (l z))) using 2
  ring

theorem exists_sections : ∃ X : ℝ → L.Sub Unit, ∀ t, (Bdl (X t) ∧ X t ≤ M.poly B.w ∧ ht (X t) ≤ ht (M.poly B.w)) ∧
    X t ≤ P.mult B.w p (B.w - mass B.ψ + t) ∧ M.V B.w t ≤ X t ⊔ B.K :=
  have n (s) : Neutral (P.mult B.w p s) := P.neutral_of_const (P.const_mult ..)
  ⟨fun t => M.poly B.w ⊓ P.mult B.w p (B.w - mass B.ψ + t), fun _ =>
    ⟨⟨Bdl.inf s.bdl (n _).1, inf_le_left, ht_inf_neutral s.bdl (n _)⟩, inf_le_right, s.free.V_le p (by linarith)⟩⟩

theorem subspace {Y : L.Sub Unit} (y : Bdl Y) (l : B.K ≤ Y) (m : ℕ) :
    ((B.w - mass B.ψ - h * Real.log p - mass M.ψ / (m + 1)) * Real.exp ξ + ∫ v, J v) * cork Y ≤
      ht Y + excMod J (M.poly B.w) Y + (m + 1) * ht (M.poly B.w) + Real.exp ξ * ∫ t in -mass M.ψ..0, cork (M.V B.w t ⊔ Y) := by
  obtain ⟨X, x⟩ := s.exists_sections
  exact s.count y (fun t => (x t).1) (fun t v a _ z => excTo_eq_zero_mono (z _ isOpen_univ) (x t).2.1 (by rwa [Plane.Band.cell, indicator_univ]))
    (fun _ _ k => jetCorank_anti (sup_le_sup_right ((M.V _).antitone k) _))
    (fun t => jetCorank_anti (sup_le ((x t).2.2.trans (sup_le_sup_left l _)) le_sup_right)) (by simp [M.V_of_le]) m

theorem gate (g : P.Gates) (b : ∀ τ ∈ vals g, Bdl (B.cell (cellOf g.1 τ))) (m : ℕ) :
    ((B.w - mass B.ψ - h * Real.log p - mass M.ψ / (m + 1)) * Real.exp ξ + ∫ v, J v) * cork B.K ≤
      ∑ τ ∈ vals g, ht (B.cell (cellOf g.1 τ)) + ∑ τ ∈ vals g, excMod J (τ • M.poly B.w ⊔ M.poly B.w) (B.cell (cellOf g.1 τ)) +
        (m + 1) * (2 * ht (M.poly B.w)) + Real.exp ξ * (cork B.K * (-M.mean - moves (B := B) g (M.on B.w B.ψ) / 2)) := by
  obtain ⟨X, x⟩ := s.exists_sections
  have sp := B.splits_values g
  let K := Lin.Sub.pi fun τ : vals g => B.cell (cellOf g.1 τ)
  let Δ (γ : vals g → Aut L) := (Lin.Map.tuple fun τ => (γ τ).1.1).image
  have cpi (A : vals g → L.Sub Unit) : cork (Lin.Sub.pi A) = ∑ τ, cork (A τ) := by simp [cork, Finset.sum_sub_distrib]
  have le γ A : Δ γ A ≤ Lin.Sub.pi (γ · • A) := Lin.Map.image_le_iff.2 fun a m =>
    Lin.Map.mem_preimage.2 (Lin.Sub.mem_pi.2 fun τ => Lin.Map.mem_image.2 ⟨a, m, rfl⟩)
  have hΔ γ t : Bdl (Δ γ (X t)) ∧ ht (Δ γ (X t)) ≤ ht (M.poly B.w) := by
    have n : Neutral (Lin.Map.tuple fun τ => (γ τ).1.1).graph := Class.HasMap.tuple fun τ => (γ τ).2.1
    exact ⟨Bdl.relImage n.1 (x t).1.1, (ht_relImage_le n.1 (x t).1.1).trans (by simpa [n.2] using (x t).1.2.2)⟩
  have two {A} t (l : X t ≤ A) : Δ (·.1) (X t) ⊔ Δ 1 (X t) ≤ Lin.Sub.pi fun τ : vals g => τ.1 • A ⊔ A :=
    sup_le ((le ..).trans (pi_mono fun τ => le_sup_of_le_left (by simpa))) ((le ..).trans (pi_mono fun τ => le_sup_of_le_right (by simpa)))
  have ge (γ : vals g → Aut L) (m : ∀ τ, γ τ ∈ P.Gate) t : Lin.Sub.pi (γ · • M.V B.w t) ≤ Δ γ (X t) ⊔ K := fun y i => by
    classical
    choose u i e using fun τ => Lin.Map.mem_image.1 (Lin.Sub.mem_pi.1 i τ)
    obtain ⟨a, c⟩ := exists_congruent (B := B) (g.2.1.isPartition _) fun τ => if m : τ ∈ vals g then u ⟨τ, m⟩ else 0
    replace c (τ : vals g) : a - u τ ∈ B.cell (cellOf g.1 τ) := by simpa using c τ τ.2
    have : a ∈ M.V B.w t ⊔ B.K := glue_values (s.free.hasShare t) g ▸ mem_finsetInf.2 fun τ m => mem_sup.2 ⟨_, i ⟨τ, m⟩, _, c ⟨τ, m⟩, by simp⟩
    obtain ⟨a, i, k, j, rfl⟩ := mem_sup.1 (sup_le (x t).2.2 le_sup_right this)
    refine mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨a, i, rfl⟩, _, Lin.Sub.mem_pi.2 fun τ => ?_, add_sub_cancel ..⟩
    convert Plane.Gate.apply_mem (m τ) (sub_mem (sp.le τ τ.2 j) (c τ)) using 1
    ext; simp [e]; abel
  set Y : B.BandFlag := M.on B.w B.ψ
  have := s.count (Y := K) (S := Lin.Sub.pi fun τ : vals g => τ.1 • M.poly B.w ⊔ M.poly B.w) (X := fun t => Δ (·.1) (X t) ⊔ Δ 1 (X t))
    (H := 2 * ht (M.poly B.w)) (q := fun t => cork B.K * (1 - rk ((g • Y ⊔ Y) t))) (Bdl.pi fun τ => b τ τ.2)
    (fun t => ⟨Bdl.sup (hΔ ..).1 (hΔ ..).1, two t (x t).1.2.1, by linarith [ht_sup_le (hΔ (·.1) t).1 (hΔ 1 t).1, (hΔ (·.1) t).2, (hΔ 1 t).2]⟩)
    (fun t v a r z => ?_) (fun _ _ l => ?_) (fun t => ?_) (by simp [Y, M.V_of_le]) m
  · convert this using 2
    · rw [cpi, ← sp.sum_jetCorank, ← Finset.sum_coe_sort]
    · rw [ht_pi fun τ : vals g => b τ τ.2, s.depth.excMod_pi]; simp only [← Finset.sum_coe_sort (vals g)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (neg_nonpos.2 (show 0 ≤ mass M.ψ from integral_nonneg M.profile.nonneg))]
    rw [(((Integrates.zero.sub (integrates_mean Y)).sub ((integrates_dist (g • Y) Y).mul 2⁻¹)).on measurableSet_Ioc fun t => ?_).2]
    · rw [s.free.mean_on B.pos, moves]; ring
    rcases lt_or_ge 0 t with l | l
    · simp [Y, M.V_of_pos _ l, l.not_ge]
    rcases le_or_gt t (-mass M.ψ) with k | k
    · simp [Y, M.V_of_le _ k, l, k.not_gt]
    · simp [l, k, dist_gate_smul_eq_two_mul_excess, exc]
  · refine excTo_eq_zero_mono ((excTo_pi r ..).trans (Finset.sum_eq_zero fun τ _ => ?_)) (two t (x t).2.1) le_rfl
    rw [Aut.smul_eq_self (mem_of_values τ.2).2 (by simp), sup_idem]; exact z _ (isOpen_cellOf ..)
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (rk_mono (GaussianFoundations.Flag.antitone _ l)) _) (jetCorank_nonneg _)
  · have l : Lin.Sub.pi (fun τ : vals g => τ.1 • M.V B.w t ⊔ (M.V B.w t ⊔ B.cell (cellOf g.1 τ))) ≤ Δ (·.1) (X t) ⊔ Δ 1 (X t) ⊔ K := by
      rw [Lin.Sub.pi_sup, Lin.Sub.pi_sup]
      exact sup_le ((ge _ (fun τ => mem_of_values τ.2) t).trans (sup_le_sup_right le_sup_left _))
        (sup_le (by simpa using (ge 1 (fun _ => one_mem _) t).trans (sup_le_sup_right (le_sup_right (a := Δ (·.1) (X t))) _)) le_sup_right)
    have e (τ : Aut L) : cork (τ • M.V B.w t ⊔ (M.V B.w t ⊔ B.cell (cellOf g.1 τ))) =
        cork (B.cell (cellOf g.1 τ)) * (1 - rk (Y t)) - exc (τ • M.V B.w t) (M.V B.w t ⊔ B.cell (cellOf g.1 τ)) := by
      have := s.free.hasShare t (isOpen_cellOf g.1 τ)
      rw [← law_Ici, s.free.law_on B.pos]
      rw [excess_eq_corank_sub] at this ⊢; linarith
    refine (jetCorank_anti l).trans ?_
    rw [cpi, Finset.sum_coe_sort (vals g) fun τ => cork (τ • M.V B.w t ⊔ (M.V B.w t ⊔ B.cell (cellOf g.1 τ)))]
    simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, sp.sum_jetCorank]
    have : cork B.K * (rk ((g • Y ⊔ Y) t) - rk (Y t)) ≤ _ := corank_mul_excess_gate_le_sum (s.free.hasShare t) g
    linarith

end Sees
end Marking
end FiniteCoverTheory
