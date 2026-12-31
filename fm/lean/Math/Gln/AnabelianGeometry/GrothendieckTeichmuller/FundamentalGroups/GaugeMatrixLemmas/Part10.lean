import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Part03

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem fg_fac {A B C : Type} (j : B ↪ A) (k : C ↪ A) (h : ∀ c, ∃ b, j b = k c) {z : G (M A)}
    (hz : profinitePathMap (fg j) z = 1) : profinitePathMap (fg k) z = 1 := by
  choose f hf using h
  have : k = (⟨f, fun a b e => k.injective (by rw [← hf, ← hf, e])⟩ : C ↪ B).trans j := by
    ext c; exact (hf c).symm
  rw [this, fg_trans, profinitePathMap_comp, hz, map_one]

theorem om_w_cls_loop_eq_one (e : El) {K : Type} [Finite K] (y : X K) (u : K) (p : Path y y) :
    e.om y u (e.w (cls p)) = 1 := by
  refine (e.auxiliaryActionDatum K y y p 1 1 0 u ⟨fun i j => by simp, by simp, fun i => ?_⟩).trans ?_
  · ext k; simp [rm_one_matrix]
  · rw [← fromBlocks_one]; simp only [aff]; congr 1
    simp

theorem diagonalTwist_of_circle (l : BaseFacts) (hQN0 : PointFollowsPoint) (hC2 : C2) (hK2 : K2) (hK4 : K4) (e : El) (K : Type)
    [Finite K] (y : X K) (u j : K) (s : ℤˣ) (t : Fin 2 → ℤ) g (n : j ≠ u)
    (h : e.IsHalfTurnCircle 2 u (((s : ℤ) : ℝ) • y.1.2 j + (2 : ℝ) • rv t) y g) : e.IsDiagonalTwist y u j g (oo s (zv t)) := by
  have T := (hC2 e K y u j s t n).2 g ⟨fb0 y u, .refl _, g, h, by simp [cls_refl, El.w]⟩
  refine ⟨n, T, fun z hz z1 zc => ?_⟩
  let k : {i // i ≠ u} ↪ K := .subtype _
  have cl' : IsClosed (ProfiniteFundamentalGroup (e.Wm K y) : Set (G (MM K))) := Subgroup.isClosed_topologicalClosure _
  have c1 := (((continuousOn_const (c := oo s (zv t))).mul (e.omega_compatibility K y u).1).prodMk
    ((e.omega_compatibility K y j).1.mul (continuousOn_const (c := oo s (zv t))))).preimage_isClosed_of_isClosed
    cl' isClosed_diagonal
  have c2 : IsClosed {z : G (MM K) | z * g = g * z} := isClosed_eq (by fun_prop) (by fun_prop)
  have c3 := ((c1.inter c2).isCompact.image (profinitePathMap (fg (sb k))).continuous).isClosed
  have pz : IsPointPushingLoop (e.Wm _ (sx k y)) (.inr ⟨j, n⟩) (profinitePathMap (fg (sb k)) z) :=
    ⟨forget_valueMap_subtuple e k y (sx k y) ⟨rfl, rfl⟩ ▸ mem_Pi.2 (P.map _ (mem_Pi.1 hz)), by
      rw [← profinitePathMap_comp, ← fg_trans]
      refine fg_fac _ _ ?_ z1
      rintro ⟨i | i, hi⟩
      · exact ⟨⟨.inl i, by simp⟩, rfl⟩
      · exact ⟨⟨.inr i.1, by simpa using i.2, by simpa [Subtype.ext_iff] using hi⟩, rfl⟩⟩
  obtain ⟨a, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := closure_minimal (by
    rintro q ⟨s', t', hq⟩
    obtain ⟨a, a1, a2, a3, a4⟩ := hQN0 e K _ k y u ⟨j, n⟩ s t g (by ext; simp [k]) h s' t' q hq
    exact ⟨a, ⟨⟨a1, a4⟩, a2⟩, a3⟩) c3 ((Set.ext_iff.1 (hK2 e _ (sx k y) ⟨j, n⟩).2.2 _).1 pz)
  have pc : IsPointPushingLoop (e.Wm K y) (.inr u) (z * a⁻¹) := ⟨mul_mem hz (inv_mem a1), by
    refine fg_fac (sb k) _ ?_ (by rw [map_mul, map_inv]; exact mul_inv_eq_one.2 a4.symm)
    rintro ⟨i | i, hi⟩
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr ⟨i, by simpa using hi⟩, rfl⟩⟩
  obtain ⟨x1, -, x3, -⟩ := (l.p3.cu _ (e.Wm K y) (.inr u) (some (.inr j)) (by simpa using n)).1 g T
  have cc := x3 1 one_pos _ pc (by
    rw [pow_one, (zc.mul_left (Commute.inv_left a3)).mul_inv_cancel]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl))
  have o1 : e.om y u 1 = 1 := by simpa [cls_refl, El.w] using om_w_cls_loop_eq_one e y u (.refl _)
  have mu := (e.omega_compatibility K y u).2
  let S : Subgroup (G (MM K)) := ⟨⟨⟨ProfiniteFundamentalGroup (e.Wm K y) ∩ e.om y u ⁻¹' {1}, fun {a b} p q =>
    ⟨mul_mem p.1 q.1, by show _ = _; rw [mu _ p.1 _ q.1, p.2, q.2, one_mul]⟩⟩, one_mem _, o1⟩,
    fun {a} p => ⟨inv_mem p.1, by
      have := mu _ (inv_mem p.1) _ p.1
      rw [inv_mul_cancel, o1, p.2, mul_one] at this
      exact this.symm⟩⟩
  have gS : g ∈ S := ⟨x1.1, by
    obtain ⟨-, γ, hγ, rfl⟩ := h
    have : ∀ a : unitInterval, a = 0 ∨ a = 1 → γ a = y := fun a ha =>
      Subtype.ext (Prod.ext (hγ a).1 ((hγ a).2.trans (Function.update_eq_self_iff.2 (by
        ext i; rcases ha with rfl | rfl <;> fin_cases i <;> simp [rot]))))
    refine Eq.trans ?_ (om_w_cls_loop_eq_one e y u ⟨γ, this 0 (.inl rfl), this 1 (.inr rfl)⟩)
    exact congrArg (fun c => e.om y u (e.w c)) (cls_congr _ _ fun _ => rfl)⟩
  have r1 : e.om y u (z * a⁻¹) = 1 := (Subgroup.topologicalClosure_minimal (t := S) _
    ((Subgroup.closure_le _).2 (Set.singleton_subset_iff.2 gS))
    ((e.omega_compatibility K y u).1.preimage_isClosed_of_isClosed cl' isClosed_singleton) cc).2
  have r2 := (hK4 e K y j _ pc.1).2.1 u n.symm pc
  rw [← inv_mul_cancel_right z a, mu _ pc.1 _ a1, (e.omega_compatibility K y j).2 _ pc.1 _ a1, r1, r2, one_mul,
    one_mul]
  exact a2

theorem qn1_of_qn0_c2_k2_k4_rk (l : BaseFacts) (hQN0 : PointFollowsPoint) (hC2 : C2) (hK2 : K2) (hK4 : K4) (hRK : ForgetTransportLiftCompatibility) : TwistNameFact1 := by
  intro e K _ x u j s t m n hm
  refine ⟨n, (hC2 e K x u j s t n).2 m hm, fun z hz z1 zc => ?_⟩
  obtain ⟨y, p, g, h, rfl⟩ := hm
  rw [← y.2.2 j n] at h
  have hp : profinitePathMap (fb x u) (cls p) ∈ P x y.1 := P.map (fb x u) (cls_mem p)
  have hq : e.w (profinitePathMap (fb x u) (cls p)) ∈ P _ _ := P.map (e.Wm K) hp
  rw [← (hRK e K x u).2.2.2 _ _ hp z hz, ← (hRK e K x j).2.2.2 _ _ hp z hz]
  generalize e.w (profinitePathMap (fb x u) (cls p)) = q at *
  refine (diagonalTwist_of_circle l hQN0 hC2 hK2 hK4 e K y.1 u j s t g n h).2.2 _
    (mem_Pi.2 (P.mul (P.mul hq (mem_Pi.1 hz)) (P.inv hq))) (by simp [z1]) ?_
  have := zc.map (MulAut.conj q)
  simpa [mul_assoc] using this

end PadicSections.GrothendieckTeichmullerTheory.R
