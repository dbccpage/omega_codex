import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing.Pairing
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup

noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.WeilPairingLegendre
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {G : (Unit × X.Φ → ℂ) → ℂ} {y : k} {r : ℕ}

def loc : Subring ((Unit × X.Φ → ℂ) → ℂ) where
  carrier := {G | Fn X.ι (stdLat X.Φ Unit) {0} G}
  one_mem' := (fn_one X 0).mono (by simp)
  zero_mem' := by simpa using ((fn_one X (n := Unit) 0).mono (B := {0}) (by simp)).smul (u := 0) (by simp)
  mul_mem' := Fn.mul
  add_mem' := Fn.add
  neg_mem' h := by simpa using Fn.smul h (u := -1) (by simp)

def disc : AddSubgroup k where
  carrier := {y | X.IsConn (stdLat X.Φ Unit) fun _ => y}
  zero_mem' w _ := ⟨1, w.isPrime.one_notMem, (mem_std X).2 (by simp [isIntegral_zero])⟩
  neg_mem' h w hw := (h w hw).imp fun a h => ⟨h.1, by simpa [mem_std] using h.2⟩
  add_mem' h h' w hw := by
    obtain ⟨a, a1, a2⟩ := h w hw
    obtain ⟨b, b1, b2⟩ := h' w hw
    refine ⟨a * b, w.isPrime.mul_notMem a1 b1, (mem_std X).2 fun i => ?_⟩
    refine (congrArg (IsIntegral ℤ) ?_).mp <| (b.isIntegral_coe.mul ((mem_std X).1 a2 i)).add (a.isIntegral_coe.mul ((mem_std X).1 b2 i))
    simp; ring

def tor (r : ℕ) : Submodule ℤ k := (disc X).toIntSubmodule ⊓ (integralClosure ℤ k).toSubmodule.comap (.mulLeft ℤ ((p : k) ^ r))

abbrev Tor (r : ℕ) : Type := tor X r ⧸ (integralClosure ℤ k).toSubmodule.comap (tor X r).subtype

instance : Fintype (Tor X r) := @Fintype.ofFinite _ (finite_quot (Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite ℤ (𝓞 k))))
  (NeZero.ne (p ^ r)) fun x h => by rw [nsmul_eq_mul, Nat.cast_pow]; exact h.2)

abbrev dir (σ : X.Φ) : Unit × X.Φ → ℂ := Pi.single ((), σ) 1

variable {X}

theorem mk_eq_iff (x : tor X r) (a : Tor X r) : Submodule.Quotient.mk x = a ↔ IsIntegral ℤ (x.1 - a.out.1) :=
  (Eq.congr_right a.out_eq.symm).trans (Submodule.Quotient.eq _)

theorem disc_tube {c : Chart X.ι (stdLat X.Φ Unit)} (h : 0 ∈ c.tube) (hy : y ∈ disc X) : pt X y ∈ c.tube :=
  (CMTypeData.IsConn.congr X X.isLevel_std c (x := 0) (y := fun _ => y) (by rwa [sub_zero]) (by rwa [map_zero])).1

theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem flat (P : X.Params) (hG : G ∈ loc X) (h0 : ∀ y ∈ tor X r, G (pt X y) = 0) (σ) :
    ‖X.ι (der (dir X σ) G 0)‖ ≤ ‖X.ι (P.ω σ)‖ * (p : ℝ)⁻¹ ^ r := by
  have ht : ∀ σ, Fn X.ι _ {0} (P.t σ) := fun σ => .of_isFn (P.isFn σ) (singleton_subset_iff.2 P.zero_mem)
  have t0 : ∀ a ∈ stdLat X.Φ Unit, ∀ σ, P.t σ a = 0 := fun a ha =>
    (P.zeros a (P.c.tube_subset_gen (zero_add a ▸ P.c.add_mem_tube P.zero_mem ha))).2 ha
  have row : ∀ G ∈ loc X, (∀ y ∈ tor X r, G (pt X y) = 0) → ∃ g : X.Φ → loc X,
      (∀ y ∈ tor X r, ∑ τ, (g τ).1 (pt X y) * P.t τ (pt X y) = 0) ∧ ∀ τ, der (dir X τ) G 0 = (g τ).1 0 * P.ω τ := fun G hG h0 => by
    obtain ⟨c, s, h⟩ := Fn.isFn hG
    have z : 0 ∈ (c.mul P.c).tube := by simp [s rfl, P.zero_mem]
    obtain ⟨g, hg, e⟩ := P.span Unit (c.mul P.c) (fun z h _ => ((c.gen_mul _).le h).2) (fun z h _ => ((c.tube_mul _).le h).2) z G (by
      obtain ⟨m, a, i, e⟩ := h
      refine ⟨m, _, (smul_add m c.H P.c.H).symm ▸ i.mul (P.c.int.pow m), fun z hz => ?_⟩
      obtain ⟨a, b⟩ := mul_ne_zero_iff.1 hz
      simp [e z a, Chart.mul, mul_pow, mul_div_mul_right _ _ (pow_ne_zero m b)])
    replace hg := fun τ => Fn.of_isFn (hg ((), τ)) (singleton_subset_iff.2 z)
    replace e : ∀ z ∈ (c.mul P.c).gen, G z = ∑ τ, g ((), τ) z * P.t τ z := fun z hz => by
      rw [e z hz, ← (pt X).map_zero, h0 0 (zero_mem _), zero_add, Fintype.sum_prod_type, Fintype.sum_unique]
    refine ⟨fun τ => ⟨_, hg τ⟩, fun y hy => (e _ (Chart.tube_subset_gen _ (disc_tube z hy.1))).symm.trans (h0 y hy), fun τ => ?_⟩
    rw [der, ((HasFDerivAt.fun_sum (u := .univ) fun τ _ => ((hg τ).an rfl).differentiableAt.hasFDerivAt.mul
      ((ht τ).an rfl).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
      (mem_of_superset ((Chart.isAff _).isOpen.mem_nhds (Chart.tube_subset_gen _ z)) e)).fderiv]
    simp [t0 0 (zero_mem _), P.deriv, Pi.single_apply]
  obtain ⟨g, g1, g2⟩ := row G hG h0
  choose M m1 m2 using fun τ => row _ ((ht τ).comp (loc X).one_mem (p ^ r • .id) (fun a h => nsmul_mem h (p ^ r)) (by simp))
    fun y hy => t0 _ (mem_div X fun _ => hy.2) τ
  let ev z : loc X →+* ℂ := (Pi.evalRingHom _ z).comp (loc X).subtype
  obtain ⟨δ, hδ⟩ : ∃ δ : loc X, ∀ z, δ.1 z = (updateRow (of fun a b => (M a b).1 z) σ fun b => (g b).1 z).det :=
    ⟨(updateRow M σ g).det, fun z => ((ev z).map_det _).trans (congrArg det (map_updateRow _))⟩
  obtain ⟨c, s, h⟩ := Fn.isFn δ.2
  have tr := X.norm_trace_le c h (a := p ^ r) (NeZero.ne _) (x := 0) (s (map_zero _))
    (Finset.univ.map ⟨fun (a : Tor X r) _ => a.out.1, fun a b e => Quotient.out_injective (Subtype.ext (congrFun e ()))⟩)
    (Finset.forall_mem_map.2 fun a _ => ⟨a.out.2.1, (mem_std X).2 fun _ => a.out.2.2⟩) fun y h1 h2 => by
      let x : tor X r := ⟨y (), h1, (mem_std X).1 h2 ()⟩
      refine ⟨_, ⟨Finset.mem_map_of_mem _ (Finset.mem_univ (Submodule.Quotient.mk x)), (mem_std X).2 fun _ => (mk_eq_iff x _).1 rfl⟩, fun _ h => ?_⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 h.1
      rw [(mk_eq_iff x a).2 ((mem_std X).1 h.2 ())]
  have zero : ∀ a : Tor X r, pt X a.out.1 ∈ stdLat X.Φ Unit ↔ 0 = a := fun a => by simpa [pt_mem] using (mk_eq_iff 0 a).symm
  have sum : ∑ a : Tor X r, δ.1 (pt X a.out.1) = δ.1 0 := by
    refine (Fintype.sum_eq_single 0 fun a ha => (hδ _).trans (exists_mulVec_eq_zero_iff.1 ⟨fun τ => P.t τ (pt X a.out.1),
      fun e => ha ((zero a).1 ((P.zeros _ (P.c.tube_subset_gen (disc_tube P.zero_mem a.out.2.1))).1 (congrFun e))).symm, funext fun τ => by
        by_cases e : τ = σ <;> simp only [mulVec, updateRow_apply, e, if_true, if_false]
        exacts [g1 _ a.out.2, m1 τ _ a.out.2]⟩)).trans ?_
    have := h.isReg.periodic ((zero 0).2 rfl) (c.tube_subset_gen (s rfl))
    rw [zero_add] at this
    exact this (c.tube_subset_gen (disc_tube (s rfl) (Quotient.out (0 : Tor X r)).2.1))
  have q0 : (p : ℂ) ^ r ≠ 0 := NeZero.ne _
  have M0 : (of fun a b => (M a b).1 0) = Matrix.diagonal fun _ => (p : ℂ) ^ r := by
    ext a b
    refine mul_right_cancel₀ (P.ω_ne b) ((m2 a b).symm.trans ?_)
    rw [der_comp _ ((ht a).an (map_zero _)), map_zero, der, P.deriv, LinearMap.smul_apply]
    by_cases e : a = b <;> simp [e, mul_comm]
  have d0 : δ.1 0 = (g σ).1 0 / p ^ r * ∏ _ : X.Φ, (p : ℂ) ^ r := by
    rw [hδ, M0, ← det_diagonal]
    refine Eq.trans ?_ (det_updateRow_sum _ σ fun b => (g b).1 0 / p ^ r)
    congr 2; ext b; simp [diagonal_apply, q0]
  simp only [Finset.sum_map, zero_add] at tr
  replace tr := (congrArg (‖X.ι ·‖) (sum.trans d0)).ge.trans tr
  have pos : (0 : ℝ) < (p : ℝ)⁻¹ ^ r := by have := NeZero.pos p; positivity
  simp only [map_mul, map_div₀, map_pow, map_natCast, norm_mul, norm_div, norm_pow, norm_p, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_unit, one_mul, mul_le_iff_le_one_left (pow_pos pos _), div_le_one pos] at tr
  rw [g2, map_mul, norm_mul, mul_comm]; gcongr

end ArtinSoluble.Z.K.WeilPairingLegendre
