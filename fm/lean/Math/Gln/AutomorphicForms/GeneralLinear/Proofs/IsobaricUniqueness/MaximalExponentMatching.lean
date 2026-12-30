import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IdeleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric Topology
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricSumUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.IsobaricUniqueness

variable {k : Type} [Field k] [NumberField k]

theorem one_lt_placeNorm₄ (hq : NumberFieldPlaces.St_q1) (p : PlaceExponentPair k) : 1 < Qp p := by
  unfold Qp
  exact one_lt_pow₀ (by linarith [(hq k).1 p.1]) p.2.ne_zero

theorem ev_add (a b : Multiset (ℝ × Sys k)) (v : Pl k) : ev (a + b) v = ev a v + ev b v := by
  simp only [ev, Multiset.add_bind]

theorem ps_ev (hq : NumberFieldPlaces.St_q1) (m : Multiset (ℝ × Sys k)) (p : PlaceExponentPair k) :
    ps 1 (ev m) p = (m.map fun x => ((Qp p ^ x.1 : ℝ) : ℂ) * ps 1 x.2 p).sum := by
  have hq0 : 0 ≤ q p.1 := by linarith [(hq k).1 p.1]
  simp only [ps, ev, one_mul, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul_pow]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  rw [Multiset.sum_map_mul_right, mul_comm]
  congr 1
  rw [← Complex.ofReal_pow, ← Real.rpow_mul_natCast hq0, Qp, ← Real.rpow_natCast_mul hq0]
  congr 2; ring

theorem core (hpo : DirichletAnalysis.St_pole) (hq : NumberFieldPlaces.St_q1) (hpair : EulerProductPoles.St_pair) (Θ : CuspFormTheory) (hΘ : Θ.Ok)
    (T : Finset (Pl k)) (m m' : Multiset (ℝ × Sys k)) (hc : ∀ x ∈ m + m', Θ.Cusp T x.2)
    (hev : ∀ v ∉ T, ev m v = ev m' v) (x₀ : ℝ × Sys k) (hx₀ : x₀ ∈ m)
    (hmax : ∀ x ∈ m + m', x.1 ≤ x₀.1) :
    ∃ x ∈ m', x.1 = x₀.1 ∧ EqOff T x.2 x₀.2 := by
  have hP := hpo (PlaceExponentPair k) Qp (one_lt_placeNorm₄ hq)
  let G : ℝ × Sys k → PlaceExponentPair k → ℂ := fun x p =>
    ((Qp p ^ (x.1 - x₀.1) : ℝ) : ℂ) * (ps 1 x.2 p * conj (ps 1 x₀.2 p))
  let c : ℝ × Sys k → ℂ := fun x => ((if x.1 = x₀.1 ∧ EqOff T x.2 x₀.2 then 1 else 0 : ℕ) : ℂ)
  have hb : Θ.Cusp T x₀.2 := hc x₀ (Multiset.mem_add.mpr (Or.inl hx₀))
  have hG : ∀ x ∈ m + m', PoleOn Qp (Ici 1) (lw T (G x)) (c x) := by
    intro x hx
    have h2 := hpair Θ hΘ k T x.2 x₀.2 (hc x hx) hb
    rcases (hmax x hx).lt_or_eq with hlt | heq
    · have h3 := hP.down _ _ (x₀.1 - x.1) (by linarith) h2
      have hc0 : c x = 0 := by simp [c, hlt.ne]
      rw [hc0]
      convert h3 using 1
      funext p
      simp only [lw, G]
      split_ifs
      · simp
      · rw [show x.1 - x₀.1 = -(x₀.1 - x.1) by ring]; push_cast; ring
    · have hc1 : c x = if EqOff T x.2 x₀.2 then 1 else 0 := by
        simp only [c, heq, true_and]; split_ifs <;> simp
      rw [hc1]
      have h2' : PoleOn Qp (Ici 1) (lw T fun p => ps 1 x.2 p * conj (ps 1 x₀.2 p)) _ := h2
      convert h2' using 1
      funext p
      simp [lw, G, heq]
  have hm := hP.sum _ m (Ici 1) (fun x => lw T (G x)) c
    (fun x hx => hG x (Multiset.mem_add.mpr (Or.inl hx)))
  have hm' := hP.sum _ m' (Ici 1) (fun x => lw T (G x)) c
    (fun x hx => hG x (Multiset.mem_add.mpr (Or.inr hx)))
  have htot := hP.add _ _ _ _ _ hm (hP.smul _ _ _ (-1) hm')
  have hzero : PoleOn Qp (Ici 1) (fun _ : PlaceExponentPair k => (0 : ℂ)) 0 :=
    hP.mono (Ioi 0) (Ici 1) _ _ (fun t (ht : (1:ℝ) ≤ t) => lt_of_lt_of_le one_pos ht) (hP.conv (fun _ => 0) 0 (fun t _ => by simp))
  have hfun : (fun p => (m.map fun x => lw T (G x) p).sum + -1 * (m'.map fun x => lw T (G x) p).sum) =
      fun _ => (0 : ℂ) := by
    funext p
    by_cases hp : p.1 ∈ T
    · simp [lw, hp]
    · have key : ∀ mm : Multiset (ℝ × Sys k), (mm.map fun x => lw T (G x) p).sum =
          (((Qp p ^ (-x₀.1) : ℝ) : ℂ) * conj (ps 1 x₀.2 p) * ((Real.log (q p.1) : ℝ) : ℂ)) * ps 1 (ev mm) p := by
        intro mm
        rw [ps_ev hq, ← Multiset.sum_map_mul_left]
        congr 1
        apply Multiset.map_congr rfl
        intro x _
        simp only [lw, if_neg hp, G]
        rw [show x.1 - x₀.1 = x.1 + -x₀.1 by ring, Real.rpow_add (by linarith [one_lt_placeNorm₄ hq p] : 0 < Qp p)]
        push_cast; ring
      rw [key, key]
      have e : ps 1 (ev m) p = ps 1 (ev m') p := by simp only [ps, hev p.1 hp]
      rw [e]; ring
  have htot' : PoleOn Qp (Ici 1) (fun _ : PlaceExponentPair k => (0 : ℂ)) ((m.map c).sum + -1 * (m'.map c).sum) := by
    rw [← hfun]; exact htot
  have hu := hP.uniq _ _ _ htot' hzero
  by_contra hne
  have hm'0 : (m'.map c).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    simp only [c]
    rw [if_neg (fun h => hne ⟨x, hx, h.1, h.2⟩)]
    simp
  have hm0 : (m.map c).sum ≠ 0 := by
    have e : (m.map c).sum =
        (((m.map fun x => if x.1 = x₀.1 ∧ EqOff T x.2 x₀.2 then 1 else 0 : Multiset ℕ)).sum : ℂ) := by
      rw [Nat.cast_multiset_sum, Multiset.map_map]; rfl
    rw [e, Nat.cast_ne_zero]
    have h1 : 1 ∈ (m.map fun x => if x.1 = x₀.1 ∧ EqOff T x.2 x₀.2 then 1 else 0 : Multiset ℕ) :=
      Multiset.mem_map.mpr ⟨x₀, hx₀, if_pos ⟨rfl, fun _ _ => rfl⟩⟩
    exact Nat.one_le_iff_ne_zero.mp (Multiset.le_sum_of_mem h1)
  rw [hm'0, mul_zero, add_zero] at hu
  exact hm0 hu

end GeneralLinearForms.Proofs₂.IsobaricSumUniqueness
