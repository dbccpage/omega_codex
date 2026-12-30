import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Deck
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem diagonalVector_apply (c : ℝ) (k : Fin 2) : dg c k = c := by fin_cases k <;> rfl
private theorem v0k (k : Fin 2) : v0 k = 2 / 3 := diagonalVector_apply _ k

private theorem rightMatrixMul_apply₂ (v : V) (g : SL(2, ℤ)) (k : Fin 2) : rm v g k = v 0 * g.1 0 k + v 1 * g.1 1 k := by
  simp [rm, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem ar (q : ℕ) (hq : q.Prime) (a d t : ℤ) (h3 : 3 < q) (ha : a ≠ 0) (hl : a.natAbs < q)
    (h : (2 / 3 + 2 * a / q : ℝ) * d = 2 * t) : (3 : ℤ) ∣ d ∧ (q : ℤ) ∣ d := by
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h1 : ((q : ℝ) + 3 * a) * d = 3 * q * t := by field_simp at h; linarith
  have h2 : ((q : ℤ) + 3 * a) * d = 3 * q * t := by exact_mod_cast h1
  have n3 : ¬ (3 : ℕ) ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h; omega
  constructor
  · have : (3 : ℤ) ∣ q * d := ⟨q * t - a * d, by linarith⟩
    rcases Int.prime_three.dvd_or_dvd this with h | h
    · exact absurd (by exact_mod_cast h) n3
    · exact h
  · have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
    have : (q : ℤ) ∣ 3 * (a * d) := ⟨3 * t - d, by linarith⟩
    rcases hp.dvd_or_dvd this with h | h
    · have := Int.le_of_dvd (by norm_num) h; omega
    · rcases hp.dvd_or_dvd h with h | h
      · have := Nat.le_of_dvd (Int.natAbs_pos.2 ha) (Int.natCast_dvd.1 h); omega
      · exact h

private theorem base (e : El) {K J : Type} [Finite K] [Finite J] (x : X K) (y : X J) (h : x.1.1 = y.1.1) :
    fg .inl (e.Wm K x) = fg .inl (e.Wm J y) := by
  obtain ⟨a, ha, ea⟩ := e.cov.rep K x
  obtain ⟨b, hb, eb⟩ := e.cov.rep J y
  rw [ea, eb, fg_mk, fg_mk]
  congr 1
  refine Subtype.ext (funext fun k => ?_)
  change a.1 (.inl k) = b.1 (.inl k)
  rw [ha, hb]
  simp only [Sum.elim_inl, h]

private theorem gr (e : El) {K J : Type} [Finite K] [Finite J] (a : RationalFamilyMaps K J) (q q' : ℕ) (hq : q.Prime) (hq' : q'.Prime)
    (i : K) (m : ℤ) (hm : a.ρ (some i) * a.n = m) (h3 : 3 < q) (h3' : 3 < q') (hl : m.natAbs < q) (hl' : a.n < q')
    (z z' : RationalTupleSpace a.ρ) (hw : z.1.1.1.2 () = dg (2 * a.n / q)) (hw' : z'.1.1.1.2 () = dg (2 * a.n / q))
    (hu : z.1.2.1.2 none = v0 + dg (2 * a.n / q')) (hu' : z'.1.2.1.2 none = v0 + dg (2 * a.n / q'))
    (hW : e.Wm _ z.1.2 = e.Wm _ z'.1.2) : e.FibreMapGraph _ (a.ψ z) ⊆ e.FibreMapGraph _ (a.ψ z') := by
  obtain ⟨g, s, t, hd⟩ := (e.cov.fib _ _ _).1 hW
  obtain ⟨h, hh⟩ := exists_deckMap_of_gammaTwo (Option K) g s t hd.1
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have q0' : (q' : ℝ) ≠ 0 := by exact_mod_cast hq'.ne_zero
  have n0 := a.den.1.1
  have m0 : m ≠ 0 := by
    rintro rfl
    have := (a.two.adm.1.1 (some i)).1
    have h2 : (a.n : ℚ) ≠ 0 := by exact_mod_cast n0.ne'
    exact mul_ne_zero this h2 (by simpa using hm)
  have hmr : (a.ρ (some i) : ℝ) * a.n = m := by exact_mod_cast hm
  have hn : ∀ k, (2 / 3 + 2 * ((a.n : ℤ) : ℝ) / q' : ℝ) * ((1 - s none * (g.1 0 k + g.1 1 k) : ℤ) : ℝ) = 2 * t none k := by
    intro k
    have := congrFun (hd.2.2 none) k
    simp only [hu, hu', Pi.add_apply, Pi.smul_apply, smul_eq_mul, rightMatrixMul_apply₂, v0k, diagonalVector_apply] at this
    push_cast at this ⊢
    linear_combination this
  have hi : ∀ k, (2 / 3 + 2 * (m : ℝ) / q : ℝ) * ((1 - s (some i) * (g.1 0 k + g.1 1 k) : ℤ) : ℝ) = 2 * t (some i) k := by
    intro k
    have := congrFun (hd.2.2 (some i)) k
    simp only [z.2.2, z'.2.2, hw, hw', Pi.add_apply, Pi.smul_apply, smul_eq_mul, rightMatrixMul_apply₂, v0k, diagonalVector_apply] at this
    rw [← hmr]
    push_cast at this ⊢
    linear_combination this
  have an := fun k => ar q' hq' a.n _ _ h3' (by omega) (by simpa using hl') (hn k)
  have ai := fun k => ar q hq m _ _ h3 m0 hl (hi k)
  have hs : s (some i) = s none := by
    have h1 := (an 0).1
    have h2 := (ai 0).1
    rcases Int.units_eq_one_or (s none) with e1 | e1 <;> rcases Int.units_eq_one_or (s (some i)) with e2 | e2 <;>
      rw [e1] at h1 ⊢ <;> rw [e2] at h2 ⊢ <;> simp at h1 h2 <;> omega
  rw [hs] at ai
  choose d1 hd1 using fun k => (an k).1
  choose d2 hd2 using fun k => (an k).2
  choose d3 hd3 using fun k => (ai k).2
  choose A hA using a.den.2.1.2
  choose B hB using a.den.2.2.2
  have ht : ∀ y : X (Option K), y.1.1 = z.1.2.1.1 → (h y).1.1 = z'.1.2.1.1 := fun y hy =>
    smul_left_cancel g (by rw [← (hh y).2.1, ← hd.2.1, hy])
  let H : C(MovingPointFibre z.1.2 none, MovingPointFibre z'.1.2 none) :=
    ⟨fun y => ⟨h y.1, ht _ y.2.1, fun i hi => by rw [(hh y.1).2.2, hd.2.2, y.2.2 i hi]⟩,
      (h.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have H0 : H (fb0 _ _) = fb0 _ _ :=
    Subtype.ext (Subtype.ext (Prod.ext (ht _ rfl) (funext fun i => ((hh z.1.2).2.2 i).trans (hd.2.2 i).symm)))
  have E1 : (e.Wm _).comp ((fb z'.1.2 none).comp H) = (e.Wm _).comp (fb z.1.2 none) :=
    ContinuousMap.ext fun y => ((e.cov.fib _ _ _).2 ⟨g, s, t, hh y.1⟩).symm
  have E2 : (e.Wm _).comp ((a.ψ z').comp H) = (e.Wm _).comp (a.ψ z) := by
    refine ContinuousMap.ext fun y => ((e.cov.fib _ (a.ψ z y) (a.ψ z' (H y))).2
      ⟨g, fun _ => s none, fun j k => d1 k + A j * d2 k + B j * d3 k, hd.1, ?_, fun j => ?_⟩).symm
    · rw [((a.h z).2.2.1 y).1, ((a.h z').2.2.1 _).1]; exact hd.2.1
    · rw [((a.h z).2.2.1 y).2, ((a.h z').2.2.1 _).2, show (H y).1.1.2 none = _ from (hh y.1).2.2 none]
      funext k
      have h0 := hn k
      have h1 := congrArg (Int.cast : ℤ → ℝ) (hd1 k)
      have h2 := congrArg (Int.cast : ℤ → ℝ) (hd2 k)
      have h4 := congrArg (Int.cast : ℤ → ℝ) (hd3 k)
      have h5 : (a.α j : ℝ) * a.n = A j := by exact_mod_cast hA j
      have h6 : (a.β j : ℝ) * a.n = B j := by exact_mod_cast hB j
      have h7 : (q : ℝ) * (q : ℝ)⁻¹ = 1 := mul_inv_cancel₀ q0
      have h8 : (q' : ℝ) * (q' : ℝ)⁻¹ = 1 := mul_inv_cancel₀ q0'
      simp only [hw, hw', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rightMatrixMul_apply₂, v0k, diagonalVector_apply]
      push_cast at h0 h1 h2 h4 ⊢
      rw [← h5, ← h6]
      linear_combination (-(a.α j : ℝ)) * h0 + (2 / 3) * h1 + (2 * (a.α j : ℝ) * a.n / q') * h2 +
        (2 * (a.β j : ℝ) * a.n / q) * h4 + 2 * (a.α j : ℝ) * a.n * d2 k * h8 + 2 * (a.β j : ℝ) * a.n * d3 k * h7
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨profinitePathMap H r, mem_Pi.2 (H0 ▸ P.map H (mem_Pi.1 hr)), ?_⟩
  simp only [El.w, ← profinitePathMap_comp, E1, E2]

theorem deckMapNormalisation2_of_graphTransport (_l : BaseFacts) (_h0 : E0) (ry : GraphTransport₂) : DeckMapNormalisation2 := by
  intro e K J _ _ hJ a
  obtain ⟨j0⟩ := hJ
  obtain ⟨i, -⟩ := (a.two.pos j0).2
  obtain ⟨m, hm⟩ := a.den.1.2 (some i)
  obtain ⟨χ, Ψ, ψ, -, h1, h2⟩ := ry e K J a.ρ a.α a.β a.η a.two
  obtain rfl : ψ = a.ψ := funext fun z => ContinuousMap.ext fun y => Subtype.ext (Prod.ext
    (((h1 z).2.1 y).1.trans ((a.h z).2.2.1 y).1.symm)
    (funext fun j => (((h1 z).2.1 y).2 j).trans (((a.h z).2.2.1 y).2 j).symm))
  filter_upwards [eventually_gt_atTop 3, eventually_gt_atTop m.natAbs] with q h3 hl hq
  filter_upwards [eventually_gt_atTop 3, eventually_gt_atTop a.n] with q' h3' hl' hq'
  rintro z ⟨-, hw, hu⟩ γ ⟨y1, y2⟩ ⟨x', p, hp, hW, rfl⟩ ⟨u', p', hp', hW', rfl⟩
  let S : C(X (Option K), RationalTupleSpace a.ρ) := ⟨fun x => ⟨(⟨(x.1.1, z.1.1.1.2), z.1.1.2⟩, ⟨(x.1.1, z.1.2.1.2), z.1.2.2⟩), rfl, z.2.2⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)) _ <;> fun_prop⟩
  have S0 : S z.1.2 = z := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext z.2.1 rfl)) rfl)
  have Sp : ∀ s, (S (p s)).1.2 = p s := fun s => Subtype.ext (Prod.ext rfl (hp s).2.symm)
  have S1 : (S x').1.2 = x' := by simpa using Sp 1
  have hP : profinitePathMap S (cls p) ∈ P z (S x') := by
    have := P.map S (cls_mem p)
    rwa [S0] at this
  have c1 : profinitePathMap χ (profinitePathMap S (cls p)) = cls p := by
    rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun s => (h1 (S (p s))).1.trans (Sp s)
  have c2 : profinitePathMap Ψ (profinitePathMap S (cls p)) = cls p' := by
    rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
    refine cls_congr _ _ fun s => (h1 (S (p s))).2.2.1.trans (Subtype.ext (Prod.ext ?_ (funext fun j => ?_)))
    · exact (((a.h _).2.2.1 _).1.trans (hp s).1).trans (hp' s).1.symm
    · rw [(hp' s).2, (a.h z).2.2.2, ((a.h _).2.2.1 _).2, ((a.h _).2.2.1 _).2]; rfl
  have hW2 : e.Wm _ (S x').1.2 = e.Wm _ z.1.2 := by rw [S1]; exact hW
  have g1 := gr e a q q' hq hq' i m hm h3 h3' hl hl' z (S x') hw hw hu hu hW2.symm
  have g2 := gr e a q q' hq hq' i m hm h3 h3' hl hl' (S x') z hw hw hu hu hW2
  refine ⟨mem_Pi.2 ?_, mem_Pi.2 ?_, ?_, fun g hg => ⟨g2 ?_, ?_⟩⟩
  · have := P.map (e.Wm _) (cls_mem p)
    rwa [hW] at this
  · have := P.map (e.Wm _) (cls_mem p')
    rwa [hW'] at this
  · simp only [El.w, gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun s => base e _ _ ((hp s).1.trans (hp' s).1.symm)
  · have := h2 _ _ _ hP g hg
    rwa [c1, c2] at this
  · have := h2 _ _ _ (P.inv hP) g (g1 hg)
    simp only [El.w, map_inv, c1, c2] at this
    simpa only [El.w, Prod.inv_mk, inv_inv] using this

end PadicSections.GrothendieckTeichmullerTheory.R
