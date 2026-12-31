import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.QuadraticMap

noncomputable section

open Classical

namespace PadicSections.G.HomRankSetup

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians Matrix

variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A] {n n' : Type} [Fintype n] [Fintype n']

def sub0 (H : Set A) (hH : 0 ∈ H ∧ ∀ u ∈ H, ∀ w ∈ H, u + w ∈ H ∧ -u ∈ H) : AddSubgroup A where
  carrier := H
  zero_mem' := hH.1
  add_mem' := fun ha hb => (hH.2 _ ha _ hb).1
  neg_mem' := fun ha => (hH.2 _ ha _ ha).2

theorem setup (hPl : ParallelogramBiadditivity) (hRk2 : PosDefQuadraticPadicRankStatement) (H : Set A) (hH : 0 ∈ H ∧ ∀ u ∈ H, ∀ w ∈ H, u + w ∈ H ∧ -u ∈ H)
    (Q : A → ℚ) (hQ0 : ∀ u ∈ H, 0 ≤ Q u) (hQ1 : ∀ u ∈ H, Q u = 0 → u = 0)
    (hQ2 : ∀ u ∈ H, ∀ w ∈ H, Q (u + w) + Q (u - w) = 2 * Q u + 2 * Q w)
    (hQ3 : ∀ u ∈ H, ∃ m : ℤ, Q u = m)
    (mat : A → Matrix n' n ℚ_[l]) (hmadd : ∀ u w, mat (u + w) = mat u + mat w)
    (hmint : ∀ u i j, ‖mat u i j‖ ≤ 1)
    (hsat : ∀ u ∈ H, ∀ b : Matrix n' n ℚ_[l], (∀ i j, ‖b i j‖ ≤ 1) → mat u = (l : ℚ_[l]) • b →
      ∃ u' ∈ H, u = l • u') :
    ∃ (N : ℕ) (e : Fin N ≃ n' × n) (rr : sub0 H hH →+ (Fin N → ℤ_[l])),
      (∀ v k, (rr v k : ℚ_[l]) = mat v (e k).1 (e k).2) ∧ Module.Finite ℤ (sub0 H hH) ∧
      (∀ v : Fin N → ℤ_[l], (l : ℤ_[l]) • v ∈ Submodule.span ℤ_[l] (Set.range rr) →
        v ∈ Submodule.span ℤ_[l] (Set.range rr)) ∧
      (∀ u, (∀ i, (l : ℤ_[l]) ∣ rr u i) → ∃ u', u = l • u') ∧
      (∀ (m : ℤ) (u : sub0 H hH), m • u = 0 → m = 0 ∨ u = 0) := by
  set S0 := sub0 H hH
  have hmem : ∀ v : S0, (v : A) ∈ H := fun v => v.2
  have hq : ∀ v : S0, ∃ m : ℤ, Q v = m := fun v => hQ3 v (hmem v)
  choose q hqQ using hq
  have hpar : ∀ a b : S0, q (a + b) + q (a - b) = 2 * q a + 2 * q b := by
    intro a b
    have h := hQ2 a (hmem a) b (hmem b)
    have e1 := hqQ (a + b); have e2 := hqQ (a - b); have e3 := hqQ a; have e4 := hqQ b
    rw [AddSubgroup.coe_add] at e1
    rw [AddSubgroup.coe_sub] at e2
    have : ((q (a + b) + q (a - b) : ℤ) : ℚ) = ((2 * q a + 2 * q b : ℤ) : ℚ) := by
      push_cast; rw [← e1, ← e2, ← e3, ← e4]; exact h
    exact_mod_cast this
  obtain ⟨qq, hqq⟩ := PadicSections.G.ParallelogramLawQuadraticMapProof.quad_of hPl S0 q hpar
  have hpos : qq.PosDef := by
    intro v hv
    rw [hqq]
    have h0 : (0 : ℚ) ≤ q v := by rw [← hqQ]; exact hQ0 v (hmem v)
    have h1 : (q v : ℚ) ≠ 0 := by
      rw [← hqQ]; intro h; exact hv (Subtype.ext (hQ1 v (hmem v) h))
    have : (0 : ℚ) < q v := lt_of_le_of_ne h0 (Ne.symm h1)
    exact_mod_cast this
  have hm0 : mat 0 = 0 := by
    have h := hmadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  set N := Fintype.card (n' × n)
  let e : Fin N ≃ n' × n := (Fintype.equivFin (n' × n)).symm
  let rr : S0 →+ (Fin N → ℤ_[l]) :=
    { toFun := fun v k => ⟨mat v (e k).1 (e k).2, hmint _ _ _⟩
      map_zero' := by funext k; apply Subtype.ext; simp [hm0]
      map_add' := fun a b => by
        funext k; apply Subtype.ext
        show mat (↑(a + b)) (e k).1 (e k).2 = mat ↑a (e k).1 (e k).2 + mat ↑b (e k).1 (e k).2
        rw [AddSubgroup.coe_add, hmadd]; rfl }
  have hyp : ∀ u : S0, (∀ i, (l : ℤ_[l]) ∣ rr u i) → ∃ u', u = l • u' := by
    intro u hu
    choose c hc using hu
    let b : Matrix n' n ℚ_[l] := fun i j => (c (e.symm (i, j)) : ℚ_[l])
    have hb : ∀ i j, ‖b i j‖ ≤ 1 := fun i j => PadicInt.norm_le_one _
    have hmb : mat u = (l : ℚ_[l]) • b := by
      ext i j
      have := congrArg (fun x : ℤ_[l] => (x : ℚ_[l])) (hc (e.symm (i, j)))
      change mat u (e (e.symm (i, j))).1 (e (e.symm (i, j))).2 = _ at this
      rw [Equiv.apply_symm_apply, PadicInt.coe_mul, PadicInt.coe_natCast] at this
      rw [Matrix.smul_apply, smul_eq_mul]
      exact this
    obtain ⟨u', hu'H, hu'⟩ := hsat u (hmem u) b hb hmb
    exact ⟨⟨u', hu'H⟩, Subtype.ext (by simpa using hu')⟩
  obtain ⟨hfin, hspan⟩ := hRk2 l S0 qq N rr hpos hyp
  have htf : ∀ (m : ℤ) (u : S0), m • u = 0 → m = 0 ∨ u = 0 := by
    intro m v hmv
    by_contra hne
    push Not at hne
    obtain ⟨hm, hv⟩ := hne
    have h1 := hpos v hv
    have h2 : qq (m • v) = (m * m) • qq v := qq.map_smul m v
    rw [hmv, QuadraticMap.map_zero, smul_eq_mul] at h2
    exact mul_ne_zero (mul_ne_zero hm hm) h1.ne' h2.symm
  exact ⟨N, e, rr, fun v k => rfl, hfin, hspan, hyp, htf⟩

end PadicSections.G.HomRankSetup
