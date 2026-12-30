import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace TurnRotationClass
open Classical

def e (t : unitInterval) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))

theorem e_norm (t : unitInterval) : ‖e t‖ = 1 := by
  have : (2 * Real.pi * Complex.I * (t : ℝ) : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, this, Complex.norm_exp_ofReal_mul_I]

theorem e_zero : e 0 = 1 := by simp [e]
theorem e_one : e 1 = 1 := by simp [e]
theorem e_cont : Continuous e := by unfold e; fun_prop

variable {I : Type} (A : Set I)

def Val (b : PlaneConfiguration I) (c : ℂ) : Prop := ∀ i ∈ A, ∀ k ∉ A, ‖b.1 i - c‖ < ‖b.1 k - c‖

def rf (b : PlaneConfiguration I) (c : ℂ) (t : unitInterval) (i : I) : ℂ :=
  if i ∈ A then c + e t * (b.1 i - c) else b.1 i

theorem rotationFamily_injective {b : PlaneConfiguration I} {c : ℂ} (h : Val A b c) (t : unitInterval) :
    Function.Injective (rf A b c t) := by
  have he : e t ≠ 0 := Complex.exp_ne_zero _
  have key : ∀ i ∈ A, ∀ k ∉ A, c + e t * (b.1 i - c) ≠ b.1 k := by
    intro i hi k hk hh
    have := h i hi k hk
    rw [← hh, add_sub_cancel_left, norm_mul, e_norm, one_mul] at this
    exact lt_irrefl _ this
  intro i k hik
  unfold rf at hik
  by_cases hi : i ∈ A <;> by_cases hk : k ∈ A
  · rw [if_pos hi, if_pos hk] at hik
    exact b.2 (sub_left_injective (mul_left_cancel₀ he (add_left_cancel hik)))
  · rw [if_pos hi, if_neg hk] at hik
    exact (key i hi k hk hik).elim
  · rw [if_neg hi, if_pos hk] at hik
    exact (key k hk i hi hik.symm).elim
  · rw [if_neg hi, if_neg hk] at hik
    exact b.2 hik

theorem rotationFamily_of_eq_one (b : PlaneConfiguration I) (c : ℂ) {t : unitInterval} (ht : e t = 1) : rf A b c t = b.1 := by
  funext i
  unfold rf
  split_ifs
  · rw [ht]; ring
  · rfl

def sq {b b' : PlaneConfiguration I} (q : Path b b') (z : C(unitInterval, ℂ)) (h : ∀ s, Val A (q s) (z s)) :
    C(unitInterval × unitInterval, PlaneConfiguration I) :=
  ⟨fun p => ⟨rf A (q p.1) (z p.1) p.2, rotationFamily_injective A (h p.1) p.2⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hq : Continuous fun p : unitInterval × unitInterval => (q p.1).1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp (q.continuous.comp continuous_fst))
    have hz : Continuous fun p : unitInterval × unitInterval => z p.1 :=
      z.continuous.comp continuous_fst
    unfold rf
    split_ifs
    · exact hz.add ((e_cont.comp continuous_snd).mul (hq.sub hz))
    · exact hq⟩

def Rot {b : PlaneConfiguration I} (c : ℂ) (γ : Path b b) : Prop := ∀ t, (γ t).1 = rf A b c t

theorem ex_rot {b : PlaneConfiguration I} {c : ℂ} (h : Val A b c) : ∃ γ : Path b b, Rot A c γ :=
  ⟨⟨(sq A (Path.refl b) (ContinuousMap.const _ c) (fun _ => h)).curry 0,
    Subtype.ext (rotationFamily_of_eq_one A b c e_zero), Subtype.ext (rotationFamily_of_eq_one A b c e_one)⟩, fun _ => rfl⟩

theorem core (hty : T.HomotopyStatement) {b b' : PlaneConfiguration I} (q : Path b b') (z : C(unitInterval, ℂ))
    (h : ∀ s, Val A (q s) (z s)) (γ : Path b b) (γ' : Path b' b')
    (hγ : Rot A (z 0) γ) (hγ' : Rot A (z 1) γ') : cls γ' * cls q = cls q * cls γ := by
  let S := sq A q z h
  let F : (S.curry 0).Homotopy (S.curry 1) := ⟨S, fun _ => rfl, fun _ => rfl⟩
  let p : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have H := (hty _ _ _ _ F 0 1).2 _ (cls_mem p)
  rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map] at H
  rw [cls_congr (F.evalAt 0) q (fun s => Subtype.ext (rotationFamily_of_eq_one A (q s) (z s) e_zero)),
    cls_congr (F.evalAt 1) q (fun s => Subtype.ext (rotationFamily_of_eq_one A (q s) (z s) e_one)),
    cls_congr (p.map (S.curry 1).continuous) γ' (fun s => Subtype.ext (by
      rw [hγ' s]; change rf A (q 1) (z 1) s = _; rw [q.target])),
    cls_congr (p.map (S.curry 0).continuous) γ (fun s => Subtype.ext (by
      rw [hγ s]; change rf A (q 0) (z 0) s = _; rw [q.source]))] at H
  exact H

theorem half {x y c d : ℂ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hc : ‖x - c‖ < ‖y - c‖)
    (hd : ‖x - d‖ < ‖y - d‖) : ‖x - (c + s * (d - c))‖ < ‖y - (c + s * (d - c))‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply] at hc hd ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hc hd ⊢
  rcases h0.eq_or_lt with rfl | h0
  · linarith
  · have a := mul_pos h0 (sub_pos.2 hd)
    have b := mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hc).le
    nlinarith

theorem same (hty : T.HomotopyStatement) {b : PlaneConfiguration I} {d : ℂ} (hd : Val A b d) (γ ρ : Path b b)
    (hγ : Turn A γ) (hρ : Rot A d ρ) : cls ρ = cls γ := by
  obtain ⟨c, r, h1, h2, h3⟩ := hγ
  have H := core A hty (Path.refl b) ⟨fun s => c + ((s : ℝ) : ℂ) * (d - c), by fun_prop⟩
    (fun s i hi k hk => half s.2.1 s.2.2 ((h1 i hi).trans (h2 k hk)) (hd i hi k hk)) γ ρ
    (by
      have : Rot A c γ := fun t => funext fun i => by
        unfold rf
        split_ifs with hi
        · exact (h3 t).1 i hi
        · exact (h3 t).2 i hi
      simpa using this)
    (by simpa using hρ)
  simpa [cls_refl] using H

end TurnRotationClass

theorem TurnRotationClass.main (hty : T.HomotopyStatement) : ModuliFrameLemmas.TurnTransport := by
  intro I _ A b b' q z γ γ' h hγ hγ'
  have v0 : TurnRotationClass.Val A b (z 0) := by
    have := h 0
    rwa [q.source] at this
  have v1 : TurnRotationClass.Val A b' (z 1) := by
    have := h 1
    rwa [q.target] at this
  obtain ⟨ρ, hρ⟩ := TurnRotationClass.ex_rot A v0
  obtain ⟨ρ', hρ'⟩ := TurnRotationClass.ex_rot A v1
  rw [← TurnRotationClass.same A hty v0 γ ρ hγ hρ, ← TurnRotationClass.same A hty v1 γ' ρ' hγ' hρ',
    ← TurnRotationClass.core A hty q z h ρ ρ' hρ hρ', mul_inv_cancel_right]

end PadicSections.GrothendieckTeichmullerTheory
