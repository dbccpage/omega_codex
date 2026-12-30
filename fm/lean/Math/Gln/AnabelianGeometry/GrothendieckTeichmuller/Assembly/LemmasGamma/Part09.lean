import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part06
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
private theorem eq_one_of_mem_cl_singleton_of_map_eq_one (l : BaseFacts) {Q : Type} [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q] (w : Q →ₜ* ProfiniteInt₃)
    {t e : Q} (he : e ∈ cl {t}) (hw : w e = 1) (ht : w t = zi 1 ∨ w t = zi (-1)) : e = 1 := by
  have zq := l.p1.zp Q ProfiniteInt₃ t
  have : e ∈ Set.range (zp t) := by rw [zq.2.2.2.2.2.2.2.1]; exact he
  obtain ⟨m, rfl⟩ := this
  rw [(zq.2.2.1 w m).1] at hw
  have hm : m = 1 := by
    rcases ht with h | h
    · rwa [h, l.p1.zh.2.2.1] at hw
    · rw [h, l.p1.zh.2.1, (l.p1.zp ProfiniteInt₃ ProfiniteInt₃ m).1] at hw
      simpa using hw
  have := zq.2.1 1 1
  rw [hm]; simpa using this
theorem tu_of_pm_me1_me2_hs (pm : AssemblyPremises) (h1 : MeridianConjugacyClass) (h2 : MeridianSecondProperty) (hs : HS) : TubeProperty := by
  intro K _ ι d f a1 a2 a3 a4 a5 D y a ty g x n z z' ok ⟨hz, ⟨u, mu, cu⟩, t0, w1⟩
    ⟨hz', ⟨u', mu', cu'⟩, t0', w1'⟩
  have l := pm.lib
  have H := (hs K ι d f a1 a2 a3 a4 a5 D y a ty).2
  obtain ⟨-, -, cj, tu, on⟩ := (h1 K ι d f a1 a2 a3 a4 a5 D y a ty g ok.1).2 u mu
  obtain ⟨k, hk, rfl⟩ := (cj u').1 mu'
  have t1 : IsClusterTwist _ _ (k.1⁻¹ * z'.1 * k.1) := MeridianAsymptotics.isT_mv' t0' (mem_Pi.1 (H k hk).1.1)
  obtain ⟨c, hc, ec⟩ := ((l.p3.cu _ (a.f0 a.b) none (x.map some) (by cases x <;> simp)).1 _ t0).2.1 _ t1
  obtain ⟨h, hh, ch, rfl⟩ := on c hc
  have c1 : Commute (k⁻¹ * z' * k) u := by
    have e := cu'.eq
    change _ * _ = _ * _
    calc k⁻¹ * z' * k * u = k⁻¹ * (z' * (k * u * k⁻¹)) * k := by group
      _ = u * (k⁻¹ * z' * k) := by rw [← e]; group
  have ce : Commute (k⁻¹ * z' * k * (h * z * h⁻¹)⁻¹) u :=
    c1.mul_left ((ch.mul_left cu.symm).mul_left ch.inv_left).inv_left
  have me : k⁻¹ * z' * k * (h * z * h⁻¹)⁻¹ ∈ a.H :=
    mul_mem (mul_mem (mul_mem (inv_mem hk) hz') hk) (inv_mem (mul_mem (mul_mem hh hz) (inv_mem hh)))
  have e1 : (k⁻¹ * z' * k * (h * z * h⁻¹)⁻¹).1 = 1 := mul_inv_eq_one.2 ec
  let i : D.Gr := ⟨_, ok.1⟩
  let j : D.Gr := ⟨_, ok.2.1⟩
  have ji : j ≠ i := fun e => by simpa [i, j] using e
  obtain ⟨⟨w, hw⟩, wd⟩ := l.p3.wd.2 _ none (some i) (some j) (some i) (by simp) (by simpa using ji)
  have we : w (k⁻¹ * z' * k * (h * z * h⁻¹)⁻¹).2.1 = 1 := by
    change w (k.2.1⁻¹ * z'.2.1 * k.2.1 * (h.2.1 * z.2.1 * h.2.1⁻¹)⁻¹) = 1
    simp only [map_mul, map_inv, w1 i j rfl rfl w hw, w1' i j rfl rfl w hw]
    rw [l.p1.zh.1 (w k.2.1)⁻¹, l.p1.zh.1 (w h.2.1)]; group
  have key : ∃ p : Option D.Gr, IsClusterTwist (cuspCondition₂ none (p.map some)) (a.f1 a.b) u.2.1 ∧
      (w u.2.1 = zi 1 ∨ w u.2.1 = zi (-1)) := by
    cases g with
    | none => exact ⟨none, tu none rfl, .inr (by rw [(wd w hw).2 _ _ _ (tu none rfl)]; simp [cnt, cuspCondition₂])⟩
    | some g =>
      exact ⟨some i, tu _ rfl, .inl (by rw [(wd w hw).2 _ _ _ (tu (some i) rfl)]; simp [cnt, cuspCondition₂, ji])⟩
  obtain ⟨p, tp, wu⟩ := key
  generalize he : k⁻¹ * z' * k * (h * z * h⁻¹)⁻¹ = e at ce me e1 we
  have c2 : e.2.1 * u.2.1 = u.2.1 * e.2.1 := congrArg (fun q : D.GG => q.2.1) ce.eq
  have e2 : e.2.1 = 1 := eq_one_of_mem_cl_singleton_of_map_eq_one l w
    (((l.p3.cu _ (a.f1 a.b) none (p.map some) (by cases p <;> simp)).1 _ tp).2.2.1 1 one_pos _
      ((H e me).2.2.2.1 e1) (by rw [pow_one, c2, mul_inv_cancel_right]; exact MeridianAsymptotics.sub_cl rfl)) we wu
  rw [h2 K ι d f a1 a2 a3 a4 a5 D y a ty g u ok mu e me ce e1 e2, mul_inv_eq_one] at he
  refine ⟨k * h, mul_mem hk hh, ?_⟩
  calc z' = k * (k⁻¹ * z' * k) * k⁻¹ := by group
    _ = _ := by rw [he]; group
end PadicSections.GrothendieckTeichmullerTheory.Y
end
