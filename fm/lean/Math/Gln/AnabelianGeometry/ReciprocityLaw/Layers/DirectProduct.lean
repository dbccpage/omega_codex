import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.SurfaceGroups.ProfiniteMaps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.DirectProduct
open Matrix

def Wreath := (Fin 3 → ℤ_[2]) × Fin 3
deriving TopologicalSpace

namespace Wreath

instance instGroup : Group Wreath where
  mul u v := (fun s => u.1 s + v.1 (s + u.2), u.2 + v.2)
  one := (0, 0)
  inv u := (fun s => -u.1 (s + -u.2), -u.2)
  mul_assoc u v w := Prod.ext (funext fun s => (add_assoc _ _ _).trans
    (congrArg (fun t => u.1 s + (v.1 (s + u.2) + w.1 t)) (add_assoc s u.2 v.2).symm))
    (add_assoc u.2 v.2 w.2)
  one_mul u := Prod.ext (funext fun s => (zero_add _).trans (congrArg u.1 (add_zero s)))
    (zero_add u.2)
  mul_one u := Prod.ext (funext fun _ => add_zero _) (add_zero u.2)
  inv_mul_cancel u := Prod.ext (funext fun _ => neg_add_cancel _) (neg_add_cancel u.2)

instance instCompactSpace : CompactSpace Wreath := inferInstanceAs (CompactSpace (_ × _))

instance instT2Space : T2Space Wreath := inferInstanceAs (T2Space (_ × _))

instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace Wreath := inferInstanceAs (TotallyDisconnectedSpace (_ × _))

instance instIsTopologicalGroup : IsTopologicalGroup Wreath := by
  have h : Continuous fun u : (Fin 3 → ℤ_[2]) × Fin 3 => u.1 u.2 :=
    continuous_prod_of_discrete_right.2 continuous_apply
  exact {
    continuous_mul := .prodMk (continuous_pi fun s =>
      ((continuous_apply s).comp continuous_fst.fst).add
        (h.comp (continuous_snd.fst.prodMk (continuous_const.add continuous_fst.snd))))
      (continuous_fst.snd.add continuous_snd.snd)
    continuous_inv := .prodMk (continuous_pi fun s =>
      (h.comp (continuous_fst.prodMk (continuous_const.add continuous_snd.neg))).neg)
      continuous_snd.neg }

def base : OpenSubgroup Wreath where
  carrier := {u | u.2 = 0}
  one_mem' := rfl
  mul_mem' hu hv := congrArg₂ (· + ·) hu hv
  inv_mem' hu := congrArg Neg.neg hu
  isOpen' := (isOpen_discrete {(0 : Fin 3)}).preimage continuous_snd

def coordinate (u : Wreath) : ℚ_[2] := u.1 0

theorem continuous_coordinate : Continuous coordinate :=
  continuous_subtype_val.comp ((continuous_apply 0).comp continuous_fst)

theorem coordinate_mul {u : Wreath} (hu : u ∈ base) (v : Wreath) :
    coordinate (u * v) = coordinate u + coordinate v :=
  congrArg (fun t => (u.1 0 : ℚ_[2]) + v.1 (0 + t)) (show u.2 = 0 from hu)

theorem coordinate_eq_zero {u : Wreath} (hu : u ∈ base) (h : u ^ 3 = 1) : coordinate u = 0 := by
  have : coordinate (u ^ 3) = 0 := congrArg coordinate h
  rw [pow_three, coordinate_mul hu, coordinate_mul hu] at this
  linear_combination this / 3

theorem exists_triangle : ∃ x y z : Wreath, x ^ 3 = 1 ∧ y ^ 3 = 1 ∧ z ^ 3 = 1 ∧ x * (y * z) = 1 ∧
    x * z⁻¹ ∈ base ∧ coordinate (x * z⁻¹) ≠ 0 := by
  let r (v : Fin 3 → ℤ) : Wreath := (fun s => v s, 1)
  have h (u v w : Fin 3 → ℤ) (h : ∀ s, u s + (v (s + 1) + w (s + 1 + 1)) = 0) :
      r u * (r v * r w) = 1 := Prod.ext (funext fun s =>
    show (u s + (v (s + 1) + w (s + 1 + 1)) : ℤ_[2]) = 0 from mod_cast h s) rfl
  simp only [pow_three]
  exact ⟨r ![1, -1, 0], r ![0, -1, 1], r 0, h _ _ _ (by decide), h _ _ _ (by decide),
    h _ _ _ (by decide), h _ _ _ (by decide), add_neg_cancel (1 : Fin 3),
    show ((((1 : ℤ) + -(0 : ℤ) : ℤ_[2])) : ℚ_[2]) ≠ 0 by simp⟩

end Wreath

variable {G : Type} [Group G] [TopologicalSpace G] {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}

theorem isSurfacePresentation_comp {H : Type} [Group H] [TopologicalSpace H] (e : G ≃ₜ* H)
    (h : IsSurfacePresentation a b c) : IsSurfacePresentation (e ∘ a) (e ∘ b) (e ∘ c) := by
  refine ⟨?_, fun Q _ _ a' b' c' hw => ?_⟩
  · rw [← map_one e, ← h.1]
    simp [surfaceWord, map_list_prod, Function.comp_def]
  obtain ⟨f, ⟨hf, hv⟩, hu⟩ := h.2 Q a' b' c' hw
  refine ⟨f.comp e.symm, ⟨hf.comp_continuous e.symm.continuous, ?_⟩, fun f' hf' => ?_⟩
  · simpa [Function.comp_def] using hv
  · ext x
    simp [← hu (f'.comp e) ⟨hf'.1.comp_continuous e.continuous, hf'.2⟩]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem exists_hom_wreath (h : IsSurfacePresentation a b c) (hgn : 2 < 2 * g + n) :
    ∃ (φ : G →* Wreath) (x : G), Continuous φ ∧ (∀ i, φ (c i) ^ 3 = 1) ∧ φ x ∈ Wreath.base ∧
      (φ x).coordinate ≠ 0 := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz, hne⟩ := Wreath.exists_triangle
  rw [Extension.isSurfacePresentation_iff] at h
  obtain _ | g := g
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨φ, hφ, -, -, hc⟩ := AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups.exists_continuous_hom_of_rel_eq_one (D := Wreath) h (a := 1) (b := 1)
      (ξ := Fin.cons x (Fin.cons y (Fin.cons z 1))) (by simpa [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel] using hxyz)
    refine ⟨φ, c 0 * (c (.succ (.succ 0)))⁻¹, hφ, ?_, ?_⟩
    · simp only [hc, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      exact ⟨hx, hy, hz, fun _ => one_pow 3⟩
    · simpa only [map_mul, map_inv, hc, Fin.cons_zero, Fin.cons_succ] using hne
  · obtain ⟨φ, hφ, ha, -, hc⟩ := AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups.exists_continuous_hom_of_rel_eq_one h (a := fun _ => x * z⁻¹) (b := 1)
      (ξ := fun _ => 1) (by simp [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel])
    exact ⟨φ, a 0, hφ, by simp [hc], by rwa [ha]⟩

variable (K : Type) [Field K] [NumberField K]

variable (c) in
abbrev extension : Extension K where
  E := G × GaloisGroup K
  proj := .snd _ _
  continuous := continuous_snd
  surjective := Prod.snd_surjective
  cuspGroups := {I | ∃ (i : Fin n) (d : G),
    I = (Subgroup.zpowers (d * c i * d⁻¹, 1)).topologicalClosure}

theorem hasType (h : IsSurfacePresentation a b c) : (extension c K).HasType g n := by
  let e : G ≃ₜ* (extension c K).Δ :=
    { toFun x := ⟨(x, 1), rfl⟩
      invFun x := x.1.1
      right_inv x := Subtype.ext (Prod.ext rfl x.2.symm)
      map_mul' _ _ := rfl }
  refine ⟨_, _, _, isSurfacePresentation_comp e h, Set.ext fun I => exists_congr fun i => ?_⟩
  rw [e.surjective.exists]
  rfl

theorem isHyperbolic (h : IsSurfacePresentation a b c) (hgn : 2 < 2 * g + n) :
    (extension c K).IsHyperbolic where
  type := ⟨g, n, hgn, hasType K h⟩
  conj_mem := by
    rintro e x ⟨_, ⟨i, d, rfl⟩, hx⟩
    refine ⟨_, ⟨i, e.1 * d, rfl⟩, map_mem_closure (f := fun y => e * y * e⁻¹) (by fun_prop) hx ?_⟩
    rintro _ ⟨m, rfl⟩
    refine ⟨m, .trans (congrArg (· ^ m) (Prod.ext ?_ ?_)) conj_zpow⟩ <;> simp [mul_assoc]

theorem exists_trivial_layer (h : IsSurfacePresentation a b c) (hgn : 2 < 2 * g + n) :
    ∃ (Y : (extension c K).Level) (V : Y.Layer 2), V.N ≠ 0 ∧ ∀ σ, V.ρ σ = 1 := by
  obtain ⟨φ, x, hφ, hc, hx, hne⟩ := exists_hom_wreath h hgn
  obtain ⟨Y, hY⟩ := (extension c K).exists_level
    (Wreath.base.comap (φ.comp (.fst _ _)) (hφ.comp continuous_fst))
  have hR (e : G × GaloisGroup K) : e ∈ Y.R ↔ φ e.1 ∈ Wreath.base := by rw [hY]; rfl
  obtain ⟨V⟩ := (isHyperbolic K h hgn).nonempty_layer Y 2
  refine ⟨Y, V, fun hN => ?_, fun σ => ?_⟩
  · have hcusp : ∀ e ∈ (extension c K).cuspidal, φ e.1 ^ 3 = 1 := by
      rintro e ⟨_, ⟨i, d, rfl⟩, he⟩
      refine closure_minimal (t := {e : G × GaloisGroup K | φ e.1 ^ 3 = 1}) ?_
        (isClosed_eq (by fun_prop) continuous_const) he
      rintro _ ⟨m, rfl⟩
      show φ ((d * c i * d⁻¹) ^ m) ^ 3 = 1
      rw [map_zpow, ← zpow_natCast, zpow_comm, zpow_natCast]
      simp [hc]
    obtain ⟨v, hv⟩ := V.exists_dotProduct_cls (fun e => (φ e.1).coordinate)
      (Wreath.continuous_coordinate.comp (hφ.comp continuous_fst)).continuousOn
      (fun e he e' _ => by simp [Wreath.coordinate_mul ((hR e).1 he.1)])
      fun e he hi => Wreath.coordinate_eq_zero ((hR e).1 he.1) (hcusp e hi)
    exact hne ((hv (x, 1) ⟨(hR _).2 hx, rfl⟩).trans
      (Finset.sum_eq_zero fun i _ => (i.cast hN).elim0))
  · let r : Y.R := ⟨(1, Y.restrict σ), by simp [hR]⟩
    have hr : Y.proj r = σ := Y.restrict_injective (Y.restrict_proj r)
    refine Units.ext (toLin'.injective (LinearMap.ext_on V.span_cls ?_))
    rintro _ ⟨e, ⟨-, he : e.2 = 1⟩, rfl⟩
    have : r.1 * e * r.1⁻¹ = e := Prod.ext (by simp [r]) (by simp [he])
    simpa [this, hr] using (V.cls_conj r e).symm

theorem exists_hasFiniteConstituent (h : IsSurfacePresentation a b c) (hgn : 2 < 2 * g + n) :
    ∃ (Y : (extension c K).Level) (V : Y.Layer 2), HasFiniteConstituent V.ρ := by
  obtain ⟨Y, V, hN, hρ⟩ := exists_trivial_layer K h hgn
  have : NeZero V.N := ⟨hN⟩
  exact ⟨Y, V, ⊥, ⊤, ⊤, bot_lt_top, inferInstance, by simp, by simp, by simp [matrixOver, hρ]⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.DirectProduct
