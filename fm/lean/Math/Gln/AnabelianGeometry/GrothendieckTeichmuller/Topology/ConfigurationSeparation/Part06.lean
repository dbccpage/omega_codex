import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace SeparationEstimate
open NestedConfigurationExpansion

section
variable {κ X : Type} [TopologicalSpace X] (Φ : C(κ → ℝ, X))

def up (M : κ → ℤ) : κ → ℝ := fun k => (M k : ℝ)

def g (M : κ → ℤ) : G X := cls ((Path.segment (0 : κ → ℝ) (up M)).map Φ.continuous)

theorem g_add (per : ∀ θ M, Φ (θ + up M) = Φ θ) (M N : κ → ℤ) :
    g Φ (M + N) = g Φ M * g Φ N := by
  have h : cls (Path.segment (0 : κ → ℝ) (up (M + N))) =
      cls ((Path.segment (0 : κ → ℝ) (up N)).trans (Path.segment (up N) (up (M + N)))) :=
    cls_hom (SimplyConnectedSpace.paths_homotopic _ _)
  have h2 := congrArg (profinitePathMap Φ) h
  rw [cls_trans, map_mul, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map] at h2
  unfold g
  rw [h2]
  congr 1
  refine cls_congr _ _ fun s => ?_
  change Φ _ = Φ _
  rw [← per (Path.segment (0 : κ → ℝ) (up M) s) N]
  congr 1
  ext k
  simp [Path.segment, AffineMap.lineMap_apply, up]

def gh (per : ∀ θ M, Φ (θ + up M) = Φ θ) : Multiplicative (κ → ℤ) →* G X :=
  MonoidHom.mk' (fun M => g Φ M.toAdd) fun M N => g_add Φ per _ _

theorem g_list (per : ∀ θ M, Φ (θ + up M) = Φ θ) (e : κ → κ → ℤ) (M : κ → ℤ) (l : List κ) :
    g Φ (l.map fun A => M A • e A).sum = (l.map fun A => g Φ (e A) ^ M A).prod := by
  induction l with
  | nil => exact (gh Φ per).map_one
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, g_add Φ per, ih]
    congr 1
    exact map_zpow (gh Φ per) (Multiplicative.ofAdd (e a)) (M a)
end

variable {I : Type}

def ex (θ : Set I → ℝ) : Set I → ℂ := fun B => Complex.exp (2 * Real.pi * Complex.I * (θ B : ℝ))

theorem norm_e (t : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))‖ = 1 := by
  have := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)
  rw [← this]; congr 2; push_cast; ring

theorem ex_per (θ : Set I → ℝ) (M : Set I → ℤ) : ex (θ + up M) = ex θ := by
  funext B
  have := Complex.exp_int_mul_two_pi_mul_I (M B)
  simp only [ex, up, Pi.add_apply]
  push_cast
  rw [mul_add, Complex.exp_add, mul_comm _ ((M B : ℤ) : ℂ), this, mul_one]

theorem ex_zero : ex (0 : Set I → ℝ) = 1 := by
  funext B; simp [ex]

theorem F_cont (L : List (Set I)) (c : Set I → I → ℂ) :
    Continuous fun θ : Set I → ℝ => F L c (ex θ) := by
  refine continuous_pi fun i => ?_
  unfold F scale₃ ex
  fun_prop

open Classical in
theorem F_congr (L : List (Set I)) (c : Set I → I → ℂ) (z z' : Set I → ℂ)
    (h : ∀ B ∈ nd L, z B = z' B) : F L c z = F L c z' := by
  funext i
  unfold F scale₃
  refine Finset.sum_congr rfl fun A _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun B hB => h B (Finset.mem_of_mem_filter _ hB)

theorem est (x y d u : ℂ) (hu : ‖u‖ = 1) (h1 : 8 * ‖x - u * d‖ ≤ ‖u * d‖)
    (h2 : 8 * ‖y - d‖ ≤ ‖d‖) : ‖x - y * u‖ ≤ ‖y‖ / 2 := by
  rw [norm_mul, hu, one_mul] at h1
  have a1 : ‖x - y * u‖ ≤ ‖x - u * d‖ + ‖y - d‖ := by
    have : x - y * u = (x - u * d) - u * (y - d) := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul u, hu, one_mul]
  have a2 : ‖d‖ ≤ ‖y‖ + ‖y - d‖ := by
    have := norm_sub_le y (y - d)
    rwa [sub_sub_cancel] at this
  have := norm_nonneg y
  linarith

end SeparationEstimate

open NestedConfigurationExpansion SeparationEstimate Classical in
theorem SeparationEstimate.main (cvx : T.Cvx) (hty : T.HomotopyStatement) (s1 : WindingAndOrder.S1) : WindingAndOrder.S4 := by
  intro I _ L c b hL hA hT hb
  have tm : ∀ θ, Tm L c (ex θ) := fun θ =>
    (s1 I L c 1 hL hA hT).2.2.1 _ fun B => by rw [ex, norm_e]; simp
  let Φ : C(Set I → ℝ, PlaneConfiguration I) :=
    ⟨fun θ => ⟨F L c (ex θ), (s1 I L c _ hL hA (tm θ)).2.1⟩, (F_cont L c).subtype_mk _⟩
  have per : ∀ θ M, Φ (θ + up M) = Φ θ := fun θ M =>
    Subtype.ext (congrArg (F L c) (ex_per θ M))
  have h0 : b = Φ 0 := Subtype.ext (funext fun i => by
    rw [hb]; exact congrFun (congrArg (F L c) ex_zero.symm) i)
  have h1 : ∀ M, b = Φ (up M) := fun M => by rw [← zero_add (up M), per, h0]
  have hs : ∀ (M : Set I → ℤ) (s : unitInterval), ex (Path.segment (0 : Set I → ℝ) (up M) s) =
      fun B => Complex.exp (2 * Real.pi * Complex.I * (s : ℝ) * (M B : ℂ)) := by
    intro M s
    funext B
    simp [ex, Path.segment, AffineMap.lineMap_apply, up, mul_assoc]
  refine ⟨fun D => ((Path.segment (0 : Set I → ℝ) (up (Pi.single D 1))).map Φ.continuous).cast
    h0 (h1 _), ?_, ?_, ?_⟩
  · intro D _ s i
    change F L c (ex (Path.segment (0 : Set I → ℝ) (up (Pi.single D 1)) s)) i = _
    rw [hs]
    congr 1
    funext B
    by_cases h : B = D
    · subst h; simp [rz]
    · simp [rz, h]
  · intro A _ B _
    simp only [cls_cast]
    change g Φ _ * g Φ _ = g Φ _ * g Φ _
    rw [← g_add Φ per, ← g_add Φ per, add_comm]
  · intro M γ hγ
    constructor
    · intro l hl hm
      simp only [cls_cast]
      refine Eq.trans ?_ (g_list Φ per (fun A => Pi.single A 1) M l)
      refine cls_congr _ _ fun s => Subtype.ext ?_
      change _ = F L c (ex (Path.segment (0 : Set I → ℝ) (up _) s))
      rw [hs, funext (hγ s)]
      refine F_congr L c _ _ fun B hB => ?_
      congr 3
      rw [← List.sum_toFinset _ hl, Finset.sum_apply, Finset.sum_eq_single B]
      · simp
      · intro A _ h; simp [h.symm]
      · intro h; exact (h (List.mem_toFinset.2 ((hm B).2 hB))).elim
    · intro i j s
      by_cases hij : i = j
      · subst hij; simp
      have t := tm (Path.segment (0 : Set I → ℝ) (up M) s)
      rw [hs] at t
      obtain ⟨A, hAn, hi, hj, -, hmin, e1⟩ := (s1 I L c _ hL hA t).1 i j hij
      obtain ⟨A', hAn', hi', hj', -, hmin', e2⟩ := (s1 I L c _ hL hA hT).1 i j hij
      obtain rfl : A = A' := (hmin _ hAn' hi' hj').antisymm (hmin' _ hAn hi hj)
      have c1 : scale₃ L 1 A = 1 := by simp [scale₃]
      have c2 : scale₃ L (fun B => Complex.exp (2 * Real.pi * Complex.I * (s : ℝ) * (M B : ℂ))) A =
          Complex.exp (2 * Real.pi * Complex.I * (s : ℝ) *
          ((∑ B ∈ (nd L).filter (fun B => i ∈ B ∧ j ∈ B), M B : ℤ) : ℂ)) := by
        unfold scale₃
        rw [← Complex.exp_sum, ← Finset.mul_sum]
        push_cast
        congr 3
        ext B
        simp only [Finset.mem_filter]
        exact and_congr_right fun hB => ⟨fun h => ⟨h hi, h hj⟩, fun h => hmin B hB h.1 h.2⟩
      rw [c1, one_mul] at e2
      rw [c2] at e1
      rw [hγ, hγ, hb, hb]
      refine est _ _ _ _ ?_ e1 e2
      have := norm_e ((s : ℝ) * ((∑ B ∈ (nd L).filter (fun B => i ∈ B ∧ j ∈ B), M B : ℤ) : ℝ))
      rw [← this]
      congr 2
      rw [Complex.ofReal_mul, Complex.ofReal_intCast]; ring

end PadicSections.GrothendieckTeichmullerTheory
