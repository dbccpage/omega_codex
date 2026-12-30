import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.SmallIndexReductions.CurveAndBox

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Topology Fintype NumberField

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Window

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems TranscendenceDegreeOne TranscendenceDegreeOne.E ValLat PP

variable {R G ι κ J : Type} [CommRing R] [Group G] [Fintype ι] [Fintype κ] [Fintype J]
  {M : FiniteLengthSystem.{0} R}

open Classical in
def evalMatrix (κ : Type) (e : J → R) : Matrix κ (κ × J) R :=
  .of fun k z => if k = z.1 then e z.2 else 0

abbrev evalSub (e : J → R) (y : M.Sub (κ × J)) : M.Sub κ := y.map (evalMatrix κ e)

variable (e : J → R)

theorem evalSub_pi (x : M.Sub κ) : evalSub e (Sub.pi fun _ : J => x) ≤ x := by
  classical
  refine JetModuleSystems.pi_map_le fun a => ?_
  have : (Matrix.of fun k' k => evalMatrix κ e k' (k, a)) = e a • (1 : Matrix κ κ R) := by
    ext k' k
    simp [evalMatrix, Matrix.one_apply]
  rw [this]
  exact (sub_map_smul_le _ _ x).trans (Sub.map_one _).le

theorem evalSub_grR (α : FiniteLengthSystem.Act G M) {d : κ → ℕ} {s : κ → G}
    (h : ∀ a a', d a = d a' → s a = s a') (y : M.Sub (κ × J)) :
    evalSub e (gradedTranslateSubmodule α (fun a => d a.1) (fun a => s a.1) y) ≤ gradedTranslateSubmodule α d s (evalSub e y) :=
  map_gradedTranslateSubmodule_le_of_triangular (t := evalMatrix κ e) (fun _ _ => h _ _)
    (fun a c => by by_cases h : a = c.1 <;> simp [evalMatrix, h])
    fun a c h => by rw [show a = c.1 from by_contra fun k => h (by simp [evalMatrix, k])]

variable {e} {bd : Finset J} {θ : Matrix (κ × J) (ι × J) R} {s : Matrix κ ι R}

theorem evalSub_map (h : ∀ k x, ∀ a ∉ bd, s k x * e a = ∑ a', θ (k, a') (x, a) * e a')
    {y : M.Sub (ι × J)} (hy : y ≤ vanishingOnSubmodule M fun z => z.2 ∈ bd) :
    evalSub e (y.map θ : M.Sub _) = (evalSub e y).map s := by
  classical
  have key : ∀ k (z : ι × J), z.2 ∉ bd → (evalMatrix κ e * θ) k z = (s * evalMatrix ι e) k z := by
    intro k z hz
    simp [Matrix.mul_apply, evalMatrix, Fintype.sum_prod_type, h k z.1 z.2 hz, mul_comm (e _)]
  exact (Sub.map_map _ _ _).trans <|
    (le_antisymm (map_le_map_of_le_vanishingOnSubmodule hy key) (map_le_map_of_le_vanishingOnSubmodule hy fun k z hz => (key k z hz).symm)).trans
      (Sub.map_map _ _ _).symm

theorem window_lemma2 [DecidableEq κ] (hM : M.mass = 1) {δ : R} {x z : M.Sub ι} (hz : z ≤ x)
    (h : (z.map (δ • s) : M.Sub κ) ≤ ⊥) :
    lg (x.map s : M.Sub κ) + lg z + lg ((⊤ : M.Sub κ).map (δ • 1 : Matrix κ κ R) : M.Sub κ) ≤
      lg x + card κ := by
  have h₁ := length_eq_map_add_ker (δ • s) x
  have h₂ := length_eq_map_add_ker (δ • 1 : Matrix κ κ R) (x.map s : M.Sub κ)
  have h₃ := length_eq_map_add_ker (δ • 1 : Matrix κ κ R) (⊤ : M.Sub κ)
  rw [Sub.map_map, Matrix.smul_mul, Matrix.one_mul] at h₂
  rw [length_top_eq, hM, mul_one] at h₃
  have h₄ := sub_length_mono (le_inf hz (Sub.map_le_iff.1 h))
  have h₅ := sub_length_mono (M := M) (inf_le_inf_right (Sub.comap (δ • 1 : Matrix κ κ R) ⊥)
    (le_top (a := (x.map s : M.Sub κ))))
  linarith

theorem window_lemma1 (hM : M.mass = 1) (bd : Finset J) (x : M.Sub ι) :
    card J * lg x - card ι * bd.card ≤
      lg ((Sub.pi fun _ : J => x) ⊓ vanishingOnSubmodule M (fun z : ι × J => z.2 ∈ bd) : M.Sub (ι × J)) := by
  classical
  have h : (Sub.pi fun a : J => if a ∈ bd then ⊥ else x : M.Sub (ι × J)) ≤
      (Sub.pi fun _ : J => x) ⊓ vanishingOnSubmodule M (fun z : ι × J => z.2 ∈ bd) := by
    refine le_inf (Sub.pi_mono fun a => by split_ifs <;> simp) fun v hv => mem_vanishingOnSubmodule.2 fun z hz => ?_
    have := Sub.mem_pi.1 hv z.2
    simp only [hz, ite_true] at this
    exact congrFun (show (fun i => v (i, z.2)) = 0 from this) z.1
  refine le_trans ?_ (sub_length_mono h)
  rw [length_pi₂]
  calc _ = ∑ a : J, (lg x - if a ∈ bd then (card ι : ℝ) else 0) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      split_ifs
      · rw [length_bot₂]
        exact sub_nonpos.2 (sub_length_le_card hM x)
      · exact (sub_zero _).le

end MainClauses.AnabelianReciprocity.ProP.Bound.Window
