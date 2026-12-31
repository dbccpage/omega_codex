import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.CornerInvariance
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Averages
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

section hk
variable {k : Type} [Field k] [NumberField k] {N : ℕ} (w : RamanujanSelberg.Pl k)

theorem exists_isReps_integralGL (g : GL (Fin N) (w.adicCompletion k)) : ∃ J, DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO w N) g J := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (v := w) g
  exact ⟨J, by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ⟩

def Jof (g : GL (Fin N) (w.adicCompletion k)) : Finset (GL (Fin N) (w.adicCompletion k)) := (exists_isReps_integralGL w g).choose

theorem Jof_spec (g : GL (Fin N) (w.adicCompletion k)) : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO w N) g (Jof w g) :=
  (exists_isReps_integralGL w g).choose_spec

def IsRightIntegralInvariant₂ (F : GL (Fin N) (w.adicCompletion k) → ℂ) : Prop := ∀ y, ∀ κ ∈ RamanujanSelberg.KO w N, F (y * κ) = F y

variable {w}

theorem localHecke_eq_sum_reps {F : GL (Fin N) (w.adicCompletion k) → ℂ} (hF : IsRightIntegralInvariant₂ w F) (g : GL (Fin N) (w.adicCompletion k))
    {J : Finset (GL (Fin N) (w.adicCompletion k))} (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO w N) g J) (y : GL (Fin N) (w.adicCompletion k)) :
    hkLoc w g F y = ∑ j ∈ J, F (y * j) := by
  unfold hkLoc
  rw [RamanujanSelberg.HeckeCosetSatake.orbit_eq (one_mem _) (one_mem _) (by group : g = 1 * g * 1) hJ, finsum_mem_coe_finset,
    Finset.sum_image (RamanujanSelberg.HeckeCosetSatake.inj_on hJ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨kk, hkk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) j
  rw [hkk, ← mul_assoc, hF _ _ kk.2]

theorem reps_left {g κ : GL (Fin N) (w.adicCompletion k)} (hκ : κ ∈ RamanujanSelberg.KO w N)
    {J : Finset (GL (Fin N) (w.adicCompletion k))} (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO w N) g J) :
    DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO w N) g (J.image (κ * ·)) := by
  refine ⟨fun j' hj' => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj'
    obtain ⟨u, hu, v, hv, rfl⟩ := hJ.1 j hj
    exact ⟨κ * u, mul_mem hκ hu, v, hv, by group⟩
  · obtain ⟨j, ⟨hj, hj2⟩, hu2⟩ := hJ.2 (κ⁻¹ * u) (mul_mem (inv_mem hκ) hu) v hv
    refine ⟨κ * j, ⟨Finset.mem_image.2 ⟨j, hj, rfl⟩, ?_⟩, fun j' ⟨hj', hj'2⟩ => ?_⟩
    · have : (κ * j)⁻¹ * (u * g * v) = j⁻¹ * (κ⁻¹ * u * g * v) := by group
      rw [this]; exact hj2
    · obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.1 hj'
      have : j₂⁻¹ * (κ⁻¹ * u * g * v) ∈ RamanujanSelberg.KO w N := by
        have e : j₂⁻¹ * (κ⁻¹ * u * g * v) = (κ * j₂)⁻¹ * (u * g * v) := by group
        rw [e]; exact hj'2
      rw [hu2 j₂ ⟨hj₂, this⟩]

theorem isRightIntegralInvariant_localHecke {F : GL (Fin N) (w.adicCompletion k) → ℂ} (hF : IsRightIntegralInvariant₂ w F) (g : GL (Fin N) (w.adicCompletion k)) :
    IsRightIntegralInvariant₂ w (hkLoc w g F) := by
  intro y κ hκ
  rw [localHecke_eq_sum_reps hF g (Jof_spec w g), localHecke_eq_sum_reps hF g (reps_left hκ (Jof_spec w g)),
    Finset.sum_image (fun a _ b _ e => mul_left_cancel e)]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]

theorem hkLoc_left (g h y : GL (Fin N) (w.adicCompletion k)) (G : GL (Fin N) (w.adicCompletion k) → ℂ) :
    hkLoc w g (fun z => G (h * z)) y = hkLoc w g G (h * y) := by
  simp only [hkLoc, mul_assoc]

def IsRightIntegralInvariantPair (F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ) : Prop :=
  ∀ y₁ y₂, ∀ κ ∈ RamanujanSelberg.KO w N, F (y₁ * κ, y₂) = F (y₁, y₂) ∧ F (y₁, y₂ * κ) = F (y₁, y₂)

theorem pairHecke_eq_sum_reps {F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ} (hF : IsRightIntegralInvariantPair F)
    (p : Bool × GL (Fin N) (w.adicCompletion k)) (y : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k)) :
    hkS w p F y = if p.1 then ∑ j ∈ Jof w p.2, F (y.1, y.2 * j) else ∑ j ∈ Jof w p.2, F (y.1 * j, y.2) := by
  unfold hkS
  split_ifs
  · exact localHecke_eq_sum_reps (fun z κ hκ => (hF y.1 z κ hκ).2) _ (Jof_spec w p.2) _
  · exact localHecke_eq_sum_reps (fun z κ hκ => (hF z y.2 κ hκ).1) _ (Jof_spec w p.2) _

theorem isRightIntegralInvariantPair_pairHecke {F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ} (hF : IsRightIntegralInvariantPair F)
    (p : Bool × GL (Fin N) (w.adicCompletion k)) : IsRightIntegralInvariantPair (hkS w p F) := by
  intro y₁ y₂ κ hκ
  rw [pairHecke_eq_sum_reps hF, pairHecke_eq_sum_reps hF, pairHecke_eq_sum_reps hF]
  split_ifs
  · refine ⟨Finset.sum_congr rfl fun j _ => (hF y₁ _ κ hκ).1, ?_⟩
    have := isRightIntegralInvariant_localHecke (F := fun z => F (y₁, z)) (fun z κ' hκ' => (hF y₁ z κ' hκ').2) p.2 y₂ κ hκ
    rwa [localHecke_eq_sum_reps (fun z κ' hκ' => (hF y₁ z κ' hκ').2) _ (Jof_spec w p.2),
      localHecke_eq_sum_reps (fun z κ' hκ' => (hF y₁ z κ' hκ').2) _ (Jof_spec w p.2)] at this
  · refine ⟨?_, Finset.sum_congr rfl fun j _ => (hF _ y₂ κ hκ).2⟩
    have := isRightIntegralInvariant_localHecke (F := fun z => F (z, y₂)) (fun z κ' hκ' => (hF z y₂ κ' hκ').1) p.2 y₁ κ hκ
    rwa [localHecke_eq_sum_reps (fun z κ' hκ' => (hF z y₂ κ' hκ').1) _ (Jof_spec w p.2),
      localHecke_eq_sum_reps (fun z κ' hκ' => (hF z y₂ κ' hκ').1) _ (Jof_spec w p.2)] at this

def Fold (l : List (Bool × GL (Fin N) (w.adicCompletion k)))
    (F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ) :
    GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ :=
  l.foldr (fun p F => hkS w p F) F

theorem fold_cons (p : Bool × GL (Fin N) (w.adicCompletion k)) (l : List (Bool × GL (Fin N) (w.adicCompletion k)))
    (F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ) :
    Fold (w := w) (p :: l) F = hkS w p (Fold (w := w) l F) := rfl

theorem fold_rk {F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ} (hF : IsRightIntegralInvariantPair F) :
    ∀ l : List (Bool × GL (Fin N) (w.adicCompletion k)), IsRightIntegralInvariantPair (Fold (w := w) l F)
  | [] => hF
  | p :: l => isRightIntegralInvariantPair_pairHecke (fold_rk hF l) p

theorem fold_left (F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ)
    (h₁ h₂ : GL (Fin N) (w.adicCompletion k)) :
    ∀ (l : List (Bool × GL (Fin N) (w.adicCompletion k))) (y : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k)),
    Fold (w := w) l (fun x => F (h₁ * x.1, h₂ * x.2)) y = Fold (w := w) l F (h₁ * y.1, h₂ * y.2)
  | [], y => rfl
  | p :: l, y => by
    rw [fold_cons, fold_cons]
    have ih : Fold (w := w) l (fun x => F (h₁ * x.1, h₂ * x.2)) = fun x => Fold (w := w) l F (h₁ * x.1, h₂ * x.2) :=
      funext (fold_left F h₁ h₂ l)
    rw [ih]
    unfold hkS
    split_ifs
    · exact hkLoc_left p.2 h₂ y.2 (fun z => Fold (w := w) l F (h₁ * y.1, z))
    · exact hkLoc_left p.2 h₁ y.1 (fun z => Fold (w := w) l F (z, h₂ * y.2))

theorem fold_smul {F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ} (hF : IsRightIntegralInvariantPair F) (a : ℂ) :
    ∀ (l : List (Bool × GL (Fin N) (w.adicCompletion k))) (y : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k)),
    Fold (w := w) l (fun x => a * F x) y = a * Fold (w := w) l F y
  | [], y => rfl
  | p :: l, y => by
    have haF : IsRightIntegralInvariantPair (w := w) (fun x => a * F x) := fun y₁ y₂ κ hκ =>
      ⟨by show a * F _ = a * F _; rw [(hF y₁ y₂ κ hκ).1], by show a * F _ = a * F _; rw [(hF y₁ y₂ κ hκ).2]⟩
    rw [fold_cons, fold_cons, pairHecke_eq_sum_reps (fold_rk haF l), pairHecke_eq_sum_reps (fold_rk hF l)]
    split_ifs
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => fold_smul hF a l _
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => fold_smul hF a l _

def Paths : List (Bool × GL (Fin N) (w.adicCompletion k)) →
    Finset (GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k))
  | [] => {(1, 1)}
  | p :: l => if p.1 then ((Jof w p.2) ×ˢ Paths l).image (fun q => (q.2.1, q.1 * q.2.2))
      else ((Jof w p.2) ×ˢ Paths l).image (fun q => (q.1 * q.2.1, q.2.2))

theorem fold_supp {F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ} (hF : IsRightIntegralInvariantPair F) :
    ∀ (l : List (Bool × GL (Fin N) (w.adicCompletion k))) (y : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k)),
    Fold (w := w) l F y ≠ 0 → ∃ a ∈ Paths (w := w) l, F (y.1 * a.1, y.2 * a.2) ≠ 0
  | [], y, h => ⟨(1, 1), Finset.mem_singleton_self _, by simp only [mul_one]; exact h⟩
  | p :: l, y, h => by
    rw [fold_cons, pairHecke_eq_sum_reps (fold_rk hF l)] at h
    unfold Paths
    split_ifs at h ⊢ with hp
    · obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨a, ha, ha0⟩ := fold_supp hF l _ hj0
      exact ⟨(a.1, j * a.2), Finset.mem_image.2 ⟨(j, a), Finset.mem_product.2 ⟨hj, ha⟩, rfl⟩, by simpa [mul_assoc] using ha0⟩
    · obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨a, ha, ha0⟩ := fold_supp hF l _ hj0
      exact ⟨(j * a.1, a.2), Finset.mem_image.2 ⟨(j, a), Finset.mem_product.2 ⟨hj, ha⟩, rfl⟩, by simpa [mul_assoc] using ha0⟩

theorem fold_bound {F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ} (hF : IsRightIntegralInvariantPair F) {B : ℝ}
    (hB : ∀ y, ‖F y‖ ≤ B) :
    ∀ (l : List (Bool × GL (Fin N) (w.adicCompletion k))) (y : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k)),
    ‖Fold (w := w) l F y‖ ≤ (l.map fun p => ((Jof w p.2).card : ℝ)).prod * B
  | [], y => by simp only [List.map_nil, List.prod_nil, one_mul]; exact hB y
  | p :: l, y => by
    rw [fold_cons, pairHecke_eq_sum_reps (fold_rk hF l), List.map_cons, List.prod_cons, mul_assoc]
    split_ifs
    · refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => fold_bound hF hB l _).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    · refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => fold_bound hF hB l _).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
end hk
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
