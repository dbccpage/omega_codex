import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.CupProductCocycles
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace StratumEmbeddingCup

theorem head_zero {Γ : Type} [Group Γ] {m : ℕ} (γ : Fin m → Γ) : headProd γ 0 = 1 := by
  simp [headProd]

theorem head_succ {Γ : Type} [Group Γ] {m : ℕ} (γ : Fin (m + 1) → Γ) (j : ℕ) :
    headProd γ (j + 1) = γ 0 * headProd (fun i => γ i.succ) j := by
  simp [headProd, List.ofFn_succ]

theorem head_cast {Γ : Type} [Group Γ] {m m' : ℕ} (h : m = m') (γ : Fin m' → Γ) (j : ℕ) :
    headProd (fun i => γ (Fin.cast h i)) j = headProd γ j := by
  subst h
  rfl

theorem pi_zero_of_cast {T Γ : Type} [CommRing T] [Group Γ] (A : Rep T Γ) {m m' : ℕ} (h : m' = m)
    (y : cocycles A m) (z : cocycles A m')
    (hz : ∀ γ, (iCocycles A m' z : (Fin m' → Γ) → A.V) γ = (iCocycles A m y : (Fin m → Γ) → A.V) fun i => γ (Fin.cast h.symm i))
    (hy : π A m y = 0) : π A m' z = 0 := by
  subst h
  have : z = y := (ModuleCat.mono_iff_injective (iCocycles A m')).1 inferInstance (funext hz)
  rw [this, hy]

section
variable {S Λ V ΓP ΓM Pa Ma : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [AddCommGroup V] [Module Λ V]
  [Group ΓP] [Group ΓM] [Group Pa] [Group Ma] {ιP : ΓP →* Pa} {ιM : ΓM →* Ma} {LP : Level S Pa} {LM : Level S Ma}
  {b : ℕ} {B : Blocks Λ V LM.K (b + 1)} {B' : Blocks Λ V LM.K b}

def strat' (X : Strat ιP ιM LP LM B) (hρ : B'.ρ = B.ρ) (hξ : B'.ξ = B.ξ) : Strat ιP ιM LP LM B' where
  pr := X.pr
  sec := X.sec
  prq := X.prq
  leviSection := X.leviSection
  projectionSection := X.projectionSection
  proj_leviSection := X.proj_leviSection
  stratumProjectionRational := X.stratumProjectionRational
  sec_rat := X.sec_rat
  prK := X.prK
  secK := X.secK
  chr := by rw [hξ]; exact X.chr
  y := X.y
  yK := by rw [hρ]; exact X.yK
  lat := X.lat

theorem cup_tail (X : Strat ιP ιM LP LM B) (hρ : B'.ρ = B.ρ) (hξ : B'.ξ = B.ξ) {q n : ℕ} (ell : Pa → ZMod n)
    (lv : V →ₗ[Λ] Λ) (hφ : ∀ v, B.φ v = lv (v 0) * B'.φ (Fin.tail v))
    (hlv : ∀ g g', lv (X.y g - X.y g') = ((ell g - ell g').val : Λ))
    (z : (Fin q → ΓM) → Ma → Λ) (hh : b + 1 + q = b + q + 1) (γ : Fin (b + q + 1) → ΓP) (g : Pa) :
    X.cup z (fun i => γ (Fin.cast hh i)) g = ((ell ((ιP (γ 0))⁻¹ * g) - ell g).val : Λ) *
      (strat' X hρ hξ).cup z (fun i => γ i.succ) ((ιP (γ 0))⁻¹ * g) := by
  unfold Strat.cup
  rw [hφ]
  have e0 : ∀ j, ((ιP (headProd (fun i => γ (Fin.cast hh i)) (j + 1)))⁻¹ * g) =
      (ιP (headProd (fun i => γ i.succ) j))⁻¹ * ((ιP (γ 0))⁻¹ * g) := fun j => by
    rw [head_cast, head_succ, map_mul, mul_inv_rev, mul_assoc]
  refine (mul_assoc _ _ _).trans (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_))
  · refine (hlv _ _).trans ?_
    have hA : (ιP (headProd (fun i => γ (Fin.cast hh i)) (((0 : Fin (b + 1)) : ℕ) + 1)))⁻¹ * g =
        (ιP (γ 0))⁻¹ * g := by
      rw [e0]
      simp [head_zero]
    have hB : (ιP (headProd (fun i => γ (Fin.cast hh i)) ((0 : Fin (b + 1)) : ℕ)))⁻¹ * g = g := by
      simp [head_zero]
    rw [hA, hB]
  · refine congrArg B'.φ (funext fun j => ?_)
    exact congrArg₂ (fun p w => X.y p - X.y w) (e0 ((j : ℕ) + 1)) (e0 j)
  · have hfun : (fun i : Fin q => X.prq (γ (Fin.cast hh (Fin.natAdd (b + 1) i)))) =
        fun i => X.prq (γ (Fin.natAdd b i).succ) :=
      funext fun i => congrArg (fun t => X.prq (γ t)) (Fin.ext (by simp; omega))
    exact congrArg₂ (fun p w => z p (X.pr w)) hfun (e0 b)
end
end StratumEmbeddingCup

theorem emb (h1 : CupMap) (h2 : CupInj) : Emb := by
  intro S Λ V ΓP ΓM Pa Ma T _ _ _ _ _ _ _ _ _ ιP ιM LP LM b B B' X _ _ aP aM q n _ Z lv hρ hξ hφ hlv hop hy
  obtain ⟨α', hα'⟩ := h1 S Λ V ΓP ΓM Pa Ma T ιP ιM LP LM b B' (StratumEmbeddingCup.strat' X hρ hξ) aP aM q hop hy
  obtain ⟨α, hα⟩ := h1 S Λ V ΓP ΓM Pa Ma T ιP ιM LP LM (b + 1) B X aP aM q hop hy
  have hinj := h2 S Λ V ΓP ΓM Pa Ma T ιP ιM LP LM (b + 1) B X aP aM q α hα
  have hX := StratumEmbeddingCup.sc_shortExact Z aP ιP
  refine ⟨(δ hX (b + q) (b + q + 1) rfl).hom ∘ₗ α', ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ : ∃ z, π (coef aM Λ ιM) q z = x :=
    groupCohomology_induction_on (C := fun x => ∃ z, π (coef aM Λ ιM) q z = x) x fun z => ⟨z, rfl⟩
  obtain ⟨z', hz', he'⟩ := hα' z
  obtain ⟨z'', hz'', he''⟩ := hα z
  obtain ⟨y, hy1, hy2⟩ := StratumEmbeddingCup.r_delta Z aP ιP z'
  have hδ : (δ hX (b + q) (b + q + 1) rfl).hom (π (coef aP Λ ιP) (b + q) z') = 0 := by
    rw [← he']
    exact hx
  have hy0 : π (coef aP Λ ιP) (b + q + 1) y = 0 := by
    rw [hy1]
    refine (congrArg _ hδ).trans (map_zero _)
  have hh : b + 1 + q = b + q + 1 := by omega
  apply hinj
  rw [map_zero, he'']
  refine StratumEmbeddingCup.pi_zero_of_cast _ hh y z'' (fun γ => ?_) hy0
  refine Fn.ext (a := aP) (N := Λ) fun g => ?_
  have hB := hy2 (fun i => γ (Fin.cast hh.symm i)) g
  have hC := hz' (fun i => γ (Fin.cast hh.symm i.succ))
    ((ιP (γ (Fin.cast hh.symm 0)))⁻¹ * g)
  refine (hz'' γ g).trans ((StratumEmbeddingCup.cup_tail X hρ hξ Z.ell lv hφ hlv _ hh (fun i => γ (Fin.cast hh.symm i)) g).trans ?_)
  exact (hB.trans (congrArg _ hC)).symm
end ArithmeticGroupCohomology
