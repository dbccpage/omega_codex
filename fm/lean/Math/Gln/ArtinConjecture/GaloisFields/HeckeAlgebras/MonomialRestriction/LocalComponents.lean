import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialRestriction.Reindexing
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeMonomialRestriction
open ArtinGalois.Fam ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44 ArtinGaloisProofs.TraceMapHeckeCommute ArtinGalois.BlockPermutationLemmas

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {n cc : ℕ}

section prod
variable [Fintype (AuxiliaryLevelPlace D n)]

def hP (g : FiniteAdelicGL₁₁ D) : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1) :=
  fun w => (rho w.1).symm (tau D w.1 (atW D w.1 g))

theorem componentAt_productEmbedding_productComponents (g : FiniteAdelicGL₁₁ D) (v : RamanujanSelberg.Pl D.K) :
    atW D v (jP (hP (n := n) g)) = if D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) v then atW D v g else 1 := by
  rw [componentAt_productEmbedding]
  by_cases hv : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) v
  · rw [dif_pos hv, if_pos hv]; simp [hP, tau_tau]
  · rw [dif_neg hv, if_neg hv]

def rr (g : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D := (jP (hP (n := n) g))⁻¹ * g

theorem componentAt_remainder (g : FiniteAdelicGL₁₁ D) (v : RamanujanSelberg.Pl D.K) :
    atW D v (rr (n := n) g) = if D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) v then 1 else atW D v g := by
  rw [rr, map_mul, map_inv, componentAt_productEmbedding_productComponents]
  split_ifs <;> simp

theorem remainder_mul₂ (g g' : FiniteAdelicGL₁₁ D) : rr (n := n) (g * g') = rr (n := n) g * rr (n := n) g' :=
  ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun v => by
    rw [map_mul, componentAt_remainder, componentAt_remainder, componentAt_remainder, map_mul]
    split_ifs <;> simp

theorem jP_hP_rr_decomposition (g : FiniteAdelicGL₁₁ D) : jP (hP (n := n) g) * rr (n := n) g = g := mul_inv_cancel_left _ _

theorem rr_apply_jP (h : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) : rr (n := n) (jP h) = 1 :=
  ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun v => by
    rw [componentAt_remainder, map_one]
    split_ifs with hv
    · rfl
    · rw [componentAt_productEmbedding, dif_neg hv]

theorem hP_mem (hcc : 1 ≤ cc) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc) (w : AuxiliaryLevelPlace D n) :
    hP (n := n) u w ∈ J1g (x := LocalCorrespondence.lf w.1) (n := 2 * B.b + 1) (B.b + 1) := by
  refine (rho_mem_J1g _ _).1 ?_
  simp only [hP, MulEquiv.apply_symm_apply]
  refine (tau_mem _).1 ?_
  rw [tau_tau]
  exact ArtinGaloisProofs.AuxiliaryPlaceOperator.localComponent_mem_parahoric_at_auxiliary_place hcc ⟨u, hu⟩ w.2

theorem jP_mem_levelSubgroup_iff (hcc : 1 ≤ cc) (h : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) :
    jP h ∈ LevelSubgroup D n cc ↔ ∀ w, h w ∈ J1g (x := LocalCorrespondence.lf w.1) (n := 2 * B.b + 1) (B.b + 1) := by
  constructor
  · intro hu w
    have := ArtinGaloisProofs.AuxiliaryPlaceOperator.localComponent_mem_parahoric_at_auxiliary_place hcc ⟨_, hu⟩ w.2
    rw [componentAt_productEmbedding, dif_pos w.2] at this
    exact (rho_mem_J1g _ _).1 ((tau_mem _).1 this)
  · intro hh
    exact jP_mem_subgroup_of_forall_mem _ _ fun w => (jw'_mem hcc w _).2 (hh w)

theorem rr_of_mem_levelSubgroup (hcc : 1 ≤ cc) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc) : rr (n := n) u ∈ LevelSubgroup D n cc :=
  (LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem ((jP_mem_levelSubgroup_iff hcc _).2 (hP_mem hcc hu))) hu

theorem rr_of_mem_levelSubgroup_zero (hcc : 1 ≤ cc) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D 0 cc) : rr (n := n) u ∈ LevelSubgroup D n cc := by
  have hs : ((LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))) = LevelSubgroupConditions D n cc := (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc).1
  have hs0 : ((LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) = LevelSubgroupConditions D 0 cc := (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D 0 cc hcc).1
  have hu' : u ∈ LevelSubgroupConditions D 0 cc := by rw [← hs0]; exact hu
  show _ ∈ (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))
  rw [hs]
  intro v
  rw [componentAt_remainder]
  by_cases hv : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) v
  · rw [if_pos hv]
    exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup (D := D), fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _,
      fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _, fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints (D := D)⟩
  · rw [if_neg hv]
    obtain ⟨h1, h2, -, h4⟩ := hu' v
    refine ⟨h1, h2, fun h => absurd h hv, fun hn => h4 fun ⟨q, hq, hov⟩ => hn ⟨q, ?_, hov⟩⟩
    rw [rn0] at hq
    rcases hq with (hq | hq) | hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr hq)
    · exact hq.elim

theorem jP_mem_levelSubgroup_zero (hcc : 1 ≤ cc) (h : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1))
    (hh : ∀ w, h w ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w.1).v (2 * B.b + 1)) : jP h ∈ LevelSubgroup D 0 cc :=
  jP_mem_subgroup_of_forall_mem _ _ fun w => reindexed_embedding_mem_levelSubgroup_zero hcc w (hh w)

theorem mem_KO_of_jP_mem_levelSubgroup_zero (hcc : 1 ≤ cc) (h : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1))
    (hu : jP h ∈ LevelSubgroup D 0 cc) (w : AuxiliaryLevelPlace D n) : h w ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w.1).v (2 * B.b + 1) := by
  have := tau_atW_mem_KO_of_mem_levelSubgroup hcc w hu
  rw [componentAt_productEmbedding, dif_pos w.2, tau_tau] at this
  exact (rho_mem_KO_iff _ _).1 this

def mP (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (x : MWt (AuxiliaryLevelPlace D n) B.b) : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1) :=
  fun w => te (ϖ w) (x w).1 * pm (x w).2

def iota (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (x : MWt (AuxiliaryLevelPlace D n) B.b) : FiniteAdelicGL₁₁ D := jP (mP ϖ x)

theorem mP_mul (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (x y : MWt (AuxiliaryLevelPlace D n) B.b) :
    mP ϖ (affineWeylMul x y) = mP ϖ x * mP ϖ y := by
  funext w
  show te (ϖ w) ((x w).1 + fun a => (y w).1 ((x w).2⁻¹ a)) * pm ((x w).2 * (y w).2) =
    te (ϖ w) (x w).1 * pm (x w).2 * (te (ϖ w) (y w).1 * pm (y w).2)
  rw [mul_assoc, ← mul_assoc (pm (x w).2), pm_mul_te_eq_te_mul_pm, te_add_eq_mul, ← permMatrix_mul₄]
  simp only [mul_assoc]
  rfl

theorem mP_inv (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (x : MWt (AuxiliaryLevelPlace D n) B.b) :
    mP ϖ (affineWeylInv x) = (mP ϖ x)⁻¹ := by
  funext w
  show te (ϖ w) (fun a => -(x w).1 ((x w).2 a)) * pm (x w).2⁻¹ = (te (ϖ w) (x w).1 * pm (x w).2)⁻¹
  rw [_root_.mul_inv_rev, permMatrix_inv₂, te_inv_eq_te_neg, pm_mul_te_eq_te_mul_pm]
  congr 2

theorem iota_mul (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (x y : MWt (AuxiliaryLevelPlace D n) B.b) :
    iota ϖ (affineWeylMul x y) = iota ϖ x * iota ϖ y := by
  rw [iota, mP_mul, map_mul]; rfl

theorem iota_inv (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (x : MWt (AuxiliaryLevelPlace D n) B.b) :
    iota ϖ (affineWeylInv x) = (iota ϖ x)⁻¹ := by
  rw [iota, mP_inv, map_inv]; rfl

theorem inW_iff_mem_WJ_block {σ : Equiv.Perm (Fin (2 * B.b + 1))} : PreservesBlocks₂ (B.b + 1) σ ↔ σ ∈ BlockPermutationGroup (2 * B.b + 1) (B.b + 1) :=
  ⟨fun h a => preservesBlocks_apply_lt_iff h a, fun h a ha => (h a).2 ha⟩

theorem mP_J (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (hϖ : ∀ w, RamanujanSelberg.Unif (LocalCorrespondence.lf w.1).v (ϖ w)) (x : MWt (AuxiliaryLevelPlace D n) B.b) :
    (∀ w, mP ϖ x w ∈ J1g (x := LocalCorrespondence.lf w.1) (n := 2 * B.b + 1) (B.b + 1)) ↔ InLeviWeylGroup x := by
  refine forall_congr' fun w => ?_
  rw [mP, torusElement_mul_permMatrix_mem_parahoric_iff (hϖ w), inW_iff_mem_WJ_block]

theorem iota_U (hcc : 1 ≤ cc) (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (hϖ : ∀ w, RamanujanSelberg.Unif (LocalCorrespondence.lf w.1).v (ϖ w))
    (x : MWt (AuxiliaryLevelPlace D n) B.b) : iota ϖ x ∈ LevelSubgroup D n cc ↔ InLeviWeylGroup x :=
  (jP_mem_levelSubgroup_iff hcc _).trans (mP_J ϖ hϖ x)

theorem iota_U0 (hcc : 1 ≤ cc) (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (hϖ : ∀ w, RamanujanSelberg.Unif (LocalCorrespondence.lf w.1).v (ϖ w))
    (x : MWt (AuxiliaryLevelPlace D n) B.b) : iota ϖ x ∈ LevelSubgroup D 0 cc ↔ ∀ w, (x w).1 = 0 := by
  constructor
  · intro h w
    exact (te_mul_pm_mem_KO_iff (hϖ w)).1 (mem_KO_of_jP_mem_levelSubgroup_zero hcc _ h w)
  · intro h
    exact jP_mem_levelSubgroup_zero hcc _ fun w => (te_mul_pm_mem_KO_iff (hϖ w)).2 (h w)

end prod
end ArtinGaloisProofs.HeckeMonomialRestriction
