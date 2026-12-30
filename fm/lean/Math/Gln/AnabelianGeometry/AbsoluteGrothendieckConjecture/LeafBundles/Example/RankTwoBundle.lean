import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafBundle

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

structure twoClassesWithCocycles (S : W4Base p Cp G) where
  H : Subgroup G
  H_open : IsOpen (H : Set G)
  x : Fin 2 → Cp
  b : Fin 2 → H → padicRationalSpace p S.h
  b_mem : ∀ i σ, b i σ ∈ S.lat 0
  b_one : ∀ i, b i 1 = 0
  b_mul : ∀ i (σ τ : H), b i (σ * τ) = b i σ + S.act σ (b i τ)
  cocycle_eq_twisted_coboundary : ∀ i (σ : H), S.be (b i σ) = chiTwistedAction S σ (x i) - x i

structure twoClassesAnalyticData (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L) extends twoClassesWithCocycles S where
  c : ℝ
  c_nn : 0 ≤ c
  preserves_tateAlgebra : ∀ r ∈ admissibleNormRadii Cp p, ∀ i, ∀ f ∈ tateAlgebraEqualRadius Cp S.g r,
    Y.ds f + C (x i) * f ∈ tateAlgebraEqualRadius Cp S.g r ∧
    polyradiusGaussNorm (fun _ => r) (Y.ds f + C (x i) * f) ≤ c * polyradiusGaussNorm (fun _ => r) f
  act_tate : ∀ r ∈ admissibleNormRadii Cp p, ∀ i (σ : H), ∀ f ∈ tateAlgebraEqualRadius Cp S.g r,
    Y.ua (b i σ) * Y.act σ f ∈ tateAlgebraEqualRadius Cp S.g r ∧
    polyradiusGaussNorm (fun _ => r) (Y.ua (b i σ) * Y.act σ f) ≤ polyradiusGaussNorm (fun _ => r) f
  act_add : ∀ (σ : G) (f g : MvPowerSeries (Fin S.g) Cp), Y.act σ (f + g) = Y.act σ f + Y.act σ g
  act_mul : ∀ (σ : G) (f g : MvPowerSeries (Fin S.g) Cp), Y.act σ (f * g) = Y.act σ f * Y.act σ g
  act_C : ∀ (σ : G) (a : Cp), Y.act σ (C a) = C (σ • a)
  act_one : ∀ f, Y.act 1 f = f
  act_comp : ∀ (σ τ : G) f, Y.act (σ * τ) f = Y.act σ (Y.act τ f)
  act_cont : ∀ r ∈ admissibleNormRadii Cp p, ∀ i, ∀ f ∈ tateAlgebraEqualRadius Cp S.g r, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ σ in nhds (1 : H), polyradiusGaussNorm (fun _ => r) (Y.ua (b i σ) * Y.act σ f - f) ≤ ε

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def rankTwoConnection (Y : leafFunctionData S L) (x : Fin 2 → Cp) :
    (Fin 2 → MvPowerSeries (Fin S.g) Cp) →+ (Fin 2 → MvPowerSeries (Fin S.g) Cp) where
  toFun w i := Y.ds (w i) + C (x i) * w i
  map_zero' := by funext i; simp
  map_add' := by
    intro v w; funext i
    simp only [Pi.add_apply, map_add, mul_add]
    ring

theorem rankOneCharacterAction_zero (T : twoClassesAnalyticData S L Y) (σ : G) : Y.act σ 0 = 0 := by
  have h := T.act_add σ 0 0
  simpa using h

def exampleRho (T : twoClassesAnalyticData S L Y) (σ : T.H) :
    (Fin 2 → MvPowerSeries (Fin S.g) Cp) →+ (Fin 2 → MvPowerSeries (Fin S.g) Cp) where
  toFun w i := Y.ua (T.b i σ) * Y.act σ (w i)
  map_zero' := by funext i; simp [rankOneCharacterAction_zero T]
  map_add' := by
    intro v w; funext i
    simp only [Pi.add_apply, T.act_add, mul_add]

theorem act_mem_lat_zero₂ (S : W4Base p Cp G) (σ : G) (a : padicRationalSpace p S.h) (ha : a ∈ S.lat 0) :
    S.act σ a ∈ S.lat 0 := by
  have ha' : ∀ i, ‖a i‖ ≤ (p : ℝ) ^ 0 := ha
  have h1 : ∀ i, ‖a i‖ ≤ 1 := fun i => by simpa using ha' i
  show ∀ i, ‖S.act σ a i‖ ≤ (p : ℝ) ^ 0
  intro i
  rw [pow_zero]
  exact S.act_lat σ a h1 i

theorem gauss_nn (r : ℝ) (f : MvPowerSeries (Fin S.g) Cp) :
    0 ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) f :=
  MvPowerSeries.gaussNorm_nonneg _ _ _ (fun a => norm_nonneg a)

theorem le_vnorm (r : ℝ) (w : Fin 2 → MvPowerSeries (Fin S.g) Cp) (i : Fin 2) :
    polyradiusGaussNorm (fun _ : Fin S.g => r) (w i) ≤ vectorGaussNorm r w := by
  unfold vectorGaussNorm
  exact le_ciSup (Finite.bddAbove_range (fun j => polyradiusGaussNorm (fun _ : Fin S.g => r) (w j))) i

theorem vnorm_nn (r : ℝ) (w : Fin 2 → MvPowerSeries (Fin S.g) Cp) : 0 ≤ vectorGaussNorm r w :=
  (gauss_nn (S := S) r (w 0)).trans (le_vnorm r w 0)

def rankTwoBundle (T : twoClassesAnalyticData S L Y) :
    polydiscConnectionBundle p Cp S.g (fun (σ : T.H) f => Y.act σ f) Y.ds where
  n := 2
  m := 2
  e := fun _ => 1
  e_mem := by
    intro r _ i j
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  e_idem := fun _ _ => mul_one 1
  e_rank := by
    intro r _
    rw [Matrix.trace_one]
    simp
  idempotent_compat := fun _ _ _ _ _ => ⟨mul_one 1, mul_one 1⟩
  na := rankTwoConnection Y T.x
  connectionMem := fun r hr w hw =>
    ⟨fun i => (T.preserves_tateAlgebra r hr i (w i) (hw.1 i)).1, Matrix.one_mulVec _⟩
  nabla_leibniz := by
    intro r _ f _ w _
    funext i
    simp only [rankTwoConnection, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, Derivation.leibniz]
    ring
  ρ := exampleRho T
  ρ_mem := fun r hr σ w hw =>
    ⟨fun i => (T.act_tate r hr i σ (w i) (hw.1 i)).1, Matrix.one_mulVec _⟩
  ρ_one := by
    intro r _ w _
    funext i
    simp [exampleRho, T.b_one, Y.unit_zero₂, T.act_one]
  ρ_mul := by
    intro r _ σ τ w _
    funext i
    simp only [exampleRho, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [T.b_mul, Subgroup.coe_mul, T.act_comp, T.act_mul, Y.act_unit₂ _ _ (T.b_mem i τ),
      Y.unit_add₂ _ (T.b_mem i σ) _ (act_mem_lat_zero₂ S _ _ (T.b_mem i τ))]
    ring
  ρ_semi := by
    intro r _ σ f _ w _
    funext i
    simp only [exampleRho, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul, T.act_mul]
    ring
  ρ_bdd := by
    intro r hr σ
    refine ⟨1, fun w hw => ?_⟩
    rw [one_mul]
    exact ciSup_le fun i => (T.act_tate r hr i σ (w i) (hw.1 i)).2.trans (le_vnorm r w i)
  ρ_cont := by
    intro r hr w hw ε hε
    have h := fun i => T.act_cont r hr i (w i) (hw.1 i) ε hε
    filter_upwards [Filter.eventually_all.mpr h] with σ hσ
    exact ciSup_le fun i => hσ i
  v := fun σ => S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  rho_nabla := by
    intro r _ σ w _
    funext i
    simp only [exampleRho, rankTwoConnection, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    rw [T.act_add, T.act_mul, T.act_C, Y.leafDeriv_equivariant, Derivation.leibniz, Y.leafDeriv_unit _ (T.b_mem i σ)]
    have hinv : S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * S.ι ((S.chi σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have key : (σ : G) • T.x i =
        S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (S.be (T.b i σ) + T.x i) := by
      rw [T.cocycle_eq_twisted_coboundary, chiTwistedAction, sub_add_cancel, ← mul_assoc, hinv, one_mul]
    rw [key]
    simp only [map_mul, map_add, smul_eq_mul]
    ring

theorem connectionSplittingBound_rankTwoBundle (T : twoClassesAnalyticData S L Y) : connectionSplittingBound (rankTwoBundle T) T.c := by
  intro la hla r hr w hw
  refine ⟨vectorGaussNorm r w, fun k => ?_⟩
  have step : ∀ k, connectionIterate (rankTwoBundle T) k w ∈ idempotentBundleSections (1 : Matrix (Fin 2) (Fin 2) _) r ∧
      vectorGaussNorm r (connectionIterate (rankTwoBundle T) k w) ≤ T.c ^ k * vectorGaussNorm r w := by
    intro k
    induction k with
    | zero => exact ⟨hw, by simp [connectionIterate]⟩
    | succ k ih =>
      have hs : connectionIterate (rankTwoBundle T) (k + 1) w =
          rankTwoConnection Y T.x (connectionIterate (rankTwoBundle T) k w) := by
        simp only [connectionIterate]
        rw [Function.iterate_succ_apply']
        rfl
      rw [hs]
      refine ⟨⟨fun i => (T.preserves_tateAlgebra r hr i _ (ih.1.1 i)).1, Matrix.one_mulVec _⟩, ?_⟩
      have : Nonempty (Fin (rankTwoBundle T).n) := ⟨⟨0, by show 0 < 2; norm_num⟩⟩
      refine ciSup_le fun i => ?_
      calc polyradiusGaussNorm (fun _ => r) (rankTwoConnection Y T.x (connectionIterate (rankTwoBundle T) k w) i)
          ≤ T.c * polyradiusGaussNorm (fun _ => r) (connectionIterate (rankTwoBundle T) k w i) :=
            (T.preserves_tateAlgebra r hr i _ (ih.1.1 i)).2
        _ ≤ T.c * (T.c ^ k * vectorGaussNorm r w) :=
            mul_le_mul_of_nonneg_left ((le_vnorm r _ i).trans ih.2) T.c_nn
        _ = T.c ^ (k + 1) * vectorGaussNorm r w := by ring
  have hcl : T.c ≤ la := by linarith
  calc vectorGaussNorm r (connectionIterate (rankTwoBundle T) k w) ≤ T.c ^ k * vectorGaussNorm r w := (step k).2
    _ ≤ la ^ k * vectorGaussNorm r w :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ T.c_nn hcl k) (vnorm_nn r w)
    _ = vectorGaussNorm r w * la ^ k := mul_comm _ _

def rankTwoLeafBundle (T : twoClassesAnalyticData S L Y) : leafBundle S L Y where
  H := T.H
  H_open := T.H_open
  B := rankTwoBundle T
  v_eq := fun _ => rfl
  la0 := T.c
  bound := connectionSplittingBound_rankTwoBundle T

theorem rankTwoLeafBundle_lines (T : twoClassesAnalyticData S L Y) :
    (rankTwoLeafBundle T).B.m = 2 ∧
    ∀ (i : Fin 2) (w : Fin 2 → MvPowerSeries (Fin S.g) Cp), (∀ j, j ≠ i → w j = 0) →
      (∀ j, j ≠ i → (rankTwoLeafBundle T).B.na w j = 0) ∧
      (∀ (σ : T.H) j, j ≠ i → (rankTwoLeafBundle T).B.ρ σ w j = 0) ∧
      (rankTwoLeafBundle T).B.na w i = Y.ds (w i) + C (T.x i) * w i := by
  refine ⟨rfl, fun i w hw => ⟨fun j hj => ?_, fun σ j hj => ?_, rfl⟩⟩
  · show Y.ds (w j) + C (T.x j) * w j = 0
    rw [hw j hj, map_zero, mul_zero, add_zero]
  · show Y.ua (T.b j σ) * Y.act σ (w j) = 0
    rw [hw j hj, rankOneCharacterAction_zero T, mul_zero]

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
