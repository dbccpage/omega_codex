import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace SP
variable {I : Type} [Fintype I] [DecidableEq I] {G A : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]

def cmp {g : ∀ i, Submodule ℝ (A i)} (Z : Submodule.pi Set.univ g) (i : I) : g i :=
  ⟨Z.1 i, Submodule.mem_pi.1 Z.2 i (Set.mem_univ i)⟩
def LinearLieGroupPi (L : ∀ i, LG (G i) (A i)) : LG (∀ i, G i) (∀ i, A i) where
  r := MonoidHom.pi fun i => (L i).r.comp (Pi.evalMonoidHom G i)
  emb := Topology.IsEmbedding.piMap fun i => (L i).emb
  g := Submodule.pi Set.univ fun i => (L i).g
  ex Z t i := (L i).ex (cmp Z i) t
  r_ex Z t := by
    funext i
    show (L i).r ((L i).ex (cmp Z i) t) = _
    rw [(L i).r_ex]
    let _ := fun i => NormedAlgebra.restrictScalars ℚ ℝ (A i)
    exact (Pi.coe_exp (t • Z.1) i).symm
  ad x Z hZ := Submodule.mem_pi.2 fun i _ => (L i).ad (x i) (Z i) (Submodule.mem_pi.1 hZ i (Set.mem_univ i))

variable (L : ∀ i, LG (G i) (A i))
theorem linearLieGroupPi_r (x : ∀ i, G i) (i : I) : (LinearLieGroupPi L).r x i = (L i).r (x i) := rfl
theorem linearLieGroupPi_ex (Z : (LinearLieGroupPi L).g) (t : ℝ) (i : I) :
  (LinearLieGroupPi L).ex Z t i = (L i).ex (cmp Z i) t := rfl
theorem ex_z' {H B : Type} [Group H] [TopologicalSpace H] [NormedRing B] [NormedAlgebra ℝ B]
    (M : LG H B) (t : ℝ) : M.ex 0 t = 1 := M.emb.injective (by simp [M.r_ex])
def sg (i : I) (Z : (L i).g) : (LinearLieGroupPi L).g :=
  ⟨Pi.single i Z.1, Submodule.mem_pi.2 fun i' _ => by
    rcases eq_or_ne i' i with rfl | h
    · simp
    · rw [Pi.single_eq_of_ne h]; exact zero_mem _⟩
theorem lieSingle_val (i : I) (Z : (L i).g) : (sg L i Z).1 = Pi.single i Z.1 := rfl
theorem lieComponent_lieSingle (i : I) (Z : (L i).g) : cmp (sg L i Z) i = Z := Subtype.ext (by simp [cmp, sg])
theorem lieComponent_lieSingle_of_ne {i i' : I} (h : i' ≠ i) (Z : (L i).g) : cmp (sg L i Z) i' = 0 :=
  Subtype.ext (by simp [cmp, sg, Pi.single_eq_of_ne h])
theorem exp_lieSingle (i : I) (Z : (L i).g) (t : ℝ) : (LinearLieGroupPi L).ex (sg L i Z) t = Pi.mulSingle i ((L i).ex Z t) := by
  funext i'
  rw [linearLieGroupPi_ex]
  rcases eq_or_ne i' i with rfl | h
  · rw [lieComponent_lieSingle, Pi.mulSingle_eq_same]
  · rw [lieComponent_lieSingle_of_ne L h, Pi.mulSingle_eq_of_ne h, ex_z']
theorem single_mul_left' (i : I) (w : ∀ i, A i) (v : A i) : w * Pi.single i v = Pi.single i (w i * v) := by
  funext i'; rcases eq_or_ne i' i with rfl | h <;> simp [*]
theorem single_mul_right' (i : I) (w : ∀ i, A i) (v : A i) : Pi.single i v * w = Pi.single i (v * w i) := by
  funext i'; rcases eq_or_ne i' i with rfl | h <;> simp [*]
theorem single_mul_single (i j : I) (v : A i) (w : A j) (h : i ≠ j) : Pi.single i v * Pi.single j w = 0 := by
  rw [single_mul_right', Pi.single_eq_of_ne h, mul_zero, Pi.single_zero]
theorem single_sum_smul {J : Type} [Fintype J] (i : I) (c : J → ℝ) (F : J → A i) :
    Pi.single i (∑ a, c a • F a) = ∑ a, c a • (Pi.single i (F a) : ∀ i, A i) := by
  have e : ∀ v : A i, (Pi.single i v : ∀ i, A i) = LinearMap.single ℝ A i v := fun _ => rfl
  simp only [e, map_sum, map_smul]
end SP
section idx
variable {I : Type} [Fintype I] [LinearOrder I] {ι : I → Type} [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)]
def cu (i : I) (y : (Σₗ i, ι i) → ℝ) : ι i → ℝ := fun j => y (toLex ⟨i, j⟩)
def uc (f : ∀ i, ι i → ℝ) : (Σₗ i, ι i) → ℝ := fun p => f (ofLex p).1 (ofLex p).2
theorem cu_uc_eq_self (f : ∀ i, ι i → ℝ) (i : I) : cu i (uc f) = f i := rfl
theorem contDiff_curryCoordinates (i : I) {n : WithTop ℕ∞} : ContDiff ℝ n (cu (ι := ι) i) :=
  contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ _
theorem sum_lex {M : Type} [AddCommMonoid M] (f : (Σₗ i, ι i) → M) : ∑ p, f p = ∑ i, ∑ j, f (toLex ⟨i, j⟩) :=
  Fintype.sum_sigma (fun p => f (toLex p))
theorem mulVec_bd (M : ∀ i, Matrix (ι i) (ι i) ℝ) (y : (Σₗ i, ι i) → ℝ) (i : I) (j : ι i) :
    ((blockDiagonal' M : Matrix (Σₗ i, ι i) (Σₗ i, ι i) ℝ) *ᵥ y) (toLex ⟨i, j⟩) = (M i *ᵥ cu i y) j := by
  simp only [mulVec, dotProduct]
  refine (sum_lex _).trans ?_
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun a _ => by
      rw [show blockDiagonal' M (toLex ⟨i, j⟩) (toLex ⟨i, a⟩) = M i j a from blockDiagonal'_apply_eq M i j a]; rfl
  · intro i' _ h; exact Finset.sum_eq_zero fun a _ => by
      show blockDiagonal' M ⟨i, j⟩ ⟨i', a⟩ * _ = 0
      rw [blockDiagonal'_apply_ne M _ _ (Ne.symm h), zero_mul]
  · simp
theorem sum_bd_single {A : I → Type} [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
    (M : ∀ i, Matrix (ι i) (ι i) ℝ) (F : ∀ i, ι i → A i) (i : I) (j : ι i) :
    ∑ q : Σₗ i, ι i, (blockDiagonal' M : Matrix (Σₗ i, ι i) (Σₗ i, ι i) ℝ) q (toLex ⟨i, j⟩) •
      (Pi.single (ofLex q).1 (F _ (ofLex q).2) : ∀ i, A i) = Pi.single i (∑ a, M i a j • F i a) := by
  refine (sum_lex _).trans ?_
  rw [Finset.sum_eq_single i, SP.single_sum_smul]
  · exact Finset.sum_congr rfl fun a _ => by
      rw [show blockDiagonal' M (toLex ⟨i, a⟩) (toLex ⟨i, j⟩) = M i a j from blockDiagonal'_apply_eq M i a j]; rfl
  · intro i' _ h; exact Finset.sum_eq_zero fun a _ => by
      show blockDiagonal' M ⟨i', a⟩ ⟨i, j⟩ • _ = 0
      rw [blockDiagonal'_apply_ne M _ _ h, zero_smul]
  · simp
end idx
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace SP
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i))

abbrev LL : LG (∀ i, G i) (∀ i, A i) := LinearLieGroupPi fun i => (S i).toLG
def ProductNoncompactBasis (p : Σₗ i, ι i) : (LL S).g := sg _ (ofLex p).1 ((S _).Y (ofLex p).2)
def ProductCompactBasis (a : Σ i, κ i) : (LL S).g := sg _ a.1 ((S a.1).X a.2)
def piAdjointP (x : ∀ i, G i) : Matrix (Σₗ i, ι i) (Σₗ i, ι i) ℝ := blockDiagonal' fun i => (S i).adp (x i)
def piAdjointK (x : ∀ i, G i) : Matrix (Σ i, κ i) (Σ i, κ i) ℝ := blockDiagonal' fun i => (S i).adk (x i)
def productStructureMatrix (a : Σ i, κ i) : Matrix (Σₗ i, ι i) (Σₗ i, ι i) ℝ := blockDiagonal' (Pi.single a.1 ((S a.1).c a.2))
def ProductMaximalCompact : Subgroup (∀ i, G i) := Subgroup.pi Set.univ fun i => (S i).K
theorem mem_productMaximalCompact {k : ∀ i, G i} : k ∈ ProductMaximalCompact S ↔ ∀ i, k i ∈ (S i).K := by simp [ProductMaximalCompact, Subgroup.mem_pi]

theorem span_P (Z : ∀ i, A i) (hZ : Z ∈ (LL S).g) : ∃ (y : (Σₗ i, ι i) → ℝ) (x : (Σ i, κ i) → ℝ),
    Z = ∑ p, y p • (ProductNoncompactBasis S p).1 + ∑ a, x a • (ProductCompactBasis S a).1 := by
  choose y x h using fun i => (S i).span (Z i) (Submodule.mem_pi.1 hZ i (Set.mem_univ i))
  refine ⟨fun p => y (ofLex p).1 (ofLex p).2, fun a => x a.1 a.2, ?_⟩
  rw [sum_lex, Fintype.sum_sigma]
  conv_lhs => rw [← Finset.univ_sum_single Z]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i, Pi.single_add, single_sum_smul, single_sum_smul]; rfl

theorem r_mul_Yp_eq_sum_piAdjointP (k : ∀ i, G i) (hk : k ∈ ProductMaximalCompact S) (i : I) (j : ι i) :
    (LL S).r k * (ProductNoncompactBasis S (toLex ⟨i, j⟩)).1 = (∑ q, piAdjointP S k q (toLex ⟨i, j⟩) • (ProductNoncompactBasis S q).1) * (LL S).r k := by
  rw [show ∑ q, piAdjointP S k q (toLex ⟨i, j⟩) • (ProductNoncompactBasis S q).1 = Pi.single i (∑ a, (S i).adp (k i) a j • ((S i).Y a).1)
    from sum_bd_single _ (fun i a => ((S i).Y a).1) i j]
  show _ * Pi.single i ((S i).Y j).1 = _
  rw [single_mul_left', single_mul_right']
  exact congrArg (Pi.single i) ((S i).adjointNoncompactEq (k i) ((mem_productMaximalCompact S).1 hk i) j)

theorem orth_bd {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (M : ∀ i, Matrix (J i) (J i) ℝ)
    (h : ∀ i, (M i)ᵀ * M i = 1) : (blockDiagonal' M)ᵀ * blockDiagonal' M = 1 := by
  rw [blockDiagonal'_transpose, ← blockDiagonal'_mul]; simp only [h]; exact blockDiagonal'_one

theorem adjointP_orthogonal_P (k : ∀ i, G i) (hk : k ∈ ProductMaximalCompact S) : (piAdjointP S k)ᵀ * piAdjointP S k = 1 := by
  have := orth_bd (fun i => (S i).adp (k i)) fun i => (S i).adjointP_orthogonal _ ((mem_productMaximalCompact S).1 hk i)
  exact this

theorem c_anti_P (a : Σ i, κ i) : (productStructureMatrix S a)ᵀ = -productStructureMatrix S a := by
  have : (fun i => ((Pi.single a.1 ((S a.1).c a.2) : ∀ i, Matrix (ι i) (ι i) ℝ) i)ᵀ) =
      fun i => -((Pi.single a.1 ((S a.1).c a.2) : ∀ i, Matrix (ι i) (ι i) ℝ) i) :=
    funext fun i => by
      rcases eq_or_ne i a.1 with rfl | h
      · simp [(S _).c_anti]
      · simp [Pi.single_eq_of_ne h]
  show (blockDiagonal' _)ᵀ = -blockDiagonal' _
  rw [blockDiagonal'_transpose, this]; exact blockDiagonal'_neg _

theorem commutator_Xp_Yp_eq_sum (i : I) (a : κ i) (j : I) (b : ι j) :
    (ProductCompactBasis S ⟨i, a⟩).1 * (ProductNoncompactBasis S (toLex ⟨j, b⟩)).1 - (ProductNoncompactBasis S (toLex ⟨j, b⟩)).1 * (ProductCompactBasis S ⟨i, a⟩).1 =
      ∑ q, productStructureMatrix S ⟨i, a⟩ q (toLex ⟨j, b⟩) • (ProductNoncompactBasis S q).1 := by
  rw [show ∑ q, productStructureMatrix S ⟨i, a⟩ q (toLex ⟨j, b⟩) • (ProductNoncompactBasis S q).1 = Pi.single j (∑ b', Pi.single (M := fun i => Matrix (ι i) (ι i) ℝ) i ((S i).c a) j b' b • ((S j).Y b').1)
    from sum_bd_single _ (fun i a => ((S i).Y a).1) j b]
  show (Pi.single i ((S i).X a).1 : ∀ i, A i) * Pi.single j ((S j).Y b).1 - Pi.single j ((S j).Y b).1 * Pi.single i ((S i).X a).1 = _
  rcases eq_or_ne i j with rfl | h
  · rw [single_mul_left', single_mul_left', ← Pi.single_sub]; simp only [Pi.single_eq_same]
    exact congrArg (Pi.single i) ((S i).brXY a b)
  · rw [single_mul_single _ _ _ _ h, single_mul_single _ _ _ _ (Ne.symm h)]; simp [Pi.single_eq_of_ne (Ne.symm h)]

theorem commutator_Yp_Yp_eq_sum (i : I) (a : ι i) (j : I) (b : ι j) :
    (ProductNoncompactBasis S (toLex ⟨i, a⟩)).1 * (ProductNoncompactBasis S (toLex ⟨j, b⟩)).1 - (ProductNoncompactBasis S (toLex ⟨j, b⟩)).1 * (ProductNoncompactBasis S (toLex ⟨i, a⟩)).1 =
      ∑ q, productStructureMatrix S q (toLex ⟨i, a⟩) (toLex ⟨j, b⟩) • (ProductCompactBasis S q).1 := by
  rw [Fintype.sum_sigma]
  show (Pi.single i ((S i).Y a).1 : ∀ i, A i) * Pi.single j ((S j).Y b).1 - Pi.single j ((S j).Y b).1 * Pi.single i ((S i).Y a).1 = _
  rcases eq_or_ne i j with rfl | h
  · rw [single_mul_left', single_mul_left', ← Pi.single_sub]; simp only [Pi.single_eq_same]
    rw [(S i).brYY a b, single_sum_smul, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun c _ => by
        show _ = blockDiagonal' _ ⟨i, a⟩ ⟨i, b⟩ • _
        rw [blockDiagonal'_apply_eq, Pi.single_eq_same]; rfl
    · intro i' _ h; exact Finset.sum_eq_zero fun c _ => by
        show blockDiagonal' _ ⟨i, a⟩ ⟨i, b⟩ • _ = _
        rw [blockDiagonal'_apply_eq, Pi.single_eq_of_ne (Ne.symm h)]; simp
    · simp
  · rw [single_mul_single _ _ _ _ h, single_mul_single _ _ _ _ (Ne.symm h), sub_zero]
    exact (Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun c _ => by
      show blockDiagonal' _ ⟨i, a⟩ ⟨j, b⟩ • _ = _
      rw [blockDiagonal'_apply_ne _ _ _ h, zero_smul]).symm
end SP
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace SP
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i))

theorem r_mul_Xp_eq_sum_piAdjointK (k : ∀ i, G i) (hk : k ∈ ProductMaximalCompact S) (i : I) (b : κ i) :
    (LL S).r k * (ProductCompactBasis S ⟨i, b⟩).1 = (∑ a, piAdjointK S k a ⟨i, b⟩ • (ProductCompactBasis S a).1) * (LL S).r k := by
  have e : ∑ a, piAdjointK S k a ⟨i, b⟩ • (ProductCompactBasis S a).1 = Pi.single i (∑ a, (S i).adk (k i) a b • ((S i).X a).1) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single i, single_sum_smul]
    · exact Finset.sum_congr rfl fun a _ => by simp only [piAdjointK, blockDiagonal'_apply_eq]; rfl
    · intro i' _ h; exact Finset.sum_eq_zero fun a _ => by simp only [piAdjointK, blockDiagonal'_apply_ne _ _ _ h, zero_smul]
    · simp
  rw [e]
  show _ * Pi.single i ((S i).X b).1 = _
  rw [single_mul_left', single_mul_right']
  exact congrArg (Pi.single i) ((S i).adjointCompactEq (k i) ((mem_productMaximalCompact S).1 hk i) b)

theorem exp_productCompactBasis_mem (a : Σ i, κ i) (t : ℝ) : (LL S).ex (ProductCompactBasis S a) t ∈ ProductMaximalCompact S := by
  rw [ProductCompactBasis, exp_lieSingle, mem_productMaximalCompact]; intro i'
  rcases eq_or_ne i' a.1 with rfl | h
  · rw [Pi.mulSingle_eq_same]; exact (S _).exK _ _
  · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _

theorem mulSingle_mem_closure {i : I} {s : Set (G i)} {T : Set (∀ i, G i)} (hs : ∀ x ∈ s, Pi.mulSingle i x ∈ T)
    {x : G i} (hx : x ∈ Subgroup.closure s) : Pi.mulSingle i x ∈ Subgroup.closure T := by
  have : Subgroup.closure s ≤ (Subgroup.closure T).comap (MonoidHom.mulSingle G i) :=
    (Subgroup.closure_le _).2 fun x hx => Subgroup.subset_closure (hs x hx)
  exact this hx

theorem pi_mem_closure_exp (x : ∀ i, G i) : x ∈ Subgroup.closure {g | ∃ Z t, g = (LL S).ex Z t} :=
  Subgroup.pi_mem_of_mulSingle_mem x fun i => mulSingle_mem_closure (fun y hy => by
    obtain ⟨Z, t, rfl⟩ := hy; exact ⟨sg _ i Z, t, (exp_lieSingle (fun i => (S i).toLG) i Z t).symm⟩) ((S i).genG (x i))

theorem mem_closure_exp_productCompactBasis (k : ∀ i, G i) (hk : k ∈ ProductMaximalCompact S) : k ∈ Subgroup.closure {x | ∃ (Z : (LL S).g) (t : ℝ)
    (y : (Σ i, κ i) → ℝ), Z.1 = ∑ a, y a • (ProductCompactBasis S a).1 ∧ x = (LL S).ex Z t} := by
  refine Subgroup.pi_mem_of_mulSingle_mem k fun i => mulSingle_mem_closure ?_ ((S i).genK (k i) ((mem_productMaximalCompact S).1 hk i))
  rintro _ ⟨Z, t, y, hZ, rfl⟩
  refine ⟨sg _ i Z, t, fun a => if h : a.1 = i then y (cast (congrArg κ h) a.2) else 0, ?_, (exp_lieSingle (fun i => (S i).toLG) i Z t).symm⟩
  rw [lieSingle_val, hZ, single_sum_smul, Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun b _ => by simp; rfl
  · intro i' _ h; exact Finset.sum_eq_zero fun b _ => by simp [h]
  · simp

theorem loc_P (V : Set (LL S).g) (hV : V ∈ 𝓝 (0 : (LL S).g)) :
    {x | ∃ Z ∈ V, x = (LL S).ex Z 1} ∈ 𝓝 (1 : ∀ i, G i) := by
  let F : (∀ i, (S i).g) → (LL S).g := fun z => ⟨fun i => (z i).1, Submodule.mem_pi.2 fun i _ => (z i).2⟩
  have hF : Continuous F :=
    Continuous.subtype_mk (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)) _
  have h1 : F ⁻¹' V ∈ 𝓝 (0 : ∀ i, (S i).g) := hF.continuousAt.preimage_mem_nhds hV
  rw [nhds_pi, Filter.mem_pi'] at h1
  obtain ⟨J, W, hW, hsub⟩ := h1
  refine Filter.mem_of_superset (set_pi_mem_nhds (Set.toFinite Set.univ) fun i _ => (S i).loc (W i) (hW i)) ?_
  intro x hx
  choose Z hZ hxZ using fun i => hx i (Set.mem_univ i)
  exact ⟨F Z, hsub fun i _ => hZ i, funext fun i => hxZ i⟩
end SP
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace SP
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i))

def ProductChartDomain : Set ((Σₗ i, ι i) → ℝ) := {y | ∀ i, cu i y ∈ (S i).U}
def productChartAction (a : ∀ i, A i) (y : (Σₗ i, ι i) → ℝ) : (Σₗ i, ι i) → ℝ := uc fun i => (S i).act (a i) (cu i y)
def ϑP (y : (Σₗ i, ι i) → ℝ) : (Σₗ i, ι i) → ℝ := uc fun i => (S i).ϑ (cu i y)
def θP : (∀ i, G i) ≃* (∀ i, G i) := MulEquiv.piCongrRight fun i => (S i).θ

theorem U_open_P : IsOpen (ProductChartDomain S) := by
  simp only [ProductChartDomain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (S i).U_open.preimage (contDiff_curryCoordinates i (n := 0)).continuous

theorem contDiffAt_productChartAction (x : ∀ i, G i) (y : (Σₗ i, ι i) → ℝ) (hy : y ∈ ProductChartDomain S) : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
    (fun p : (∀ i, A i) × ((Σₗ i, ι i) → ℝ) => productChartAction S p.1 p.2) ((LL S).r x, y) := by
  refine contDiffAt_pi.2 fun p => ?_
  have hl : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun q : (∀ i, A i) × ((Σₗ i, ι i) → ℝ) => (q.1 (ofLex p).1, cu (ofLex p).1 q.2)) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := A) (ofLex p).1).contDiff.comp contDiff_fst).prodMk
      ((contDiff_curryCoordinates _).comp contDiff_snd)
  exact (contDiffAt_pi.1 ((S _).actionSmooth (x (ofLex p).1) _ (hy _)) (ofLex p).2).comp ((LL S).r x, y) hl.contDiffAt

theorem act_K_P (k : ∀ i, G i) (hk : k ∈ ProductMaximalCompact S) (y : (Σₗ i, ι i) → ℝ) (hy : y ∈ ProductChartDomain S) :
    productChartAction S ((LL S).r k) y = piAdjointP S k *ᵥ y := funext fun p => by
  show (S (ofLex p).1).act ((S (ofLex p).1).r (k (ofLex p).1)) (cu (ofLex p).1 y) (ofLex p).2 = _
  rw [(S _).act_K _ ((mem_productMaximalCompact S).1 hk _) _ (hy _)]
  exact (mulVec_bd (fun i => (S i).adp (k i)) y (ofLex p).1 (ofLex p).2).symm

theorem act_Y_P (i : I) (j : ι i) : HasDerivAt (fun t => productChartAction S ((LL S).r ((LL S).ex (ProductNoncompactBasis S (toLex ⟨i, j⟩)) t)) 0)
    (Pi.single (toLex ⟨i, j⟩) 1) 0 := by
  have key : ∀ i' (j' : ι i'), HasDerivAt (fun t => productChartAction S ((LL S).r ((LL S).ex (ProductNoncompactBasis S (toLex ⟨i, j⟩)) t)) 0 (toLex ⟨i', j'⟩))
      ((Pi.single (toLex ⟨i, j⟩) (1 : ℝ) : (Σₗ i, ι i) → ℝ) (toLex ⟨i', j'⟩)) 0 := by
    intro i' j'
    have e : ∀ t, (LL S).ex (ProductNoncompactBasis S (toLex ⟨i, j⟩)) t = Pi.mulSingle i ((S i).ex ((S i).Y j) t) :=
      fun t => exp_lieSingle (fun i => (S i).toLG) i _ t
    rcases eq_or_ne i' i with rfl | h
    · have hf : (fun t => productChartAction S ((LL S).r ((LL S).ex (ProductNoncompactBasis S (toLex ⟨i', j⟩)) t)) 0 (toLex ⟨i', j'⟩)) =
          fun t => (S i').act ((S i').r ((S i').ex ((S i').Y j) t)) 0 j' := funext fun t => by
        rw [e]; show (S i').act ((S i').r (Pi.mulSingle i' _ i')) 0 j' = _; rw [Pi.mulSingle_eq_same]
      rw [hf]; refine (hasDerivAt_pi.1 ((S i').act_Y j) j').congr_deriv ?_
      by_cases hj : j' = j
      · subst hj; rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne]
        intro hc; apply hj; have := congrArg ofLex hc; simp only [ofLex_toLex, Sigma.mk.inj_iff, heq_eq_eq, true_and] at this; exact this
    · have hf : (fun t => productChartAction S ((LL S).r ((LL S).ex (ProductNoncompactBasis S (toLex ⟨i, j⟩)) t)) 0 (toLex ⟨i', j'⟩)) =
          fun _ => 0 := funext fun t => by
        rw [e]; show (S i').act ((S i').r (Pi.mulSingle i _ i')) 0 j' = _
        rw [Pi.mulSingle_eq_of_ne h, (S i').act_one 0 (S i').U_zero]; rfl
      rw [hf, Pi.single_apply, if_neg (by simp [h])]; exact hasDerivAt_const _ _
  exact hasDerivAt_pi.2 fun q => key (ofLex q).1 (ofLex q).2

theorem proper_P (Q : Set ((Σₗ i, ι i) → ℝ)) (hQ : Q ⊆ ProductChartDomain S) (hc : IsCompact Q) :
    IsCompact {x | productChartAction S ((LL S).r x) 0 ∈ Q} := by
  have hcont : ∀ i, Continuous fun x : G i => (S i).act ((S i).r x) 0 := fun i =>
    continuous_iff_continuousAt.2 fun x => ((S i).actionSmooth x 0 (S i).U_zero).continuousAt.comp
      (f := fun x => ((S i).r x, (0 : ι i → ℝ))) ((S i).emb.continuous.prodMk continuous_const).continuousAt
  have hf : Continuous fun x : (∀ i, G i) => productChartAction S ((LL S).r x) 0 :=
    continuous_pi fun p => by exact (continuous_apply (ofLex p).2).comp ((hcont (ofLex p).1).comp (continuous_apply (ofLex p).1))
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun i => (S i).proper (cu i '' Q) ?_
    (hc.image (contDiff_curryCoordinates i (n := 0)).continuous)) (hc.isClosed.preimage hf) ?_
  · rintro _ ⟨y, hy, rfl⟩; exact hQ hy i
  · intro x hx i _; exact ⟨_, hx, rfl⟩

theorem θY_P {s : ℝ} (hS : ∀ i, (S i).s = s) (p : Σₗ i, ι i) (t : ℝ) :
    θP S ((LL S).ex (ProductNoncompactBasis S p) t) = (LL S).ex (ProductNoncompactBasis S p) (s * t) := by
  simp only [ProductNoncompactBasis, exp_lieSingle]; funext i'
  show (S i').θ (Pi.mulSingle _ _ i') = Pi.mulSingle _ _ i'
  rcases eq_or_ne i' (ofLex p).1 with h | h
  · subst h; simp only [Pi.mulSingle_eq_same]; rw [(S _).θY, hS]
  · simp only [Pi.mulSingle_eq_of_ne h, map_one]

def symPi (s : ℝ) (hs : s = 1 ∨ s = -1) (hS : ∀ i, (S i).s = s) :
    Sym (∀ i, G i) (∀ i, A i) (Σₗ i, ι i) (Σ i, κ i) where
  toLG := LL S
  K := ProductMaximalCompact S
  cpt := by rw [ProductMaximalCompact, Subgroup.coe_pi]; exact isCompact_univ_pi fun i => (S i).cpt
  Y := ProductNoncompactBasis S
  X := ProductCompactBasis S
  span := span_P S
  adp := piAdjointP S
  adk := piAdjointK S
  adjointNoncompactEq k hk p := r_mul_Yp_eq_sum_piAdjointP S k hk (ofLex p).1 (ofLex p).2
  adjointCompactEq k hk b := r_mul_Xp_eq_sum_piAdjointK S k hk b.1 b.2
  adjointP_orthogonal := adjointP_orthogonal_P S
  adjointK_orthogonal k hk := orth_bd _ fun i => (S i).adjointK_orthogonal _ ((mem_productMaximalCompact S).1 hk i)
  exK := exp_productCompactBasis_mem S
  c := productStructureMatrix S
  c_anti := c_anti_P S
  brXY a p := commutator_Xp_Yp_eq_sum S a.1 a.2 (ofLex p).1 (ofLex p).2
  brYY p q := commutator_Yp_Yp_eq_sum S (ofLex p).1 (ofLex p).2 (ofLex q).1 (ofLex q).2
  genK := mem_closure_exp_productCompactBasis S
  genG := pi_mem_closure_exp S
  loc := loc_P S
  U := ProductChartDomain S
  U_open := U_open_P S
  U_zero i := (S i).U_zero
  act := productChartAction S
  actionSmooth := contDiffAt_productChartAction S
  act_mem x y hy i := (S i).act_mem (x i) _ (hy i)
  act_one y hy := funext fun p => congrFun ((S _).act_one _ (hy _)) _
  act_mul x x' y hy := funext fun p => congrFun ((S _).act_mul (x _) (x' _) _ (hy _)) _
  act_K := act_K_P S
  act_Y p := act_Y_P S (ofLex p).1 (ofLex p).2
  stab x h := (mem_productMaximalCompact S).2 fun i => (S i).stab (x i) (congrArg (cu i) h)
  trans y hy := by
    choose x hx using fun i => (S i).trans (cu i y) (hy i)
    exact ⟨x, funext fun p => congrFun (hx (ofLex p).1) (ofLex p).2⟩
  proper := proper_P S
  θ := θP S
  θ_cont := continuous_pi fun i => (S i).θ_cont.comp (continuous_apply i)
  θθ x := funext fun i => (S i).θθ (x i)
  θK k hk := funext fun i => (S i).θK _ ((mem_productMaximalCompact S).1 hk i)
  s := s
  hs := hs
  θY := θY_P S hS
  ϑ := ϑP S
  contDiffOn_theta := contDiffOn_pi.2 fun p => (contDiffOn_pi.1 (S (ofLex p).1).contDiffOn_theta (ofLex p).2).comp
    (contDiff_curryCoordinates _).contDiffOn fun _ hy => hy _
  ϑ_act x := funext fun p => congrFun ((S _).ϑ_act (x _)) _
end SP
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i)) (s : ℝ) (hs : s = 1 ∨ s = -1) (hS : ∀ i, (S i).s = s)

def Sym.pi : Sym (∀ i, G i) (∀ i, A i) (Σₗ i, ι i) (Σ i, κ i) := SP.symPi S s hs hS

theorem Sym.pi_K : (Sym.pi S s hs hS).K = Subgroup.pi Set.univ fun i => (S i).K := rfl
theorem Sym.pi_mem_K {k : ∀ i, G i} : k ∈ (Sym.pi S s hs hS).K ↔ ∀ i, k i ∈ (S i).K := SP.mem_productMaximalCompact S
theorem Sym.pi_r (x : ∀ i, G i) (i : I) : (Sym.pi S s hs hS).r x i = (S i).r (x i) := rfl
theorem Sym.pi_g : (Sym.pi S s hs hS).g = Submodule.pi Set.univ fun i => (S i).g := rfl
theorem Sym.pi_ex (Z : (Sym.pi S s hs hS).g) (t : ℝ) (i : I) :
    (Sym.pi S s hs hS).ex Z t i = (S i).ex (SP.cmp Z i) t := rfl
theorem Sym.pi_Y (i : I) (j : ι i) : ((Sym.pi S s hs hS).Y (toLex ⟨i, j⟩)).1 = Pi.single i ((S i).Y j).1 := rfl
theorem Sym.pi_X (i : I) (a : κ i) : ((Sym.pi S s hs hS).X ⟨i, a⟩).1 = Pi.single i ((S i).X a).1 := rfl
theorem Sym.pi_ex_Y (i : I) (j : ι i) (t : ℝ) :
    (Sym.pi S s hs hS).ex ((Sym.pi S s hs hS).Y (toLex ⟨i, j⟩)) t = Pi.mulSingle i ((S i).ex ((S i).Y j) t) :=
  SP.exp_lieSingle (fun i => (S i).toLG) i _ t
theorem Sym.pi_ex_X (i : I) (a : κ i) (t : ℝ) :
    (Sym.pi S s hs hS).ex ((Sym.pi S s hs hS).X ⟨i, a⟩) t = Pi.mulSingle i ((S i).ex ((S i).X a) t) :=
  SP.exp_lieSingle (fun i => (S i).toLG) i _ t
theorem Sym.pi_adp_eq_blockDiagonal (x : ∀ i, G i) : (Sym.pi S s hs hS).adp x = blockDiagonal' fun i => (S i).adp (x i) := rfl
theorem Sym.pi_adjointCompact_eq_blockDiagonal (x : ∀ i, G i) : (Sym.pi S s hs hS).adk x = blockDiagonal' fun i => (S i).adk (x i) := rfl
theorem Sym.pi_θ (x : ∀ i, G i) (i : I) : (Sym.pi S s hs hS).θ x i = (S i).θ (x i) := rfl
theorem Sym.pi_s : (Sym.pi S s hs hS).s = s := rfl
theorem Sym.pi_act (a : ∀ i, A i) (y : (Σₗ i, ι i) → ℝ) (i : I) (j : ι i) :
    (Sym.pi S s hs hS).act a y (toLex ⟨i, j⟩) = (S i).act (a i) (cu i y) j := rfl

theorem SP.det_bd_ne {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (M : ∀ i, Matrix (J i) (J i) ℝ)
    (h : ∀ i, (M i).det ≠ 0) : (blockDiagonal' M).det ≠ 0 := by
  have e : blockDiagonal' (fun i => (M i)⁻¹) * blockDiagonal' M = 1 := by
    rw [← blockDiagonal'_mul]
    simp only [fun i => Matrix.nonsing_inv_mul (M i) (isUnit_iff_ne_zero.2 (h i))]
    exact blockDiagonal'_one
  intro h0; have := congrArg Matrix.det e; rw [det_mul, h0, mul_zero, det_one] at this; exact zero_ne_one this

theorem Sym.pi_ell [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] (k : ∀ i, G i) (hk : ∀ i, (S i).Ell (k i)) :
    (Sym.pi S s hs hS).Ell k where
  mem := (Sym.pi_mem_K S s hs hS).2 fun i => (hk i).mem
  nd := by
    have e : (1 : Matrix (Σ i, ι i) (Σ i, ι i) ℝ) - s • blockDiagonal' (fun i => (S i).adp (k i)) =
        blockDiagonal' fun i => 1 - s • (S i).adp (k i) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      rcases eq_or_ne i j with rfl | h
      · simp [blockDiagonal'_apply_eq, one_apply]
      · simp [blockDiagonal'_apply_ne _ _ _ h, one_apply, h]
    have := SP.det_bd_ne (fun i => 1 - s • (S i).adp (k i)) fun i => by simpa [hS i] using (hk i).nd
    rw [← e] at this
    exact this
  uniq x h := (Sym.pi_mem_K S s hs hS).2 fun i => (hk i).uniq (x i) ((Sym.pi_mem_K S s hs hS).1 h i)
  prop Q hQ := by
    have hc : Continuous fun x : (∀ i, G i) => ((Sym.pi S s hs hS).θ x)⁻¹ * k * x :=
      (((continuous_pi fun i => (S i).θ_cont.comp (continuous_apply i)).inv).mul continuous_const).mul continuous_id
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun i => (hk i).prop _ (hQ.image (continuous_apply i)))
      (hQ.isClosed.preimage hc) ?_
    intro x hx i _; exact ⟨_, hx, rfl⟩
end UnitaryBaseChange
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace SP
variable {I : Type} [Fintype I] [DecidableEq I] {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]

theorem prod_sum_eq_sum_pi_prod {R : Type} [CommSemiring R] (f : ∀ i, δ i → R) :
    ∏ i, ∑ j, f i j = ∑ x : ∀ i, δ i, ∏ i, f i (x i) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

def pm (M : ∀ i, Matrix (δ i) (δ i) ℂ) : Matrix (∀ i, δ i) (∀ i, δ i) ℂ := of fun a b => ∏ i, M i (a i) (b i)
theorem piKronecker_apply₂ (M : ∀ i, Matrix (δ i) (δ i) ℂ) (a b : ∀ i, δ i) : pm M a b = ∏ i, M i (a i) (b i) := rfl
theorem piKronecker_mul₄ (M N : ∀ i, Matrix (δ i) (δ i) ℂ) : pm M * pm N = pm fun i => M i * N i := by
  ext a b
  simp only [piKronecker_apply₂, mul_apply, prod_sum_eq_sum_pi_prod (fun i c => M i (a i) c * N i c (b i))]
  exact Finset.sum_congr rfl fun x _ => Finset.prod_mul_distrib.symm
theorem pm_one : pm (fun i => (1 : Matrix (δ i) (δ i) ℂ)) = 1 := by
  ext a b
  rw [piKronecker_apply₂]
  by_cases h : a = b
  · subst h; simp [one_apply]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [one_apply_ne h]; exact Finset.prod_eq_zero (Finset.mem_univ i) (one_apply_ne hi)
theorem pm_eq_one_of_forall_eq_one (M : ∀ i, Matrix (δ i) (δ i) ℂ) (h : ∀ i, M i = 1) : pm M = 1 := by
  rw [show M = fun _ => 1 from funext h, pm_one]
theorem trace_piKronecker (M : ∀ i, Matrix (δ i) (δ i) ℂ) : (pm M).trace = ∏ i, (M i).trace := by
  simp only [trace, diag, piKronecker_apply₂, prod_sum_eq_sum_pi_prod (fun i c => M i c c)]
theorem conjTranspose_pm (M : ∀ i, Matrix (δ i) (δ i) ℂ) : (pm M)ᴴ = pm fun i => (M i)ᴴ := by
  ext a b; simp [piKronecker_apply₂, conjTranspose_apply, star_prod]
theorem piKronecker_eq_zero (M : ∀ i, Matrix (δ i) (δ i) ℂ) (i : I) (h : M i = 0) : pm M = 0 := by
  ext a b; rw [piKronecker_apply₂]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h]; rfl)

def D1 (i : I) (M : Matrix (δ i) (δ i) ℂ) : Matrix (∀ i, δ i) (∀ i, δ i) ℂ := pm (Pi.mulSingle i M)
theorem D1_apply (i : I) (M : Matrix (δ i) (δ i) ℂ) (a b : ∀ i, δ i) :
    D1 i M a b = M (a i) (b i) * ∏ j ∈ Finset.univ.erase i, (1 : Matrix (δ j) (δ j) ℂ) (a j) (b j) := by
  rw [D1, piKronecker_apply₂, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.mulSingle_eq_same]
  congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj)]
theorem D1_mul (i : I) (M N : Matrix (δ i) (δ i) ℂ) : D1 i M * D1 i N = D1 i (M * N) := by
  rw [D1, D1, piKronecker_mul₄, D1, Pi.mulSingle_mul]; rfl
theorem D1_add (i : I) (M N : Matrix (δ i) (δ i) ℂ) : D1 i (M + N) = D1 i M + D1 i N := by
  ext a b; simp only [Matrix.add_apply, D1_apply, add_mul]
theorem D1_sub (i : I) (M N : Matrix (δ i) (δ i) ℂ) : D1 i (M - N) = D1 i M - D1 i N := by
  ext a b; simp only [Matrix.sub_apply, D1_apply, sub_mul]
theorem D1_smul (i : I) (c : ℂ) (M : Matrix (δ i) (δ i) ℂ) : D1 i (c • M) = c • D1 i M := by
  ext a b; simp only [Matrix.smul_apply, D1_apply, smul_eq_mul, mul_assoc]
theorem D1_sum {J : Type} (i : I) (s : Finset J) (M : J → Matrix (δ i) (δ i) ℂ) :
    D1 i (∑ j ∈ s, M j) = ∑ j ∈ s, D1 i (M j) := by
  ext a b; simp only [Matrix.sum_apply, D1_apply, Finset.sum_mul]
theorem D1_one (i : I) : D1 i (1 : Matrix (δ i) (δ i) ℂ) = 1 := by rw [D1, Pi.mulSingle_one]; exact pm_one
theorem D1_zero (i : I) : D1 i (0 : Matrix (δ i) (δ i) ℂ) = 0 := piKronecker_eq_zero _ i (Pi.mulSingle_eq_same i 0)
theorem D1_conjTranspose (i : I) (M : Matrix (δ i) (δ i) ℂ) : (D1 i M)ᴴ = D1 i Mᴴ := by
  rw [D1, conjTranspose_pm, D1]; congr 1; funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [Pi.mulSingle_eq_of_ne h]
end SP
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace SP
theorem ex_zero' {H B : Type} [Group H] [TopologicalSpace H] [NormedRing B] [NormedAlgebra ℝ B]
    (M : LG H B) (Z : M.g) : M.ex Z 0 = 1 := M.emb.injective (by simp [M.r_ex])
theorem coefficientLieAction_zero {G A ι κ : Type} [Group G] [TopologicalSpace G] [NormedRing A] [NormedAlgebra ℝ A]
    [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ]
    (w : S.CoefficientSystem δ) : w.dW 0 = 0 := by
  ext a b
  refine (w.hasDerivAtCoefficient 0 a b).unique ((hasDerivAt_const (0 : ℝ) (w.W 1 a b)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_))
  show w.W (S.ex 0 t) a b = w.W 1 a b; rw [ex_z']
end SP
open SP
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i)) (s : ℝ) (hs : s = 1 ∨ s = -1) (hS : ∀ i, (S i).s = s)
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (S i).CoefficientSystem (δ i))
namespace SP
def ProductTensorRepresentation : (∀ i, G i) →* Matrix (∀ i, δ i) (∀ i, δ i) ℂ where
  toFun x := pm fun i => (w i).W (x i)
  map_one' := by simp only [Pi.one_apply, map_one]; exact pm_one
  map_mul' x y := by simp only [Pi.mul_apply, map_mul]; exact (piKronecker_mul₄ _ _).symm
theorem WP_apply (x : ∀ i, G i) : ProductTensorRepresentation S w x = pm fun i => (w i).W (x i) := rfl
def piLieAction (Z : (Sym.pi S s hs hS).g) : Matrix (∀ i, δ i) (∀ i, δ i) ℂ := ∑ i, D1 i ((w i).dW (cmp Z i))
theorem piLieAction_lieSingle (i : I) (Z : (S i).g) : piLieAction S s hs hS w (sg _ i Z) = D1 i ((w i).dW Z) := by
  show ∑ i', D1 i' ((w i').dW (cmp (sg (fun i => (S i).toLG) i Z) i')) = _
  rw [Finset.sum_eq_single i, lieComponent_lieSingle]
  · intro j _ h; rw [lieComponent_lieSingle_of_ne _ h, coefficientLieAction_zero, D1_zero]
  · simp
theorem piLieAction_noncompactBasis (i : I) (j : ι i) : piLieAction S s hs hS w ((Sym.pi S s hs hS).Y (toLex ⟨i, j⟩)) = D1 i ((w i).dW ((S i).Y j)) :=
  piLieAction_lieSingle S s hs hS w i _
theorem piLieAction_compactBasis (i : I) (a : κ i) : piLieAction S s hs hS w ((Sym.pi S s hs hS).X ⟨i, a⟩) = D1 i ((w i).dW ((S i).X a)) :=
  piLieAction_lieSingle S s hs hS w i _
theorem hasDerivAt_productTensorRepresentation (Z : (Sym.pi S s hs hS).g) (a b : ∀ i, δ i) :
    HasDerivAt (fun t => ProductTensorRepresentation S w ((Sym.pi S s hs hS).ex Z t) a b) (piLieAction S s hs hS w Z a b) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := (0 : ℝ))
    (f := fun i t => (w i).W ((S i).ex (cmp Z i) t) (a i) (b i)) (f' := fun i => (w i).dW (cmp Z i) (a i) (b i))
    fun i _ => (w i).hasDerivAtCoefficient _ _ _
  refine h.congr_deriv ?_
  rw [piLieAction, Matrix.sum_apply]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [D1_apply, smul_eq_mul, mul_comm]; congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ex_zero', map_one]
theorem productTensorRepresentation_locally_smooth (a b : ∀ i, δ i) (x : ∀ i, G i) : ∃ F : (∀ i, A i) → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ᶠ y in 𝓝 x, ProductTensorRepresentation S w y a b = F ((Sym.pi S s hs hS).r y) := by
  choose F hF hev using fun i => (w i).sm (a i) (b i) (x i)
  refine ⟨fun z => ∏ i, F i (z i), contDiff_prod fun i _ =>
    (hF i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := A) i).contDiff, ?_⟩
  have : ∀ᶠ y in 𝓝 x, ∀ i, (w i).W (y i) (a i) (b i) = F i ((S i).r (y i)) :=
    Filter.eventually_all.2 fun i => ((continuous_apply i).tendsto x).eventually (hev i)
  exact this.mono fun y hy => Finset.prod_congr rfl fun i _ => hy i
theorem pi_casimir_eq_sum_smul_one : ∑ p, piLieAction S s hs hS w ((Sym.pi S s hs hS).Y p) * piLieAction S s hs hS w ((Sym.pi S s hs hS).Y p) -
    ∑ a, piLieAction S s hs hS w ((Sym.pi S s hs hS).X a) * piLieAction S s hs hS w ((Sym.pi S s hs hS).X a) =
    (((∑ i, (w i).cas : ℝ)) : ℂ) • 1 := by
  rw [sum_lex, Fintype.sum_sigma]
  simp only [piLieAction_noncompactBasis, piLieAction_compactBasis, D1_mul, ← D1_sum, ← Finset.sum_sub_distrib, ← D1_sub]
  rw [Finset.sum_congr rfl fun i _ => congrArg (D1 i) ((w i).casimirEq)]
  simp only [D1_smul, D1_one]; push_cast; rw [Finset.sum_smul]
end SP

def Sym.CoefficientSystem.pi : (Sym.pi S s hs hS).CoefficientSystem (∀ i, δ i) where
  W := ProductTensorRepresentation S w
  sm := productTensorRepresentation_locally_smooth S s hs hS w
  dW := piLieAction S s hs hS w
  hasDerivAtCoefficient := hasDerivAt_productTensorRepresentation S s hs hS w
  herm p := by
    show (piLieAction S s hs hS w (sg _ (ofLex p).1 ((S _).Y (ofLex p).2)))ᴴ = piLieAction S s hs hS w (sg _ (ofLex p).1 ((S _).Y (ofLex p).2))
    rw [piLieAction_lieSingle, D1_conjTranspose, (w _).herm]
  unit k hk := by
    rw [WP_apply, conjTranspose_pm, piKronecker_mul₄]
    exact pm_eq_one_of_forall_eq_one _ fun i => (w i).unit _ ((Sym.pi_mem_K S s hs hS).1 hk i)
  cas := ∑ i, (w i).cas
  casimirEq := pi_casimir_eq_sum_smul_one S s hs hS w
  I := pm fun i => (w i).I
  I_eq x := by
    rw [WP_apply, WP_apply, piKronecker_mul₄, piKronecker_mul₄]; congr 1; funext i; exact (w i).I_eq (x i)

theorem Sym.CoefficientSystem.pi_W (x : ∀ i, G i) : (Sym.CoefficientSystem.pi S s hs hS w).W x = pm fun i => (w i).W (x i) := rfl
theorem Sym.CoefficientSystem.pi_I : (Sym.CoefficientSystem.pi S s hs hS w).I = pm fun i => (w i).I := rfl
theorem Sym.CoefficientSystem.pi_coefficientLieAction_eq_sum (Z : (Sym.pi S s hs hS).g) : (Sym.CoefficientSystem.pi S s hs hS w).dW Z = ∑ i, D1 i ((w i).dW (cmp Z i)) := rfl
theorem Sym.CoefficientSystem.pi_coefficientLieAction_noncompactBasis (i : I) (j : ι i) :
    (Sym.CoefficientSystem.pi S s hs hS w).dW ((Sym.pi S s hs hS).Y (toLex ⟨i, j⟩)) = D1 i ((w i).dW ((S i).Y j)) := piLieAction_noncompactBasis S s hs hS w i j
theorem Sym.CoefficientSystem.pi_casimir_eq_sum : (Sym.CoefficientSystem.pi S s hs hS w).cas = ∑ i, (w i).cas := rfl
theorem Sym.CoefficientSystem.pi_intertwiner_mul_self (h : ∀ i, (w i).I * (w i).I = 1) : (Sym.CoefficientSystem.pi S s hs hS w).I * (Sym.CoefficientSystem.pi S s hs hS w).I = 1 := by
  rw [pi_I, piKronecker_mul₄]; exact pm_eq_one_of_forall_eq_one _ h
theorem Sym.CoefficientSystem.pi_trace (x : ∀ i, G i) : ((Sym.CoefficientSystem.pi S s hs hS w).I * (Sym.CoefficientSystem.pi S s hs hS w).W x).trace =
    ∏ i, ((w i).I * (w i).W (x i)).trace := by
  rw [pi_I, pi_W, piKronecker_mul₄, trace_piKronecker]
end UnitaryBaseChange
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace SP
variable {I : Type} [Fintype I] [LinearOrder I] {ι : I → Type} [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)]

def sigmaLexFiber (P : Finset (Σₗ i, ι i)) (i : I) : Finset (ι i) := Finset.univ.filter fun j => toLex ⟨i, j⟩ ∈ P
def feB (f : ∀ i, Finset (ι i)) : Finset (Σₗ i, ι i) := (Finset.univ.sigma f : Finset (Σ i, ι i))
theorem mem_sigmaLexFiber (P : Finset (Σₗ i, ι i)) (i : I) (j : ι i) : j ∈ sigmaLexFiber P i ↔ toLex ⟨i, j⟩ ∈ P := by simp [sigmaLexFiber]
theorem mem_sigmaLexUnion (f : ∀ i, Finset (ι i)) (i : I) (j : ι i) : toLex ⟨i, j⟩ ∈ feB f ↔ j ∈ f i := by
  show (⟨i, j⟩ : Σ i, ι i) ∈ Finset.univ.sigma f ↔ _; simp
def fe : Finset (Σₗ i, ι i) ≃ ∀ i, Finset (ι i) where
  toFun := sigmaLexFiber
  invFun := feB
  left_inv P := by ext ⟨i, j⟩; exact (mem_sigmaLexUnion _ i j).trans (mem_sigmaLexFiber P i j)
  right_inv f := by funext i; ext j; exact (mem_sigmaLexFiber _ i j).trans (mem_sigmaLexUnion f i j)
theorem mem_sigmaFinsetEquiv (P : Finset (Σₗ i, ι i)) (i : I) (j : ι i) : j ∈ fe P i ↔ toLex ⟨i, j⟩ ∈ P := mem_sigmaLexFiber P i j
theorem mem_sigmaFinsetEquiv_symm (f : ∀ i, Finset (ι i)) (i : I) (j : ι i) : toLex ⟨i, j⟩ ∈ fe.symm f ↔ j ∈ f i := mem_sigmaLexUnion f i j
theorem card_sigmaFinsetEquiv_symm (f : ∀ i, Finset (ι i)) : (fe.symm f).card = ∑ i, (f i).card := Finset.card_sigma _ _
theorem card_eq_sum_card_sigmaFinsetEquiv (P : Finset (Σₗ i, ι i)) : P.card = ∑ i, (fe P i).card := by
  conv_lhs => rw [← fe.symm_apply_apply P]
  exact card_sigmaFinsetEquiv_symm _

theorem sigma_toLex_lt_iff_of_ne {i i0 : I} (h : i ≠ i0) (a : ι i) (j : ι i0) : toLex (⟨i, a⟩ : Σ i, ι i) < toLex ⟨i0, j⟩ ↔ i < i0 := by
  show Sigma.Lex (· < ·) (fun _ => (· < ·)) ⟨i, a⟩ ⟨i0, j⟩ ↔ _
  rw [Sigma.lex_iff]; simp [h]
theorem sigma_toLex_lt_iff_same {i0 : I} (a j : ι i0) : toLex (⟨i0, a⟩ : Σ i, ι i) < toLex ⟨i0, j⟩ ↔ a < j := by
  show Sigma.Lex (· < ·) (fun _ => (· < ·)) ⟨i0, a⟩ ⟨i0, j⟩ ↔ _
  rw [Sigma.lex_iff]; simp

theorem count_lt (Q : Finset (Σₗ i, ι i)) (i0 : I) (j : ι i0) :
    (Q.filter (· < toLex ⟨i0, j⟩)).card = ∑ i ∈ Finset.univ.filter (· < i0), (fe Q i).card + ((fe Q i0).filter (· < j)).card := by
  conv_lhs => rw [← fe.symm_apply_apply Q]
  rw [Finset.card_filter]
  show ∑ x ∈ Finset.univ.sigma (fe Q), _ = _
  rw [Finset.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), add_comm, Finset.sum_filter]
  congr 1
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), if_neg (lt_irrefl _), zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := Finset.ne_of_mem_erase hi
    by_cases hl : i < i0
    · rw [if_pos hl, Finset.card_eq_sum_ones]; exact Finset.sum_congr rfl fun a _ => if_pos ((sigma_toLex_lt_iff_of_ne h a j).2 hl)
    · rw [if_neg hl]; exact Finset.sum_eq_zero fun a _ => if_neg (fun h' => hl ((sigma_toLex_lt_iff_of_ne h a j).1 h'))
  · rw [Finset.card_filter]; exact Finset.sum_congr rfl fun a _ => by
      by_cases hh : a < j
      · exact (if_pos ((sigma_toLex_lt_iff_same a j).2 hh)).trans (if_pos hh).symm
      · exact (if_neg fun h' => hh ((sigma_toLex_lt_iff_same a j).1 h')).trans (if_neg hh).symm

theorem fe_insert_eq_update (Q : Finset (Σₗ i, ι i)) (i0 : I) (j : ι i0) :
    fe (insert (toLex ⟨i0, j⟩) Q) = Function.update (fe Q) i0 (insert j (fe Q i0)) := by
  funext i; ext b
  rw [mem_sigmaFinsetEquiv, Finset.mem_insert]
  rcases eq_or_ne i i0 with rfl | h
  · rw [Function.update_self, Finset.mem_insert, mem_sigmaFinsetEquiv]; simp
  · rw [Function.update_of_ne h, mem_sigmaFinsetEquiv]; simp [h]

theorem eps_lex {R : Type} [CommRing R] (i0 : I) (j : ι i0) (P Q : Finset (Σₗ i, ι i)) :
    eps R (toLex ⟨i0, j⟩) P Q = (-1) ^ (∑ i ∈ Finset.univ.filter (· < i0), (fe Q i).card) * eps R j (fe P i0) (fe Q i0) *
      ∏ i ∈ Finset.univ.erase i0, (if fe P i = fe Q i then 1 else 0) := by
  have hc : (toLex ⟨i0, j⟩ ∉ Q ∧ P = insert (toLex ⟨i0, j⟩) Q) ↔
      (j ∉ fe Q i0 ∧ fe P i0 = insert j (fe Q i0)) ∧ ∀ i ∈ Finset.univ.erase i0, fe P i = fe Q i := by
    rw [← fe.injective.eq_iff, fe_insert_eq_update, Function.eq_update_iff, mem_sigmaFinsetEquiv]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  simp only [eps, of_apply]
  split_ifs with h h1 h2
  · obtain ⟨_, h3⟩ := hc.1 h
    rw [Finset.prod_eq_one fun i hi => if_pos (h3 i hi), count_lt, pow_add, mul_one]
  · exact absurd (hc.1 h).1 h1
  · have : ∃ i ∈ Finset.univ.erase i0, fe P i ≠ fe Q i := by
      by_contra hn; push Not at hn; exact h (hc.2 ⟨h2, hn⟩)
    obtain ⟨i, hi, hne⟩ := this; rw [Finset.prod_eq_zero hi (if_neg hne), mul_zero]
  · rw [mul_zero, zero_mul]

theorem collapse {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {R : Type} [CommSemiring R]
    (y : ∀ i, X i) (i0 : I) (g : (∀ i, X i) → R) :
    ∑ x, (∏ i ∈ Finset.univ.erase i0, if x i = y i then (1 : R) else 0) * g x = ∑ t, g (Function.update y i0 t) := by
  calc _ = ∑ x ∈ Finset.univ.image (Function.update y i0),
        (∏ i ∈ Finset.univ.erase i0, if x i = y i then (1 : R) else 0) * g x := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
        have : ∃ i ∈ Finset.univ.erase i0, x i ≠ y i := by
          by_contra hn; push Not at hn; apply hx
          refine Finset.mem_image.2 ⟨x i0, Finset.mem_univ _, ?_⟩
          funext i; rcases eq_or_ne i i0 with rfl | h
          · simp
          · rw [Function.update_of_ne h, hn i (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)]
        obtain ⟨i, hi, hne⟩ := this; rw [Finset.prod_eq_zero hi (if_neg hne), zero_mul]
    _ = ∑ x ∈ Finset.univ.image (Function.update y i0), g x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.prod_eq_one fun i hi => if_pos (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _), one_mul]
    _ = _ := Finset.sum_image fun a _ b _ h => Function.update_injective y i0 h
end SP
end UnitaryBaseChange
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace SP
variable {I : Type} [Fintype I] [LinearOrder I] {ι : I → Type} [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)]
  {R : Type} [CommRing R]

def sgn (F : ∀ i, Finset (ι i)) (i0 : I) : R := (-1) ^ (∑ i ∈ Finset.univ.filter (· < i0), (F i).card)
def tm (A : ∀ i, Matrix (Finset (ι i)) (Finset (ι i)) R) : Matrix (Finset (Σₗ i, ι i)) (Finset (Σₗ i, ι i)) R :=
  of fun P Q => ∏ i, A i (fe P i) (fe Q i)
theorem exteriorTensorMatrix_apply (A : ∀ i, Matrix (Finset (ι i)) (Finset (ι i)) R) (P Q) : tm A P Q = ∏ i, A i (fe P i) (fe Q i) := rfl

theorem sgn_update (F : ∀ i, Finset (ι i)) (i0 : I) (t : Finset (ι i0)) : sgn (R := R) (Function.update F i0 t) i0 = sgn F i0 := by
  unfold sgn; congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_lt (Finset.mem_filter.1 hi).2)]

theorem prod_update' (A : ∀ i, Matrix (Finset (ι i)) (Finset (ι i)) R) (F H : ∀ i, Finset (ι i)) (i0 : I) (t : Finset (ι i0)) :
    ∏ i, A i (F i) (Function.update H i0 t i) = A i0 (F i0) t * ∏ i ∈ Finset.univ.erase i0, A i (F i) (H i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), Function.update_self]
  congr 1; exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
theorem prod_update'' (A : ∀ i, Matrix (Finset (ι i)) (Finset (ι i)) R) (F H : ∀ i, Finset (ι i)) (i0 : I) (t : Finset (ι i0)) :
    ∏ i, A i (Function.update H i0 t i) (F i) = A i0 t (F i0) * ∏ i ∈ Finset.univ.erase i0, A i (H i) (F i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), Function.update_self]
  congr 1; exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem exteriorTensorMatrix_mul_eps_apply (A : ∀ i, Matrix (Finset (ι i)) (Finset (ι i)) R) (i0 : I) (j : ι i0) (P Q : Finset (Σₗ i, ι i)) :
    (tm A * eps R (toLex (⟨i0, j⟩ : Σ i, ι i))) P Q =
      sgn (fe Q) i0 * (∏ i ∈ Finset.univ.erase i0, A i (fe P i) (fe Q i)) * (A i0 * eps R j) (fe P i0) (fe Q i0) := by
  rw [mul_apply, ← fe.symm.sum_comp]
  simp only [exteriorTensorMatrix_apply, eps_lex, Equiv.apply_symm_apply]
  rw [Finset.sum_congr rfl fun f _ => show (∏ i, A i (fe P i) (f i)) * ((-1) ^ (∑ i ∈ Finset.univ.filter (· < i0), (fe Q i).card) *
      eps R j (f i0) (fe Q i0) * ∏ i ∈ Finset.univ.erase i0, (if f i = fe Q i then (1 : R) else 0)) =
      (∏ i ∈ Finset.univ.erase i0, (if f i = fe Q i then (1 : R) else 0)) *
        (sgn (fe Q) i0 * eps R j (f i0) (fe Q i0) * ∏ i, A i (fe P i) (f i)) by unfold sgn; ring]
  rw [collapse (fe Q) i0 (fun f => sgn (fe Q) i0 * eps R j (f i0) (fe Q i0) * ∏ i, A i (fe P i) (f i))]
  simp only [Function.update_self, prod_update']
  rw [mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem eps_mul_exteriorTensorMatrix_apply (A : ∀ i, Matrix (Finset (ι i)) (Finset (ι i)) R) (i0 : I) (j : ι i0) (P Q : Finset (Σₗ i, ι i)) :
    (eps R (toLex (⟨i0, j⟩ : Σ i, ι i)) * tm A) P Q =
      sgn (fe P) i0 * (∏ i ∈ Finset.univ.erase i0, A i (fe P i) (fe Q i)) * (eps R j * A i0) (fe P i0) (fe Q i0) := by
  rw [mul_apply, ← fe.symm.sum_comp]
  simp only [exteriorTensorMatrix_apply, eps_lex, Equiv.apply_symm_apply]
  rw [Finset.sum_congr rfl fun f _ => show (-1) ^ (∑ i ∈ Finset.univ.filter (· < i0), (f i).card) *
      eps R j (fe P i0) (f i0) * (∏ i ∈ Finset.univ.erase i0, (if fe P i = f i then (1 : R) else 0)) *
      (∏ i, A i (f i) (fe Q i)) =
      (∏ i ∈ Finset.univ.erase i0, (if f i = fe P i then (1 : R) else 0)) *
        (sgn f i0 * eps R j (fe P i0) (f i0) * ∏ i, A i (f i) (fe Q i)) by
    rw [Finset.prod_congr rfl fun i _ => show (if fe P i = f i then (1 : R) else 0) = if f i = fe P i then 1 else 0 by
      by_cases h : f i = fe P i <;> simp [h, eq_comm]]
    unfold sgn; ring]
  rw [collapse (fe P) i0 (fun f => sgn f i0 * eps R j (fe P i0) (f i0) * ∏ i, A i (f i) (fe Q i))]
  simp only [Function.update_self, prod_update'', sgn_update]
  rw [mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring
end SP
end UnitaryBaseChange
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace SP
variable {I : Type} [Fintype I] [LinearOrder I] {ι : I → Type} [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)]
  {R : Type} [CommRing R]

theorem fe_empty_apply (i : I) : fe (∅ : Finset (Σₗ i, ι i)) i = ∅ := by ext j; simp [mem_sigmaFinsetEquiv]

theorem sum_bd_eps (M : ∀ i, Matrix (ι i) (ι i) R) (i0 : I) (j : ι i0) :
    ∑ q : Σₗ i, ι i, (blockDiagonal' M : Matrix (Σₗ i, ι i) (Σₗ i, ι i) R) q (toLex ⟨i0, j⟩) • eps R q =
      ∑ j', M i0 j' j • eps R (toLex (⟨i0, j'⟩ : Σ i, ι i)) := by
  refine (sum_lex _).trans ?_
  rw [Finset.sum_eq_single i0]
  · exact Finset.sum_congr rfl fun a _ => by
      rw [show blockDiagonal' M (toLex ⟨i0, a⟩) (toLex ⟨i0, j⟩) = M i0 a j from blockDiagonal'_apply_eq M i0 a j]
  · intro i' _ h; exact Finset.sum_eq_zero fun a _ => by
      show blockDiagonal' M ⟨i', a⟩ ⟨i0, j⟩ • _ = _
      rw [blockDiagonal'_apply_ne M _ _ h, zero_smul]
  · simp

theorem Lam_bd (M : ∀ i, Matrix (ι i) (ι i) R) :
    Lam (ι := Σₗ i, ι i) (blockDiagonal' M) = tm fun i => Lam (M i) := by
  have key : ∀ i0 (j : ι i0), (tm fun i => Lam (M i)) * eps R (toLex (⟨i0, j⟩ : Σ i, ι i)) =
      (∑ q : Σₗ i, ι i, (blockDiagonal' M : Matrix (Σₗ i, ι i) (Σₗ i, ι i) R) q (toLex ⟨i0, j⟩) • eps R q) * tm fun i => Lam (M i) := by
    intro i0 j
    rw [sum_bd_eps]; ext P Q
    rw [exteriorTensorMatrix_mul_eps_apply, Finset.sum_mul, Matrix.sum_apply, Lam_eps (M i0) j, Finset.sum_mul, Matrix.sum_apply, Finset.mul_sum]
    simp only [smul_mul_assoc, Matrix.smul_apply, eps_mul_exteriorTensorMatrix_apply, smul_eq_mul]
    have hs : sgn (R := R) (fe Q) i0 * ∏ i ∈ Finset.univ.erase i0, Lam (M i) (fe P i) (fe Q i) =
        sgn (fe P) i0 * ∏ i ∈ Finset.univ.erase i0, Lam (M i) (fe P i) (fe Q i) := by
      by_cases hall : ∀ i ∈ Finset.univ.filter (· < i0), (fe P i).card = (fe Q i).card
      · unfold sgn; rw [Finset.sum_congr rfl hall]
      · push Not at hall; obtain ⟨i, hi, hne⟩ := hall
        have h0 : ∏ i ∈ Finset.univ.erase i0, Lam (M i) (fe P i) (fe Q i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne_of_lt (Finset.mem_filter.1 hi).2, Finset.mem_univ _⟩)
            (Lam_deg _ _ _ hne)
        rw [h0, mul_zero, mul_zero]
    exact Finset.sum_congr rfl fun j' _ => by linear_combination (M i0 j' j * (eps R j' * Lam (M i0)) (fe P i0) (fe Q i0)) * hs
  refine ext_eps _ _ (fun q => ∑ q' : Σₗ i, ι i, (blockDiagonal' M : Matrix (Σₗ i, ι i) (Σₗ i, ι i) R) q' q • eps R q')
    (fun q => Lam_eps _ q) (fun q => key (ofLex q).1 (ofLex q).2) fun P => ?_
  rw [exteriorTensorMatrix_apply]; simp only [fe_empty_apply]
  by_cases hP : P = ∅
  · subst hP; simp only [fe_empty_apply, Lam_empty, Finset.prod_const_one]; exact Lam_empty _
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 hP
    refine (Lam_deg (ι := Σₗ i, ι i) _ P ∅ (by rw [Finset.card_empty]; exact Finset.card_ne_zero.2 ⟨p, hp⟩)).trans ?_
    refine (Finset.prod_eq_zero (Finset.mem_univ (ofLex p).1) (Lam_deg _ _ _ ?_)).symm
    rw [Finset.card_empty, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact ⟨(ofLex p).2, (mem_sigmaFinsetEquiv P _ _).2 hp⟩
end SP
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace SP
theorem collapseM {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {M : Type} [AddCommMonoid M] [Module ℂ M] (y : ∀ i, X i) (i0 : I) (g : (∀ i, X i) → M) :
    ∑ x, (∏ i ∈ Finset.univ.erase i0, if y i = x i then (1 : ℂ) else 0) • g x = ∑ t, g (Function.update y i0 t) := by
  calc _ = ∑ x ∈ Finset.univ.image (Function.update y i0),
        (∏ i ∈ Finset.univ.erase i0, if y i = x i then (1 : ℂ) else 0) • g x := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
        have : ∃ i ∈ Finset.univ.erase i0, y i ≠ x i := by
          by_contra hn; push Not at hn; apply hx
          refine Finset.mem_image.2 ⟨x i0, Finset.mem_univ _, ?_⟩
          funext i; rcases eq_or_ne i i0 with rfl | h
          · simp
          · rw [Function.update_of_ne h, hn i (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)]
        obtain ⟨i, hi, hne⟩ := this; rw [Finset.prod_eq_zero hi (if_neg hne), zero_smul]
    _ = ∑ x ∈ Finset.univ.image (Function.update y i0), g x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.prod_eq_one fun i hi => if_pos (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).symm, one_smul]
    _ = _ := Finset.sum_image fun a _ b _ h => Function.update_injective y i0 h
end SP
open SP SmoothVectorEstimates
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i)) (s : ℝ) (hs : s = 1 ∨ s = -1) (hS : ∀ i, (S i).s = s)
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (S i).CoefficientSystem (δ i)) (π : UnitaryContinuousRep (∀ i, G i))
namespace SP
abbrev πi (i0 : I) : UnitaryContinuousRep (G i0) := π.comp (MonoidHom.mulSingle G i0) (continuous_mulSingle i0)
def slc {E : Type} (c : Finset (Σₗ i, ι i) × (∀ i, δ i) → E) (F : ∀ i, Finset (ι i)) (d : ∀ i, δ i) (i0 : I) :
    Finset (ι i0) × δ i0 → E := fun q => c (fe.symm (Function.update F i0 q.1), Function.update d i0 q.2)

theorem LC_pi_mulSingle (i0 : I) (k0 : G i0) (P Q : Finset (Σₗ i, ι i)) :
    LC (Sym.pi S s hs hS) (Pi.mulSingle i0 k0) P Q =
      LC (S i0) k0 (fe P i0) (fe Q i0) * ∏ i ∈ Finset.univ.erase i0, (if fe P i = fe Q i then (1 : ℂ) else 0) := by
  rw [LC, Matrix.map_apply, Sym.pi_adp_eq_blockDiagonal, Lam_bd, exteriorTensorMatrix_apply, Complex.ofReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  congr 1
  · rw [Pi.mulSingle_eq_same]; rfl
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hi), (adp_one_mul_hasDerivAt (S := S i)).2.1, Lam_one, one_apply]
    split_ifs <;> simp

theorem Wpi_single (i0 : I) (k0 : G i0) (a b : ∀ i, δ i) : (Sym.CoefficientSystem.pi S s hs hS w).W (Pi.mulSingle i0 k0) a b =
    (w i0).W k0 (a i0) (b i0) * ∏ i ∈ Finset.univ.erase i0, (if a i = b i then (1 : ℂ) else 0) := by
  rw [Sym.CoefficientSystem.pi_W, piKronecker_apply₂, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), Pi.mulSingle_eq_same]
  congr 1; refine Finset.prod_congr rfl fun i hi => ?_
  rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hi), map_one, one_apply]

theorem T_single (i0 : I) (k0 : G i0) (c : Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E) (F : ∀ i, Finset (ι i)) (d : ∀ i, δ i) :
    slc (matrixTensorOperator (LC (Sym.pi S s hs hS) (Pi.mulSingle i0 k0) ⊗ₖ (Sym.CoefficientSystem.pi S s hs hS w).W (Pi.mulSingle i0 k0))
      (rE π (Pi.mulSingle i0 k0)) c) F d i0 = matrixTensorOperator (LC (S i0) k0 ⊗ₖ (w i0).W k0) (rE (πi π i0) k0) (slc c F d i0) := by
  funext ⟨q1, q2⟩
  show ∑ p, (LC (Sym.pi S s hs hS) (Pi.mulSingle i0 k0) ⊗ₖ (Sym.CoefficientSystem.pi S s hs hS w).W (Pi.mulSingle i0 k0))
      (fe.symm (Function.update F i0 q1), Function.update d i0 q2) p • rE π (Pi.mulSingle i0 k0) (c p) =
    ∑ p, (LC (S i0) k0 ⊗ₖ (w i0).W k0) (q1, q2) p • rE (πi π i0) k0 (slc c F d i0 p)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← fe.symm.sum_comp]
  have hterm : ∀ f e, (LC (Sym.pi S s hs hS) (Pi.mulSingle i0 k0) ⊗ₖ (Sym.CoefficientSystem.pi S s hs hS w).W (Pi.mulSingle i0 k0))
      (fe.symm (Function.update F i0 q1), Function.update d i0 q2) (fe.symm f, e) • rE π (Pi.mulSingle i0 k0) (c (fe.symm f, e)) =
      (∏ i ∈ Finset.univ.erase i0, if Function.update F i0 q1 i = f i then (1 : ℂ) else 0) •
        ((∏ i ∈ Finset.univ.erase i0, if Function.update d i0 q2 i = e i then (1 : ℂ) else 0) •
          ((LC (S i0) k0 q1 (f i0) * (w i0).W k0 q2 (e i0)) • rE π (Pi.mulSingle i0 k0) (c (fe.symm f, e)))) := by
    intro f e
    simp only [kroneckerMap_apply, LC_pi_mulSingle, Wpi_single, Equiv.apply_symm_apply, Function.update_self, smul_smul]
    congr 1; ring
  simp only [hterm, ← Finset.smul_sum, collapseM]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  simp only [Function.update_self, Function.update_idem, kroneckerMap_apply, slc]; rfl
end SP
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
open SP SmoothVectorEstimates
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i)) (s : ℝ) (hs : s = 1 ∨ s = -1) (hS : ∀ i, (S i).s = s)
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (S i).CoefficientSystem (δ i)) (π : UnitaryContinuousRep (∀ i, G i))

theorem SP.mulSingle_mem_K (i0 : I) {k0 : G i0} (hk0 : k0 ∈ (S i0).K) : Pi.mulSingle i0 k0 ∈ (Sym.pi S s hs hS).K :=
  (Sym.pi_mem_K S s hs hS).2 fun i => by
    rcases eq_or_ne i i0 with rfl | h
    · rw [Pi.mulSingle_eq_same]; exact hk0
    · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _

theorem SP.slc_fe_self {E : Type} (c : Finset (Σₗ i, ι i) × (∀ i, δ i) → E) (P : Finset (Σₗ i, ι i)) (e : ∀ i, δ i) (i : I) :
    slc c (fe P) e i (fe P i, e i) = c (P, e) := by
  simp only [slc, Function.update_eq_self, Equiv.symm_apply_apply]

theorem Sym.CoefficientSystem.pi_mem_Co (c : Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E) :
    c ∈ (Sym.CoefficientSystem.pi S s hs hS w).RelativeLieCochains π ↔ ∀ i0 F d, slc c F d i0 ∈ (w i0).RelativeLieCochains (πi π i0) := by
  constructor
  · intro hc i0 F d
    rw [mem_Co] at hc ⊢
    intro k0 hk0
    rw [← T_single S s hs hS w π, hc _ (SP.mulSingle_mem_K S s hs hS i0 hk0)]
  · intro h
    rw [mem_Co]
    let T : (∀ i, G i) → Module.End ℂ (Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E) :=
      fun k => matrixTensorOperator (LC (Sym.pi S s hs hS) k ⊗ₖ (Sym.CoefficientSystem.pi S s hs hS w).W k) (rE π k)
    have Tmul : ∀ k ∈ (Sym.pi S s hs hS).K, ∀ k' ∈ (Sym.pi S s hs hS).K, T (k * k') = T k * T k' :=
      fun k hk k' hk' => by simp only [T, LC_mul hk hk', map_mul, rE_mul, matrixTensorOperator_mul₂, mul_kronecker_mul]
    have Tone : T 1 = 1 := by simp only [T, LC_one, map_one, rE_one, one_kronecker_one, matrixTensorOperator_one₂]
    let H : Subgroup (∀ i, G i) :=
      { carrier := {k | k ∈ (Sym.pi S s hs hS).K ∧ T k c = c}
        mul_mem' := fun {k k'} hk hk' => ⟨mul_mem hk.1 hk'.1, by
          rw [Tmul k hk.1 k' hk'.1, Module.End.mul_apply, hk'.2, hk.2]⟩
        one_mem' := ⟨one_mem _, by rw [Tone]; rfl⟩
        inv_mem' := fun {k} hk => ⟨inv_mem hk.1, by
          conv_lhs => rw [← hk.2]
          rw [← Module.End.mul_apply, ← Tmul _ (inv_mem hk.1) _ hk.1, inv_mul_cancel, Tone]; rfl⟩ }
    have hH : ∀ k ∈ (Sym.pi S s hs hS).K, k ∈ H := fun k hk => Subgroup.pi_mem_of_mulSingle_mem k fun i => by
      have hki : k i ∈ (S i).K := (Sym.pi_mem_K S s hs hS).1 hk i
      refine ⟨SP.mulSingle_mem_K S s hs hS i hki, funext fun ⟨P, e⟩ => ?_⟩
      have h2 := (mem_Co (w i)).1 (h i (fe P) e) (k i) hki
      calc T (Pi.mulSingle i (k i)) c (P, e) = slc (T (Pi.mulSingle i (k i)) c) (fe P) e i (fe P i, e i) :=
            (SP.slc_fe_self _ P e i).symm
        _ = _ := congrFun (T_single S s hs hS w π i (k i) c (fe P) e) _
        _ = slc c (fe P) e i (fe P i, e i) := by rw [h2]
        _ = c (P, e) := SP.slc_fe_self c P e i
    exact fun k hk => (hH k hk).2
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
open SP SmoothVectorEstimates
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i)) (s : ℝ) (hs : s = 1 ∨ s = -1) (hS : ∀ i, (S i).s = s)
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (S i).CoefficientSystem (δ i)) (π : UnitaryContinuousRep (∀ i, G i))

theorem Sym.smoothVector_factor_of_pi {v : π.E} (hv : (Sym.pi S s hs hS).SmV π v) (i : I) : (S i).SmV (πi π i) v := by
  intro x0
  obtain ⟨F, hF, hev⟩ := hv (Pi.mulSingle i x0)
  refine ⟨fun a => F (Function.update ((Sym.pi S s hs hS).r 1) i a), hF.comp (contDiff_update _ _ i), ?_⟩
  refine (((continuous_mulSingle i).tendsto x0).eventually hev).mono fun y hy => ?_
  have e : (Sym.pi S s hs hS).r (Pi.mulSingle i y) = Function.update ((Sym.pi S s hs hS).r 1) i ((S i).r y) := by
    funext j; rcases eq_or_ne j i with rfl | h
    · simp [Sym.pi_r]
    · simp [Sym.pi_r, h]
  rw [e] at hy; exact hy

theorem Sym.pi_lieDerivative_noncompactBasis (i : I) (j : ι i) (v : π.E) :
    (Sym.pi S s hs hS).DL π ((Sym.pi S s hs hS).Y (toLex ⟨i, j⟩)) v = (S i).DL (πi π i) ((S i).Y j) v := by
  unfold Sym.DL
  rw [show (fun t => π.ρ ((Sym.pi S s hs hS).ex ((Sym.pi S s hs hS).Y (toLex ⟨i, j⟩)) t) v) =
    fun t => (πi π i).ρ ((S i).ex ((S i).Y j) t) v from funext fun t => by rw [Sym.pi_ex_Y]; rfl]
theorem Sym.pi_lieDerivative_compactBasis (i : I) (a : κ i) (v : π.E) :
    (Sym.pi S s hs hS).DL π ((Sym.pi S s hs hS).X ⟨i, a⟩) v = (S i).DL (πi π i) ((S i).X a) v := by
  unfold Sym.DL
  rw [show (fun t => π.ρ ((Sym.pi S s hs hS).ex ((Sym.pi S s hs hS).X ⟨i, a⟩) t) v) =
    fun t => (πi π i).ρ ((S i).ex ((S i).X a) t) v from funext fun t => by rw [Sym.pi_ex_X]; rfl]

theorem Sym.pi_casimirActsByScalar (c : I → ℝ) (hc : ∀ i, (S i).CasimirActsByScalar (πi π i) (c i)) : (Sym.pi S s hs hS).CasimirActsByScalar π (∑ i, c i) := by
  intro v hv
  rw [sum_lex, Fintype.sum_sigma]
  simp only [Sym.pi_lieDerivative_noncompactBasis, Sym.pi_lieDerivative_compactBasis]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => hc i v (Sym.smoothVector_factor_of_pi S s hs hS π hv i)]
  push_cast; rw [Finset.sum_smul]

theorem Sym.CoefficientSystem.pi_Co_ne_bot (h : (Sym.CoefficientSystem.pi S s hs hS w).RelativeLieCochains π ≠ ⊥) (i0 : I) : (w i0).RelativeLieCochains (πi π i0) ≠ ⊥ := by
  rw [Submodule.ne_bot_iff] at h ⊢
  obtain ⟨c, hc, hc0⟩ := h
  have : ∃ p, c p ≠ 0 := by by_contra hn; push Not at hn; exact hc0 (funext hn)
  obtain ⟨⟨P, e⟩, hp⟩ := this
  refine ⟨slc c (fe P) e i0, (Sym.CoefficientSystem.pi_mem_Co S s hs hS w π c).1 hc i0 (fe P) e, fun h0 => hp ?_⟩
  rw [← SP.slc_fe_self c P e i0, h0]; rfl

theorem Sym.CoefficientSystem.pi_kuga (c : I → ℝ)
    (hK : ∀ i, (S i).CasimirActsByScalar (πi π i) (c i) → (w i).RelativeLieCochains (πi π i) ≠ ⊥ → c i ≤ (w i).cas)
    (hc : ∀ i, (S i).CasimirActsByScalar (πi π i) (c i)) (h : (Sym.CoefficientSystem.pi S s hs hS w).RelativeLieCochains π ≠ ⊥) (i : I) : c i ≤ (w i).cas :=
  hK i (hc i) (Sym.CoefficientSystem.pi_Co_ne_bot S s hs hS w π h i)

theorem Sym.CoefficientSystem.pi_kuga_eq (c : I → ℝ)
    (hK : ∀ i, (S i).CasimirActsByScalar (πi π i) (c i) → (w i).RelativeLieCochains (πi π i) ≠ ⊥ → c i ≤ (w i).cas)
    (hc : ∀ i, (S i).CasimirActsByScalar (πi π i) (c i)) (h : (Sym.CoefficientSystem.pi S s hs hS w).RelativeLieCochains π ≠ ⊥)
    (hsum : ∑ i, c i = (Sym.CoefficientSystem.pi S s hs hS w).cas) (i : I) : c i = (w i).cas := by
  have hle := Sym.CoefficientSystem.pi_kuga S s hs hS w π c hK hc h
  by_contra hne
  have : ∑ i, c i < ∑ i, (w i).cas :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) hne⟩
  rw [hsum, Sym.CoefficientSystem.pi_casimir_eq_sum] at this; exact lt_irrefl _ this
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
open SP SmoothVectorEstimates
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i)) (s : ℝ) (hs : s = 1 ∨ s = -1) (hS : ∀ i, (S i).s = s)
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (S i).CoefficientSystem (δ i)) (π : UnitaryContinuousRep (∀ i, G i))

theorem SP.eps_D1 {E : Type} [AddCommGroup E] [Module ℂ E] (i0 : I) (j : ι i0) (N : Matrix (δ i0) (δ i0) ℂ)
    (g : Finset (Σₗ i, ι i) × (∀ i, δ i) → E) (P : Finset (Σₗ i, ι i)) (e : ∀ i, δ i) :
    matrixTensorOperator (eps ℂ (toLex (⟨i0, j⟩ : Σ i, ι i)) ⊗ₖ D1 i0 N) 1 g (P, e) =
      sgn (R := ℂ) (fe P) i0 • matrixTensorOperator (eps ℂ j ⊗ₖ N) 1 (slc g (fe P) e i0) (fe P i0, e i0) := by
  show ∑ p, (eps ℂ (toLex (⟨i0, j⟩ : Σ i, ι i)) ⊗ₖ D1 i0 N) (P, e) p • g p =
    sgn (fe P) i0 • ∑ p, (eps ℂ j ⊗ₖ N) (fe P i0, e i0) p • slc g (fe P) e i0 p
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← fe.symm.sum_comp]
  have hterm : ∀ f e', (eps ℂ (toLex (⟨i0, j⟩ : Σ i, ι i)) ⊗ₖ D1 i0 N) (P, e) (fe.symm f, e') • g (fe.symm f, e') =
      (∏ i ∈ Finset.univ.erase i0, if fe P i = f i then (1 : ℂ) else 0) •
        ((∏ i ∈ Finset.univ.erase i0, if e i = e' i then (1 : ℂ) else 0) •
          ((sgn f i0 * (eps ℂ j (fe P i0) (f i0) * N (e i0) (e' i0))) • g (fe.symm f, e'))) := by
    intro f e'
    simp only [kroneckerMap_apply, eps_lex, D1_apply, one_apply, Equiv.apply_symm_apply, smul_smul]
    congr 1; unfold sgn; ring
  simp only [hterm, ← Finset.smul_sum, collapseM, sgn_update, ← smul_smul]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  simp only [Function.update_self, kroneckerMap_apply, slc, smul_smul, Module.End.one_apply]

theorem Sym.CoefficientSystem.pi_d_apply (c : Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E) (P : Finset (Σₗ i, ι i)) (e : ∀ i, δ i) :
    (Sym.CoefficientSystem.pi S s hs hS w).d π c (P, e) =
      ∑ i0, sgn (R := ℂ) (fe P) i0 • (w i0).d (πi π i0) (slc c (fe P) e i0) (fe P i0, e i0) := by
  simp only [Sym.CoefficientSystem.d, Finset.sum_apply, Pi.add_apply]
  rw [sum_lex]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_add, Sym.CoefficientSystem.pi_coefficientLieAction_noncompactBasis, eps_D1, ← D1_one i0, eps_D1]
  simp only [Sym.pi_lieDerivative_noncompactBasis]; rfl

theorem Sym.CoefficientSystem.pi_d_zero (c : Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E)
    (h : ∀ i0 F d, (w i0).d (πi π i0) (slc c F d i0) = 0) : (Sym.CoefficientSystem.pi S s hs hS w).d π c = 0 := by
  funext ⟨P, e⟩
  rw [Sym.CoefficientSystem.pi_d_apply]; simp [h]

theorem Sym.CoefficientSystem.pi_d_zero_of_Co (h : ∀ i, ∀ x ∈ (w i).RelativeLieCochains (πi π i), (w i).d (πi π i) x = 0)
    {c : Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E} (hc : c ∈ (Sym.CoefficientSystem.pi S s hs hS w).RelativeLieCochains π) :
    (Sym.CoefficientSystem.pi S s hs hS w).d π c = 0 :=
  Sym.CoefficientSystem.pi_d_zero S s hs hS w π c fun i0 F d => h i0 _ ((Sym.CoefficientSystem.pi_mem_Co S s hs hS w π c).1 hc i0 F d)
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace SP
theorem iter_ne_bot {V J : Type} [AddCommGroup V] [Module ℂ V] [Fintype J] (F : J → Submodule ℂ V)
    (𝒞 : Set (Submodule ℂ V)) (hC : ∀ i, ∀ V' ∈ 𝒞, V' ⊓ F i ∈ 𝒞) (hP : ∀ i, ∀ V' ∈ 𝒞, V' ≠ ⊥ → V' ⊓ F i ≠ ⊥)
    {V0 : Submodule ℂ V} (hV0 : V0 ∈ 𝒞) (h0 : V0 ≠ ⊥) : V0 ⊓ ⨅ i, F i ≠ ⊥ := by
  classical
  have key : ∀ T : Finset J, V0 ⊓ (⨅ i ∈ T, F i) ∈ 𝒞 ∧ V0 ⊓ (⨅ i ∈ T, F i) ≠ ⊥ := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using ⟨hV0, h0⟩
    | insert a T _ ih =>
      have e : V0 ⊓ (⨅ i ∈ insert a T, F i) = (V0 ⊓ ⨅ i ∈ T, F i) ⊓ F a := by
        rw [Finset.iInf_insert]; ac_rfl
      rw [e]; exact ⟨hC a _ ih.1, hP a _ ih.1 ih.2⟩
  have := (key Finset.univ).2
  simpa using this
end SP
open SP SmoothVectorEstimates
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i)) (s : ℝ) (hs : s = 1 ∨ s = -1) (hS : ∀ i, (S i).s = s)
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (S i).CoefficientSystem (δ i)) (π : UnitaryContinuousRep (∀ i, G i))

def SP.FactorInvariantCochains (i0 : I) : Submodule ℂ (Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E) where
  carrier := {c | ∀ F d, slc c F d i0 ∈ (w i0).RelativeLieCochains (πi π i0)}
  zero_mem' _ _ := ((w i0).RelativeLieCochains (πi π i0)).zero_mem
  add_mem' {c c'} h h' F d := ((w i0).RelativeLieCochains (πi π i0)).add_mem (h F d) (h' F d)
  smul_mem' a c h F d := ((w i0).RelativeLieCochains (πi π i0)).smul_mem a (h F d)

theorem Sym.CoefficientSystem.pi_Co_eq_iInf : (Sym.CoefficientSystem.pi S s hs hS w).RelativeLieCochains π = ⨅ i, SP.FactorInvariantCochains S w π i := by
  ext c; rw [Submodule.mem_iInf, Sym.CoefficientSystem.pi_mem_Co]; rfl

theorem Sym.CoefficientSystem.pi_Co_ne_bot_of (𝒞 : Set (Submodule ℂ (Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E)))
    (hC : ∀ i, ∀ V' ∈ 𝒞, V' ⊓ SP.FactorInvariantCochains S w π i ∈ 𝒞) (hP : ∀ i, ∀ V' ∈ 𝒞, V' ≠ ⊥ → V' ⊓ SP.FactorInvariantCochains S w π i ≠ ⊥)
    (htop : ⊤ ∈ 𝒞) (hne : Nontrivial π.E) (d0 : ∀ i, δ i) : (Sym.CoefficientSystem.pi S s hs hS w).RelativeLieCochains π ≠ ⊥ := by
  have h0 : (⊤ : Submodule ℂ (Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E)) ≠ ⊥ := by
    obtain ⟨v, hv⟩ := exists_ne (0 : π.E)
    intro h; apply hv
    have : (fun _ => v : Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E) ∈ (⊥ : Submodule ℂ _) := h ▸ Submodule.mem_top
    exact congrFun ((Submodule.mem_bot ℂ).1 this) (∅, d0)
  have := iter_ne_bot (SP.FactorInvariantCochains S w π) 𝒞 hC hP htop h0
  rwa [top_inf_eq, ← Sym.CoefficientSystem.pi_Co_eq_iInf] at this
end UnitaryBaseChange
end
end
