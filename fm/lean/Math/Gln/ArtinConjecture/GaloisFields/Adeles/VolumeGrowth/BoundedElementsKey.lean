import Gln.ArtinConjecture.GaloisFields.Adeles.VolumeGrowth.ArchimedeanDecompositionKey
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanDecompositionKey
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def evW (w : InfinitePlace k) : InfiniteAdeles k →+* w.Completion := Pi.evalRingHom _ w

theorem isCompact_closedBall_completion (w : InfinitePlace k) (X : ℝ) : IsCompact (Metric.closedBall (0 : w.Completion) X) := by
  have hi := InfinitePlace.Completion.isometry_extensionEmbedding w
  have h := hi.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (0 : ℂ) X)
  have e : (InfinitePlace.Completion.extensionEmbedding w) 0 = 0 := map_zero _
  rw [← e, hi.preimage_closedBall] at h
  exact h

def BoundedArchimedeanElements (X : ℝ) : Set (GL (Fin r) (InfiniteAdeles k)) :=
  {x | ∀ i j (w : InfinitePlace k), ‖x.val i j w‖ ≤ X ∧ ‖(x⁻¹ : GL (Fin r) (InfiniteAdeles k)).val i j w‖ ≤ X}

theorem mul_ent (A B : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) (a b : ℝ) (ha : 0 ≤ a)
    (hA : ∀ i j (w : InfinitePlace k), ‖A i j w‖ ≤ a) (hB : ∀ i j (w : InfinitePlace k), ‖B i j w‖ ≤ b) :
    ∀ i j (w : InfinitePlace k), ‖(A * B) i j w‖ ≤ r * a * b := by
  intro i j w
  have e : (A * B) i j w = ∑ l, A i l w * B l j w := by
    change evW w ((A * B) i j) = _
    rw [Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => map_mul _ _ _
  rw [e]
  calc ‖∑ l, A i l w * B l j w‖ ≤ ∑ l, ‖A i l w‖ * ‖B l j w‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => norm_mul_le _ _)
    _ ≤ ∑ l : Fin r, a * b := Finset.sum_le_sum fun l _ => mul_le_mul (hA _ _ _) (hB _ _ _) (norm_nonneg _) ha
    _ = r * a * b := by simp; ring

theorem one_ent (i j : Fin r) (w : InfinitePlace k) : ‖(1 : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) i j w‖ ≤ 1 := by
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq]; change ‖(1 : w.Completion)‖ ≤ 1; rw [norm_one]
  · rw [Matrix.one_apply_ne h]; change ‖(0 : w.Completion)‖ ≤ 1; rw [norm_zero]; exact zero_le_one

theorem sub_ent (A B : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) (i j : Fin r) (w : InfinitePlace k) :
    (A - B) i j w = A i j w - B i j w := by
  change evW w ((A - B) i j) = evW w (A i j) - evW w (B i j)
  rw [Matrix.sub_apply, map_sub]

theorem add_ent (A B : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) (i j : Fin r) (w : InfinitePlace k) :
    (A + B) i j w = A i j w + B i j w := by
  change evW w ((A + B) i j) = evW w (A i j) + evW w (B i j)
  rw [Matrix.add_apply, map_add]

theorem AX_sub_range (X : ℝ) : ∃ K : Set (GL (Fin r) (InfiniteAdeles k)), IsCompact K ∧ BoundedArchimedeanElements X ⊆ K := by
  let Bx : Set (Matrix (Fin r) (Fin r) (InfiniteAdeles k)) :=
    Set.pi Set.univ fun i => Set.pi Set.univ fun j => Set.pi Set.univ fun w => Metric.closedBall 0 X
  have hBx : IsCompact Bx :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_univ_pi fun w => isCompact_closedBall_completion w X
  haveI : T2Space (InfiniteAdeles k) := inferInstanceAs (T2Space ((w : InfinitePlace k) → w.Completion))
  haveI : T2Space (Matrix (Fin r) (Fin r) (InfiniteAdeles k)) := inferInstanceAs (T2Space (Fin r → Fin r → InfiniteAdeles k))
  let C : Set (Matrix (Fin r) (Fin r) (InfiniteAdeles k) × Matrix (Fin r) (Fin r) (InfiniteAdeles k)) :=
    {p | p.1 * p.2 = 1 ∧ p.2 * p.1 = 1} ∩ Bx ×ˢ Bx
  have hcl : IsClosed {p : Matrix (Fin r) (Fin r) (InfiniteAdeles k) × Matrix (Fin r) (Fin r) (InfiniteAdeles k) | p.1 * p.2 = 1 ∧ p.2 * p.1 = 1} :=
    (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)
  have hC : IsCompact C := (hBx.prod hBx).of_isClosed_subset (hcl.inter (hBx.isClosed.prod hBx.isClosed))
    Set.inter_subset_right
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  let f : C → GL (Fin r) (InfiniteAdeles k) := fun p => ⟨p.1.1, p.1.2, p.2.1.1, p.2.1.2⟩
  have hf : Continuous f := Units.continuous_iff.2
    ⟨continuous_fst.comp continuous_subtype_val, continuous_snd.comp continuous_subtype_val⟩
  refine ⟨Set.range f, isCompact_range hf, fun x hx => ?_⟩
  have hb : ∀ y : GL (Fin r) (InfiniteAdeles k), y ∈ BoundedArchimedeanElements X → y.val ∈ Bx := fun y hy =>
    fun i _ j _ w _ => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hy i j w).1
  refine ⟨⟨(x.val, x.inv), ⟨x.val_inv, x.inv_val⟩, hb x hx, ?_⟩, Units.ext rfl⟩
  have := hb x⁻¹ (fun i j w => ⟨(hx i j w).2, by simpa using (hx i j w).1⟩)
  exact this

theorem continuous_infiniteMatrixEmbed : Continuous (eI : Matrix (Fin r) (Fin r) (InfiniteAdeles k) →* Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun M : Matrix (Fin r) (Fin r) (InfiniteAdeles k) =>
    (((M i j, (1 : Matrix (Fin r) (Fin r) (FiniteAdelesOfField₂ k)) i j) : InfiniteAdeles k × FiniteAdelesOfField₂ k) : RamanujanSelberg.Ad k)
  exact (continuous_id.matrix_elem i j).prodMk continuous_const

theorem continuous_finiteMatrixEmbed : Continuous (eF : Matrix (Fin r) (Fin r) (FiniteAdelesOfField₂ k) →* Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun M : Matrix (Fin r) (Fin r) (FiniteAdelesOfField₂ k) =>
    ((((1 : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) i j, M i j) : InfiniteAdeles k × FiniteAdelesOfField₂ k) : RamanujanSelberg.Ad k)
  exact continuous_const.prodMk (continuous_id.matrix_elem i j)

theorem continuous_infiniteEmbed : Continuous (gI : GL (Fin r) (InfiniteAdeles k) →* RamanujanSelberg.G k r) :=
  Units.continuous_iff.2 ⟨continuous_infiniteMatrixEmbed.comp Units.continuous_val, continuous_infiniteMatrixEmbed.comp (Units.continuous_val.comp continuous_inv)⟩

theorem continuous_finiteEmbed : Continuous (gF : GL (Fin r) (FiniteAdelesOfField₂ k) →* RamanujanSelberg.G k r) :=
  Units.continuous_iff.2 ⟨continuous_finiteMatrixEmbed.comp Units.continuous_val, continuous_finiteMatrixEmbed.comp (Units.continuous_val.comp continuous_inv)⟩

theorem continuous_finitePartHom : Continuous (pF : RamanujanSelberg.G k r →* GL (Fin r) (FiniteAdelesOfField₂ k)) := by
  have hs : Continuous (adeleFiniteProjection : RamanujanSelberg.Ad k → FiniteAdelesOfField₂ k) := continuous_snd
  refine Units.continuous_iff.2 ⟨Units.continuous_val.matrix_map hs, ?_⟩
  have : (fun x : RamanujanSelberg.G k r => ((pF x)⁻¹ : GL (Fin r) (FiniteAdelesOfField₂ k)).val) = fun x => (x⁻¹).val.map adeleFiniteProjection :=
    funext fun x => by rw [← map_inv]; rfl
  rw [this]
  exact (Units.continuous_val.comp continuous_inv).matrix_map hs

theorem cont_htI : Continuous (htI : RamanujanSelberg.G k r → ℝ) := by
  have e : (htI : RamanujanSelberg.G k r → ℝ) = fun g : RamanujanSelberg.G k r => 1 + ∑ w : InfinitePlace k, ∑ i, ∑ j,
      (‖(g.val i j).1 w‖ + ‖((g⁻¹ : RamanujanSelberg.G k r).val i j).1 w‖) := rfl
  rw [e]
  refine continuous_const.add (continuous_finsetSum _ fun w _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)
  have hv : Continuous (fun g : RamanujanSelberg.G k r => g.val) := Units.continuous_val
  have hvi : Continuous (fun g : RamanujanSelberg.G k r => (g⁻¹ : RamanujanSelberg.G k r).val) := Units.continuous_val.comp continuous_inv
  have hf : Continuous (fun a : RamanujanSelberg.Ad k => (a.1 : InfiniteAdeles k)) := continuous_fst
  have hw : Continuous (fun a : InfiniteAdeles k => a w) := continuous_apply w
  have h1 : Continuous (fun g : RamanujanSelberg.G k r => ‖(g.val i j).1 w‖) :=
    continuous_norm.comp (hw.comp (hf.comp (hv.matrix_elem i j)))
  have h2 : Continuous (fun g : RamanujanSelberg.G k r => ‖((g⁻¹ : RamanujanSelberg.G k r).val i j).1 w‖) :=
    continuous_norm.comp (hw.comp (hf.comp (hvi.matrix_elem i j)))
  exact h1.add h2

theorem ent_htI (g : RamanujanSelberg.G k r) (i j : Fin r) (w : InfinitePlace k) :
    ‖(g.val i j).1 w‖ ≤ htI g ∧ ‖((g⁻¹ : RamanujanSelberg.G k r).val i j).1 w‖ ≤ htI g := by
  have h : ‖(g.val i j).1 w‖ + ‖((g⁻¹ : RamanujanSelberg.G k r).val i j).1 w‖ ≤
      ∑ w' : InfinitePlace k, ∑ i', ∑ j', (‖(g.val i' j').1 w'‖ + ‖((g⁻¹ : RamanujanSelberg.G k r).val i' j').1 w'‖) := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ w))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j' => ‖(g.val i j').1 w‖ + ‖((g⁻¹ : RamanujanSelberg.G k r).val i j').1 w‖)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  have h1 := norm_nonneg ((g.val i j).1 w)
  have h2 := norm_nonneg (((g⁻¹ : RamanujanSelberg.G k r).val i j).1 w)
  have e : htI g = 1 + ∑ w' : InfinitePlace k, ∑ i', ∑ j',
      (‖(g.val i' j').1 w'‖ + ‖((g⁻¹ : RamanujanSelberg.G k r).val i' j').1 w'‖) := rfl
  rw [e]
  constructor <;> linarith

theorem infinitePart_mem_boundedArchimedeanElements (g : RamanujanSelberg.G k r) : pI g ∈ BoundedArchimedeanElements (htI g) := fun i j w => by
  refine ⟨(ent_htI g i j w).1, ?_⟩
  rw [← map_inv]
  exact (ent_htI g i j w).2

end ArtinGaloisProofs.ArchimedeanDecompositionKey
