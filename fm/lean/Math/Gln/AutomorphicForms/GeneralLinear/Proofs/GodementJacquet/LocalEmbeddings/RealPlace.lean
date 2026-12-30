import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalEmbeddings.RealHeight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GlobalEmbeddingRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (τ : k →+* ℂ) {n : ℕ}

theorem realPlace_ne_of_ne {τ' : k →+* ℂ} (h : τ' ≠ τ) : ww τ' ≠ ww τ := by
  intro e
  have e' : InfinitePlace.mk τ' = InfinitePlace.mk τ := congrArg Subtype.val e
  rcases InfinitePlace.mk_eq_iff.1 e' with h' | h'
  · exact h h'
  · have hr : ComplexEmbedding.IsReal τ' := InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
    rw [ComplexEmbedding.isReal_iff.1 hr] at h'
    exact h h'

theorem transposeInv_inv₃ {R : Type} [CommRing R] (g : GL (Fin n) R) : transposeInverse₃ g⁻¹ = (transposeInverse₃ g)⁻¹ := Units.ext rfl

theorem near_one {M : (Ad k)ˣ} {y : G k n} (hy : Near Set.univ 0 M y) : GeneralLinearGroup.map (grA τ) y = 1 := by
  have : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
  rw [map_adeleRealComponent, this, map_one]

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_ht → St_lcR → RealPlaceAdelicEmbedding := by
  intro hB hwl hht hlc k _ _ _ τ
  have hb := hB.bas k
  have hc := fun n => hB.cmp k n
  have mt : ∀ {n : ℕ} (g : GL (Fin n) (EE k)), GeneralLinearGroup.map (p1 τ) (transposeInverse₃ g) = transposeInverse₃ (GeneralLinearGroup.map (p1 τ) g) :=
    fun {n} g => ((hwl (EE k) n).2.2.2.2.2 ℝ (p1 τ)).2 g
  refine ⟨e1 τ, i0 τ, fun n => ⟨rfl, fun τ' hτ x => ?_⟩, ?_⟩
  · rw [emb_i0_eq]
    change GeneralLinearGroup.map (p1 τ') (glInfiniteComponent (jE _)) = 1
    rw [((hc n).jE _).1]
    refine map_emb_zero (i1 τ) (p1 τ') (fun a => ?_) x
    change (Pi.single (ww τ) a : _ → ℝ) (ww τ') = 0
    exact Pi.single_eq_of_ne (realPlace_ne_of_ne τ hτ) _
  · refine ⟨⟨?_, fun n x => ⟨?_, ?_, lnd_emb_eq_log_norm_det τ (hc n) x, fun y hy => ?_⟩⟩, fun n => hm τ (hc n) (hht k n), fun n => ⟨fun κ hκ => ?_, fun κ hκ => ?_⟩,
      fun n v _ x => ?_, fun n => ⟨fun Ψ _ => ⟨1, ⟨map_one _, fun v => ?_, fun v hv => absurd (Set.mem_univ v) hv⟩, fun y hy => ?_⟩,
        fun M y hy => ?_⟩, fun n o ho => ⟨(emb (i1 τ) (GeneralLinearGroup.map (p1 τ) o))⁻¹ * o, ?_, ?_⟩⟩
    · exact (continuous_apply (ww τ)).comp (continuous_fst.comp hb.cont.1)
    · refine map_emb (i0 τ) (grA τ) (fun a => ?_) x
      rw [i0_eq]
      change p1 τ (pinf (infiniteInclusion _)) = a
      rw [(hb.infiniteEmbeddingComponents _).1, p1_i1]
    · intro v _
      rw [emb_i0_eq]; exact ((hc n).jE _).2 v
    · exact emb_comm (i0 τ) (grA τ) (fun b a h => fac τ hb b a h) x y hy
    · have h := (hlc.1 n κ).1 hκ
      rw [emb_i0_eq]
      refine ⟨?_, fun v => ?_⟩
      · rw [((hc n).jE _).1, transposeInv_embedding, h]
      · rw [((hc n).jE _).2 v]; exact one_mem _
    · refine (hlc.1 n _).2 ?_
      rw [map_adeleRealComponent, ← mt, hκ.1]
    · rw [map_adeleRealComponent, ((hc n).jF v x).1, map_one]
    · rw [Units.val_one, map_one, norm_one]
    · rw [near_one τ hy, inv_one]
      funext x
      unfold lt
      rw [Units.val_one, one_mul]; rfl
    · rw [near_one τ hy, map_one, inv_one, one_mul]; exact hy
    · rw [((hwl (EE k) n).1 _ _).1, transposeInv_inv₃, transposeInv_embedding, ← mt, ho]
    · rw [map_adeleRealComponent, ((hc n).jE _).1, emb_i0_eq, ← map_mul, mul_inv_cancel_left]

end GeneralLinearForms.GodementJacquet.GlobalEmbeddingRealPlace
