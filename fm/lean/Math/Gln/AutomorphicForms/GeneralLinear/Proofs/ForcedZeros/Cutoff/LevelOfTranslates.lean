import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.Cutoff.CharacterOrthogonality
import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Help

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalCutoffOperators
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def LocalElementaryUnipotent (n : ℕ) (v : Pl k) (x : v.adicCompletion k) : G k n := col 1 fun _ : Fin 1 => ev v x

theorem col_zero {R : Type} [CommRing R] (Mt : MatApi R n) (l : ℕ) : (col l (0 : Fin l → R) : GL (Fin n) R) = 1 := by
  have := (Mt.col l 0 0).2.1
  rw [add_zero] at this
  exact (mul_eq_left (a := (col l (0 : Fin l → R) : GL (Fin n) R))).1 this.symm

theorem on_singleton_Yy (hb : AdeleComponentProperties k) (hm : St_mat) (v : Pl k) (x : v.adicCompletion k) : IsTrivialOffPlaces {v} (LocalElementaryUnipotent n v x) := by
  refine ⟨?_, fun u hu => ?_⟩
  · show GeneralLinearGroup.map pinf (col 1 _) = 1
    rw [((hm (Ad k) n).map _ pinf).1]
    have : (pinf ∘ fun _ : Fin 1 => ev v x) = 0 := funext fun _ => (hb.ev v x).1
    rw [this, col_zero (hm _ n)]
  · show GeneralLinearGroup.map (pv u) (col 1 _) = 1
    rw [((hm (Ad k) n).map _ (pv u)).1]
    have : (pv u ∘ fun _ : Fin 1 => ev v x) = 0 := funext fun _ => (hb.ev v x).2.2 u (by simpa using hu)
    rw [this, col_zero (hm _ n)]

theorem Yy_zero_eq_one (hb : AdeleComponentProperties k) (hm : St_mat) (v : Pl k) : LocalElementaryUnipotent n v 0 = 1 := by
  unfold LocalElementaryUnipotent
  have : (fun _ : Fin 1 => ev v (0 : v.adicCompletion k)) = 0 := funext fun _ => by
    apply hb.ext
    · rw [(hb.ev v 0).1]; simp
    · intro u
      by_cases hu : u = v
      · subst hu; rw [(hb.ev u 0).2.1]; simp
      · rw [(hb.ev v 0).2.2 u hu]; simp
  rw [this, col_zero (hm _ n)]

theorem sup_Yy_eq_ev (hm : St_mat) (h2n : 2 ≤ n) (v : Pl k) (x : v.adicCompletion k) : sup 0 (LocalElementaryUnipotent n v x) = ev v x := by
  unfold LocalElementaryUnipotent
  rw [((hm (Ad k) n).col 1 _ 0).2.2 0, if_pos ⟨by omega, by omega⟩]
  simp [lastEntry]

theorem continuous_Yy (hb : AdeleComponentProperties k) (v : Pl k) : Continuous (LocalElementaryUnipotent n v) :=
  RoundPart1.cont_col.comp (continuous_pi fun _ => (hb.cont.2.2 v).2)

theorem jFin_dia_mul_Yy [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hC : St_cmp) (hm : St_mat) (hn : 1 ≤ n) (v : Pl k) (t : (v.adicCompletion k)ˣ) (x : v.adicCompletion k) :
    (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k n) * LocalElementaryUnipotent n v x = LocalElementaryUnipotent n v (t.val * x) * finitePlaceEmbedding v (blockScalarDiagonal 1 t) := by
  have e1 : (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k n) = up hn (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1) := by
    rw [GlobalIntegralFactorization.up_jFin hC hm, upperLeftEmbedding_partialScalar_one (hm _ n) hn one_pos]
  rw [e1]
  unfold LocalElementaryUnipotent
  rw [((hm (Ad k) n).cj 1 hn _ _).1]
  congr 2
  funext i
  rw [mulVec, dotProduct, Fin.sum_univ_one]
  apply hb.ext
  · rw [map_mul, (hb.ev v x).1, (hb.ev v _).1, mul_zero]
  · intro u
    rw [map_mul]
    by_cases hu : u = v
    · subst hu
      rw [(hb.ev u x).2.1, (hb.ev u _).2.1]
      congr 1
      show (gv u (finitePlaceEmbedding u (blockScalarDiagonal 1 t) : G k 1)).val i 0 = _
      rw [((hC k 1).jF u _).2.1]
      have : i = 0 := Subsingleton.elim _ _
      rw [this]; exact diagonal_first_entry_eq t 0 rfl
    · rw [(hb.ev v x).2.2 u hu, (hb.ev v _).2.2 u hu, mul_zero]

theorem near_on {v : Pl k} {ε : ℝ} {M : (Ad k)ˣ} {y : G k n} (hy : IsTrivialOffPlaces {v} y) (h : Near Set.univ ε M y) : Near {v} 0 M y :=
  ⟨by rw [hy.1]; simp, fun u hu => hy.2 u (by simpa using hu), h.2.2⟩

theorem on_mul {v : Pl k} {y z : G k n} (hy : IsTrivialOffPlaces {v} y) (hz : IsTrivialOffPlaces {v} z) : IsTrivialOffPlaces {v} (y * z) :=
  ⟨by rw [map_mul, hy.1, hz.1, mul_one], fun u hu => by rw [map_mul, hy.2 u hu, hz.2 u hu, mul_one]⟩

theorem on_inv {v : Pl k} {y : G k n} (hy : IsTrivialOffPlaces {v} y) : IsTrivialOffPlaces {v} y⁻¹ :=
  ⟨by rw [map_inv, hy.1, inv_one], fun u hu => by rw [map_inv, hy.2 u hu, inv_one]⟩

theorem lev_tr [AdeleTopologyProperties k] (hc : AdelicGLComponentProperties k n) {J : Type} [Fintype J] (c : J → ℂ) (y : J → G k n) (v : Pl k) (hy : ∀ j, IsTrivialOffPlaces {v} (y j)) (Mv : (Ad k)ˣ) (φ : AdelicBoundedContinuous k n) (hLv : Lev {v} Mv φ) :
    ∃ M₀, IsModulus₂ {v} M₀ ∧ Lev {v} M₀ (Top Finset.univ c y φ) := by
  have hW := hc.opn 1 Mv one_pos
  have hU : (⋂ j, {z : G k n | (y j)⁻¹ * z * y j ∈ {y : G k n | Near Set.univ 1 Mv y}}) ∈ 𝓝 (1 : G k n) := by
    refine Filter.iInter_mem.2 fun j => ?_
    have hcont : Continuous fun z : G k n => (y j)⁻¹ * z * y j := (continuous_const.mul continuous_id).mul continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨ε, M, hε, hM, hN⟩ := hc.nhd _ hU {v}
  refine ⟨M, by simpa using hM, fun z g hz => ?_⟩
  have hz' : Near (({v} : Finset (Pl k)) : Set (Pl k)) ε M z := by
    rw [Finset.coe_singleton]; exact ⟨hz.1.trans hε.le, hz.2⟩
  have hzon : IsTrivialOffPlaces {v} z := ⟨Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hz.1)), fun u hu => hz.2.1 u (by simpa using hu)⟩
  rw [Top_app, Top_app]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := Set.mem_iInter.1 (hN z hz') j
  have h2 : Near {v} 0 Mv ((y j)⁻¹ * z * y j) := near_on (on_mul (on_mul (on_inv (hy j)) hzon) (hy j)) h1
  have e : g * z * y j = g * y j * ((y j)⁻¹ * z * y j) := by group
  rw [e, hLv _ _ h2]

end GeneralLinearForms.Proofs₂.LocalCutoffOperators
