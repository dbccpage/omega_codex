import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction

namespace GeneralLinearForms.Proofs₂.LastRowFamilies
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k]
theorem cont_up {m n : ℕ} (h : m ≤ n) : Continuous (up h : G k m → G k n) := Continuous.units_map _ (by
  show Continuous fun g : Matrix (Fin m) (Fin m) (Ad k) =>
    (1 + inc (Ad k) n m * (g - 1) * (inc (Ad k) n m)ᵀ : Matrix (Fin n) (Fin n) (Ad k))
  fun_prop)
theorem continuous_lastRow₈ {m : ℕ} : Continuous (lastRow₄ : G k m → Fin m → Ad k) := by
  unfold lastRow₄ lastEntry
  have cv : Continuous fun g : G k m => g.val := Units.continuous_val
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact continuous_pi fun b => cv.matrix_elem a b
  · exact continuous_const

theorem mirabolicChain_mono {R : Type} [CommRing R] {n p p' : ℕ} {g : GL (Fin n) R} (h : IsUnipotentFromRow p g) (hp : p ≤ p') : IsUnipotentFromRow p' g :=
  fun a b ha hb => h a b (hp.trans ha) hb
theorem qs_of_unipotent {R : Type} [CommRing R] {n p : ℕ} {g : GL (Fin n) R} (h : Uni g) : IsUnipotentFromRow p g :=
  fun a b _ hb => h a b hb
theorem lr {R : Type} [CommRing R] {m : ℕ} (M : MatApi R m) (hm : 0 < m) (y g : GL (Fin m) R) (hy : IsUnipotentFromRow (m - 1) y) :
    lastRow₄ (y * g) = lastRow₄ g := by
  rw [M.lrow, ((M.z0 y).2.2.2.2.2.1 hm).1 hy, ← M.lrow, one_mul]

theorem main : ReductionTheory.St_mat → St_co1 → St_co2 → St_half := by
  intro hM h1 h2 k _ _ _ m n h c Φ hΦ hI
  have Mm := hM (Ad k) m
  have Mn := hM (Ad k) n
  have Km := hM k m
  have Kn := hM k n
  refine ⟨fun p hp => ?_, fun p hp γ g hγ => ?_, fun p hp y g hy => ?_, fun p hp p0 => ?_⟩
  · obtain ⟨L, -, hL⟩ := (h1 k n c).clm p
    have e : (fun g : G k m => co c p (Φ (lastRow₄ g)) (up h g)) = fun g => (L (Φ (lastRow₄ g))) (up h g) := by
      funext g; rw [hL]
    rw [e]
    exact (L.continuous.comp (hΦ.comp continuous_lastRow₈)).eval (cont_up h)
  · have q1 : IsUnipotentFromRow p (rat γ : G k m) := ((Km.map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.1 p hγ
    have e1 : up h (rat γ : G k m) = rat (up h γ) := ((Kn.map (Ad k) (algebraMap k (Ad k))).2.1 m h γ).symm
    show co c p (Φ (lastRow₄ (rat γ * g))) (up h (rat γ * g)) = _
    rw [lr Mm (by omega) _ g (mirabolicChain_mono q1 (by omega)), map_mul, e1]
    exact (h2 k n c _ (hI _) p).1 _ _ (((Kn.up m h γ).2.1 p hp.le).2 hγ)
  · show co c p (Φ (lastRow₄ (y * g))) (up h (y * g)) = _
    rw [lr Mm (by omega) _ g (qs_of_unipotent hy.1), map_mul, (h2 k n c _ (hI _) p).2.1 _ _ ((Mn.up m h y).2.2.1 _ hy),
      (Mn.up m h y).2.2.2.1 p]
  · funext g
    show co c (p - 1) (Φ (lastRow₄ g)) (up h g) = _
    rw [(h1 k n c).step p _ p0 (hp.trans_le h)]
    unfold step
    congr 1; funext x
    beta_reduce
    rw [lr Mm (by omega) _ g (qs_of_unipotent (Mm.col p x 0).1.1), map_mul, ((Mn.reductionTheoryField1.2 p m hp.le h).2 hp x)]

end GeneralLinearForms.Proofs₂.LastRowFamilies
