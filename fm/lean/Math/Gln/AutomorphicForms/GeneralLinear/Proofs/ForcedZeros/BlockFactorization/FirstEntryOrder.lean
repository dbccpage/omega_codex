import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.BlockFactorization.SuperdiagonalDifference

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

def Good (v : Pl k) (h : m ≤ n) (l : ℕ) (U : Set (GL (Fin n) (v.adicCompletion k))) (Mv : (Ad k)ˣ) (x : GL (Fin m) (v.adicCompletion k)) (j : ℕ) : Prop :=
  ∃ b η ρ, IsUnipotentFromRow 1 b ∧ η ∈ U ∧ InPrincipalCongruenceSubgroup₂ v Mv ρ ∧ IsUnipotentFromRow l (b * η) ∧ up h x = b * η * ρ ∧ ∀ i : Fin n, i.val = 0 → Valued.v (b.val i i) = WithZero.exp (-(j : ℤ))

theorem ev_sub (hb : AdeleComponentProperties k) (v : Pl k) (x y : v.adicCompletion k) : ev v x + algebraMap k (Ad k) (-1) * ev v y = ev v (x - y) := by
  rw [map_neg, map_one, neg_one_mul]
  apply hb.ext
  · rw [map_add, map_neg, (hb.ev v _).1, (hb.ev v _).1, (hb.ev v _).1]; simp
  · intro u
    by_cases hu : u = v
    · subst hu; rw [map_add, map_neg, (hb.ev u _).2.1, (hb.ev u _).2.1, (hb.ev u _).2.1]; ring
    · rw [map_add, map_neg, (hb.ev v _).2.2 u hu, (hb.ev v _).2.2 u hu, (hb.ev v _).2.2 u hu]; simp

theorem K2 [AdeleTopologyProperties k] (hb : St_bas) (hC : St_cmp) (hpsi : St_psi) (hm : St_mat) (h1 : St_co1) (h2 : St_co2) (l : ℕ) (d : GivenVectorRankinSelbergData k m n) (α α' : ℂ)
    (ϑ : GL (Fin n) (d.v.adicCompletion k) → ℂ) (Mb : (Ad k)ˣ) (φ' : AdelicBoundedContinuous k m) (U : Set (GL (Fin n) (d.v.adicCompletion k))) (hd : d.Ok) (hinv' : IsInvariantRationalUnipotentFromRow m φ')
    (hV : ∀ w ∈ d.V, ∀ g y, IsUnipotentFromRow l g → gv d.v y = 1 → co 1 0 w (y * finitePlaceEmbedding d.v g) = ϑ g * co 1 0 w y) (hU : ∀ η ∈ U, InPrincipalCongruenceSubgroup₂ d.v Mb η)
    (hϑ : ∀ g, IsUnipotentFromRow l g → ∀ b, ∀ η ∈ U, IsUnipotentFromRow 1 b → g = b * η → ∀ j : ℕ, (∀ i : Fin n, i.val = 0 → Valued.v (b.val i i) = WithZero.exp (-(j : ℤ))) →
      ϑ g = psi (ev d.v (sup 0 b)) * (α / √(q d.v) ^ (n - 1)) ^ j)
    (hray : ∀ y, gv d.v y = 1 → IsWhittakerRayAt d.v (-1) φ' α' y) (hLb : Lev {d.v} Mb φ')
    (hψ : ∀ x : d.v.adicCompletion k, ‖x‖ ≤ ‖pv d.v Mb.val‖ → psi (ev d.v x) = 1) (hle : ‖pv d.v d.Mv.val‖ ≤ ‖pv d.v Mb.val‖)
    (x : GL (Fin m) (d.v.adicCompletion k)) (j : ℕ) (hG : Good d.v d.h l U d.Mv x j) :
    (∀ w ∈ d.V, ∀ (z : G k n) (y : G k m), gv d.v z = 1 → gv d.v y = 1 → co 1 0 w (z * finitePlaceEmbedding d.v (up d.h x)) * co (-1) 0 φ' (y * finitePlaceEmbedding d.v x) =
      (α * α' / (√(q d.v) ^ (n - 1) * √(q d.v) ^ (m - 1))) ^ j * (co 1 0 w z * co (-1) 0 φ' y)) ∧
    ∃ b' κ', IsUnipotentFromRow 1 b' ∧ InPrincipalCongruenceSubgroup₂ d.v Mb κ' ∧ x = b' * κ' ∧ ∀ i : Fin m, i.val = 0 → Valued.v (b'.val i i) = WithZero.exp (-(j : ℤ)) := by
  obtain ⟨b, η, ρ, hb1, hηU, hρ, hQl, he, hval⟩ := hG
  have hm0 := hd.pos
  have hn0 : 0 < n := lt_of_lt_of_le hm0 d.h
  have Mt := hm (d.v.adicCompletion k) n
  have hη2 : InPrincipalCongruenceSubgroup₂ d.v Mb (η * ρ) := KM_mul_of_KM (hC k n) (hU η hηU) (congruenceSubgroup_mono₂ hρ hle)
  have he' : up d.h x = b * (η * ρ) := by rw [he, mul_assoc]
  obtain ⟨b', η', hx, hb', hη', hη'i⟩ := blk Mt d.h hm0 x b (η * ρ) hb1 he'
  have hKη' : InPrincipalCongruenceSubgroup₂ d.v Mb η' := by
    refine ⟨((hC k m).ko d.v η').2 fun a c => ⟨?_, ?_⟩, fun a c => ?_⟩
    · rw [hη']; exact (((hC k n).ko d.v _).1 hη2.1 _ _).1
    · rw [hη'i]; exact (((hC k n).ko d.v _).1 hη2.1 _ _).2
    · have := hη2.2 (Fin.castLE d.h a) (Fin.castLE d.h c)
      rw [Matrix.sub_apply] at this ⊢
      rw [hη']
      have e3 : (1 : Matrix (Fin m) (Fin m) (d.v.adicCompletion k)) a c = (1 : Matrix (Fin n) (Fin n) (d.v.adicCompletion k)) (Fin.castLE d.h a) (Fin.castLE d.h c) := by
        simp only [one_apply, Fin.ext_iff, Fin.val_castLE]
      rw [e3]; exact this
  have hQb' : IsUnipotentFromRow 1 b' := by
    intro a c ha hca
    rw [hb']
    simp only [sb, submatrix_apply]
    rw [hb1 _ _ (by simpa using ha) (by rw [Fin.le_def] at hca ⊢; simpa using hca)]
    simp only [Fin.ext_iff, Fin.val_castLE]
  have hval' : ∀ i : Fin m, i.val = 0 → Valued.v (b'.val i i) = WithZero.exp (-(j : ℤ)) := fun i hi => by
    rw [hb']; exact hval _ (by simpa using hi)
  refine ⟨fun w hw z y hz hy => ?_, b', η', hQb', hKη', hx, hval'⟩
  have f1 : co 1 0 w (z * finitePlaceEmbedding d.v (up d.h x)) = psi (ev d.v (sup 0 b)) * (α / √(q d.v) ^ (n - 1)) ^ j * co 1 0 w z := by
    rw [he, map_mul, ← mul_assoc, whittakerCoeff_mul_congruenceSubgroup h1 (hC k n) 1 w (hd.mem w hw).2.2 hρ, hV w hw _ z hQl hz, hϑ _ hQl b η hηU hb1 rfl j hval]
  have hne : b.val ⟨0, hn0⟩ ⟨0, hn0⟩ ≠ 0 := by
    intro h0
    have := hval ⟨0, hn0⟩ rfl
    rw [h0, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  set τ : (d.v.adicCompletion k)ˣ := Units.mk0 _ hne with hτ
  have hτ' : ∀ i : Fin m, i.val = 0 → b'.val i i = τ.val := fun i hi => by
    rw [hb']
    simp only [sb, submatrix_apply, hτ, Units.val_mk0]
    have : Fin.castLE d.h i = ⟨0, hn0⟩ := Fin.ext (by simpa using hi)
    rw [this]
  have hτv : Valued.v τ.val = WithZero.exp (-(j : ℤ)) := hval ⟨0, hn0⟩ rfl
  have f2 : co (-1) 0 φ' (y * finitePlaceEmbedding d.v x) = psi (algebraMap k _ (-1) * ev d.v (sup 0 b')) * co (-1) 0 φ' (y * finitePlaceEmbedding d.v (blockScalarDiagonal 1 τ)) := by
    rw [hx, map_mul, ← mul_assoc, whittakerCoeff_mul_congruenceSubgroup h1 (hC k m) (-1) φ' hLb hKη', wq1 (hb k) hC hm h2 (-1) φ' hinv' d.v b' hQb' τ hτ' y hy]
  have f3 := hray y hy τ j hτv
  have hq1 : 1 < q d.v := by unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm d.v
  have h00 : ∀ i : Fin n, i.val = 0 → ‖b.val i i‖ ≤ 1 := fun i hi => by
    rw [(((hb k).nrm d.v _).2.1 j).1 (hval i hi)]
    exact zpow_le_one_of_nonpos₀ hq1.le (by omega)
  have f4 : psi (ev d.v (sup 0 b)) * psi (algebraMap k _ (-1) * ev d.v (sup 0 b')) = 1 := by
    rw [← (hpsi k).1, ev_sub (hb k)]
    exact hψ _ (norm_superdiagonal_sub_le (hC k n) d.v Mt d.h Mb x b (η * ρ) b' η' hb1 hη2 he' hx hb' hη' h00)
  have hs : ((√(q d.v) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < √(q d.v) := Real.sqrt_pos.2 (by linarith)
    exact_mod_cast this.ne'
  have f5 : co (-1) 0 φ' (y * finitePlaceEmbedding d.v (blockScalarDiagonal 1 τ)) = α' ^ j * co (-1) 0 φ' y / ((√(q d.v) : ℝ) : ℂ) ^ (j * (m - 1)) := by
    rw [eq_div_iff (pow_ne_zero _ hs)]; exact f3
  rw [f1, f2, f5]
  have e6 : ((√(q d.v) : ℝ) : ℂ) ^ (j * (m - 1)) = (((√(q d.v) : ℝ) : ℂ) ^ (m - 1)) ^ j := by rw [mul_comm, pow_mul]
  rw [e6]
  calc _ = (psi (ev d.v (sup 0 b)) * psi (algebraMap k _ (-1) * ev d.v (sup 0 b'))) *
        ((α / ((√(q d.v) : ℝ) : ℂ) ^ (n - 1)) ^ j * (α' ^ j / (((√(q d.v) : ℝ) : ℂ) ^ (m - 1)) ^ j)) * (co 1 0 w z * co (-1) 0 φ' y) := by ring
    _ = _ := by
      rw [f4, one_mul, ← div_pow, ← mul_pow]
      congr 2
      field_simp

end GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization
