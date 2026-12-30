import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.AutomorphismFiniteOrderAlgClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianFiniteOrderAutomorphismFixingTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.FieldExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverField
section
open NumberField IsDedekindDomain
noncomputable section
namespace UnitaryShimuraModels
namespace CanonicalSubgroupRationality
open LocalAnnihilatorLattice
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)

theorem mem_radical_ann_smul_of_intM {δ : D.G} (rb' : ∀ u ∈ D.Λ, l.b ∈ (Ann D (δ • u)).radical)
    (rp' : ∀ u ∈ D.Λ, (l.p : D.Z) ∈ (Ann D (δ • u)).radical) (hI : IsIntegralMatrix₅ (l.cw δ)) {y : D.V} (hy : y ∈ D.Λ) :
    l.π' ∈ (Ann D (δ • y)).radical ∧ (l.p : D.Z) ∈ (Ann D (δ • y)).radical := by
  obtain ⟨n₀, hn₀, hG⟩ := D.G_commensurable δ
  obtain ⟨j, M₀, hM, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn₀.ne' l.p l.prime.ne_one
  have rb := rb' y hy
  have rp := rp' y hy
  have hp0 : l.p ^ j ≠ 0 := pow_ne_zero _ l.prime.ne_zero
  obtain ⟨k₁, hk, s, hs⟩ := fin_idem l.π hp0
  obtain ⟨k₂, hk', s', hs'⟩ := fin_idem l.b₀ hp0
  obtain ⟨e, he⟩ : ∃ e, e = l.π ^ k₁ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = l.b₀ ^ k₂ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (l.p : D.Z) ^ j := ⟨_, rfl⟩
  have hee : e * e - e = P * s := by
    rw [he, hP, ← pow_add, ← two_mul, hs]; push_cast; rfl
  have hff : f * f - f = P * s' := by
    rw [hf, hP, ← pow_add, ← two_mul, hs']; push_cast; rfl
  obtain ⟨E, hE⟩ : ∃ E, E = (1 - e) * (1 - f) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : D.V, l.p ^ j • v = y := by
    refine ⟨((l.p ^ j : ℕ) : ℚ)⁻¹ • y, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by exact_mod_cast hp0)]
  have hvP : P ∈ Ann D v := by rw [hP]; exact (prime_pow_mem_annihilator_iff l).2 (hv ▸ hy)
  have r1 : l.b₀ ∈ (Ann D ((E : D.O) • v)).radical := by
    refine ⟨k₂, ann_smul.2 ?_⟩
    have : l.b₀ ^ k₂ * E = (-s' * (1 - e)) * P := by
      rw [← hf, hE]; linear_combination (-(1 - e)) * hff
    rw [this]; exact Ideal.mul_mem_left _ _ hvP
  have r2 : (l.p : D.Z) ∈ (Ann D ((E : D.O) • v)).radical := by
    refine ⟨j, ann_smul.2 ?_⟩
    rw [← hP]; exact Ideal.mul_mem_right _ _ hvP
  obtain ⟨Y₁, hY⟩ := l.ι_range _ (wt_of_rad l r1 r2)
  have hEy : (E : D.O) • y = l.p ^ j • (E : D.O) • v := by rw [← hv, smul_comm]
  have hpY : l.ι (l.p ^ j • Y₁) ∈ D.Λ := by
    have h1 : l.ι (l.p ^ j • Y₁) = (E : D.O) • y - l.p ^ j • ((E : D.O) • v - l.ι Y₁) := by
      rw [map_nsmul, hEy, smul_sub]; abel
    rw [h1]
    exact D.Λ.sub_mem (D.Λ.smul_mem _ hy) (D.Λ.toAddSubgroup.nsmul_mem hY _)
  have h3 : δ • l.ι (l.p ^ j • Y₁) ∈ D.Λ := by
    rw [l.smul_embedding_eq_localMatrix_mul, l.ι_mem]
    exact isIntegralMatrix_mul_square hI ((l.ι_mem _).1 hpY)
  have h4 : l.p ^ j • δ • ((E : D.O) • v - l.ι Y₁) ∈ D.Λ := by
    obtain ⟨lam, hlam⟩ : ∃ u, u = (E : D.O) • v - l.ι Y₁ := ⟨_, rfl⟩
    rw [← hlam]
    rw [← hlam] at hY
    obtain ⟨m, hm⟩ := rp' _ hY
    obtain ⟨u, t, hut⟩ := nat_cop l m hM
    have h5 : (l.p : D.Z) ^ j * (M₀ : D.Z) ∈ Ann D (δ • lam) := by
      have := ann_nat.2 (hG lam hY)
      push_cast at this
      exact this
    refine (prime_pow_mem_annihilator_iff l).1 ?_
    have e1 : (l.p : D.Z) ^ j = u * ((l.p : D.Z) ^ j * (M₀ : D.Z)) + ((l.p : D.Z) ^ j * t) * (l.p : D.Z) ^ m := by
      linear_combination (-(l.p : D.Z) ^ j) * hut
    rw [e1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h5) (Ideal.mul_mem_left _ _ hm)
  have h5 : E ∈ Ann D (δ • y) := by
    rw [mem_Ann, ← G_z, hEy]
    have e1 : δ • l.p ^ j • (E : D.O) • v = δ • l.ι (l.p ^ j • Y₁) + l.p ^ j • δ • ((E : D.O) • v - l.ι Y₁) := by
      simp only [map_nsmul, smul_sub, smul_comm δ (l.p ^ j)]
      abel
    rw [e1]
    exact D.Λ.add_mem h3 h4
  refine ⟨?_, rp⟩
  obtain ⟨k₀, rfl⟩ : ∃ k₀, k₁ = k₀ + 1 := ⟨k₁ - 1, by omega⟩
  obtain ⟨k₀', rfl⟩ : ∃ k₀, k₂ = k₀ + 1 := ⟨k₂ - 1, by omega⟩
  obtain ⟨t, ht⟩ := pi_mul_dvd l
  have e1 : l.π' = l.π' * E + (l.b₀ ^ k₀' * (1 - e)) * l.b + (l.π ^ k₀ * t) * (l.p : D.Z) := by
    rw [hE, hf, he]; simp only [Loc.b]
    linear_combination (l.π ^ k₀) * ht
  rw [e1]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.le_radical h5))
    (Ideal.mul_mem_left _ _ rb)) (Ideal.mul_mem_left _ _ rp)

theorem half' {δ : D.G} (hS : D.Sim δ 1) (rb : ∀ u ∈ D.Λ, l.b ∈ (Ann D (δ • u)).radical)
    (rp : ∀ u ∈ D.Λ, (l.p : D.Z) ∈ (Ann D (δ • u)).radical)
    (rb' : ∀ u ∈ D.Λ, l.b ∈ (Ann D (δ⁻¹ • u)).radical)
    (rp' : ∀ u ∈ D.Λ, (l.p : D.Z) ∈ (Ann D (δ⁻¹ • u)).radical) (hI : IsIntegralMatrix₅ (l.cw δ)) (hI' : IsIntegralMatrix₅ (l.cw δ⁻¹))
    {y : D.V} (hy : y ∈ D.Λ) : δ • y ∈ D.Λ := by
  obtain ⟨u, hu⟩ := hS
  rw [D.perf]
  intro y' hy'
  obtain ⟨a1, a2⟩ := mem_radical_ann_smul_of_intM l rb rp hI hy
  obtain ⟨b1, b2⟩ := mem_radical_ann_smul_of_intM l rb' rp' hI' hy'
  have c1 : l.π' ∈ (Ann D (δ • y) ⊓ Ann D (δ⁻¹ • y')).radical := by
    rw [Ideal.radical_inf]; exact ⟨a1, b1⟩
  have c2 : (l.p : D.Z) ∈ (Ann D (δ • y) ⊓ Ann D (δ⁻¹ • y')).radical := by
    rw [Ideal.radical_inf]; exact ⟨a2, b2⟩
  obtain ⟨n, h1, h2⟩ := rad_pow c1 c2
  obtain ⟨a, c, d, hacd⟩ := exists_bezout_three_pow l n
  obtain ⟨β, hβ⟩ : ∃ β, β = l.π ^ n * c := ⟨_, rfl⟩
  have hα : 1 - β ∈ Ann D (δ • y) := by
    have : 1 - β = a * l.π' ^ n + d * (l.p : D.Z) ^ n := by rw [hβ]; linear_combination -hacd
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1.1) (Ideal.mul_mem_left _ _ h2.1)
  have hs : star (β : D.O) • δ⁻¹ • y' ∈ D.Λ := by
    have e : star (β : D.O) = star (c : D.O) * ((l.π' ^ n : D.Z) : D.O) := by
      rw [hβ, Subring.coe_mul, star_mul, coe_pow', star_pow, star_pi, coe_pow']
    rw [e, mul_smul]
    exact D.Λ.smul_mem _ h1.2
  have s1 : δ • y = ((1 - β : D.Z) : D.O) • δ • y + (β : D.O) • δ • y := by
    rw [← add_smul]; simp
  have z1 : D.ψ (((1 - β : D.Z) : D.O) • δ • y) y' = 0 := (D.perf _).1 hα y' hy'
  have y'eq : star (β : D.O) • y' = δ • star (β : D.O) • δ⁻¹ • y' := by
    rw [D.G_lin, smul_inv_smul]
  have z2 : D.ψ ((β : D.O) • δ • y) y' = 0 := by
    rw [D.ψ_adj, y'eq, hu, one_smul, (D.perf y).1 hy _ hs, map_zero]
  rw [s1, map_add, AddMonoidHom.add_apply, z1, z2, add_zero]

theorem supp {a d : D.G} {x : D.Z} (hd : NilpotentOnDifferences D d x) (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) {u : D.V} (hu : u ∈ D.Λ) :
    x ∈ (Ann D ((d⁻¹ * a * d) • u)).radical := by
  have e : (d⁻¹ * a * d) • u = (d⁻¹ • (a • d • u) - a • d • u) + (a • (d • u - u) + a • u) := by
    simp only [mul_smul, smul_sub]; abel
  rw [e]
  refine rad_add (tr_inv hd _) (rad_add ?_ (Ideal.le_radical (ann_of_mem _ ((ha _).2 hu))))
  obtain ⟨n, hn⟩ := hd u
  refine ⟨n, ?_⟩
  rw [mem_Ann, ← G_z]
  exact (ha _).2 hn

theorem sim_inv {δ : D.G} (hS : D.Sim δ 1) : D.Sim δ⁻¹ 1 := by
  obtain ⟨u, hu⟩ := hS
  refine ⟨u.symm, fun s t => ?_⟩
  have := hu (δ⁻¹ • s) (δ⁻¹ • t)
  rw [smul_inv_smul, smul_inv_smul, one_smul] at this
  rw [one_smul, this, AddEquiv.symm_apply_apply]

theorem inv_pres {a : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) (y : D.V) : a⁻¹ • y ∈ D.Λ ↔ y ∈ D.Λ := by
  rw [← ha (a⁻¹ • y), smul_inv_smul]

theorem conj_inv (a d : D.G) : (d⁻¹ * a * d)⁻¹ = d⁻¹ * a⁻¹ * d := by group

theorem conj_pres {a d : D.G} (hT : l.Triv d) (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) (hS : D.Sim (d⁻¹ * a * d) 1)
    (hI : IsIntegralMatrix₅ (l.cw (d⁻¹ * a * d))) (hI' : IsIntegralMatrix₅ (l.cw (d⁻¹ * a⁻¹ * d))) (y : D.V) :
    (d⁻¹ * a * d) • y ∈ D.Λ ↔ y ∈ D.Λ := by
  obtain ⟨tb, tp⟩ := tr_of_triv l hT
  have ha' := inv_pres ha
  have e := conj_inv a d
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := half' l (δ := (d⁻¹ * a * d)⁻¹) (sim_inv hS) (by rw [e]; exact fun u hu => supp tb ha' hu)
      (by rw [e]; exact fun u hu => supp tp ha' hu) (by rw [inv_inv]; exact fun u hu => supp tb ha hu)
      (by rw [inv_inv]; exact fun u hu => supp tp ha hu) (by rw [e]; exact hI') (by rw [inv_inv]; exact hI) h
    rwa [inv_smul_smul] at this
  · exact half' l hS (fun u hu => supp tb ha hu) (fun u hu => supp tp ha hu)
      (by rw [e]; exact fun u hu => supp tb ha' hu) (by rw [e]; exact fun u hu => supp tp ha' hu) hI
      (by rw [e]; exact hI') h

theorem sim_conj {a d : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) : D.Sim (d⁻¹ * a * d) 1 := by
  obtain ⟨ua, hua⟩ := Lvc.sim_one ha
  obtain ⟨c, u, hc, hu⟩ := D.G_sim d
  have lin : ∀ (g : D.G) (y : D.V), g • (c⁻¹ • y) = c⁻¹ • g • y := fun g y =>
    map_rat_smul (DistribSMul.toAddMonoidHom D.V g) c⁻¹ y
  refine ⟨(u.trans ua).trans u.symm, fun y y' => ?_⟩
  have h1 := hu ((d⁻¹ * a * d) • (c⁻¹ • y)) ((d⁻¹ * a * d) • y')
  have e : ∀ z : D.V, d • (d⁻¹ * a * d) • z = a • d • z := fun z => by simp [mul_smul]
  rw [e, e, hua, hu, lin (d⁻¹ * a * d) y, smul_inv_smul₀ hc.ne', smul_inv_smul₀ hc.ne'] at h1
  rw [one_smul, AddEquiv.trans_apply, AddEquiv.trans_apply, h1, AddEquiv.symm_apply_apply]

theorem intM_one : IsIntegralMatrix₅ (1 : Matrix (Fin D.N) (Fin D.N) (Kw w)) := fun i j => by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem intM_cw_of_smul_mem_iff {a : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) : IsIntegralMatrix₅ (l.cw a) := by
  have := (ha (l.ι 1)).2 ((l.ι_mem 1).2 intM_one)
  rwa [l.smul_embedding_eq_localMatrix_mul, mul_one, l.ι_mem] at this

variable [NeZero D.N]

theorem int_conj {a d : D.G} (hI : IsIntegralMatrix₅ (l.cw a)) (hP : ∀ i, i ≠ 0 → l.cw a i 0 = 0)
    (hd0 : ∀ i j, i ≠ j → l.cw d i j = 0) (hd1 : ∀ i, i ≠ 0 → l.cw d i i = 1)
    (hv : 1 ≤ Valued.v (l.cw d 0 0)) : IsIntegralMatrix₅ (l.cw (d⁻¹ * a * d)) := by
  obtain ⟨f, hf⟩ : ∃ f : Fin D.N → Kw w, f = fun i => l.cw d i i := ⟨_, rfl⟩
  have hD : l.cw d = Matrix.diagonal f := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hf]
    · rw [hd0 i j h, Matrix.diagonal_apply_ne _ h]
  have hf0 : Valued.v (f 0) ≠ 0 := by
    rw [hf]; exact (lt_of_lt_of_le zero_lt_one hv).ne'
  have hfn : ∀ i, i ≠ 0 → f i = 1 := fun i hi => by rw [hf]; exact hd1 i hi
  have hne : ∀ i, f i ≠ 0 := fun i => by
    by_cases h : i = 0
    · subst h; exact fun h0 => hf0 (by rw [h0, map_zero])
    · rw [hfn i h]; exact one_ne_zero
  have hE : l.cw d⁻¹ = Matrix.diagonal fun i => (f i)⁻¹ := by
    have h1 : l.cw d * l.cw d⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have h2 : (Matrix.diagonal fun i => (f i)⁻¹) * l.cw d = 1 := by
      rw [hD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; exact inv_mul_cancel₀ (hne i)
    calc l.cw d⁻¹ = ((Matrix.diagonal fun i => (f i)⁻¹) * l.cw d) * l.cw d⁻¹ := by rw [h2, one_mul]
      _ = _ := by rw [mul_assoc, h1, mul_one]
  have hfi : ∀ i, Valued.v (f i)⁻¹ ≤ 1 := fun i => by
    by_cases h : i = 0
    · subst h; rw [map_inv₀]; exact inv_le_one_of_one_le₀ (by rw [hf]; exact hv)
    · rw [hfn i h]; simp
  intro i j
  rw [map_mul, map_mul, hE, hD, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i = 0
    · subst hi
      rw [mul_comm (f 0)⁻¹, mul_assoc, inv_mul_cancel₀ (hne 0), mul_one]; exact hI 0 0
    · rw [hP i hi]; simp
  · rw [hfn j hj, mul_one, map_mul]
    exact mul_le_one' (hfi i) (hI i j)

theorem conj_mem (i : Lev D) (good : l.Good i) {a d : D.G} (ha : a ∈ i.K) (hT : l.Triv d)
    (hP : ∀ i, i ≠ 0 → l.cw a i 0 = 0) (hP' : ∀ i, i ≠ 0 → l.cw a⁻¹ i 0 = 0)
    (hd0 : ∀ i j, i ≠ j → l.cw d i j = 0) (hd1 : ∀ i, i ≠ 0 → l.cw d i i = 1)
    (hv : 1 ≤ Valued.v (l.cw d 0 0)) : d⁻¹ * a * d ∈ i.K := by
  have hpres := conj_pres l hT ha.1 (sim_conj ha.1) (int_conj l (intM_cw_of_smul_mem_iff l ha.1) hP hd0 hd1 hv)
    (int_conj l (intM_cw_of_smul_mem_iff l (inv_pres ha.1)) hP' hd0 hd1 hv)
  refine ⟨hpres, fun j => ?_, fun s => ?_⟩
  · have hn : (i.n : ℚ) ≠ 0 := by have := i.hn; exact_mod_cast (by omega : i.n ≠ 0)
    refine LocalAnnihilatorLattice.conj l hT ha.1 ⟨(i.n : D.Z), etaleCentral_natCast l good.1, ?_⟩ (ha.2.1 j) hpres
    have : (((i.n : D.Z)) : D.O) • ((i.n : ℚ)⁻¹ • D.e j) = D.e j := by
      rw [show ((i.n : D.Z) : D.O) = (i.n : D.O) by simp, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
        smul_inv_smul₀ hn]
    rw [this]; exact D.e_mem j
  · exact LocalAnnihilatorLattice.conj l hT ha.1 (good.2.2 s) (ha.2.2 s) hpres

end CanonicalSubgroupRationality
end UnitaryShimuraModels
end
end
section
open NumberField
noncomputable section
namespace UnitaryShimuraModels.IgusaReduction
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
theorem psi_eq_zero_of_mem {y y' : D.V} (h : y ∈ D.Λ) (h' : y' ∈ D.Λ) : D.ψ y y' = 0 := (D.perf y).1 h y' h'
theorem psi_n (m : ℕ) (y y' : D.V) : D.ψ (m • y) y' = D.ψ y (m • y') := by
  rw [map_nsmul, map_nsmul]; rfl
theorem nsmul_inv_smul_cancel {m : ℕ} (hm : 0 < m) (y : D.V) : m • (m : ℚ)⁻¹ • y = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
theorem perf_surj {m : ℕ} (hm : 0 < m) (χ : D.V →+ RatModInt) (hχ : ∀ y ∈ D.Λ, χ (m • y) = 0) :
    ∃ z, m • z ∈ D.Λ ∧ ∀ y ∈ D.Λ, D.ψ y z = χ y := by
  have hr : ∀ x : RatModInt, m • x = 0 → ∃ r : Fin m, ((((r : ℕ) : ℚ) / m * 1 : ℚ) : RatModInt) = x := fun x hx => by
    obtain ⟨r, h1, h2⟩ := (AddCircle.nsmul_eq_zero_iff hm).1 hx
    exact ⟨⟨r, h1⟩, h2⟩
  choose r hr using hr
  let s : (Fin (2 * D.g) → Fin m) → D.V := fun c => ∑ j, ((c j : ℕ) : ℤ) • D.e j
  have hs : ∀ c, s c ∈ D.Λ := fun c => Submodule.sum_mem _ fun j _ => zsmul_mem (D.e_mem j) _
  have ht : ∀ c j, m • D.ψ (D.e j) ((m : ℚ)⁻¹ • s c) = 0 := fun c j => by
    rw [← map_nsmul, nsmul_inv_smul_cancel hm]; exact psi_eq_zero_of_mem (D.e_mem j) (hs c)
  have ext : ∀ (f f' : D.V →+ RatModInt), (∀ y ∈ D.Λ, f (m • y) = 0) → (∀ y ∈ D.Λ, f' (m • y) = 0) →
      (∀ j, f (D.e j) = f' (D.e j)) → ∀ y ∈ D.Λ, f y = f' y := fun f f' h h' he y hy => by
    obtain ⟨c, z, hz, rfl⟩ := D.e_span m y hm hy
    simp only [map_add, map_sum, map_zsmul, he, h z hz, h' z hz]
  have hk : ∀ c, ∀ y ∈ D.Λ, (D.ψ.flip ((m : ℚ)⁻¹ • s c)) (m • y) = 0 := fun c y hy => by
    rw [AddMonoidHom.flip_apply, psi_n, nsmul_inv_smul_cancel hm]; exact psi_eq_zero_of_mem hy (hs c)
  let Φ : (Fin (2 * D.g) → Fin m) → (Fin (2 * D.g) → Fin m) := fun c j => r _ (ht c j)
  have hinj : Function.Injective Φ := fun c c' h => by
    have h1 : (m : ℚ)⁻¹ • s c - (m : ℚ)⁻¹ • s c' ∈ D.Λ := by
      rw [D.perf]
      intro y hy
      have := ext _ _ (hk c) (hk c') (fun j => by
        rw [AddMonoidHom.flip_apply, AddMonoidHom.flip_apply, ← hr _ (ht c j), ← hr _ (ht c' j)]
        exact congrArg (fun r : Fin m => ((((r : ℕ) : ℚ) / m * 1 : ℚ) : RatModInt)) (congrFun h j)) y hy
      rw [D.ψ_skew, map_sub, neg_eq_zero, sub_eq_zero]; exact this
    have h2 := D.e_ind m (fun j => ((c j : ℕ) : ℤ) - ((c' j : ℕ) : ℤ)) _ h1 (by
      rw [smul_sub, nsmul_inv_smul_cancel hm, nsmul_inv_smul_cancel hm]; simp only [s, sub_smul, Finset.sum_sub_distrib])
    funext j
    have h3 := Int.eq_zero_of_abs_lt_dvd (h2 j) (by
      have := (c j).2; have := (c' j).2; rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  have hj : ∀ j, m • χ (D.e j) = 0 := fun j => by rw [← map_nsmul]; exact hχ _ (D.e_mem j)
  obtain ⟨c, hc⟩ := Finite.injective_iff_surjective.1 hinj fun j => r _ (hj j)
  refine ⟨(m : ℚ)⁻¹ • s c, by rw [nsmul_inv_smul_cancel hm]; exact hs c, ext _ χ (hk c) hχ fun j => ?_⟩
  rw [AddMonoidHom.flip_apply, ← hr _ (ht c j), ← hr _ (hj j)]
  exact congrArg (fun r : Fin m => ((((r : ℕ) : ℚ) / m * 1 : ℚ) : RatModInt)) (congrFun hc j)
theorem mkEquiv (Γ : Submodule D.O (D.V × D.V)) (h1 : ∀ z, (0, z) ∈ Γ ↔ z ∈ D.Λ) (h2 : ∀ y, (y, 0) ∈ Γ ↔ y ∈ D.Λ)
    (s : ∀ y, ∃ z, (y, z) ∈ Γ) (s' : ∀ z, ∃ y, (y, z) ∈ Γ) :
    ∃ α : (D.V ⧸ D.Λ) ≃ₗ[D.O] (D.V ⧸ D.Λ), ∀ y z, α (D.Λ.mkQ y) = D.Λ.mkQ z ↔ (y, z) ∈ Γ := by
  let f := Γ.mkQ ∘ₗ LinearMap.inr D.O D.V D.V
  let f' := -(Γ.mkQ ∘ₗ LinearMap.inl D.O D.V D.V)
  have key : ∀ y z, f z = f' y ↔ (y, z) ∈ Γ := fun y z => by
    simp only [f, f', LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.inl_apply]
    rw [eq_neg_iff_add_eq_zero, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; simp
  obtain ⟨α, hα⟩ := Lvc.exists_A D.Λ f.toAddMonoidHom f'.toAddMonoidHom (fun b x => b • x)
    (fun y => by rw [← h1, ← key, map_zero]; rfl) (fun y => by rw [← h2, ← key, map_zero, eq_comm]; rfl)
    (fun b y => f.map_smul b y) (fun b y => f'.map_smul b y)
    (fun y => (s y).imp fun z hz => (key y z).2 hz) (fun z => (s' z).imp fun y hy => ((key y z).2 hy).symm)
  exact ⟨α, fun y z => (hα y z).trans (key y z)⟩
theorem q0 {y : D.V} : D.Λ.mkQ y = 0 ↔ y ∈ D.Λ := Submodule.Quotient.mk_eq_zero _
abbrev Aut (D : Dat k) := (D.V ⧸ D.Λ) ≃ₗ[D.O] (D.V ⧸ D.Λ)
theorem tors_iff {α : Aut D} {a a' : D.V} (h : α (D.Λ.mkQ a) = D.Λ.mkQ a') (m : ℕ) :
    m • a ∈ D.Λ ↔ m • a' ∈ D.Λ := by
  rw [← q0, ← q0, map_nsmul, map_nsmul, ← h, ← map_nsmul α, α.map_eq_zero_iff]
structure Dec (D : Dat k) (p : ℕ) where
  A : Submodule D.O D.V
  C : Submodule D.O D.V
  lA : D.Λ ≤ A
  lC : D.Λ ≤ C
  sum : ∀ y, ∃ a ∈ A, ∃ c ∈ C, y = a + c
  inf : ∀ y ∈ A, y ∈ C → y ∈ D.Λ
  pos : 0 < p
  isoC : ∀ (m : ℕ), ∀ c ∈ C, ∀ c' ∈ C, m • c ∈ D.Λ → m • c' ∈ D.Λ → D.ψ (m • c) c' = 0
  isoA : ∀ (n : ℕ), ∀ c ∈ A, ∀ c' ∈ A, p ^ n • c ∈ D.Λ → p ^ n • c' ∈ D.Λ → D.ψ (p ^ n • c) c' = 0
  torC : ∀ c ∈ C, ∃ n : ℕ, p ^ n • c ∈ D.Λ
variable {p : ℕ} (E : Dec D p)
theorem Dec.split {a c : D.V} (ha : a ∈ E.A) (hc : c ∈ E.C) {m : ℕ} (h : m • (a + c) ∈ D.Λ) :
    m • a ∈ D.Λ ∧ m • c ∈ D.Λ := by
  have h1 : m • a ∈ D.Λ := E.inf _ (nsmul_mem ha m) (by
    have := E.C.sub_mem (E.lC h) (nsmul_mem hc m); simpa using this)
  exact ⟨h1, by have := D.Λ.sub_mem h h1; simpa using this⟩
def TorsionCompatibilityRelation (α : Aut D) (u : RatModInt ≃+ RatModInt) (m : ℕ) (z z' : D.V) : Prop := 0 < m ∧ m • z ∈ D.Λ ∧ m • z' ∈ D.Λ ∧
  ∀ a ∈ E.A, ∀ a', α (D.Λ.mkQ a) = D.Λ.mkQ a' → m • a ∈ D.Λ → D.ψ (m • a') z' = u (D.ψ (m • a) z)
variable {E} {α : Aut D} {u : RatModInt ≃+ RatModInt} {m : ℕ} {z z' : D.V}
theorem TorsionCompatibilityRelation.up (h : TorsionCompatibilityRelation E α u m z z') {n : ℕ} (hn : 0 < n) : TorsionCompatibilityRelation E α u (m * n) z z' := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨Nat.mul_pos h0 hn, by rw [mul_comm, mul_smul]; exact nsmul_mem h1 _,
    by rw [mul_comm, mul_smul]; exact nsmul_mem h2 _, fun a ha a' haa hm => ?_⟩
  rw [mul_smul] at hm ⊢
  rw [mul_smul]
  exact h3 _ (nsmul_mem ha n) _ (by rw [map_nsmul, map_nsmul, map_nsmul, haa]) hm
theorem psi_congr {a b : D.V} (h : D.Λ.mkQ a = D.Λ.mkQ b) (hz : m • z ∈ D.Λ) : D.ψ (m • a) z = D.ψ (m • b) z := by
  rw [← sub_eq_zero, ← map_sub, q0] at h
  rw [← sub_eq_zero, ← AddMonoidHom.sub_apply, ← map_sub, ← smul_sub, psi_n]; exact psi_eq_zero_of_mem h hz
theorem TorsionCompatibilityRelation.down {n : ℕ} (h : TorsionCompatibilityRelation E α u (m * n) z z') (h1 : m • z ∈ D.Λ) (h2 : m • z' ∈ D.Λ) : TorsionCompatibilityRelation E α u m z z' := by
  obtain ⟨h0, -, -, h3⟩ := h
  have hn : 0 < n := Nat.pos_of_mul_pos_left h0
  refine ⟨Nat.pos_of_mul_pos_right h0, h1, h2, fun a ha a' haa hm => ?_⟩
  obtain ⟨b, hb, c, hc, e⟩ := E.sum ((n : ℚ)⁻¹ • a)
  have e1 : a = n • b + n • c := by rw [← smul_add, ← e, nsmul_inv_smul_cancel hn]
  have e2 : n • c ∈ D.Λ := E.inf _ (by
    have := E.A.sub_mem ha (nsmul_mem hb n); rwa [e1, add_sub_cancel_left] at this) (nsmul_mem hc n)
  have e3 : D.Λ.mkQ a = D.Λ.mkQ (n • b) := by rw [e1, map_add, q0.2 e2, add_zero]
  obtain ⟨b', hb'⟩ := D.Λ.mkQ_surjective (α (D.Λ.mkQ b))
  have e4 : D.Λ.mkQ a' = D.Λ.mkQ (n • b') := by rw [← haa, e3, map_nsmul, map_nsmul, map_nsmul, hb']
  have := h3 b hb b' hb'.symm (by rw [mul_smul, ← q0, map_nsmul, ← e3, ← map_nsmul, q0]; exact hm)
  rw [psi_congr e3 h1, psi_congr e4 h2, ← mul_smul, ← mul_smul, this]
theorem TorsionCompatibilityRelation.to (h : TorsionCompatibilityRelation E α u m z z') {n : ℕ} (hn : 0 < n) (h1 : n • z ∈ D.Λ) (h2 : n • z' ∈ D.Λ) :
    TorsionCompatibilityRelation E α u n z z' := TorsionCompatibilityRelation.down (n := m) (by rw [mul_comm]; exact h.up hn) h1 h2
def Ok (E : Dec D p) (α : Aut D) : Prop := (∀ a a', α (D.Λ.mkQ a) = D.Λ.mkQ a' → (a ∈ E.A ↔ a' ∈ E.A)) ∧
  ∀ c ∈ E.C, α (D.Λ.mkQ c) = D.Λ.mkQ c
theorem Ok.symm (h : Ok E α) : Ok E α.symm :=
  ⟨fun a a' e => (h.1 a' a (by rw [← e]; simp)).symm, fun c hc => by rw [LinearEquiv.symm_apply_eq, h.2 c hc]⟩
theorem TorsionCompatibilityRelation.symm (ok : Ok E α) (h : TorsionCompatibilityRelation E α u m z z') : TorsionCompatibilityRelation E α.symm u.symm m z' z := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h2, h1, fun a ha a' haa hm => ?_⟩
  rw [h3 a' ((ok.symm.1 _ _ haa).1 ha) a (by rw [← haa]; simp) ((tors_iff haa m).1 hm)]; simp
theorem TorsionCompatibilityRelation.uniq (ok : Ok E α) (h : TorsionCompatibilityRelation E α u m z z') (hz : z ∈ D.Λ) (hz' : z' ∈ E.C) : z' ∈ D.Λ := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [D.perf]
  intro y hy
  obtain ⟨b, hb, c, hc, e⟩ := E.sum ((m : ℚ)⁻¹ • y)
  have e1 : y = m • (b + c) := by rw [← e, nsmul_inv_smul_cancel h0]
  obtain ⟨t1, t2⟩ := E.split hb hc (e1 ▸ hy)
  obtain ⟨a, ha⟩ := D.Λ.mkQ_surjective (α.symm (D.Λ.mkQ b))
  have haa : α (D.Λ.mkQ a) = D.Λ.mkQ b := by rw [ha]; simp
  have t3 := (tors_iff haa m).2 t1
  rw [D.ψ_skew, e1, smul_add, map_add, AddMonoidHom.add_apply, E.isoC m c hc z' hz' t2 h2,
    h3 a ((ok.1 _ _ haa).2 hb) b haa t3, psi_eq_zero_of_mem t3 hz]; simp
theorem TorsionCompatibilityRelation.ex (ok : Ok E α) (u : RatModInt ≃+ RatModInt) (hz : z ∈ E.C) : ∃ z' ∈ E.C, ∃ m, TorsionCompatibilityRelation E α u m z z' := by
  obtain ⟨n, hn⟩ := E.torC z hz
  have h0 : 0 < p ^ n := pow_pos E.pos n
  let B : D.V ⧸ D.Λ →+ RatModInt := QuotientAddGroup.lift D.Λ.toAddSubgroup
    ((D.ψ.flip z).comp (nsmulAddMonoidHom (p ^ n))) fun y hy => by
      show D.ψ (p ^ n • y) z = 0
      rw [psi_n]; exact psi_eq_zero_of_mem hy hn
  have hB : ∀ y, B (D.Λ.mkQ y) = D.ψ (p ^ n • y) z := fun _ => rfl
  let χ : D.V →+ RatModInt := u.toAddMonoidHom.comp (B.comp (α.symm.toLinearMap.toAddMonoidHom.comp
    (D.Λ.mkQ.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom D.V (((p ^ n : ℕ) : ℚ)⁻¹)))))
  have hχ : ∀ y, χ (p ^ n • y) = u (B (α.symm (D.Λ.mkQ y))) := fun y => by
    show u (B (α.symm (D.Λ.mkQ (((p ^ n : ℕ) : ℚ)⁻¹ • p ^ n • y)))) = _
    rw [smul_comm, nsmul_inv_smul_cancel h0]
  obtain ⟨x, hx, hx'⟩ := perf_surj h0 χ fun y hy => by rw [hχ, q0.2 hy]; simp
  obtain ⟨b, hb, c, hc, rfl⟩ := E.sum x
  obtain ⟨t1, t2⟩ := E.split hb hc hx
  refine ⟨c, hc, _, h0, hn, t2, fun a ha a' haa hm => ?_⟩
  have t3 := (tors_iff haa _).1 hm
  have := hx' _ t3
  rw [hχ, ← haa, LinearEquiv.symm_apply_apply, hB, map_add,
    E.isoA n a' ((ok.1 _ _ haa).1 ha) b hb t3 t1, zero_add] at this
  exact this
end UnitaryShimuraModels.IgusaReduction
end
end
section
open NumberField
noncomputable section
namespace UnitaryShimuraModels.IgusaReduction
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {p : ℕ} {E : Dec D p} {α : Aut D} {u : RatModInt ≃+ RatModInt}
theorem psi_nsmul_swap (m : ℕ) (y y' : D.V) : D.ψ (m • y) y' = -D.ψ (m • y') y := by
  rw [psi_n, D.ψ_skew]
theorem nsmul_order_smul_comm (m : ℕ) (b : D.O) (y : D.V) : m • b • y = b • m • y := (smul_comm b m y).symm
def Gam (E : Dec D p) (α : Aut D) (u : RatModInt ≃+ RatModInt) : Submodule D.O (D.V × D.V) where
  carrier := {x | ∃ a ∈ E.A, ∃ a', ∃ c ∈ E.C, ∃ c' ∈ E.C, α (D.Λ.mkQ a) = D.Λ.mkQ a' ∧ (∃ m, TorsionCompatibilityRelation E α u m c c') ∧
    x = (a + c, a' + c')}
  zero_mem' := ⟨0, zero_mem _, 0, 0, zero_mem _, 0, zero_mem _, by simp, ⟨1, one_pos, by simp, by simp, by simp⟩, Prod.ext (by simp) (by simp)⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, a', c, hc, c', hc', h, ⟨m, hm⟩, rfl⟩ ⟨b, hb, b', d, hd, d', hd', h', ⟨n, hn⟩, rfl⟩
    have h1 := hm.up hn.1
    have h2 := hn.up hm.1
    rw [mul_comm] at h2
    refine ⟨a + b, add_mem ha hb, a' + b', c + d, add_mem hc hd, c' + d', add_mem hc' hd',
      by rw [map_add, map_add, map_add, h, h'], ⟨m * n, h1.1, ?_, ?_, fun x hx x' e t => ?_⟩, ?_⟩
    · rw [smul_add]; exact add_mem h1.2.1 h2.2.1
    · rw [smul_add]; exact add_mem h1.2.2.1 h2.2.2.1
    · rw [map_add, map_add, map_add, h1.2.2.2 x hx x' e t, h2.2.2.2 x hx x' e t]
    · simp only [Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> abel
  smul_mem' := by
    rintro b _ ⟨a, ha, a', c, hc, c', hc', h, ⟨m, h0, h1, h2, h3⟩, rfl⟩
    refine ⟨b • a, E.A.smul_mem b ha, b • a', b • c, E.C.smul_mem b hc, b • c', E.C.smul_mem b hc',
      by rw [map_smul, map_smul, map_smul, h], ⟨m, h0, ?_, ?_, fun x hx x' e t => ?_⟩, by simp⟩
    · rw [nsmul_order_smul_comm]; exact D.Λ.smul_mem _ h1
    · rw [nsmul_order_smul_comm]; exact D.Λ.smul_mem _ h2
    · have := h3 (star b • x) (E.A.smul_mem _ hx) (star b • x') (by rw [map_smul, map_smul, map_smul, e])
        (by rw [nsmul_order_smul_comm]; exact D.Λ.smul_mem _ t)
      rwa [nsmul_order_smul_comm, nsmul_order_smul_comm, D.ψ_adj, D.ψ_adj, star_star] at this
theorem Gam.symm (ok : Ok E α) {y z : D.V} (h : (y, z) ∈ Gam E α u) : (z, y) ∈ Gam E α.symm u.symm := by
  obtain ⟨a, ha, a', c, hc, c', hc', h, ⟨m, hm⟩, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨a', (ok.1 _ _ h).1 ha, a, c', hc', c, hc, by rw [← h]; simp, ⟨m, hm.symm ok⟩, rfl⟩
theorem Gam.ker (ok : Ok E α) (z : D.V) : (0, z) ∈ Gam E α u ↔ z ∈ D.Λ := by
  constructor
  · rintro ⟨a, ha, a', c, hc, c', hc', h, ⟨m, hm⟩, e⟩
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain ⟨t1, t2⟩ := E.split ha hc (m := 1) (by rw [← e1]; simp)
    have := (tors_iff h 1).1 t1
    rw [one_smul] at *
    exact add_mem this (hm.uniq ok t2 hc')
  · intro hz
    exact ⟨0, zero_mem _, z, 0, zero_mem _, 0, zero_mem _, by rw [q0.2 hz]; simp,
      ⟨1, one_pos, by simp, by simp, by simp⟩, by simp⟩
theorem Gam.ex (ok : Ok E α) (y : D.V) : ∃ z, (y, z) ∈ Gam E α u := by
  obtain ⟨a, ha, c, hc, rfl⟩ := E.sum y
  obtain ⟨a', ha'⟩ := D.Λ.mkQ_surjective (α (D.Λ.mkQ a))
  obtain ⟨c', hc', hm⟩ := TorsionCompatibilityRelation.ex ok u hc
  exact ⟨_, a, ha, a', c, hc, c', hc', ha'.symm, hm, rfl⟩
theorem glue (ok : Ok E α) (hAA : ∀ (m : ℕ), ∀ a ∈ E.A, ∀ b ∈ E.A, ∀ a' b', 0 < m → m • a ∈ D.Λ → m • b ∈ D.Λ →
    α (D.Λ.mkQ a) = D.Λ.mkQ a' → α (D.Λ.mkQ b) = D.Λ.mkQ b' → D.ψ (m • a') b' = u (D.ψ (m • a) b)) :
    ∃ δ : D.G, (∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ ∀ y ∈ E.A, D.Λ.mkQ (δ • y) = α (D.Λ.mkQ y) := by
  obtain ⟨β, hβ⟩ := mkEquiv (Gam E α u) (Gam.ker ok)
    (fun y => ⟨fun h => (Gam.ker ok.symm y).1 (Gam.symm ok h),
      fun h => Gam.symm ok.symm ((Gam.ker (u := u.symm) ok.symm y).2 h)⟩) (Gam.ex ok)
    (fun z => (Gam.ex (u := u.symm) ok.symm z).imp fun y h => Gam.symm (u := u.symm) ok.symm h)
  obtain ⟨δ, h1, h2⟩ := D.G_full β u (fun m y y' z z' hm t t' e e' => by
    have s := (tors_iff e m).1 t
    have s' := (tors_iff e' m).1 t'
    obtain ⟨a, ha, a', c, hc, c', hc', h, ⟨n, hn⟩, f⟩ := (hβ _ _).1 e
    obtain ⟨b, hb, b', d, hd, d', hd', h', ⟨n', hn'⟩, f'⟩ := (hβ _ _).1 e'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj f
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj f'
    obtain ⟨t1, t2⟩ := E.split ha hc t
    obtain ⟨t3, t4⟩ := E.split hb hd t'
    obtain ⟨s1, s2⟩ := E.split ((ok.1 _ _ h).1 ha) hc' s
    obtain ⟨s3, s4⟩ := E.split ((ok.1 _ _ h').1 hb) hd' s'
    simp only [smul_add, map_add, AddMonoidHom.add_apply]
    rw [hAA m a ha b hb a' b' hm t1 t3 h h', E.isoC m c hc d hd t2 t4, E.isoC m c' hc' d' hd' s2 s4,
      (hn'.to hm t4 s4).2.2.2 a ha a' h t1, psi_nsmul_swap m c' b', psi_nsmul_swap m c b, (hn.to hm t2 s2).2.2.2 b hb b' h' t3]
    simp)
  refine ⟨δ, h1, fun y hy => ?_⟩
  obtain ⟨a', ha'⟩ := D.Λ.mkQ_surjective (α (D.Λ.mkQ y))
  rw [h2, ← ha', hβ]
  exact ⟨y, hy, a', 0, zero_mem _, 0, zero_mem _, ha'.symm, ⟨1, one_pos, by simp, by simp, by simp⟩, by simp⟩
theorem similitude_of_similitude_prime_to_p (hp : p.Prime) (ok : Ok E α) (h : ∀ (m : ℕ), ∀ a b a' b', ¬ p ∣ m → m • a ∈ D.Λ → m • b ∈ D.Λ →
    a ∈ E.A → b ∈ E.A →
    α (D.Λ.mkQ a) = D.Λ.mkQ a' → α (D.Λ.mkQ b) = D.Λ.mkQ b' → D.ψ (m • a') b' = u (D.ψ (m • a) b)) :
    ∀ (m : ℕ), ∀ a ∈ E.A, ∀ b ∈ E.A, ∀ a' b', 0 < m → m • a ∈ D.Λ → m • b ∈ D.Λ →
    α (D.Λ.mkQ a) = D.Λ.mkQ a' → α (D.Λ.mkQ b) = D.Λ.mkQ b' → D.ψ (m • a') b' = u (D.ψ (m • a) b) := by
  intro m a ha b hb a' b' hm ta tb ea eb
  obtain ⟨j, M, hM, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have sm : ∀ (n : ℕ) {x x'}, α (D.Λ.mkQ x) = D.Λ.mkQ x' → α (D.Λ.mkQ (n • x)) = D.Λ.mkQ (n • x') :=
    fun n x x' e => by rw [map_nsmul, map_nsmul, map_nsmul, e]
  have h1 := h M (p ^ j • a) (p ^ j • b) _ _ hM (by rwa [← mul_smul, mul_comm]) (by rwa [← mul_smul, mul_comm])
    (nsmul_mem ha _) (nsmul_mem hb _) (sm _ ea) (sm _ eb)
  have iso : ∀ x ∈ E.A, ∀ y ∈ E.A, (p ^ j * M) • x ∈ D.Λ → (p ^ j * M) • y ∈ D.Λ →
      M • D.ψ ((p ^ j * M) • x) y = 0 := fun x hx y hy tx ty => by
    rw [← map_nsmul, mul_smul]
    exact E.isoA j _ (nsmul_mem hx M) _ (nsmul_mem hy M) (by rwa [← mul_smul]) (by rwa [← mul_smul])
  have i1 := iso a ha b hb ta tb
  have i2 := iso a' ((ok.1 _ _ ea).1 ha) b' ((ok.1 _ _ eb).1 hb) ((tors_iff ea _).1 ta) ((tors_iff eb _).1 tb)
  rw [← mul_smul, ← mul_smul, mul_comm M, map_nsmul (D.ψ _), map_nsmul (D.ψ _), map_nsmul u] at h1
  rw [← sub_eq_zero] at h1 ⊢
  rw [← smul_sub] at h1
  set X := D.ψ ((p ^ j * M) • a') b' - u (D.ψ ((p ^ j * M) • a) b)
  have h2 : M • X = 0 := by rw [smul_sub, i2, ← map_nsmul u, i1]; simp
  have := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero h2)
  rw [(Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hM)), Nat.dvd_one] at this
  exact AddMonoid.addOrderOf_eq_one_iff.1 this
variable {w : FinitePlace₂ k} (l : Loc D w)
open LocalAnnihilatorLattice
theorem zc (z : D.Z) (n : ℕ) (b : D.O) (y : D.V) : (z : D.O) ^ n • b • y = b • (z : D.O) ^ n • y := by
  rw [smul_smul, smul_smul, Subring.mem_center_iff.1 (pow_mem z.2 n) b]
theorem isoGen (x x' : D.Z) (hs : star (x' : D.O) = x) (n j : ℕ) (a c d : D.Z)
    (h : a * x' ^ n + x ^ n * c + d * (l.p : D.Z) ^ n = 1) (y y' : D.V) (t : (x : D.O) ^ n • y ∈ D.Λ)
    (t' : (x : D.O) ^ n • y' ∈ D.Λ) (s : j • y ∈ D.Λ) (s' : j • y' ∈ D.Λ) (r' : l.p ^ n • y' ∈ D.Λ) :
    D.ψ (j • y) y' = 0 := by
  have e : y' = (x' : D.O) ^ n • (a : D.O) • y' + (c : D.O) • (x : D.O) ^ n • y' + (d : D.O) • l.p ^ n • y' := by
    have := congrArg (fun z : D.Z => (z : D.O) • y') h
    simp only [Subring.coe_add, Subring.coe_mul, add_smul, mul_smul, coe_pow', Subring.coe_one, one_smul,
      Subring.coe_natCast] at this
    rw [zc x', ← zc x, ← Nat.cast_smul_eq_nsmul D.O, Nat.cast_pow, this]
  rw [e, map_add, map_add, psi_eq_zero_of_mem s (D.Λ.smul_mem _ t'), psi_eq_zero_of_mem s (D.Λ.smul_mem _ r'), add_zero, add_zero,
    ← star_star ((x' : D.O) ^ n), ← D.ψ_adj, star_pow, hs, ← nsmul_order_smul_comm, psi_n]
  exact psi_eq_zero_of_mem t (by rw [nsmul_order_smul_comm]; exact D.Λ.smul_mem _ s')
theorem pow_add_smul_mem {x : D.O} {y : D.V} {n : ℕ} (m : ℕ) (h : x ^ n • y ∈ D.Λ) : x ^ (m + n) • y ∈ D.Λ := by
  rw [pow_add, mul_smul]; exact D.Λ.smul_mem _ h
theorem nat_pow_add_smul_mem {x : ℕ} {y : D.V} {n : ℕ} (m : ℕ) (h : x ^ n • y ∈ D.Λ) : x ^ (m + n) • y ∈ D.Λ := by
  rw [pow_add, mul_smul]; exact nsmul_mem h _
theorem visible_smul₂ (b : D.O) {y : D.V} (h : l.HasTrivialConjugateComponent y) : l.HasTrivialConjugateComponent (b • y) := by
  obtain ⟨m, n, h1, h2⟩ := h
  exact ⟨m, n, h1, by rw [nsmul_order_smul_comm, zc]; exact D.Λ.smul_mem _ h2⟩
theorem exists_pi_pow_smul_mem_of_vis {y : D.V} (h : l.HasTrivialConjugateComponent y) {j : ℕ} (t : l.p ^ j • y ∈ D.Λ) : ∃ n : ℕ, (l.π : D.O) ^ n • y ∈ D.Λ := by
  obtain ⟨m, n, h1, h2⟩ := h
  obtain ⟨a, b, e⟩ := nat_cop l j h1
  refine ⟨n, pow_mem_Ann.1 ?_⟩
  have : l.π ^ n = a * ((m : D.Z) * l.π ^ n) + b * l.π ^ n * (l.p : D.Z) ^ j := by linear_combination (-l.π ^ n) * e
  rw [this]
  exact add_mem (Ideal.mul_mem_left _ _ ((visible_mem l).1 h2)) (Ideal.mul_mem_left _ _ ((prime_pow_mem_annihilator_iff l).2 t))
def dec : Dec D l.p where
  A := ⟨⟨⟨{y | l.HasTrivialConjugateComponent y}, visible_add l⟩, visible_of_mem_lattice l (zero_mem _)⟩, fun b _ h => visible_smul₂ l b h⟩
  C := ⟨⟨⟨{z | ∃ n : ℕ, (l.π' : D.O) ^ n • z ∈ D.Λ ∧ l.p ^ n • z ∈ D.Λ}, by
      rintro a b ⟨n, h1, h2⟩ ⟨m, h3, h4⟩
      refine ⟨m + n, ?_, ?_⟩ <;> rw [smul_add]
      · exact add_mem (pow_add_smul_mem m h1) (add_comm n m ▸ pow_add_smul_mem n h3)
      · exact add_mem (nat_pow_add_smul_mem m h2) (add_comm n m ▸ nat_pow_add_smul_mem n h4)⟩, ⟨0, by simp⟩⟩, by
      rintro b y ⟨n, h1, h2⟩
      exact ⟨n, by rw [zc]; exact D.Λ.smul_mem _ h1, by rw [nsmul_order_smul_comm]; exact D.Λ.smul_mem _ h2⟩⟩
  lA := fun _ h => visible_of_mem_lattice l h
  lC := fun _ h => ⟨0, by simpa using h, by simpa using h⟩
  sum := fun y => by
    obtain ⟨a, c, h1, h2, h3⟩ := (locAlg_holds k D w l).2.2.1 y
    exact ⟨a, h1, c, h2, h3⟩
  inf := fun y h ⟨n, h1, h2⟩ => mem_lattice_of_vis_of_pow_smul_mem l h h1 h2
  pos := l.prime.pos
  isoC := by
    rintro j a ⟨n, h1, h2⟩ b ⟨m, h3, h4⟩ s s'
    obtain ⟨x, y, z, e⟩ := exists_bezout_three_pow l (m + n)
    exact isoGen l l.π' l.π (star_pi l) (m + n) j y x z (by linear_combination e) a b (pow_add_smul_mem m h1)
      (add_comm n m ▸ pow_add_smul_mem n h3) s s' (add_comm n m ▸ nat_pow_add_smul_mem n h4)
  isoA := by
    intro j a ha b hb s s'
    obtain ⟨n, h1⟩ := exists_pi_pow_smul_mem_of_vis l ha s
    obtain ⟨m, h3⟩ := exists_pi_pow_smul_mem_of_vis l hb s'
    obtain ⟨x, y, z, e⟩ := exists_bezout_three_pow l (j + m + n)
    refine isoGen l l.π l.π' (star_pi' l) (j + m + n) _ x y z e a b (pow_add_smul_mem _ h1) ?_ s s' ?_
    · rw [add_right_comm]; exact pow_add_smul_mem _ h3
    · rw [add_assoc, add_comm]; exact nat_pow_add_smul_mem _ s'
  torC := fun c ⟨n, _, h⟩ => ⟨n, h⟩
end UnitaryShimuraModels.IgusaReduction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain
noncomputable section
namespace UnitaryShimuraModels.IgusaReduction
open AbS
theorem aut_id {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ} (X : AbS κ g) (L : X.A.Modules) (hL : Inv L)
    (va : Scheme.Modules.ClosedImmersionBySections L X.f) (χ : Hom X X) [hχ : IsIso (Hom.m χ)]
    (h : LocallyIsomorphicOnBase X (pb (Hom.m χ) L) L) (n : ℕ) (hn : 3 ≤ n) (hn' : (n : κ) ≠ 0)
    (fix : ∀ x : X.P κ, n • x = 0 → Hom.app χ _ x = x) : χ = Hom.id X := by
  haveI : IsProper X.f := X.bundle.proper
  let u : PolarisedAbelianScheme g (Scheme.Modules.geomFibreH0Finrank X.f L κ (RingHom.id κ)) 1 κ :=
    { A := X.A, f := X.f, L := X.L, comm := X.comm, bundle := X.bundle, dim_fibre := X.dim
      P := fun _ => X.L.one _
      P_torsion := fun _ => one_nsmul (0 : X.Pt (𝟙 _))
      P_indep := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
      P_span := fun k _ _ sk Q hQ => ⟨fun _ => 0, by
        have : Q = X.L.one _ := (one_nsmul (M := X.Pt _) Q).symm.trans hQ
        rw [this]
        simp [RelativeGroupLaw.finComb]
        rfl⟩
      pol := L, pol_isInvertible := hL, pol_veryAmple := va
      pol_finrank := fun k _ _ sk => Scheme.Modules.geomFibreH0Finrank_comp_eq X.f L hL κ k (RingHom.id κ) sk }
  have hh : ∀ {T : Scheme.{0}} (t : T ⟶ Sp κ) (x y : SchemeHomOver t X.f),
      NeronModelInfra.schemeHomOverComp (X.L.mul t x y) χ.1 =
        X.L.mul t (NeronModelInfra.schemeHomOverComp x χ.1) (NeronModelInfra.schemeHomOverComp y χ.1) :=
    fun t x y => (Hom.app χ t).map_add' x y
  obtain ⟨m, hm, ho⟩ := u.exists_schemeHomOverNpow_eq_schemeHomOverId_of_isIso_of_pullback_pol_iso_of_isAlgClosed
    χ.1 hχ hh h
  refine Subtype.ext (RelativeGroupLaw.eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_three_le
    κ X.f X.L X.comm X.bundle n hn hn' χ.1 hh m hm ho fun x hx => ?_)
  have e : 𝟙 _ ≫ 𝟙 (Sp κ) = spm (algebraMap κ κ) := by rw [Category.id_comp]; exact (Spec.map_id _).symm
  have h1 : n • (show X.Pt (𝟙 _) from x) = 0 := hx
  have := congrArg Subtype.val (fix (Pt.res X (𝟙 _) e x) (by rw [← map_nsmul]; exact (congrArg _ h1).trans (map_zero _)))
  exact Subtype.ext (by simpa using this)
variable {k : Type} [Field k] [NumberField k] {w : FinitePlace₂ k}
theorem lim (ϖ : Kw w) (hϖ : Valued.v ϖ < 1) (x : ℕ → Kw w) (h : ∀ n, Valued.v (x (n + 1) - x n) ≤ Valued.v (ϖ ^ n)) :
    ∃ L, ∀ n, Valued.v (L - x n) ≤ Valued.v (ϖ ^ n) := by
  have h1 : ∀ n m, Valued.v (x (n + m) - x n) ≤ Valued.v (ϖ ^ n) := fun n m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← sub_add_sub_cancel _ (x (n + m))]
      refine Valuation.map_add_le _ ((h _).trans ?_) ih
      rw [map_pow, map_pow]; exact pow_le_pow_right_of_le_one' hϖ.le (Nat.le_add_right _ _)
  have hc : CauchySeq x := cauchySeq_of_le_geometric ‖ϖ‖ 1 (Valued.toNormedField.norm_lt_one_iff.2 hϖ) fun n => by
    rw [dist_comm, dist_eq_norm, one_mul, ← norm_pow]; exact Valued.toNormedField.norm_le_iff.2 (h n)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun n => Valued.toNormedField.norm_le_iff.1 (le_of_tendsto (hL.sub_const (x n)).norm ?_)⟩
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact Valued.toNormedField.norm_le_iff.2 (h1 n m)
end UnitaryShimuraModels.IgusaReduction
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace UnitaryShimuraModels.IgusaReduction
open LocalAnnihilatorLattice
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) [NeZero D.N]
abbrev Mat (D : Dat k) (w : FinitePlace₂ k) := Matrix (Fin D.N) (Fin D.N) (Kw w)
def Low (Y : Mat D w) : Prop := ∀ i j, i ≠ 0 → Valued.v (Y i j) ≤ 1
structure SpecialisationActionData {P : Type} [AddCommGroup P] (act : D.O → P → P) (f : D.V →+ P) : Prop where
  lin : ∀ b y, f (b • y) = act b (f y)
  ker : ∀ y Y, l.Et y → (f (y + l.ι Y) = 0 ↔ y ∈ D.Λ ∧ Low Y)
omit [NeZero D.N] in
theorem et_mem {y : D.V} (h : y ∈ D.Λ) : l.Et y :=
  ⟨(1 : ℕ), etaleCentral_natCast l fun h => l.prime.one_lt.ne' (Nat.dvd_one.1 h), D.Λ.smul_mem _ h⟩
omit [NeZero D.N] in
theorem et_smul (b : D.O) {y : D.V} (h : l.Et y) : l.Et (b • y) := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, h1, by rw [← pow_one (c : D.O), zc, pow_one]; exact D.Λ.smul_mem _ h2⟩
omit [NeZero D.N] in
theorem et_add {y y' : D.V} (h : l.Et y) (h' : l.Et y') : l.Et (y + y') := by
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨c', h3, h4⟩ := h'
  exact ⟨c * c', etaleCentral_mul l h1 h3, ann_add (Ideal.mul_mem_right _ (Ann D y) h2) (Ideal.mul_mem_left (Ann D y') _ h4)⟩
omit [NeZero D.N] in
theorem visible_local_embedding (Y : Mat D w) : l.HasTrivialConjugateComponent (l.ι Y) := vis_of_pow_smul_mem l (wt_iota l Y)
omit [NeZero D.N] in
theorem exists_eventual_valuation_bound_entries (Y : Mat D w) : ∃ n : ℕ, ∀ m ≥ n, ∀ i j, Valued.v (Y i j) ≤ WithZero.exp (m : ℤ) := by
  have : ∀ ij : Fin D.N × Fin D.N, ∃ n : ℕ, Valued.v (Y ij.1 ij.2) ≤ WithZero.exp (n : ℤ) := fun ij => by
    rcases eq_or_ne (Valued.v (Y ij.1 ij.2)) 0 with h | h
    · exact ⟨0, by rw [h]; exact zero_le⟩
    · refine ⟨(WithZero.log (Valued.v (Y ij.1 ij.2))).toNat, ?_⟩
      conv_lhs => rw [← WithZero.exp_log h]
      exact WithZero.exp_le_exp.2 (Int.self_le_toNat _)
  choose n hn using this
  refine ⟨Finset.univ.sup n, fun m hm i j => (hn (i, j)).trans (WithZero.exp_le_exp.2 ?_)⟩
  exact_mod_cast (Finset.le_sup (f := n) (Finset.mem_univ (i, j))).trans hm
omit [NeZero D.N] in
theorem mul_le {Y Z : Mat D w} {i j : Fin D.N} {a b : WithZero (Multiplicative ℤ)} (h : ∀ t, Valued.v (Y i t) ≤ a)
    (h' : ∀ t, Valued.v (Z t j) ≤ b) : Valued.v ((Y * Z) i j) ≤ a * b := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun t _ => ?_
  rw [map_mul]; exact mul_le_mul' (h t) (h' t)
omit [NeZero D.N] in
theorem approx (Z : Mat D w) (hZ : IsIntegralMatrix₅ Z) (n : ℕ) : ∃ b : D.O, ∀ Y : Mat D w,
    (∀ i j, Valued.v (Y i j) ≤ WithZero.exp (n : ℤ)) → b • l.ι Y - l.ι (Y * Z) ∈ D.Λ := by
  obtain ⟨b, hb⟩ := l.ρ_surj n Z hZ
  refine ⟨b, fun Y hY => ?_⟩
  rw [← l.ι_lin, ← map_sub, ← mul_sub, l.ι_mem]
  intro i j
  refine (mul_le (hY i) (hb · j)).trans_eq ?_
  rw [← WithZero.exp_add]; simp
omit [NeZero D.N] in
theorem z_iota (z : D.Z) (Y : Mat D w) : (z : D.O) • l.ι Y = l.ι (integersToCompletion w (D.τ z) • Y) := by
  rw [← l.ι_lin, l.ρ_cen]; congr 1; ext i j; simp [mul_comm]
omit [NeZero D.N] in
theorem val_one {x : 𝓞 k} (h : x ∉ w.asIdeal) : Valued.v (integersToCompletion w x) = 1 := by
  show Valued.v (algebraMap k (Kw w) (algebraMap (𝓞 k) k x)) = 1
  have := (w.valuation_eq_one_iff_notMem (K := k)).2 h
  rwa [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at this
variable {l} {P : Type} [AddCommGroup P] {act : D.O → P → P} {f f' : D.V →+ P}
theorem SpecialisationActionData.lam (h : SpecialisationActionData l act f) {y : D.V} (hy : y ∈ D.Λ) : f y = 0 := by
  have := (h.ker y 0 (et_mem l hy)).2 ⟨hy, fun i j _ => by simp⟩
  simpa using this
theorem SpecialisationActionData.congr (h : SpecialisationActionData l act f) {y y' : D.V} (hy : y - y' ∈ D.Λ) : f y = f y' := by
  rw [← sub_eq_zero, ← map_sub, h.lam hy]
theorem SpecialisationActionData.low (h : SpecialisationActionData l act f) (Y : Mat D w) : f (l.ι Y) = 0 ↔ Low Y := by
  have := h.ker 0 Y (et_mem l (zero_mem _)); simpa using this
theorem SpecialisationActionData.et (h : SpecialisationActionData l act f) {y : D.V} (hy : l.Et y) (h0 : f y = 0) : y ∈ D.Λ :=
  ((h.ker y 0 hy).1 (by simpa using h0)).1
theorem rmul (h : SpecialisationActionData l act f) (h' : SpecialisationActionData l act f') {Y Y' Z : Mat D w} (e : f (l.ι Y') = f' (l.ι Y)) (hZ : IsIntegralMatrix₅ Z) :
    f (l.ι (Y' * Z)) = f' (l.ι (Y * Z)) := by
  obtain ⟨n, hn⟩ := exists_eventual_valuation_bound_entries Y
  obtain ⟨m, hm⟩ := exists_eventual_valuation_bound_entries Y'
  obtain ⟨b, hb⟩ := approx l Z hZ (n + m)
  rw [← h.congr (hb _ (hm _ (by omega))), ← h'.congr (hb _ (hn _ (by omega))), h.lin, h'.lin, e]
def Onto (l : Loc D w) (f f' : D.V →+ P) : Prop := ∀ y, l.HasTrivialConjugateComponent y → ∃ y', l.HasTrivialConjugateComponent y' ∧ f y' = f' y
theorem Onto.ex (h : SpecialisationActionData l act f) (o : Onto l f f') {y : D.V} (hy : l.HasTrivialConjugateComponent y) :
    ∃ e Y, l.Et e ∧ f (e + l.ι Y) = f' y := by
  obtain ⟨y', h1, h2⟩ := o y hy
  obtain ⟨e, Y, h3, h4⟩ := ((locAlg_holds k D w l).1 y').1 h1
  exact ⟨e, Y, h3, by rw [← h2, h.congr (y := y') (by rwa [← sub_sub])]⟩
theorem kill (h : SpecialisationActionData l act f) (h' : SpecialisationActionData l act f') {e y : D.V} {Y : Mat D w} (he : l.Et e)
    (e1 : f (e + l.ι Y) = f' y) (z : D.Z) (hz : (z : D.O) • y ∈ D.Λ) :
    (z : D.O) • e ∈ D.Λ ∧ Low (integersToCompletion w (D.τ z) • Y) := by
  rw [← h.ker _ _ (et_smul l _ he), ← z_iota, ← smul_add, h.lin, e1, ← h'.lin, h'.lam hz]
theorem exW (h : SpecialisationActionData l act f) (h' : SpecialisationActionData l act f') (o : Onto l f f') (Y : Mat D w) :
    ∃ Y', f (l.ι Y') = f' (l.ι Y) := by
  obtain ⟨e, Y', he, e1⟩ := o.ex h (visible_local_embedding l Y)
  obtain ⟨n, h1, h2⟩ := wt_iota l Y
  obtain ⟨Y'', h3⟩ := l.ι_range e ⟨n, pow_mem_Ann.1 (kill h h' he e1 _ (pow_mem_Ann.2 h1)).1,
    (prime_pow_mem_annihilator_iff l).1 (kill h h' he e1 _ ((prime_pow_mem_annihilator_iff l).2 h2)).1⟩
  have := et_iota l (Y := -Y'') he (by rwa [map_neg, ← sub_eq_add_neg])
  exact ⟨Y', by rw [← e1, map_add, h.lam this, zero_add]⟩
theorem exE (h : SpecialisationActionData l act f) (h' : SpecialisationActionData l act f') (o : Onto l f f') {y : D.V} (hy : l.Et y) :
    ∃ e, l.Et e ∧ f e = f' y := by
  obtain ⟨e, Y', he, e1⟩ := o.ex h (visible_of_etale l hy)
  obtain ⟨c, hc, h1⟩ := hy
  have := (kill h h' he e1 c h1).2
  have t : Low Y' := fun i j hi => by
    have := this i j hi
    rwa [Matrix.smul_apply, smul_eq_mul, map_mul, val_one hc.1, one_mul] at this
  exact ⟨e, he, by rw [← e1, map_add, (h.low Y').2 t, add_zero]⟩
theorem exH (h : SpecialisationActionData l act f) (h' : SpecialisationActionData l act f') (o : Onto l f f') :
    ∃ H : Mat D w, (∀ Y j, (H * Y) 0 j = Y 0 j) ∧ ∀ Y, f (l.ι (H * Y)) = f' (l.ι Y) := by
  set ϖ := integersToCompletion w (D.τ l.b₀)
  have hv : Valued.v ϖ = WithZero.exp (-1 : ℤ) := l.b₀_val
  have h0 : ϖ ≠ 0 := fun e => by rw [e, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
  have h1 : Valued.v ϖ < 1 := by rw [hv, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega)
  choose Y hY using fun n : ℕ => exW h h' o ((ϖ ^ n)⁻¹ • 1)
  have st : ∀ n, Low (ϖ • Y (n + 1) - Y n) := fun n => by
    have := rmul h h' (hY (n + 1)) (Z := ϖ • 1) fun i j => by
      rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp [h1.le]
    rw [mul_smul_comm, mul_one, mul_smul_comm, mul_one, smul_smul, pow_succ', mul_inv, ← mul_assoc,
      mul_inv_cancel₀ h0, one_mul, ← hY n] at this
    rw [← h.low, map_sub, map_sub, this, sub_self]
  have : ∀ i j, i ≠ 0 → ∃ L, ∀ n, Valued.v (L - ϖ ^ n * Y n i j) ≤ Valued.v (ϖ ^ n) := fun i j hi =>
    lim ϖ h1 _ fun n => by
      rw [pow_succ, mul_assoc, ← mul_sub, map_mul]
      exact mul_le_of_le_one_right' (st n i j hi)
  choose! L hL using this
  refine ⟨Matrix.of fun i j => if i = 0 then (1 : Mat D w) 0 j else L i j, fun Z j => ?_, fun Z => ?_⟩
  · conv_rhs => rw [← one_mul Z]
    simp [Matrix.mul_apply]
  · obtain ⟨n, hn⟩ := exists_eventual_valuation_bound_entries Z
    have hp : Valued.v (ϖ ^ n) = WithZero.exp (-n : ℤ) := by rw [map_pow, hv, ← WithZero.exp_nsmul]; simp
    have := rmul h h' (hY n) (Z := ϖ ^ n • Z) fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, hp]
      refine (mul_le_mul' le_rfl (hn n le_rfl i j)).trans_eq ?_
      rw [← WithZero.exp_add]; simp
    rw [smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero _ h0), one_smul, one_mul] at this
    rw [← this, ← sub_eq_zero, ← map_sub, ← map_sub, h.low, mul_smul_comm, ← smul_mul_assoc, ← sub_mul]
    intro i j hi
    refine (mul_le (a := WithZero.exp (-n : ℤ)) (fun t => ?_) (hn n le_rfl · j)).trans_eq ?_
    · rw [← hp]; simpa [hi] using hL i t hi n
    · rw [← WithZero.exp_add]; simp
theorem low_int {H Y : Mat D w} (h0 : ∀ Y j, (H * Y) 0 j = Y 0 j) (hl : Low (H * Y) ↔ Low Y) :
    IsIntegralMatrix₅ (H * Y) ↔ IsIntegralMatrix₅ Y := by
  constructor <;> intro hi i j <;> by_cases e : i = 0
  · rw [e, ← h0 Y j]; exact hi _ _
  · exact hl.1 (fun i j _ => hi i j) i j e
  · rw [e, h0]; exact hi _ _
  · exact hl.2 (fun i j _ => hi i j) i j e
theorem exAut (h : SpecialisationActionData l act f) (h' : SpecialisationActionData l act f') (o : Onto l f f') (o' : Onto l f' f) :
    ∃ α : Aut D, Ok (dec l) α ∧ ∀ y y', l.HasTrivialConjugateComponent y → α (D.Λ.mkQ y) = D.Λ.mkQ y' → f y' = f' y := by
  obtain ⟨H, H0, H1⟩ := exH h h' o
  have Hi : ∀ Y, l.ι (H * Y) ∈ D.Λ ↔ l.ι Y ∈ D.Λ := fun Y => by
    rw [l.ι_mem, l.ι_mem]; exact low_int H0 (by rw [← h.low, ← h'.low, H1])
  let Γ : Submodule D.O (D.V × D.V) :=
    { carrier := {x | ∃ e e' Y, ∃ c ∈ (dec l).C, l.Et e ∧ l.Et e' ∧ f e' = f' e ∧
        x = (e + l.ι Y + c, e' + l.ι (H * Y) + c)}
      zero_mem' := ⟨0, 0, 0, 0, zero_mem _, et_mem l (zero_mem _), et_mem l (zero_mem _), by simp,
        Prod.ext (by simp) (by simp)⟩
      add_mem' := by
        rintro _ _ ⟨e, e', Y, c, hc, h1, h2, h3, rfl⟩ ⟨d, d', Z, c', hc', g1, g2, g3, rfl⟩
        refine ⟨e + d, e' + d', Y + Z, c + c', add_mem hc hc', et_add l h1 g1, et_add l h2 g2,
          by rw [map_add, map_add, h3, g3], ?_⟩
        simp only [Prod.mk_add_mk, Prod.mk.injEq, mul_add, map_add]; constructor <;> abel
      smul_mem' := by
        rintro b _ ⟨e, e', Y, c, hc, h1, h2, h3, rfl⟩
        refine ⟨b • e, b • e', Y * (l.ρ b).unop, b • c, Submodule.smul_mem _ b hc, et_smul l b h1, et_smul l b h2,
          by rw [h.lin, h'.lin, h3], ?_⟩
        rw [← mul_assoc, l.ι_lin, l.ι_lin]; simp }
  have vc : ∀ {e c} (Y : Mat D w), l.Et e → c ∈ (dec l).C → (l.HasTrivialConjugateComponent (e + l.ι Y + c) ↔ c ∈ D.Λ) := fun Y he hc =>
    ⟨fun hv => (dec l).inf _ (by
      have := (dec l).A.sub_mem hv (visible_add l (visible_of_etale l he) (visible_local_embedding l Y)); simpa using this) hc,
    fun hc => visible_add l (visible_add l (visible_of_etale l he) (visible_local_embedding l Y)) (visible_of_mem_lattice l hc)⟩
  have zz : ∀ {e c} (Y : Mat D w), l.Et e → c ∈ (dec l).C → 0 = e + l.ι Y + c →
      e ∈ D.Λ ∧ l.ι Y ∈ D.Λ ∧ c ∈ D.Λ := fun {e c} Y he hc h0 => by
    have h1 := (vc Y he hc).1 (h0 ▸ visible_of_mem_lattice l (zero_mem _))
    have h2 : e + l.ι Y ∈ D.Λ := by rw [eq_neg_of_add_eq_zero_left h0.symm]; exact neg_mem h1
    have h3 := et_iota l he h2
    exact ⟨h3, by simpa using sub_mem h2 h3, h1⟩
  refine Exists.elim (mkEquiv Γ (fun z => ⟨?_, fun hz => ?_⟩) (fun z => ⟨?_, fun hz => ?_⟩) (fun y => ?_)
    (fun y => ?_)) fun α hα => ?_
  rotate_right
  · refine ⟨α, ⟨fun a a' e => ?_, fun c hc => (hα _ _).2 ⟨0, 0, 0, c, hc, et_mem l (zero_mem _),
      et_mem l (zero_mem _), by simp, by simp⟩⟩, fun y y' hy e => ?_⟩
    · obtain ⟨e, e', Y, c, hc, h1, h2, h3, h4⟩ := (hα _ _).1 e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      exact (vc Y h1 hc).trans (vc _ h2 hc).symm
    · obtain ⟨e, e', Y, c, hc, h1, h2, h3, h4⟩ := (hα _ _).1 e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      have := (vc Y h1 hc).1 hy
      simp only [map_add, h3, H1, h.lam this, h'.lam this]
  · rintro ⟨e, e', Y, c, hc, h1, h2, h3, h4⟩
    obtain ⟨h5, rfl⟩ := Prod.mk.inj h4
    obtain ⟨t1, t2, t3⟩ := zz Y h1 hc h5
    exact add_mem (add_mem (h.et h2 (h3.trans (h'.lam t1))) ((Hi Y).2 t2)) t3
  · exact ⟨0, z, 0, 0, zero_mem _, et_mem l (zero_mem _), et_mem l hz, by simp [h.lam hz], by simp⟩
  · rintro ⟨e, e', Y, c, hc, h1, h2, h3, h4⟩
    obtain ⟨rfl, h5⟩ := Prod.mk.inj h4
    obtain ⟨t1, t2, t3⟩ := zz _ h2 hc h5
    exact add_mem (add_mem (h'.et h1 (h3.symm.trans (h.lam t1))) ((Hi Y).1 t2)) t3
  · exact ⟨z, 0, 0, 0, zero_mem _, et_mem l hz, et_mem l (zero_mem _), by simp [h'.lam hz], by simp⟩
  · obtain ⟨a, ha, c, hc, rfl⟩ := (dec l).sum y
    obtain ⟨e, Y, h3, h4⟩ := ((locAlg_holds k D w l).1 a).1 ha
    have h5 := et_add l h3 (et_mem l h4)
    obtain ⟨e', h6, h7⟩ := exE h h' o h5
    exact ⟨_, _, e', Y, c, hc, h5, h6, h7, Prod.ext (by simp only []; abel) rfl⟩
  · obtain ⟨a, ha, c, hc, rfl⟩ := (dec l).sum y
    obtain ⟨e, Y, h3, h4⟩ := ((locAlg_holds k D w l).1 a).1 ha
    obtain ⟨Z, hZ⟩ := exW h' h o' Y
    let Z' : Mat D w := Matrix.of fun i j => if i = 0 then Y i j else Z i j
    have t1 : f' (l.ι Z') = f' (l.ι Z) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub, h'.low]; intro i j hi; simp [Z', hi]
    have t2 : l.ι (Y - H * Z') ∈ D.Λ := by
      rw [l.ι_mem]
      intro i j
      by_cases e : i = 0
      · rw [e, Matrix.sub_apply, H0]; simp [Z']
      · exact (h.low _).1 (by rw [map_sub, map_sub, H1, t1, hZ, sub_self]) i j e
    have h5 := et_add l (et_add l h3 (et_mem l h4)) (et_mem l t2)
    obtain ⟨e', h6, h7⟩ := exE h' h o' h5
    exact ⟨_, e', _, Z', c, hc, h6, h5, h7.symm, Prod.ext rfl (by simp only [map_sub]; abel)⟩
end UnitaryShimuraModels.IgusaReduction
end
end
