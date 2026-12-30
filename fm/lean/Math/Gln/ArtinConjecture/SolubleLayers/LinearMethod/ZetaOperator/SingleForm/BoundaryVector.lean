import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.BoundaryVector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.IntegralClass
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Sequences
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.SingleFormEigenvalue
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ Under auxiliaryObject₂)
open C.Rec (Pole)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]

open Classical in
theorem nebentypusIndicator_subgroup_eq {G : Type} [Group G] (J : Subgroup G) (g) : nebentypusIndicator (R := ℂ_[p]) J 1 g = if g ∈ J then 1 else 0 := by
  split_ifs with h
  · exact (Subtype.val_injective.extend_apply _ _ (⟨g, h⟩ : J)).trans (by simp)
  · exact Function.extend_apply' _ _ _ fun ⟨a, e⟩ => h (e ▸ a.2)

theorem isCc_sum {G I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Φ : G → ℂ_[p]} (h : IsCc Φ) (T : Finset I) (c : I → ℂ_[p]) (g : I → G) :
    IsCc fun x => ∑ i ∈ T, c i • Φ (g i * x) := by
  have := Finset.sum_induction (s := T) (fun z x => c z • Φ (g z * x * 1)) (IsCc (G := G) (R := ℂ_[p]))
    (by exact fun _ _ a b => ⟨a.1.add b.1, a.2.add b.2⟩) (by exact ⟨.const _, .zero⟩) fun z _ => by
      have k := ZetaEigenvalues.cc_tr h (g z) 1
      exact ⟨k.1.comp (c z • ·), k.2.comp_left (smul_zero (c z))⟩
  simpa only [Finset.sum_fn, mul_one] using this

section
variable {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {F : Model 𝔈 𝒦} {𝒱 : Weight N} {s : Bool} {Φ : GL (Fin N) 𝒦 → ℂ_[p]} {ν χ : Chars 𝒦ˣ ℂ_[p]}

theorem isCc_spread (h : IsCc Φ) (w : 𝒦ˣ →₀ ℂ_[p]) : IsCc (spread w Φ) := isCc_sum h w.support w fun z => GeneralLinearGroup.scalar _ z⁻¹

theorem boundaryVector_spread_single (pos : F.PosOn s 𝒱 χ) (w : 𝒦ˣ →₀ ℂ_[p]) (a b α) :
    Vec.tf F 𝒱 s χ (spread w fun x => Matrix.single b a (Φ x)) α = F.t s 𝒱 χ (spread w Φ) α a b := by
  have e u v : F.tM s 𝒱 χ (fun k => spread w (fun x => Matrix.single b a (Φ x)) k v u) u v =
      if b = v ∧ a = u then F.tM s 𝒱 χ (spread w Φ) u v else 0 := by
    simp only [spread, Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply]
    split_ifs
    · rfl
    · simp only [smul_zero, Finset.sum_const_zero]
      exact pos.tM_finset_sum (∅ : Finset Unit) (Φ := 0) (by simp) u v
  simp only [Vec.tf, e, ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]; rfl

variable (F 𝒱 s Φ) in
theorem t_twist (hν : IsLocallyConstant ν) (alg : IsAlg (ν * χ)) (w : 𝒦ˣ →₀ ℂ_[p]) : ∃ w', (∀ ϰ, mass N w' (ϰ * ν ^ N) = mass N w ϰ) ∧
    F.t s 𝒱 (ν * χ) (spread w fun x : GL (Fin N) 𝒦 => (ν x.det).val * Φ x) = F.t s 𝒱 χ (spread w' Φ) := by
  have i := isAlg_of_smooth (χ := ν⁻¹) (hν.comp (·⁻¹))
  have e := (i.1.mul alg).2
  rw [i.2, zero_add, inv_mul_cancel_left] at e
  refine ⟨.onFinset w.support (fun z => w z / (ν z).val ^ N) (by simp), fun ϰ => ?_, ?_⟩
  · rw [mass, Finsupp.onFinset_sum _ (by simp)]
    refine Finset.sum_congr rfl fun z _ => congrArg (· * _) ?_
    simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val]
    field_simp
  have key (g : GL (Fin N) 𝒦) : spread w (fun x : GL (Fin N) 𝒦 => (ν x.det).val * Φ x) g / sm (ν * χ) g.det =
      spread (.onFinset w.support (fun z => w z / (ν z).val ^ N) (by simp)) Φ g / sm χ g.det := by
    rw [sm, ← e, mul_div_assoc, ContinuousMonoidHom.mul_apply, Units.val_mul, ← div_div, spread, spread, Finsupp.onFinset_sum _ (by simp), Finsupp.sum]
    refine congrArg (· / _) ((Finset.sum_div ..).trans (Finset.sum_congr rfl fun z _ => ?_))
    rw [map_mul, GeneralLinearGroup.det_scalar]
    simp
    field_simp
  unfold Model.t Model.tM
  simp only [key, e]

end

variable {𝒱 : Weight N}

def IsLat (M : (Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p])ˣ) : Prop := ∀ g : ∀ v, GL (Fin N) (𝒦 v), (∀ v, g v ∈ Vec.cpt (𝒦 v) N) →
  ∀ i j, (M.val * ZetaOperatorExistence.sigmaTensorMatrix (fun v => 𝒱.loc (1 : (𝒦 v)ˣ →ₜ* ℂ_[p]ˣ) (g v)) * M⁻¹.val) i j ∈ Witt p

variable (𝒦 𝒱) in
theorem exists_isLat : ∃ M, IsLat (𝒦 := 𝒦) (𝒱 := 𝒱) M := by
  choose T h using fun v => exists_lattice (𝒦 v) 𝒱
  have one : ZetaOperatorExistence.sigmaTensorMatrix (fun v => (1 : 𝒱.End (𝒦 v) ℂ_[p])) = 1 := by
    ext; simp [ZetaOperatorExistence.sigmaTensorMatrix, Matrix.one_apply, Finset.prod_boole, funext_iff, Sigma.forall]
  refine ⟨⟨ZetaOperatorExistence.sigmaTensorMatrix fun v => (T v).val, ZetaOperatorExistence.sigmaTensorMatrix fun v => (T v)⁻¹.val, by simp only [ZetaOperatorExistence.sigmaTensorMatrix_mul, Units.mul_inv, one],
    by simp only [ZetaOperatorExistence.sigmaTensorMatrix_mul, Units.inv_mul, one]⟩, fun g m i j => ?_⟩
  simp only [Units.inv_mk, ZetaOperatorExistence.sigmaTensorMatrix_mul]
  exact prod_mem fun v _ => h v _ (m v) _ _

theorem exists_expand (M M' : Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p]) (j : (AllEmbeddings 𝒦 → 𝒱.d) × (AllEmbeddings 𝒦 → 𝒱.d)) :
    ∃ x : (∀ v, (Emb p (𝒦 v) → 𝒱.d) × (Emb p (𝒦 v) → 𝒱.d)) → ℂ_[p], ∀ Y : ∀ v, 𝒱.End (𝒦 v) ℂ_[p],
      ∑ i, x i * ∏ v, Y v (i v).1 (i v).2 = (M * ZetaOperatorExistence.sigmaTensorMatrix Y * M') j.1 j.2 := by
  let e : (∀ v, (Emb p (𝒦 v) → 𝒱.d) × (Emb p (𝒦 v) → 𝒱.d)) ≃ (AllEmbeddings 𝒦 → 𝒱.d) × (AllEmbeddings 𝒦 → 𝒱.d) :=
    ⟨fun i => (fun σ => (i σ.1).2 σ.2, fun σ => (i σ.1).1 σ.2), fun a v => (fun σ => a.2 ⟨v, σ⟩, fun σ => a.1 ⟨v, σ⟩), fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun i => M j.1 (e i).2 * M' (e i).1 j.2, fun Y => ?_⟩
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun i => mul_right_comm ..

theorem lc {B : Base p} {L : LimitField p} {ψ : Fam.Ch L} (h : IsOfFinOrder ψ) (v : B.PrimesAboveP L) : IsLocallyConstant (B.comp v.emb ψ) :=
  .desc _ Units.val (Fam.LimitFieldTwists.lc ((MonoidHom.mk' (B.comp v.emb) fun _ _ => rfl).isOfFinOrder h)) Units.val_injective

theorem exists_vector {B : Base p} [Fam.IsIso B] (𝔰 : Fam.Source B) {W : Basic} (hW : 0 < W.κ) {L : LimitField p} [B.Over L.toSubgroup]
    (S : Set (Place p)) [Fact (IsLevel L.toSubgroup S)] (s : Bool) {ν : Fam.Ch L} (fix : Fam.IsFix ν) (O : ∀ v : B.PrimesAboveP L, OpenSubgroup v.Kˣ) (C : Fam.Coef p)
    (hν : ∀ g, (ν g : ℂ_[p]) ∈ C.Br) {J : ∀ v : B.PrimesAboveP L, Subgroup (GL (Fin W.N) v.K)} (cc : ∀ v, IsCc (nebentypusIndicator (R := ℂ_[p]) (J v) 1))
    (le : ∀ v, ∀ g ∈ J v, g ∈ Vec.cpt v.K W.N) {M} (lat : IsLat (𝒦 := fun v : B.PrimesAboveP L => v.K) (𝒱 := 𝔰.𝒱 W) M) :
    ∃ (c : ℕ) (a : _ × _ → Pole p (Idx (fun v : B.PrimesAboveP L => 𝔰.F v.K) W.N) → (Fam.edge B L S).𝔸 C.Br), (∀ j, Bdry.Null c (a j)) ∧
      (Fam.edge B L S).Far fun n δ => ∀ (z : Roots p ℂ_[p]) χ, (Fam.edge B L S).θ z n * δ = χ →
        (∀ v : B.PrimesAboveP L, (𝔰.F v.K).PosOn s (𝔰.𝒱 W) (B.comp v.emb (Fam.tw ν χ))) → ∃ w : ∀ v : B.PrimesAboveP L, v.Kˣ →₀ ℂ_[p],
          (∀ (v : B.PrimesAboveP L) (ϰ : Chars v.Kˣ ℂ_[p]), (∀ u ∈ O v, ϰ u = 1) → mass W.N (w v) (ϰ * B.comp v.emb ν ^ W.N) = ((𝔰.values W).u v.K s ϰ n (B.comp v.emb (Fam.tw ν χ)))⁻¹) ∧
          ∀ j α, (Fam.edge B L S).val C.Br.subtype (a j α) χ = (M.val * Op.tprod (F := fun v : B.PrimesAboveP L => 𝔰.F v.K)
            (fun v => (𝔰.F v.K).t s (𝔰.𝒱 W) (B.comp v.emb (χ.comp (toCl _ S))) (spread (w v) (nebentypusIndicator (J v) 1))) α * M⁻¹.val) j.1 j.2 := by
  choose x hx using exists_expand M.val M⁻¹.val
  obtain ⟨c, a, null, far⟩ := exists_boundary 𝔰 W hW S s fix C hν O
    (I := fun v => (Emb p v.K → (𝔰.𝒱 W).d) × (Emb p v.K → (𝔰.𝒱 W).d))
    (fun v i g => Matrix.single i.2 i.1 ((B.comp v.emb ν g.det).val * nebentypusIndicator (J v) 1 g))
    (fun v i => ⟨⟨((((lc fix.fin v).comp Units.val).comp_continuous GeneralLinearGroup.continuous_det).mul (cc v).1).comp (Matrix.single i.2 i.1),
      (cc v).2.mono fun g => mt fun e => by simp [e]⟩, fun g h => le v g (not_not.1 fun n => h (by simp [nebentypusIndicator_subgroup_eq, n]))⟩) x fun j g => by
      simp only [Vec.coef, trace_single_mul, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm (x j _), ← Finset.mul_sum]
      by_cases! h : ∀ v, g v ∈ J v
      · rw [hx j fun v => (𝔰.𝒱 W).loc (1 : v.Kˣ →ₜ* ℂ_[p]ˣ) (g v)⁻¹]
        exact mul_mem (mul_mem (prod_mem fun v _ => hν _) (prod_mem fun v _ => by simp [nebentypusIndicator_subgroup_eq, h v]))
          (witt_le C (lat _ (fun v => le v _ (inv_mem (h v))) _ _))
      · obtain ⟨v, h⟩ := h
        rw [Finset.prod_eq_zero (f := fun v => nebentypusIndicator (R := ℂ_[p]) (J v) 1 (g v)) (Finset.mem_univ v) (by simp [nebentypusIndicator_subgroup_eq, h]), mul_zero, zero_mul]
        exact zero_mem _
  refine ⟨c, a, null, far.mono fun n δ _ h z χ e pos => ?_⟩
  replace h := h z
  simp only [e] at h
  obtain ⟨w, m, val⟩ := h pos
  choose w' m' tw using fun v : B.PrimesAboveP L => t_twist (𝔰.F v.K) (𝔰.𝒱 W) s (nebentypusIndicator (J v) 1) (χ := B.comp v.emb (χ.comp (toCl _ S))) (lc fix.fin v) (pos v).isAlg (w v)
  refine ⟨w', fun v ϰ o => (m' v _).trans (eq_inv_of_mul_eq_one_left (m v ϰ o)), fun j α => ?_⟩
  simp only [← tw, val, boundaryVector_spread_single (pos _)]
  exact hx j _

end ArtinSoluble.L.Op.SingleFormEigenvalue
