import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.ProjectiveHypersurfaces
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.ArithmeticFrobenius
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HodgeBundleAmple
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SpecializationData
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.G
def FermatCohomologyData.L {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {m M : ℕ} [NeZero m] (p : FermatCohomologyData l j m M) (a : Fin (M + 1) → ZMod m) :
    Submodule (Ql l) (Ql l ⊗[ℚ_[l]] p.V) where
  carrier := {v | ∀ ξ, LinearMap.baseChange (Ql l) (p.ρ ξ) v = (chi j a ξ)⁻¹ • v}
  add_mem' := fun {x y} hx hy ξ => by rw [map_add, hx, hy, smul_add]
  zero_mem' := fun ξ => by simp
  smul_mem' := fun c x hx ξ => by rw [map_smul, hx, smul_comm]

namespace T
def JacobiCharacterEigenvalues : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l)
  (pk : ∀ (m M : ℕ) [NeZero m], ¬ l ∣ m → 1 ≤ M → FermatCohomologyData l j m M), ∃ J : DworkFamily.Jac l j,
  ∀ (m M : ℕ) [NeZero m] (hl : ¬ l ∣ m) (hM : 1 ≤ M) (a : Fin (M + 1) → ZMod m), (∀ i, a i ≠ 0) → ∑ i, a i = 0 →
    ∀ g ∈ Gal (cyc m), ∀ v ∈ (pk m M hl hM).L a, LinearMap.baseChange (Ql l) ((pk m M hl hM).gal g) v =
      ((J.th m (M + 1) a g : Ol l) : Ql l) • v
def WeightedAffineCountEqJacobiCount : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (m M : ℕ) [NeZero m] (a : Fin (M + 1) → ZMod m)
  (P : Ideal Zb) (Q : ℕ) (η : (Fin (M + 1) → rootsOfUnity m Qb) → Fin (M + 1) → Zb), P.IsMaximal → (m : Zb) ∉ P →
  1 < Q → (∀ ξ i, ((η ξ i : Zb) : Qb) * ((ξ i : Qbˣ) : Qb) = 1) →
  ∑ ξ, chi j a ξ * ((Nat.card {x : Fin (M + 1) → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
      ∀ i, x i ^ Q = Ideal.Quotient.mk P (η ξ i) * x i} : Ql l) / ((Q : Ql l) - 1)) =
    (m : Ql l) ^ (M + 1) * j (DworkFamily.fermatJacobiTwistedCount m (M + 1) a P Q)
end T
end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkFrobeniusTraces
open DworkFibreRepresentation DworkFibreLabels BaseFieldRootsOfUnity

variable {M : ℕ} {P : Ideal Zb}

def et (M : ℕ) (ξ : Fin (M + 1) → Qb) (k : Fin (M + 1)) : Zb :=
  if h : (ξ k)⁻¹ ^ (M + 1) = 1 then (lift_root (Nat.succ_pos M) h).choose else 0

theorem et_spec {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) (k : Fin (M + 1)) :
    ((et M ξ k : Zb) : Qb) = (ξ k)⁻¹ ∧ et M ξ k ^ (M + 1) = 1 := by
  have hz : (ξ k)⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, h.1 k, inv_one]
  unfold et
  rw [dif_pos hz]
  exact (lift_root (Nat.succ_pos M) hz).choose_spec

def inverseRootReduction (P : Ideal Zb) (ξ : Fin (M + 1) → Qb) : Fin (M + 1) → Zb ⧸ P :=
  fun k => Ideal.Quotient.mk P (et M ξ k)

def Hbu (M : ℕ) (P : Ideal Zb) : Set (Fin (M + 1) → Zb ⧸ P) := {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1}

theorem eq_one_of_coe_eq_one {w : Zb} (h : (w : Qb) = 1) : w = 1 :=
  NumberField.RingOfIntegers.ext (by simpa using h)

theorem prim_res [P.IsMaximal] (hN : ((M + 1 : ℕ) : Zb) ∉ P) :
    ∃ w : Zb, w ^ (M + 1) = 1 ∧ IsPrimitiveRoot (Ideal.Quotient.mk P w) (M + 1) := by
  obtain ⟨ζ, hζ⟩ := prim M
  obtain ⟨w, rfl, hw⟩ := lift_root (Nat.succ_pos M) hζ.pow_eq_one
  refine ⟨w, hw, ⟨by rw [← map_pow, hw, map_one], fun a ha => ?_⟩⟩
  have h1 : (w ^ a) ^ (M + 1) = 1 := by rw [pow_right_comm, hw, one_pow]
  have h2 : w ^ a - 1 ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ha, map_one, sub_self]
  have h3 := root_eq_one hN h1 h2
  refine hζ.dvd_of_pow_eq_one a ?_
  have := congrArg (fun x : Zb => (x : Qb)) h3
  simpa using this

theorem reduction_mem_diagonalGroup [P.IsMaximal] {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) : inverseRootReduction P ξ ∈ Hbu M P := by
  refine ⟨fun k => ?_, ?_⟩
  · change Ideal.Quotient.mk P (et M ξ k) ^ (M + 1) = 1
    rw [← map_pow, (et_spec h k).2, map_one]
  · change ∏ k, Ideal.Quotient.mk P (et M ξ k) = 1
    rw [← map_prod]
    have : ∏ k, et M ξ k = 1 := by
      apply eq_one_of_coe_eq_one
      have e : ((∏ k, et M ξ k : Zb) : Qb) = ∏ k, ((et M ξ k : Zb) : Qb) := by
        change algebraMap Zb Qb _ = ∏ k, algebraMap Zb Qb _
        rw [map_prod]
      rw [e, Finset.prod_congr rfl fun k _ => (et_spec h k).1, Finset.prod_inv_distrib, h.2, inv_one]
    rw [this, map_one]

theorem reduction_diagonalGroup_injOn [P.IsMaximal] (hN : ((M + 1 : ℕ) : Zb) ∉ P) : Set.InjOn (inverseRootReduction (M := M) P) (DiagonalProductOneGroup M) := by
  intro ξ h ξ' h' e
  funext k
  have e1 : et M ξ k - et M ξ' k ∈ P := Ideal.Quotient.eq.1 (congrFun e k)
  have e2 := root_inj (Nat.succ_pos M) hN (et_spec h k).2 (et_spec h' k).2 e1
  have e3 := (et_spec h k).1
  rw [e2, (et_spec h' k).1] at e3
  exact (inv_injective e3).symm

theorem reduction_diagonalGroup_surjOn [P.IsMaximal] (hN : ((M + 1 : ℕ) : Zb) ∉ P) : Set.SurjOn (inverseRootReduction (M := M) P) (DiagonalProductOneGroup M) (Hbu M P) := by
  intro y hy
  obtain ⟨w, hw, hp⟩ := prim_res (M := M) (P := P) hN
  have hi : ∀ k, ∃ i, Ideal.Quotient.mk P (w ^ i) = y k := fun k => by
    obtain ⟨i, -, e⟩ := hp.eq_pow_of_pow_eq_one (hy.1 k)
    exact ⟨i, by rw [map_pow, e]⟩
  choose i hi using hi
  have hz : ∀ k, (w ^ i k) ^ (M + 1) = 1 := fun k => by rw [pow_right_comm, hw, one_pow]
  have hpr : ∏ k, w ^ i k = 1 := by
    refine root_eq_one hN ?_ ?_
    · rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun k _ => hz k
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_prod, map_one,
        Finset.prod_congr rfl fun k _ => hi k, hy.2, sub_self]
  have hc : ∀ a : Zb, (a : Qb) ^ (M + 1) = 1 ↔ a ^ (M + 1) = 1 := fun a => by
    constructor
    · intro e
      refine NumberField.RingOfIntegers.ext ?_
      change algebraMap Zb Qb _ = algebraMap Zb Qb _
      rw [map_pow, map_one]; exact e
    · intro e
      have := congrArg (algebraMap Zb Qb) e
      rwa [map_pow, map_one] at this
  have hm : (fun k => (((w ^ i k : Zb) : Qb))⁻¹) ∈ DiagonalProductOneGroup M := by
    refine ⟨fun k => ?_, ?_⟩
    · rw [inv_pow, (hc _).2 (hz k), inv_one]
    · rw [Finset.prod_inv_distrib]
      have e : ∏ k, ((w ^ i k : Zb) : Qb) = ((∏ k, w ^ i k : Zb) : Qb) := by
        change ∏ k, algebraMap Zb Qb _ = algebraMap Zb Qb _
        rw [map_prod]
      rw [e, hpr]; simp
  refine ⟨_, hm, ?_⟩
  funext k
  have e1 := (et_spec hm k).1
  have e2 : et M (fun k => (((w ^ i k : Zb) : Qb))⁻¹) k = w ^ i k := by
    refine NumberField.RingOfIntegers.ext ?_
    rw [e1, inv_inv]
  change Ideal.Quotient.mk P (et M _ k) = y k
  rw [e2, hi k]

theorem reduction_diagonalGroup_bijOn [P.IsMaximal] (hN : ((M + 1 : ℕ) : Zb) ∉ P) : Set.BijOn (inverseRootReduction (M := M) P) (DiagonalProductOneGroup M) (Hbu M P) :=
  ⟨fun _ h => reduction_mem_diagonalGroup h, reduction_diagonalGroup_injOn hN, reduction_diagonalGroup_surjOn hN⟩

theorem teichmuller_reduction_eq_inv [P.IsMaximal] (hN : ((M + 1 : ℕ) : Zb) ∉ P) {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M)
    (k : Fin (M + 1)) : DworkFamily.tch (M + 1) P (inverseRootReduction P ξ k) = (ξ k)⁻¹ := by
  have hx : ∃ z : Zb, z ^ (M + 1) = 1 ∧ Ideal.Quotient.mk P z = inverseRootReduction P ξ k := ⟨_, (et_spec h k).2, rfl⟩
  unfold DworkFamily.tch
  rw [dif_pos hx]
  have e := root_inj (Nat.succ_pos M) hN hx.choose_spec.1 (et_spec h k).2
    (Ideal.Quotient.eq.1 hx.choose_spec.2)
  rw [e, (et_spec h k).1]

variable (l : ℕ) [Fact l.Prime]

theorem cnt_eq [P.IsMaximal] (hN : ((M + 1 : ℕ) : Zb) ∉ P) (j : Qb →+* Ql l) (n u : ℕ) (cb τb : Zb ⧸ P) (Q : ℕ) :
    j (DworkFamily.cnt (M + 1) n u P cb τb Q) = ((Nat.card (DiagonalProductOneGroup M) : Ql l) * ((Q : Ql l) - 1))⁻¹ *
      ∑ ξ ∈ DiagonalProductOneFinset M, diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ *
        (Nat.card {x : Fin (M + 1) → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.dw (M + 1) cb τb x = 0 ∧
          ∀ i, x i ^ Q = Ideal.Quotient.mk P (et M ξ i) * x i} : Ql l) := by
  have hb := reduction_diagonalGroup_bijOn (M := M) hN
  have e1 : Nat.card (Hbu M P) = Nat.card (DiagonalProductOneGroup M) := (Nat.card_congr (hb.equiv _)).symm
  have e2 : ∀ F : (Fin (M + 1) → Zb ⧸ P) → Qb, (∑ᶠ (y) (_ : y ∈ Hbu M P), F y) = ∑ ξ ∈ DiagonalProductOneFinset M, F (inverseRootReduction P ξ) := by
    intro F
    rw [← finsum_mem_eq_of_bijOn (f := fun ξ => F (inverseRootReduction P ξ)) (inverseRootReduction P) hb (fun _ _ => rfl),
      finsum_mem_eq_finite_toFinset_sum _ (diagonalProductOneGroup_finite M)]
    rfl
  change j (((Nat.card (Hbu M P) : Qb) * ((Q : Qb) - 1))⁻¹ * ∑ᶠ (y) (_ : y ∈ Hbu M P), _) = _
  rw [e1, e2, map_mul, map_inv₀, map_mul, map_sub, map_natCast, map_natCast, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  have h := mem_HF.1 hξ
  rw [map_mul, map_natCast, map_inv₀, map_prod, ← Finset.prod_inv_distrib, diagonalCharacterValue]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [teichmuller_reduction_eq_inv hN h, map_pow, map_inv₀, inv_pow, inv_inv]

end DworkFrobeniusTraces
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatDiagonalActionJacobiCount

structure FermatVarietyData (m M : ℕ) [NeZero m] where
  X₀ : Scheme.{0}
  i₀ : X₀ ⟶ Proj (HomogeneousGrading₂ ℤ M)
  h₀ : Hyp M (fermatDiagonalForm M m (fun _ => (1 : ℤ))) i₀
  mQ : HypersurfaceBaseChange i₀ (Int.castRingHom Qb)
  hQ : Hyp M (fermatDiagonalForm M m (fun _ => (1 : Qb))) mQ.i₂
  h : (Fin (M + 1) → rootsOfUnity m Qb) →
    (UnitarySimilitudeShimura.bc (i₀ ≫ ProjSpace.π ℤ M) (Int.castRingHom Qb) ⟶ UnitarySimilitudeShimura.bc (i₀ ≫ ProjSpace.π ℤ M) (Int.castRingHom Qb))
  iso : ∀ ξ, IsIso (h ξ)
  eff : ∀ ξ, Eff mQ.i₂ mQ.i₂ (RingHom.id Qb) (fun k => ((ξ k : Qbˣ) : Qb)) (h ξ)

theorem frm {R : Type} [CommRing R] {M m : ℕ} (hm : 0 < m) (hM : 1 ≤ M) : Frm M m (fermatDiagonalForm M m (fun _ => (1 : R))) :=
  ((dworkFormJacobianCriterion_holds R M hM).2 m _ hm).1

theorem fd_ne (m M : ℕ) [NeZero m] (hM : 1 ≤ M) : Nonempty (FermatVarietyData m M) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨X₀, i₀, h₀⟩ := hyp ℤ M m _ hm (frm (R := ℤ) hm hM)
  obtain ⟨mQ, hQ⟩ := exists_hypersurfaceBaseChange h₀ (Int.castRingHom Qb)
  rw [map_fermat_diagonalForm] at hQ
  have ex : ∀ ξ : Fin (M + 1) → rootsOfUnity m Qb, ∃ α, IsIso α ∧
      Eff mQ.i₂ mQ.i₂ (RingHom.id Qb) (fun k => ((ξ k : Qbˣ) : Qb)) α := fun ξ =>
    eff_aut hQ (fun k => (ξ k : Qbˣ)) 1 (eval_fermat_diagonalForm_scaling (m := m) _ (fun k => (ξ k).2))
  choose h h1 h2 using ex
  exact ⟨⟨X₀, i₀, h₀, mQ, hQ, h, h1, h2⟩⟩

theorem smoothProper_fermat {A : Type} [CommRing A] {M m : ℕ} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ A M)} (hm : 0 < m) (hM : 1 ≤ M)
    (hu : IsUnit (m : A)) (h : Hyp M (fermatDiagonalForm M m (fun _ => (1 : A))) i) : UnitarySimilitudeShimura.SP (M - 1) (i ≫ ProjSpace.π A M) := by
  have := hypersurfaceSmoothProjective_holds A M m _ X i hM hm (frm hm hM) h (((dworkFormJacobianCriterion_holds A M hM).2 m _ hm).2 hu fun _ => isUnit_one)
  exact this

namespace FermatVarietyData
variable {m M : ℕ} [NeZero m] (D : FermatVarietyData m M)

abbrev f : D.X₀ ⟶ UnitarySimilitudeShimura.Sp ℤ := D.i₀ ≫ ProjSpace.π ℤ M
abbrev BaseChangeToQbar₂ : UnitarySimilitudeShimura.SmallScheme₃ := UnitarySimilitudeShimura.bc D.f (Int.castRingHom Qb)
abbrev fQ : D.BaseChangeToQbar₂ ⟶ UnitarySimilitudeShimura.Sp Qb := D.mQ.i₂ ≫ ProjSpace.π Qb M
abbrev gm (g : G) : D.BaseChangeToQbar₂ ⟶ D.BaseChangeToQbar₂ := UnitarySimilitudeShimura.galMap D.f (Int.castRingHom Qb) (g : Qb →+* Qb)

theorem h_one : D.h 1 = 𝟙 _ := by
  have := D.eff 1
  refine Eff.uniq this ?_
  simpa using Eff.id' (i := D.mQ.i₂)

theorem h_mul (ξ ξ') : D.h (ξ * ξ') = D.h ξ ≫ D.h ξ' := by
  refine Eff.uniq (D.eff _) ?_
  have := Eff.comp (D.eff ξ) (D.eff ξ')
  simpa using this

theorem hz (g : Qb →+* Qb) : g.comp (Int.castRingHom Qb) = Int.castRingHom Qb := RingHom.ext_int _ _

theorem gm_eff (g : G) : Eff D.mQ.i₂ D.mQ.i₂ (g : Qb →+* Qb) (fun _ => 1) (D.gm g) := by
  refine D.mQ.lift _ _ _ _ ?_ ?_
  · rw [galMap_snd (hz _), ← Category.assoc, D.mQ.snd]
  · rw [galMap_fst (hz _), hz]
    exact D.mQ.fst

theorem gm_mul (g g' : G) : D.gm (g * g') = D.gm g ≫ D.gm g' := by
  refine Eff.uniq (ψ := ((g * g' : G) : Qb →+* Qb)) (ξ := fun _ => 1) (D.gm_eff _) ?_
  have := Eff.comp (D.gm_eff g) (D.gm_eff g')
  have e : ((g * g' : G) : Qb →+* Qb) = (g : Qb →+* Qb).comp (g' : Qb →+* Qb) := RingHom.ext fun _ => rfl
  rw [e]
  simpa using this

theorem gm_one : D.gm 1 = 𝟙 _ := by
  refine Eff.uniq (D.gm_eff 1) ?_
  have e : ((1 : G) : Qb →+* Qb) = RingHom.id Qb := RingHom.ext fun _ => rfl
  rw [e]
  exact Eff.id'

theorem gm_h (g : G) {ξ ξ' : Fin (M + 1) → rootsOfUnity m Qb}
    (hx : ∀ i, g ((ξ i : Qbˣ) : Qb) = ((ξ' i : Qbˣ) : Qb)) : D.gm g ≫ D.h ξ = D.h ξ' ≫ D.gm g := by
  have e1 := Eff.comp (D.gm_eff g) (D.eff ξ)
  have e2 := Eff.comp (D.eff ξ') (D.gm_eff g)
  refine Eff.uniq e1 ?_
  have e : (RingHom.id Qb).comp (g : Qb →+* Qb) = (g : Qb →+* Qb).comp (RingHom.id Qb) := rfl
  rw [← e]
  convert e2 using 2
  simpa using hx _

instance gm_iso (g : G) : IsIso (D.gm g) :=
  ⟨D.gm g⁻¹, by rw [← gm_mul]; simp [gm_one], by rw [← gm_mul]; simp [gm_one]⟩

instance h_iso (ξ) : IsIso (D.h ξ) := D.iso ξ

theorem h_over (ξ) : D.h ξ ≫ D.fQ = D.fQ := by
  have := (D.eff ξ).1
  have e : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id Qb) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]
  rw [e, Category.comp_id] at this
  simpa using this

theorem gm_over (g : G) : D.gm g ≫ D.fQ = D.fQ ≫ UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb) := by
  have := (D.gm_eff g).1
  simpa using this
end FermatVarietyData
end FermatDiagonalActionJacobiCount
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatDiagonalActionJacobiCount
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m] (W : UnitarySimilitudeShimura.Coh l) (hW : UnitarySimilitudeShimura.WeilCoh W) (D : FermatVarietyData m M)

namespace FermatVarietyData
def rho (i : ℕ) : (Fin (M + 1) → rootsOfUnity m Qb) →* Module.End ℚ_[l] (W.H D.BaseChangeToQbar₂ i) where
  toFun ξ := W.pull (D.h ξ) i
  map_one' := by rw [h_one, hW.pull_id]; rfl
  map_mul' ξ ξ' := by rw [h_mul, hW.pull_comp]; rfl

def galoisCohomologyAction (i : ℕ) : G →* Module.End ℚ_[l] (W.H D.BaseChangeToQbar₂ i) where
  toFun g := W.gal D.f (Int.castRingHom Qb) i g
  map_one' := by
    have : W.gal D.f (Int.castRingHom Qb) i 1 = W.pull (D.gm 1) i := rfl
    rw [this, gm_one, hW.pull_id]; rfl
  map_mul' g g' := by
    have : W.gal D.f (Int.castRingHom Qb) i (g * g') = W.pull (D.gm (g * g')) i := rfl
    rw [this, gm_mul, hW.pull_comp]; rfl

theorem galoisCohomologyAction_mul_rho (i : ℕ) (g : G) {ξ ξ' : Fin (M + 1) → rootsOfUnity m Qb}
    (hx : ∀ k, g ((ξ k : Qbˣ) : Qb) = ((ξ' k : Qbˣ) : Qb)) :
    D.galoisCohomologyAction W hW i g * D.rho W hW i ξ = D.rho W hW i ξ' * D.galoisCohomologyAction W hW i g := by
  have e := congrArg (fun u => W.pull u i) (D.gm_h g hx)
  simp only [hW.pull_comp] at e
  exact e
end FermatVarietyData

structure FermatModelOver {A : Type} [CommRing A] (D : FermatVarietyData m M) (toQ : A →+* Qb) where
  mA : HypersurfaceBaseChange D.i₀ (Int.castRingHom A)
  hA : Hyp M (fermatDiagonalForm M m (fun _ => (1 : A))) mA.i₂
  B : HypersurfaceBaseChange mA.i₂ toQ
  hB : Hyp M (fermatDiagonalForm M m (fun _ => (1 : Qb))) B.i₂

theorem tw_ne {A : Type} [CommRing A] (D : FermatVarietyData m M) (toQ : A →+* Qb) : Nonempty (FermatModelOver D toQ) := by
  obtain ⟨mA, hA⟩ := exists_hypersurfaceBaseChange D.h₀ (Int.castRingHom A)
  rw [map_fermat_diagonalForm] at hA
  obtain ⟨B, hB⟩ := exists_hypersurfaceBaseChange hA toQ
  rw [map_fermat_diagonalForm] at hB
  exact ⟨⟨mA, hA, B, hB⟩⟩

namespace FermatModelOver
variable {A : Type} [CommRing A] {D} {toQ : A →+* Qb} (t : FermatModelOver D toQ)

abbrev fA : UnitarySimilitudeShimura.bc D.f (Int.castRingHom A) ⟶ UnitarySimilitudeShimura.Sp A := t.mA.i₂ ≫ ProjSpace.π A M
abbrev Y : UnitarySimilitudeShimura.SmallScheme₃ := UnitarySimilitudeShimura.bc t.fA toQ
abbrev τ : t.Y ⟶ D.BaseChangeToQbar₂ := tau toQ t.mA

instance : IsIso t.τ := tau_iso toQ t.mA

def Tq (i : ℕ) : (W.H D.BaseChangeToQbar₂ i) ≃ₗ[ℚ_[l]] (W.H t.Y i) :=
  LinearEquiv.ofLinear (W.pull t.τ i) (W.pull (inv t.τ) i)
    (by rw [← hW.pull_comp, IsIso.hom_inv_id, hW.pull_id])
    (by rw [← hW.pull_comp, IsIso.inv_hom_id, hW.pull_id])

theorem pullbackOperator_apply (i : ℕ) (x) : t.Tq W hW i x = W.pull t.τ i x := rfl

theorem gal_Tq_eq_Tq_galoisCohomologyAction (i : ℕ) (g : G) (hg : (g : Qb →+* Qb).comp toQ = toQ) (x) :
    W.gal t.fA toQ i g (t.Tq W hW i x) = t.Tq W hW i (D.galoisCohomologyAction W hW i g x) := by
  have e := congrArg (fun u => W.pull u i x) (tau_gal toQ t.mA hg)
  simp only [hW.pull_comp] at e
  exact e

theorem gal_conj (i : ℕ) (g : G) (hg : (g : Qb →+* Qb).comp toQ = toQ) :
    W.gal t.fA toQ i g = (t.Tq W hW i).conj (D.galoisCohomologyAction W hW i g) := by
  ext y
  obtain ⟨x, rfl⟩ := (t.Tq W hW i).surjective y
  rw [gal_Tq_eq_Tq_galoisCohomologyAction W hW t i g hg]
  simp [LinearEquiv.conj_apply]
end FermatModelOver
end FermatDiagonalActionJacobiCount
end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkRationalTraces
open DworkFibreRepresentation IsLocalRing

theorem memPowersMod_inverse {N n u : ℕ} {s s' : ZMod N} (hp : DworkFamily.Par N n u) (hs : DworkFamily.MemPowersMod N n u s) (h : s * s' = 1) :
    DworkFamily.MemPowersMod N n u s' := by
  obtain ⟨i, hi, rfl⟩ := hs
  have hn : (u : ZMod N) ^ n = 1 := by
    rw [← hp.ord]
    exact pow_orderOf_eq_one _
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact ⟨0, hp.np.pos, by simpa using h⟩
  · refine ⟨n - i, by omega, ?_⟩
    have e : (u : ZMod N) ^ i * (u : ZMod N) ^ (n - i) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hi.le, hn]
    calc s' = ((u : ZMod N) ^ i * (u : ZMod N) ^ (n - i)) * s' := by rw [e, one_mul]
      _ = ((u : ZMod N) ^ i * s') * (u : ZMod N) ^ (n - i) := by ring
      _ = _ := by rw [h, one_mul]

theorem trace_comp_eigenProjector {l : ℕ} [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W] (j : Qb →+* Ql l)
    (a : Fin (M + 1) → ℕ) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) (A : W →ₗ[Ql l] W) :
    LinearMap.trace (Ql l) W (A ∘ₗ CharacterProjector l j a D) = ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ *
      ∑ ξ ∈ DworkFibreLabels.DiagonalProductOneFinset M, diagonalCharacterValue l j a ξ * LinearMap.trace (Ql l) W (A ∘ₗ D ξ) := by
  rw [DworkFibreLabels.characterAverage_eq_smul_sum, LinearMap.comp_smul, map_smul, DworkFibreLabels.comp_sum', map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [LinearMap.comp_smul, map_smul, smul_eq_mul]

theorem reducedTraceCyclotomic_of_autTrace (h3 : T.SymmetrisedLatticeAutTrace) : T.ReducedTraceCyclotomic := by
  intro l _ M n u H _ _ L D₀ P₀ j s s' G₀ G₀' m b f sys hs hss nG nG' e1 e2 hL hL' hf
  have : FiniteDimensional (Ql l) (Ql l ⊗[ℚ_[l]] H) := sys.fd
  have : Module.Finite ℚ_[l] H := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (Ql l)
  have hs' := memPowersMod_inverse sys.par hs hss
  have c1 : G₀.baseChange (Ql l) ∘ₗ G₀'.baseChange (Ql l) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    exact (congrArg (LinearMap.baseChange (Ql l)) e1).trans LinearMap.baseChange_id
  have c2 : G₀'.baseChange (Ql l) ∘ₗ G₀.baseChange (Ql l) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    exact (congrArg (LinearMap.baseChange (Ql l)) e2).trans LinearMap.baseChange_id
  have htr := (h3 l j s s' (G₀.baseChange (Ql l)) (G₀'.baseChange (Ql l)) sys hs hss nG nG' c1 c2 hL hL').2 b
  rw [← LinearMap.comp_assoc, trace_comp_eigenProjector] at htr
  set X := (mxB l b (G₀.baseChange (Ql l))).val with hX
  have t1 : (X.map (algebraMap (Ol l) (Ql l))).trace = ((X.trace : Ol l) : Ql l) :=
    (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)).toAddMonoidHom X).symm
  have t2 : (X.map (residue (Ol l))).trace = residue (Ol l) X.trace :=
    (AddMonoidHom.map_trace (residue (Ol l)).toAddMonoidHom X).symm
  rw [t2, ← mem_Fr]
  rw [t1] at htr
  have hin : ∀ (y : Ql l) (hy : y ∈ Ol l), (⟨y, hy⟩ : Ol l) ∈ Fr l f → y ∈ (Fr l f).map (Ol l).subtype :=
    fun y hy h => ⟨_, h, rfl⟩
  have hN0 : (Nat.card (DiagonalProductOneGroup M) : Ql l) ≠ 0 := by
    rw [DworkFibreLabels.H_card]
    exact_mod_cast pow_ne_zero _ (Nat.succ_ne_zero M)
  have hcard : ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ ∈ (Fr l f).map (Ol l).subtype := by
    have hO := DworkFibreLabels.inv_card_diagonalGroup_mem_integers l (M := M) sys.lN
    refine hin _ hO (Fr_inv (x := ((Nat.card (DiagonalProductOneGroup M) : ℕ) : Ol l)) (Fr_of_res (map_natCast _ _)) ?_)
    refine Subtype.ext ?_
    change ((Nat.card (DiagonalProductOneGroup M) : ℕ) : Ql l) * ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ = 1
    exact mul_inv_cancel₀ hN0
  have hchi : ∀ ξ ∈ DiagonalProductOneGroup M, diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ ∈ (Fr l f).map (Ol l).subtype := by
    intro ξ hξ
    refine hin _ (DworkFibreLabels.diagonalCharacter_mem_integers l j _ hξ) (Fr_root hf (Subtype.ext ?_))
    change (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ) ^ (M + 1) = 1
    rw [diagonalCharacterValue, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [pow_right_comm, ← map_pow, hξ.1 k, map_one, one_pow]
  have htau : ∀ ξ ∈ DiagonalProductOneGroup M, LinearMap.trace (Ql l) (Ql l ⊗[ℚ_[l]] H)
      (((P₀ s').baseChange (Ql l) ∘ₗ G₀.baseChange (Ql l)) ∘ₗ (D₀ ξ).baseChange (Ql l)) ∈ (Fr l f).map (Ol l).subtype := by
    intro ξ hξ
    have e : ((P₀ s').baseChange (Ql l) ∘ₗ G₀.baseChange (Ql l)) ∘ₗ (D₀ ξ).baseChange (Ql l) =
        ((P₀ s' ∘ₗ G₀) ∘ₗ D₀ ξ).baseChange (Ql l) := by
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]
    have hm := trace_mem L sys.fg sys.span
      (((P₀ s').baseChange (Ql l) ∘ₗ G₀.baseChange (Ql l)) ∘ₗ (D₀ ξ).baseChange (Ql l))
      (fun v hv => sys.PermMem s' hs' _ (hL _ (sys.DL ξ hξ v hv)))
    rw [e, LinearMap.trace_baseChange] at hm ⊢
    exact hin _ hm (Fr_padic _ hm)
  have hmem : ((X.trace : Ol l) : Ql l) ∈ (Fr l f).map (Ol l).subtype := by
    rw [htr]
    refine mul_mem hcard (sum_mem fun ξ hξ => mul_mem (hchi ξ (DworkFibreLabels.mem_HF.1 hξ)) ?_)
    exact htau ξ (DworkFibreLabels.mem_HF.1 hξ)
  obtain ⟨y, hy, e⟩ := hmem
  rwa [← Subtype.ext (a1 := y) (a2 := X.trace) e]
end DworkRationalTraces

theorem latticeMatrixContinuity_holds : T.LatticeMatrixContinuity := DworkRationalTraces.latticeMatrixContinuity_holds₂

theorem reducedTraceCyclotomic_holds (_h1 : T.EigenProjectorBasicFacts) (_h2 : T.SymmetrisedLatticeFree) (h3 : T.SymmetrisedLatticeAutTrace) (_h4 : T.LatticeMatrixMultiplicativity) : T.ReducedTraceCyclotomic := DworkRationalTraces.reducedTraceCyclotomic_of_autTrace h3
end DworkFamily.G

end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkGaloisCoefficientAction
open DworkFibreRepresentation

section arith
variable {k : Fld}

theorem int_of {x : Qb} (hx : x ∈ k) (x₀ : Zb) (h : (x₀ : Qb) = x) :
    ∃ y : 𝓞 k, algebraMap (𝓞 k) Zb y = x₀ ∧ algebraMap k Qb (algebraMap (𝓞 k) k y) = x := by
  have hi : IsIntegral ℤ (⟨x, hx⟩ : k) := by
    have : IsIntegral ℤ x := h ▸ x₀.2
    exact (CompatibilityTheory.isIntegral_algebraMap_iff (A := k) (algebraMap k Qb).injective).1 this
  exact ⟨⟨⟨x, hx⟩, hi⟩, RingOfIntegers.coe_injective h.symm, rfl⟩

theorem toQ_alg (w : HeightOneSpectrum (𝓞 k)) (y : 𝓞 k) :
    UnitarySimilitudeShimura.LocalizedIntegers.toQ w (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w) y) = algebraMap k Qb (algebraMap (𝓞 k) k y) := by
  simp only [UnitarySimilitudeShimura.LocalizedIntegers.toQ, UnitarySimilitudeShimura.LocalizedIntegers.toK, RingHom.comp_apply]
  rw [IsLocalization.lift_eq]

theorem unit_of (w : HeightOneSpectrum (𝓞 k)) {y : 𝓞 k} (hy : y ∉ w.asIdeal) :
    IsUnit (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w) y) :=
  IsLocalization.map_units (M := w.asIdeal.primeCompl) _ (⟨y, hy⟩ : w.asIdeal.primeCompl)

theorem place [FiniteDimensional ℚ k] {M : ℕ} {c τ : Qb} {P : Ideal Zb} {cb τb : Zb ⧸ P} (hc : c ∈ k) (ht : τ ∈ k)
    (hP : P.IsMaximal) (hN : ((M + 1 : ℕ) : Zb) ∉ P) (hG : DworkFamily.Good (M + 1) P c τ cb τb) :
    ∃ (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w) (c' τ' : UnitarySimilitudeShimura.LocalizedIntegers w), v.P = P ∧ UnitarySimilitudeShimura.LocalizedIntegers.toQ w c' = c ∧
      UnitarySimilitudeShimura.LocalizedIntegers.toQ w τ' = τ ∧ IsUnit c' ∧ IsUnit (τ' ^ (M + 1) - c') ∧ IsUnit ((M + 1 : ℕ) : UnitarySimilitudeShimura.LocalizedIntegers w) := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  obtain ⟨c₀, τ₀, e1, e2, n1, n2, -, -⟩ := hG
  obtain ⟨cO, a1, a2⟩ := int_of hc c₀ e1
  obtain ⟨tO, b1, b2⟩ := int_of ht τ₀ e2
  let w : HeightOneSpectrum (𝓞 k) := ⟨P.under (𝓞 k), inferInstance, under_ne_bot k P⟩
  have mem : ∀ y : 𝓞 k, algebraMap (𝓞 k) Zb y ∉ P → y ∉ w.asIdeal := fun y h => h
  refine ⟨w, ⟨P, hP, rfl⟩, algebraMap _ _ cO, algebraMap _ _ tO, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toQ_alg, a2]
  · rw [toQ_alg, b2]
  · exact unit_of w (mem _ (by rwa [a1]))
  · have := unit_of w (y := tO ^ (M + 1) - cO) (mem _ (by simpa only [map_sub, map_pow, a1, b1] using n2))
    simpa only [map_sub, map_pow] using this
  · have := unit_of w (y := ((M + 1 : ℕ) : 𝓞 k)) (mem _ (by simpa only [map_natCast] using hN))
    simpa only [map_natCast] using this
end arith

section cmp
variable {M : ℕ} {Y Z : Scheme.{0}} {i : Y ⟶ Proj (HomogeneousGrading₂ Qb M)} {j : Z ⟶ Proj (HomogeneousGrading₂ Qb M)}

theorem cmp [Mono i] [Mono j] {F : MvPolynomial (Fin (M + 1)) Qb} (h : Hyp M F i) (h' : Hyp M F j) :
    ∃ e : Y ⟶ Z, IsIso e ∧ ScalesAndPermutesCoordinates i j (RingHom.id Qb) (fun _ => 1) 1 e := by
  have hz : ∀ (B : Type) [CommRing B] (φ : Qb →+* B) (a : Fin (M + 1) → B), eval₂Hom φ a F = 0 →
      eval₂Hom (φ.comp (RingEquiv.refl Qb).toRingHom) (fun k => φ (((1 : Qbˣ) : Qb)) * a ((1 : Equiv.Perm (Fin (M + 1))) k)) F = 0 := by
    intro B _ φ a e
    have : φ.comp (RingEquiv.refl Qb).toRingHom = φ := RingHom.ext fun _ => rfl
    simpa [this] using e
  obtain ⟨α, a1, a2⟩ := DworkGenericSpecialisation.smap (RingEquiv.refl Qb).toRingHom h' h (fun _ => 1) 1 hz
  obtain ⟨β, b1, b2⟩ := DworkGenericSpecialisation.smap (RingEquiv.refl Qb).toRingHom h h' (fun _ => 1) 1 hz
  obtain ⟨c1, c2⟩ := DworkGenericSpecialisation.iso_of (i := j) (i' := i) (RingEquiv.refl Qb) a1 b1 a2 b2 (by simp) (by simp) (by simp)
  exact ⟨α, ⟨β, c2, c1⟩, a1, fun B g a φ c e => by simpa using a2 B g a φ c e⟩

theorem eff_l {ψ : Qb →+* Qb} {ξ : Fin (M + 1) → Qb} {γ : Y ⟶ Y} {e : Y ⟶ Z} (h : ScalesAndPermutesCoordinates i i ψ ξ 1 γ)
    (h' : ScalesAndPermutesCoordinates i j (RingHom.id Qb) (fun _ => 1) 1 e) : ScalesAndPermutesCoordinates i j ψ ξ 1 (γ ≫ e) := by
  simpa using ScalesAndPermutesCoordinates.comp h h'

theorem eff_r {ψ : Qb →+* Qb} {ξ : Fin (M + 1) → Qb} {γ : Z ⟶ Z} {e : Y ⟶ Z}
    (h : ScalesAndPermutesCoordinates i j (RingHom.id Qb) (fun _ => 1) 1 e) (h' : ScalesAndPermutesCoordinates j j ψ ξ 1 γ) : ScalesAndPermutesCoordinates i j ψ ξ 1 (e ≫ γ) := by
  simpa using ScalesAndPermutesCoordinates.comp h h'
end cmp

section bm
variable {A : Type} [CommRing A] {M : ℕ} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ A M)} {ψ : A →+* Qb}

theorem gal_eff (B : FermatDiagonalActionJacobiCount.HypersurfaceBaseChange i ψ) (g : Qb →+* Qb) (h : g.comp ψ = ψ) :
    ScalesAndPermutesCoordinates B.i₂ B.i₂ g (fun _ => 1) 1 (UnitarySimilitudeShimura.galMap (i ≫ ProjSpace.π A M) ψ g) := by
  refine ScalesAndPermutesCoordinates.of_eff (B.lift _ _ _ _ ?_ ?_)
  · rw [FermatDiagonalActionJacobiCount.galMap_snd h, ← Category.assoc, B.snd]
  · rw [FermatDiagonalActionJacobiCount.galMap_fst h, h]
    exact B.fst

theorem effP_baseChange (B : FermatDiagonalActionJacobiCount.HypersurfaceBaseChange i ψ) (ξ : Fin (M + 1) → A) (α : X ⟶ X)
    (hα : α ≫ i ≫ ProjSpace.π A M = i ≫ ProjSpace.π A M) (h : ScalesAndPermutesCoordinates i i (RingHom.id A) ξ 1 α) :
    ScalesAndPermutesCoordinates B.i₂ B.i₂ (RingHom.id Qb) (fun k => ψ (ξ k)) 1 (UnitarySimilitudeShimura.bcMap ψ α hα) := by
  refine ScalesAndPermutesCoordinates.of_eff (B.lift _ _ _ _ ?_ ?_)
  · have : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id Qb) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]
    rw [this, Category.comp_id, B.snd]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  · have e := ScalesAndPermutesCoordinates.comp (ScalesAndPermutesCoordinates.of_eff B.fst) h
    have e' : ScalesAndPermutesCoordinates B.i₂ i ((RingHom.id Qb).comp ψ) (fun k => ψ (ξ k)) 1 (pullback.fst _ _ ≫ α) := by simpa using e
    have f : UnitarySimilitudeShimura.bcMap ψ α hα ≫ pullback.fst _ _ = pullback.fst _ _ ≫ α := pullback.lift_fst _ _ _
    rw [f]
    exact e'
end bm
end DworkGaloisCoefficientAction

open DworkFibreRepresentation DworkGaloisCoefficientAction in
theorem dwork_integral_model : T.DworkSmoothModel := by
  intro M hM n u k _ c τ P cb τb hK hc ht hP hN hG
  obtain ⟨w, v, c', τ', hv, hcq, htq, uc, ud, uN⟩ := place (M := M) hc ht hP hN hG
  have H := dwH hM c' τ'
  obtain ⟨B, hB⟩ := FermatDiagonalActionJacobiCount.exists_hypersurfaceBaseChange H (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  rw [map_dworkForm, hcq, htq] at hB
  have : Mono (iq hM n u c τ) := (dworkFibreBaseChangeData hM n u c τ).mono
  obtain ⟨e, ei, ee⟩ := cmp hB (iqH hM n u c τ)
  have hk0 : k0 (M := M) n u c τ ≤ k := sup_le hK ((IntermediateField.adjoin_le_iff).2 (by
    rintro x (rfl | rfl)
    · exact hc
    · exact ht))
  refine ⟨w, v, dwX hM c' τ', dwI hM c' τ', c', τ', e, hv, hcq, htq, H, uc, ud, uN, ?_, ei, ?_, ?_⟩
  · have C := (dworkFormJacobianCriterion_holds (UnitarySimilitudeShimura.LocalizedIntegers w) M hM).1 c' τ'
    exact hypersurfaceSmoothProjective_holds _ M (M + 1) _ _ _ hM (Nat.succ_pos _) C.1 H (C.2 uN uc ud)
  · intro g hg
    have h1 : (g : Qb →+* Qb).comp (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) = UnitarySimilitudeShimura.LocalizedIntegers.toQ w :=
      RingHom.ext fun x => mem_Gal.1 hg _ (UnitarySimilitudeShimura.LocalizedIntegers.toK w x).2
    have h2 : (g : Qb →+* Qb).comp (fe (M := M) n u c τ) = fe (M := M) n u c τ :=
      RingHom.ext fun x => mem_Gal.1 hg _ (hk0 x.2)
    exact ScalesAndPermutesCoordinates.uniq (eff_l (gal_eff B g h1) ee) (eff_r ee (gal_eff (dworkFibreBaseChangeData hM n u c τ) g h2))
  · intro ξ α hα hE hx hτ
    have S := substitutionMap_isSubstitution_dwork (iqH hM n u c τ) (fun k => UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k)) 1 rfl hx hτ
    exact ScalesAndPermutesCoordinates.uniq (eff_l (effP_baseChange B _ α hα hE) ee) (eff_r ee (isSub_iff.1 S).2)
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkFibreRepresentation
def DiagonalEigenspace (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) {m M : ℕ} {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M))
    (a : Fin (M + 1) → ZMod m) (r : ℕ) : Submodule (Ql l) (V l X r) where
  carrier := {v | ∀ ξ : Fin (M + 1) → Qb, (∀ k, ξ k ^ m = 1) →
    pb l (sm i ξ 1) r v = (∏ k, j (ξ k) ^ (a k).val)⁻¹ • v}
  add_mem' hx hy ξ h := by rw [map_add, hx ξ h, hy ξ h, smul_add]
  zero_mem' ξ h := by simp
  smul_mem' c x hx ξ h := by rw [map_smul, hx ξ h, smul_comm]
end DworkFibreRepresentation

namespace T
open DworkFibreRepresentation
def FermatEigenspaceRanks (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) : Prop := ∀ (m M : ℕ), 0 < m → ¬ l ∣ m → 1 ≤ M →
  ∀ {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M)), Hyp M (fermatDiagonalForm M m (fun _ => 1)) i →
  ∀ a : Fin (M + 1) → ZMod m, ∑ k, a k = 0 → (∃ k, a k ≠ 0) →
    ((∀ k, a k ≠ 0) → Module.finrank (Ql l) (DiagonalEigenspace l j i a (M - 1)) = 1) ∧
    ((∃ k, a k = 0) → DiagonalEigenspace l j i a (M - 1) = ⊥) ∧
    ∀ r, r ≠ M - 1 → DiagonalEigenspace l j i a r = ⊥
def JacobiCharacterOnEigenlines (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (J : DworkFamily.Jac l j) : Prop := ∀ (m M : ℕ), 0 < m → ¬ l ∣ m → 1 ≤ M →
  ∀ {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M)) (a : Fin (M + 1) → ZMod m) (g : G) (Γ : X ⟶ X), Hyp M (fermatDiagonalForm M m (fun _ => 1)) i →
  ∑ k, a k = 0 → (∀ k, a k ≠ 0) → g ∈ Gal (AutomorphyLiftingStatement.cyc m) → ScalesAndPermutesCoordinates i i (g : Qb →+* Qb) (fun _ => 1) 1 Γ →
  ∀ v ∈ DiagonalEigenspace l j i a (M - 1), pb l Γ (M - 1) v = ((J.th m (M + 1) a g : Ol l) : Ql l) • v
def DworkLefschetzNumber : Prop := ∀ (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (k : Fld) (c τ : Qb) (P : Ideal Zb)
  (cb τb : Zb ⧸ P) (φ : G) (r : ℕ) (ξ : Fin (M + 1) → Qb) (η : Fin (M + 1) → Zb), FiniteDimensional ℚ k →
  DworkFamily.K0 (M + 1) n u ≤ k → AutomorphyLiftingStatement.cyc (M + 1) ≤ k → c ∈ k → τ ∈ k → P.IsMaximal → (l : Zb) ∉ P → ((M + 1 : ℕ) : Zb) ∉ P →
  DworkFamily.Good (M + 1) P c τ cb τb → IsFrob k P φ → 0 < r → GaloisComparison.qq k P ^ r ≡ 1 [MOD M + 1] →
  (∀ i, ξ i ^ (M + 1) = 1) → τ * ∏ i, ξ i = τ → (∀ i, ((η i : Zb) : Qb) * ξ i = 1) →
  (∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : ℚ_[l]) ^ i * LinearMap.trace ℚ_[l] _
      ((EtaleCohomologyTheory.W l).pull (sm (iq hM n u c τ) ξ 1) i * (EtaleCohomologyTheory.W l).pull (gm hM n u c τ (φ⁻¹ ^ r)) i)) *
    (((GaloisComparison.qq k P ^ r : ℕ) : ℚ_[l]) - 1) =
  (Nat.card {x : Fin (M + 1) → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.dw (M + 1) cb τb x = 0 ∧
    ∀ i, x i ^ (GaloisComparison.qq k P ^ r) = Ideal.Quotient.mk P (η i) * x i} : ℚ_[l])

def FermatFibreRankVanishing (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : Prop :=
  Module.finrank (Ql l) (SymmetrisedEigenspace₃ l (fA hM n u 1 0) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) = n ∧
  ∀ r, r ≠ M - 1 → Ech l (fA hM n u 1 0) j (DworkFamily.labelNat (M + 1) n u) r = 0
def ScalingEigenbasisExists (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : Prop :=
  ∀ c : Qb, c ≠ 0 → ∃ b, IsScalingEigenbasis l (fA hM n u c 0) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) b

section fields
variable (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l)
def DworkFibreIsRep : Prop := ∀ (k : Fld) (c τ : Qb), FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → τ ∈ k → c ≠ 0 →
  τ ^ (M + 1) ≠ c → IsRep (Gal k) ((DworkFibreRepresentation.R l hM n u j) c τ)
def DworkFibreUnramified : Prop := ∀ (k : Fld) (c τ : Qb) (P : Ideal Zb) cb τb, FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k →
  τ ∈ k → P.IsMaximal → (l : Zb) ∉ P → ((M + 1 : ℕ) : Zb) ∉ P → DworkFamily.Good (M + 1) P c τ cb τb → Unram k P ((DworkFibreRepresentation.R l hM n u j) c τ)
def DworkFibreFrobenius : Prop := ∀ (k : Fld) (c τ : Qb) (P : Ideal Zb) cb τb (φ : G) (r : ℕ), FiniteDimensional ℚ k →
  DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → τ ∈ k → P.IsMaximal → (l : Zb) ∉ P → ((M + 1 : ℕ) : Zb) ∉ P →
  DworkFamily.Good (M + 1) P c τ cb τb → IsFrob k P φ → 0 < r → GaloisComparison.qq k P ^ r ≡ 1 [MOD M + 1] →
  (gen ((DworkFibreRepresentation.R l hM n u j) c τ) (φ⁻¹ ^ r)).val.trace = (-1) ^ (M + 1 - 2) * j (DworkFamily.cnt (M + 1) n u P cb τb (GaloisComparison.qq k P ^ r))
def DworkFibreCrystalline : Prop := ∀ (k : Fld) (c τ : Qb) (P : Ideal Zb) cb τb, FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k →
  τ ∈ k → P.IsMaximal → (l : Zb) ∈ P → ((M + 1 : ℕ) : Zb) ∉ P → DworkFamily.Good (M + 1) P c τ cb τb →
  TameTaylorWilesSystems.Box n (M + 1 - 2) k P ((DworkFibreRepresentation.R l hM n u j) c τ)
def DworkFibrePolarised : Prop := ∀ (k : Fld) (c τ : Qb), FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → PolarisedDeformation.CM (PolarisedDeformation.kp k) k →
  c ∈ PolarisedDeformation.kp k → τ ∈ PolarisedDeformation.kp k → c ≠ 0 → τ ^ (M + 1) ≠ c →
  (∀ s ∈ Gal (PolarisedDeformation.kp k), s ∉ Gal k → ∃ a, DworkFamily.MemPowersMod (M + 1) n u a ∧ DworkFamily.ActsOnRootsOfUnityByPow (M + 1) s (-a)) →
  PolarisedDeformation.IsPolarisedOnTraces₂ (M + 1 - 2) (PolarisedDeformation.kp k) k (eps l) (gen ((DworkFibreRepresentation.R l hM n u j) c τ))
def DworkFibreRational : Prop := ∀ (k : Fld) (c τ : Qb), FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → τ ∈ k → c ≠ 0 →
  τ ^ (M + 1) ≠ c → ∀ g ∈ Gal k, ∀ f : ℕ, l ^ f ≡ 1 [MOD M + 1] →
    (red ((DworkFibreRepresentation.R l hM n u j) c τ) g).val.trace ^ (l ^ f) = (red ((DworkFibreRepresentation.R l hM n u j) c τ) g).val.trace
def DworkFibreFermat (J : DworkFamily.Jac l j) : Prop := ∀ (k : Fld) (c : Qb), FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → c ≠ 0 →
  ∃ (θ : G → (Ol l)ˣ) (b e : ZMod (M + 1)), DworkFamily.MemPowersMod (M + 1) n u (-b) ∧ IsUnit e ∧
    IsRep (Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1))) (PolarisedDeformation.c1 θ) ∧
    (∀ γ : Qb, γ ^ (M + 1) = c → ∀ g ∈ Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)), ((θ g : Ol l) : Ql l) =
      ((J.th (M + 1) (M + 1) (fun i => DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1)) + b) g : Ol l) : Ql l) *
        j (g γ / γ) ^ e.val) ∧
    ∀ σ : Fin n → G, (∀ i, σ i ∈ Gal k ∧ DworkFamily.ActsOnRootsOfUnityByPow (M + 1) (σ i) ((u : ZMod (M + 1)) ^ i.val)) →
      ∃ W : AutomorphyLiftingStatement.Rep n (Ol l), TensorProductLifting.IsInd k (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) σ θ W ∧ Iso (Gal k) W ((DworkFibreRepresentation.R l hM n u j) c 0)
def DworkFibreScaling : Prop := ∀ (k : Fld) (c τ lam : Qb), FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → τ ∈ k → lam ∈ k →
  lam ≠ 0 → Iso (Gal k) ((DworkFibreRepresentation.R l hM n u j) c τ) ((DworkFibreRepresentation.R l hM n u j) (c * lam ^ (M + 1)) (τ * lam))
def DworkZeroFibreMultiplicative : Prop := ∀ σ σ' (z z' : Qb), σ ∈ Gal (DworkFamily.K0 (M + 1) n u) → σ' ∈ Gal (DworkFamily.K0 (M + 1) n u) → z ^ (M + 1) = 1 →
  z' ^ (M + 1) = 1 → (DworkFibreRepresentation.V0 l hM n u j) (σ * σ') (z * σ z') = (DworkFibreRepresentation.V0 l hM n u j) σ z * (DworkFibreRepresentation.V0 l hM n u j) σ' z'
def ZeroFibreRestrictsToRep : Prop := ∀ σ ∈ Gal (DworkFamily.K0 (M + 1) n u), (DworkFibreRepresentation.V0 l hM n u j) σ 1 = (DworkFibreRepresentation.R l hM n u j) 1 0 σ
def ZeroFibreKummerTwistIso : Prop := ∀ (k : Fld) (c γ : Qb), FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → γ ^ (M + 1) = c → c ≠ 0 →
  Iso (Gal k) (fun σ => (DworkFibreRepresentation.V0 l hM n u j) σ (γ / σ γ)) ((DworkFibreRepresentation.R l hM n u j) c 0)
def ZeroFibreRootsOfUnityDiagonal : Prop := ∃ e : ZMod (M + 1), IsUnit e ∧ ∀ z : Qb, z ^ (M + 1) = 1 →
  (DworkFamily.gn ((DworkFibreRepresentation.V0 l hM n u j) 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod (M + 1)) ^ i.val).val
end fields
end T
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
noncomputable section
namespace DworkFamily.G.FermatPointCount
attribute [local instance] MvPolynomial.gradedAlgebra

open UnitaryShimuraModels.AffineOrdinaryLocusAux in
theorem lift_root (P : Ideal Zb) [P.IsMaximal] (n : ℕ) (p : Polynomial Zb) (hp : p.Monic) (hn : p.natDegree = n)
    (t : UnitarySimilitudeShimura.primeResidueField P) (ht : (p.map (piP P)).eval t = 0) : ∃ y, p.eval y = 0 ∧ piP P y = t := by
  induction n generalizing p with
  | zero =>
    obtain rfl := hp.natDegree_eq_zero.1 hn
    simp at ht
  | succ n ih =>
    have hdeg : (p.map (algebraMap Zb Qb)).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective (RingOfIntegers.coe_injective),
        Polynomial.degree_eq_natDegree hp.ne_zero, hn]
      exact_mod_cast n.succ_ne_zero
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
    have hint : IsIntegral Zb r := ⟨p, hp, by simpa [Polynomial.IsRoot, Polynomial.eval_map] using hr⟩
    have hint' : IsIntegral ℤ r := isIntegral_trans r hint
    let z : Zb := (⟨r, hint'⟩ : integralClosure ℤ Qb)
    have hz : algebraMap Zb Qb z = r := rfl
    have hroot : p.IsRoot z := by
      apply RingOfIntegers.coe_injective (K := Qb)
      have := Polynomial.eval₂_at_apply (p := p) (algebraMap Zb Qb) z
      rw [Polynomial.IsRoot, Polynomial.eval_map, ← hz, this] at hr
      simpa using hr
    have hm := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot
    set q := p /ₘ (Polynomial.X - Polynomial.C z) with hq
    have hqm : q.Monic := Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C z) (hm ▸ hp)
    have hqd : q.natDegree = n := by
      have := congrArg Polynomial.natDegree hm
      rw [Polynomial.Monic.natDegree_mul (Polynomial.monic_X_sub_C z) hqm, Polynomial.natDegree_X_sub_C, hn] at this
      omega
    rw [← hm, Polynomial.map_mul, Polynomial.eval_mul] at ht
    rcases mul_eq_zero.1 ht with h | h
    · refine ⟨z, hroot, ?_⟩
      have h' : t - piP P z = 0 := by simpa using h
      exact (sub_eq_zero.1 h').symm
    · obtain ⟨y, h1, h2⟩ := ih q hqm hqd h
      exact ⟨y, by rw [← hm, Polynomial.eval_mul, h1, mul_zero], h2⟩

theorem eval_fermat_form {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) (M m : ℕ) (a : Fin (M + 1) → B) :
    eval₂Hom φ a (fermatDiagonalForm M m (fun _ => (1 : R))) = ∑ k, a k ^ m := by
  simp [fermatDiagonalForm]

variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {M m : ℕ} {X : Scheme.{0}}
  {i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)}

theorem lift_pt (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (b : Fin (M + 1) → UnitarySimilitudeShimura.ClosureValuationRing v.P) (j : Fin (M + 1))
    (hj : IsUnit (b j)) (hb : ∑ k, b k ^ m = 0) :
    ∃ y : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toO, IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.ClosureValuationRing v.P)) (y.1 ≫ i) b := by
  obtain ⟨f, hf, ef⟩ := exists_isHomogeneousCoordsInChart (B := .of (UnitarySimilitudeShimura.ClosureValuationRing v.P)) (UnitarySimilitudeShimura.spectrumMap₂ v.toO) b j hj
  obtain ⟨z, rfl⟩ := (h.2 _ f b (CommRingCat.ofHom v.toO) ⟨j, hf⟩ ef).2 (by
    rw [CommRingCat.hom_ofHom, eval_fermat_form]; exact hb)
  exact ⟨⟨z, by simpa using ef⟩, j, hf⟩

open UnitaryShimuraModels.AffineOrdinaryLocusAux in
theorem exists_lift (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (hm : 0 < m) (z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes) :
    ∃ x, v.Red x z := by
  obtain ⟨a, ha, ha0, hF⟩ := (pts _ M _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes).1 z
  rw [eval_fermat_form] at hF
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ha0
  choose c hc using fun l => piP_surjective v.P (a l)
  set S : Zb := ∑ l ∈ Finset.univ.erase j, c l ^ m with hS
  have hS' : piP v.P S = ∑ l ∈ Finset.univ.erase j, a l ^ m := by
    rw [hS, map_sum]; exact Finset.sum_congr rfl fun l _ => by rw [map_pow, hc]
  obtain ⟨y, hy, hyj⟩ := lift_root v.P m (Polynomial.X ^ m + Polynomial.C S)
    (Polynomial.monic_X_pow_add_C _ hm.ne') (Polynomial.natDegree_X_pow_add_C) (a j) (by
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hS']
      rw [Finset.add_sum_erase _ (fun l => a l ^ m) (Finset.mem_univ j)]
      exact hF)
  set b : Fin (M + 1) → Zb := Function.update c j y with hb
  have hbj : b j = y := Function.update_self ..
  have hbl : ∀ l, l ≠ j → b l = c l := fun l hl => Function.update_of_ne hl ..
  have hab : ∀ l, piP v.P (b l) = a l := fun l => by
    by_cases e : l = j
    · subst e; rw [hbj, hyj]
    · rw [hbl l e, hc]
  have hsum : ∑ l, b l ^ m = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hbj,
      Finset.sum_congr rfl fun l hl => by rw [hbl l (Finset.ne_of_mem_erase hl)]]
    have hy' : y ^ m + S = 0 := by simpa using hy
    exact hy'
  have hu : IsUnit (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b j)) := by
    have : IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b j)) ≠ 0 := by
      change piP v.P (b j) ≠ 0
      rw [hab]; exact hj
    rwa [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at this
  obtain ⟨t, ht⟩ := lift_pt v h (fun l => algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b l)) j hu (by
    rw [← map_zero (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P)), ← hsum, map_sum]; simp)
  have hc1 := ht.nat (CommRingCat.ofHom (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)))
  refine ⟨⟨UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P) ≫ t.1, ?_⟩, t, rfl, ?_⟩
  · rw [Category.assoc, t.2, EtaleCohomologyTheory.Van.spm_toQ_eq_comp v]
  · have e : (UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ≫ t.1) ≫ i ≫ ProjSpace.π _ M = UnitarySimilitudeShimura.spectrumMap₂ v.toRes := by
      rw [Category.assoc, t.2, EtaleCohomologyTheory.Van.spm_toRes_eq_residue_comp_toO v]
    have ea : (fun l => (CommRingCat.ofHom (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P))).hom
        (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b l))) = a := funext hab
    rw [ea, ← Category.assoc] at hc1
    exact congrArg Subtype.val (((pts _ M _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes).2.2
      ⟨UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ≫ t.1, e⟩ z a a hc1 ha).2 ⟨1, one_ne_zero, by simp⟩)

theorem jl : T.FermatSpecialPointsLift := by
  intro k _ w v M m X i _ hm _ h
  exact ⟨fun z => (exists_lift v h hm z).choose, fun z => (exists_lift v h hm z).choose_spec⟩
end DworkFamily.G.FermatPointCount
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace DworkFamily.G.FermatPointCount
attribute [local instance] MvPolynomial.gradedAlgebra

section alg
variable {K : Type} [Field K]

theorem card_mu [IsAlgClosed K] (p Q : ℕ) [CharP K p] (hp : p ∣ Q) (hQ : 1 < Q) :
    Nat.card {u : K // u ^ Q = u ∧ u ≠ 0} = Q - 1 := by
  have hs := galois_poly_separable (K := K) p Q hp
  have hd := FiniteField.X_pow_card_sub_X_natDegree_eq K hQ
  have hne : (Polynomial.X ^ Q - Polynomial.X : Polynomial K) ≠ 0 := fun e => by
    rw [e, Polynomial.natDegree_zero] at hd; omega
  have hc := (IsAlgClosed.splits (Polynomial.X ^ Q - Polynomial.X : Polynomial K)).natDegree_eq_card_roots
  have hR : (Polynomial.X ^ Q - Polynomial.X : Polynomial K).roots.toFinset.card = Q := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs), ← hc, hd]
  have h0 : (0 : K) ∈ (Polynomial.X ^ Q - Polynomial.X : Polynomial K).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    simp [Polynomial.IsRoot, zero_pow (by omega : Q ≠ 0)]
  rw [Nat.subtype_card ((Polynomial.X ^ Q - Polynomial.X : Polynomial K).roots.toFinset.erase 0) fun u => by
    rw [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    simp [Polynomial.IsRoot, sub_eq_zero, and_comm], Finset.card_erase_of_mem h0, hR]

theorem card_fib {ι Z : Type} (Q : ℕ) (η : ι → K) (C : (ι → K) → Prop)
    (hC : ∀ x, C x → x ≠ 0 ∧ ∀ i, x i ^ Q = η i * x i)
    (hS : ∀ x (u : K), C x → u ^ Q = u → u ≠ 0 → C fun k => u * x k)
    (g : {x // C x} → Z) (gs : Function.Surjective g)
    (ge : ∀ x y, g x = g y ↔ ∃ u : K, u ≠ 0 ∧ y.1 = fun k => u * x.1 k) :
    Nat.card {x // C x} = Nat.card Z * Nat.card {u : K // u ^ Q = u ∧ u ≠ 0} := by
  let t := Function.surjInv gs
  have ht : ∀ z, g (t z) = z := Function.surjInv_eq gs
  let Φ : Z × {u : K // u ^ Q = u ∧ u ≠ 0} → {x // C x} := fun p =>
    ⟨fun k => p.2.1 * (t p.1).1 k, hS _ _ (t p.1).2 p.2.2.1 p.2.2.2⟩
  have hg : ∀ p, g (Φ p) = p.1 := fun p => by
    rw [← (ge (t p.1) (Φ p)).2 ⟨p.2.1, p.2.2.2, rfl⟩, ht]
  have bij : Function.Bijective Φ := by
    constructor
    · rintro ⟨z, u, hu⟩ ⟨z', u', hu'⟩ e
      have ez : z = z' := by
        have := congrArg g e
        rwa [hg, hg] at this
      subst ez
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (hC _ (t z).2).1
      have := congrFun (congrArg Subtype.val e) j
      have hu2 : u = u' := mul_right_cancel₀ hj this
      subst hu2
      rfl
    · intro y
      obtain ⟨u, hu, e⟩ := (ge (t (g y)) y).1 (ht _)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (hC _ (t (g y)).2).1
      have h1 := (hC _ y.2).2 j
      have h2 := (hC _ (t (g y)).2).2 j
      rw [e] at h1
      simp only at h1
      have hx : (t (g y)).1 j ^ Q ≠ 0 := pow_ne_zero _ hj
      have huQ : u ^ Q = u := by
        apply mul_right_cancel₀ hx
        rw [← mul_pow] 
        rw [h1, h2]; ring
      exact ⟨⟨g y, u, huQ, hu⟩, Subtype.ext e.symm⟩
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective Φ bij)).symm
end alg

section geo
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w)

theorem res_pow [FiniteDimensional ℚ k] (a : UnitarySimilitudeShimura.LocalizedIntegers w) :
    v.toRes a ^ Nat.card (𝓞 k ⧸ w.asIdeal) = v.toRes a := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 k ⧸ w.asIdeal) := Ideal.Quotient.field _
  have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let _ := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  let ρ := v.toRes.comp (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w))
  have hk : ∀ x ∈ w.asIdeal, ρ x = 0 := fun x hx => UnitaryShimuraModels.AffineOrdinaryLocusAux.toRes_mem v hx
  have hb : ∀ b : 𝓞 k, ρ b ^ Nat.card (𝓞 k ⧸ w.asIdeal) = ρ b := fun b => by
    rw [← Ideal.Quotient.lift_mk w.asIdeal ρ hk, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective w.asIdeal.primeCompl a
  have e : v.toRes (IsLocalization.mk' (UnitarySimilitudeShimura.LocalizedIntegers w) b s) * ρ s = ρ b := by
    change _ * v.toRes _ = v.toRes _
    rw [← map_mul, IsLocalization.mk'_spec]
  have hs : ρ s.1 ≠ 0 := ((IsLocalization.map_units (UnitarySimilitudeShimura.LocalizedIntegers w) s).map v.toRes).ne_zero
  apply mul_right_cancel₀ hs
  calc _ = (v.toRes (IsLocalization.mk' (UnitarySimilitudeShimura.LocalizedIntegers w) b s) * ρ s) ^ Nat.card (𝓞 k ⧸ w.asIdeal) := by
        rw [mul_pow, hb]
    _ = _ := by rw [e, hb]

theorem frob_ex [FiniteDimensional ℚ k] (r : ℕ) : ∃ σ : UnitarySimilitudeShimura.primeResidueField v.P →+* UnitarySimilitudeShimura.primeResidueField v.P,
    (∀ a, σ a = a ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ r) ∧ σ.comp v.toRes = v.toRes := by
  obtain ⟨p, e, hP, hp, hq, he⟩ := EtaleCohomologyTheory.Frob.frob_data' v
  have : Fact p.Prime := ⟨hP⟩
  have : CharP (UnitarySimilitudeShimura.primeResidueField v.P) p := (CharP.charP_iff_prime_eq_zero hP).2 hp
  have : ExpChar (UnitarySimilitudeShimura.primeResidueField v.P) p := ExpChar.prime hP
  have h1 : ∀ a : UnitarySimilitudeShimura.primeResidueField v.P, iterateFrobenius (UnitarySimilitudeShimura.primeResidueField v.P) p (e * r) a = a ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ r := fun a => by
    rw [iterateFrobenius_def, hq, pow_mul]
  refine ⟨iterateFrobenius _ p (e * r), h1, RingHom.ext fun a => ?_⟩
  rw [RingHom.comp_apply, h1]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih (fun a => by rw [iterateFrobenius_def, hq, pow_mul]), res_pow]

variable {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)}

theorem cnt_eq (hp : UnitarySimilitudeShimura.IsProj f) (α : X ⟶ X) (hα : α ≫ f = f) (x : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))
    (z : UnitarySimilitudeShimura.Pts f v.toRes) (T : UnitarySimilitudeShimura.Pts f v.toRes → Prop) (hz : v.Red x z) :
    (gr f α hα).cnt v x T = if T (z.map α hα) then 1 else 0 := by
  have hr : v.Red (x.map α hα) (z.map α hα) := by
    obtain ⟨y, h1, h2⟩ := hz
    refine ⟨y.map α hα, ?_, ?_⟩
    · change _ ≫ y.1 ≫ α = x.1 ≫ α
      rw [← Category.assoc, h1]
    · change _ ≫ y.1 ≫ α = z.1 ≫ α
      rw [← Category.assoc, h2]
  have key : ∀ y : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w), (y.map (𝟙 X) (Category.id_comp f) = x ∧
      ∃ t, v.Red (y.map α hα) t ∧ T t) ↔ (y = x ∧ T (z.map α hα)) := fun y => by
    have e : y.map (𝟙 X) (Category.id_comp f) = y := Subtype.ext (Category.comp_id _)
    rw [e]
    constructor
    · rintro ⟨rfl, t, ht, hT⟩
      exact ⟨rfl, UnitarySimilitudeShimura.ShimuraTowerCohomology.red_unique v hp hr ht ▸ hT⟩
    · rintro ⟨rfl, hT⟩
      exact ⟨rfl, _, hr, hT⟩
  change Nat.card {y : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) // y.map (𝟙 X) (Category.id_comp f) = x ∧
    ∃ t, v.Red (y.map α hα) t ∧ T t} = _
  simp only [key]
  split_ifs with e
  · exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (a.2.1.trans b.2.1.symm)⟩, ⟨⟨x, rfl, e⟩⟩⟩
  · have : IsEmpty {y : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) // y = x ∧ T (z.map α hα)} := ⟨fun a => e a.2.2⟩
    exact Nat.card_of_isEmpty

variable {M : ℕ} {i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)}

theorem co_map {ξ : Fin (M + 1) → UnitarySimilitudeShimura.LocalizedIntegers w} {α : X ⟶ X} (hE : Eff i i (RingHom.id _) ξ α)
    (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M) (z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes)
    {a : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P} (ha : IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z.1 ≫ i) a) :
    IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) ((z.map α hα).1 ≫ i) fun k => v.toRes (ξ k) * a k := by
  have := hE.2 (.of (UnitarySimilitudeShimura.primeResidueField v.P)) z.1 a (CommRingCat.ofHom v.toRes) ha z.2
  change IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) ((z.1 ≫ α) ≫ i) _
  rw [Category.assoc]
  exact this

theorem fr_iff [FiniteDimensional ℚ k] {F : MvPolynomial (Fin (M + 1)) (UnitarySimilitudeShimura.LocalizedIntegers w)} (h : Hyp M F i) (r : ℕ)
    (z₁ z₂ : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes) {a₁ a₂ : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P}
    (c₁ : IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z₁.1 ≫ i) a₁) (c₂ : IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z₂.1 ≫ i) a₂) :
    v.Fr r z₁ z₂ ↔ ∃ u : UnitarySimilitudeShimura.primeResidueField v.P, u ≠ 0 ∧ ∀ l, a₁ l ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = u * a₂ l := by
  obtain ⟨σ, hσ, hc⟩ := frob_ex v r
  let z₃ : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes := ⟨UnitarySimilitudeShimura.spectrumMap₂ σ ≫ z₁.1, by
    rw [Category.assoc, z₁.2, UnitarySimilitudeShimura.spectrumMap₂, UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc]⟩
  have c₃ : IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z₃.1 ≫ i) fun k => σ (a₁ k) := by
    have := c₁.nat (CommRingCat.ofHom σ)
    rw [← Category.assoc] at this
    exact this
  have key := (pts _ M _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes).2.2 z₂ z₃ a₂ _ c₂ c₃
  constructor
  · rintro ⟨σ', hσ', e⟩
    obtain rfl : σ' = σ := RingHom.ext fun a => by rw [hσ, hσ']
    obtain ⟨u, hu, e2⟩ := key.1 (Subtype.ext e)
    exact ⟨u, hu, fun l => by rw [← hσ]; exact congrFun e2 l⟩
  · rintro ⟨u, hu, e⟩
    exact ⟨σ, hσ, congrArg Subtype.val (key.2 ⟨u, hu, funext fun l => by rw [hσ, e]⟩)⟩
end geo
end DworkFamily.G.FermatPointCount
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatPointCount

theorem finsum_ind {Y : Type} (p : Y → Prop) [Finite {y // p y}] (R : Type) [Semiring R] :
    ∑ᶠ y, (((if p y then 1 else 0 : ℕ)) : R) = (Nat.card {y // p y} : R) := by
  have hf : {y | p y}.Finite := (Set.finite_coe_iff (s := {y | p y})).1 (inferInstanceAs (Finite {y // p y}))
  have hc := Nat.subtype_card (p := p) hf.toFinset (by simp)
  rw [finsum_eq_sum_of_support_subset (s := hf.toFinset) _ (fun y hy => by
    have : p y := by
      by_contra hn
      exact hy (by simp [hn])
    simpa using this), hc, Finset.sum_congr rfl (g := fun _ => (1 : R)) (fun y hy => by
    have : p y := by simpa using hy
    simp [this])]
  simp

theorem fin_pow {K : Type} [Field K] {Q : ℕ} (hQ : 1 < Q) (c : K) : Finite {a : K // a ^ Q = c * a} := by
  have hne : (Polynomial.X ^ Q - Polynomial.C c * Polynomial.X : Polynomial K) ≠ 0 := fun e => by
    have := congrArg (fun f => Polynomial.coeff f Q) e
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, hQ.ne] at this
  have : {a : K | a ^ Q = c * a}.Finite :=
    Set.Finite.subset (Polynomial.X ^ Q - Polynomial.C c * Polynomial.X : Polynomial K).roots.toFinset.finite_toSet
      fun a ha => by
        have ha' : a ^ Q = c * a := ha
        simp [Polynomial.mem_roots hne, Polynomial.IsRoot, ha']
  exact this.to_subtype

variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {M m : ℕ} {X : Scheme.{0}}
  {i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)}

theorem toRes_pow_card_pow [FiniteDimensional ℚ k] (r : ℕ) (a : UnitarySimilitudeShimura.LocalizedIntegers w) :
    v.toRes a ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = v.toRes a := by
  obtain ⟨σ, h1, h2⟩ := frob_ex v r
  rw [← h1]; exact RingHom.congr_fun h2 a

theorem inv_res {x : UnitarySimilitudeShimura.LocalizedIntegers w} {y : Zb} (e : (y : Qb) * UnitarySimilitudeShimura.LocalizedIntegers.toQ w x = 1) :
    v.toRes x * UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P y = 1 := by
  have h1 : UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) y) = (y : Qb) := IsLocalization.lift_eq _ _
  have h2 : UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P (v.toO x) = UnitarySimilitudeShimura.LocalizedIntegers.toQ w x := RingHom.congr_fun (EtaleCohomologyTheory.Van.toQ_comp v) x
  have h3 : v.toO x * algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) y = 1 := UnitarySimilitudeShimura.ShimuraTowerCohomology.closureValuationRing_toQ_injective v.P (by
    rw [map_mul, map_one, h1, h2, mul_comm]; exact e)
  have := congrArg (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) h3
  rwa [map_mul, map_one] at this

def TwistedFermatPointEquations (Q : ℕ) (η : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) (m : ℕ) (x : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) : Prop :=
  x ≠ 0 ∧ ∑ l, x l ^ m = 0 ∧ ∀ l, x l ^ Q = η l * x l

theorem card_quot (Q : ℕ) (η : Fin (M + 1) → Zb) :
    Nat.card {x : Fin (M + 1) → Zb ⧸ v.P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
      ∀ i, x i ^ Q = Ideal.Quotient.mk v.P (η i) * x i} =
    Nat.card {x // TwistedFermatPointEquations v Q (fun l => UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l)) m x} := by
  let e : (Zb ⧸ v.P) ≃+* UnitarySimilitudeShimura.primeResidueField v.P := IsLocalization.AtPrime.equivQuotMaximalIdeal v.P (UnitarySimilitudeShimura.ClosureValuationRing v.P)
  have he : ∀ y, e (Ideal.Quotient.mk v.P y) = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P y := fun y =>
    IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk v.P (UnitarySimilitudeShimura.ClosureValuationRing v.P) y
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => e.toEquiv) fun x => ?_)
  unfold TwistedFermatPointEquations DworkFamily.fer
  have h1 : (fun l => e (x l)) ≠ 0 ↔ x ≠ 0 := by
    refine not_congr ⟨fun h => funext fun l => e.injective ?_, fun h => funext fun l => ?_⟩
    · simpa using congrFun h l
    · simp [h]
  have h2 : ∑ l, e (x l) ^ m = 0 ↔ ∑ l, x l ^ m = 0 := by
    rw [← map_eq_zero_iff e e.injective, map_sum]
    simp
  have h3 : ∀ l, e (x l) ^ Q = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l) * e (x l) ↔ x l ^ Q = Ideal.Quotient.mk v.P (η l) * x l := fun l => by
    rw [← he, ← map_pow, ← map_mul]; exact e.injective.eq_iff
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  exact and_congr h1.symm (and_congr h2.symm (forall_congr' fun l => (h3 l).symm))

theorem fermat_solution_smul {K : Type} [Field K] {x : Fin (M + 1) → K} {u : K} (hu : u ≠ 0) (h0 : x ≠ 0) (h1 : ∑ l, x l ^ m = 0) :
    (fun l => u * x l) ≠ 0 ∧ ∑ l, (u * x l) ^ m = 0 := by
  refine ⟨fun e => h0 (funext fun l => ?_), ?_⟩
  · have := congrFun e l
    simpa [hu] using this
  · simp only [mul_pow]
    rw [← Finset.mul_sum, h1, mul_zero]

theorem main_card [FiniteDimensional ℚ k] (h : Hyp M (fermatDiagonalForm M m (fun _ => 1)) i) (ξ : Fin (M + 1) → UnitarySimilitudeShimura.LocalizedIntegers w)
    (η : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) (hξ : ∀ l, v.toRes (ξ l) * η l = 1) {α : X ⟶ X}
    (hE : Eff i i (RingHom.id _) ξ α) (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M) (r : ℕ) (hr : 1 ≤ r) :
    Finite {z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes // v.Fr r (z.map α hα) z} ∧
    Nat.card {x // TwistedFermatPointEquations v (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r) η m x} =
      Nat.card {z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes // v.Fr r (z.map α hα) z} *
        (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r - 1) := by
  obtain ⟨p, e, hP, hp, hq, he⟩ := EtaleCohomologyTheory.Frob.frob_data' v
  have : CharP (UnitarySimilitudeShimura.primeResidueField v.P) p := (CharP.charP_iff_prime_eq_zero hP).2 hp
  have hQp : Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = p ^ (e * r) := by rw [hq, pow_mul]
  have hne : e * r ≠ 0 := Nat.mul_ne_zero he.ne' (by omega)
  generalize hQd : Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = Q at hQp ⊢
  have hQ1 : 1 < Q := hQp ▸ Nat.one_lt_pow hne hP.one_lt
  have hdvd : p ∣ Q := hQp ▸ dvd_pow_self p hne
  have P := pts _ M _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes
  have hres : ∀ a, v.toRes a ^ Q = v.toRes a := fun a => hQd ▸ toRes_pow_card_pow v r a
  have hpt : ∀ x : {x // TwistedFermatPointEquations v Q η m x}, ∃ z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes,
      IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z.1 ≫ i) x.1 := fun x =>
    P.2.1 x.1 x.2.1 (by rw [eval_fermat_form]; exact x.2.2.1)
  choose zf hzf using hpt
  have hmem : ∀ x, v.Fr r ((zf x).map α hα) (zf x) := fun x =>
    (fr_iff v h r _ _ (co_map v hE hα _ (hzf x)) (hzf x)).2 ⟨1, one_ne_zero, fun l => by
      rw [hQd, mul_pow, hres, x.2.2.2 l, one_mul, ← mul_assoc, hξ, one_mul]⟩
  let g : {x // TwistedFermatPointEquations v Q η m x} → {z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes // v.Fr r (z.map α hα) z} :=
    fun x => ⟨zf x, hmem x⟩
  have gs : Function.Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha, ha0, hF⟩ := P.1 z
    rw [eval_fermat_form] at hF
    obtain ⟨u, hu, e⟩ := (fr_iff v h r _ _ (co_map v hE hα _ ha) ha).1 hz
    have e1 : ∀ l, a l ^ Q = u * η l * a l := fun l => by
      have h1 := e l
      rw [hQd, mul_pow, hres] at h1
      calc a l ^ Q = η l * (v.toRes (ξ l) * a l ^ Q) := by
            rw [← mul_assoc, mul_comm (η l), hξ, one_mul]
        _ = _ := by rw [h1]; ring
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (n := Q - 1) (by omega)
    have c0 : c ≠ 0 := fun e0 => by
      rw [e0, zero_pow (by omega)] at hc
      exact inv_ne_zero hu hc.symm
    have hcu : c ^ Q * u = c := by
      obtain ⟨n, rfl⟩ : ∃ n, Q = n + 1 := ⟨Q - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hc
      rw [pow_succ, hc]
      field_simp
    have pre := fermat_solution_smul (m := m) c0 ha0 hF
    have hC : TwistedFermatPointEquations v Q η m (fun l => c * a l) := ⟨pre.1, pre.2, fun l => by
      rw [mul_pow, e1]
      linear_combination (η l * a l) * hcu⟩
    refine ⟨⟨_, hC⟩, Subtype.ext ?_⟩
    exact (P.2.2 (zf ⟨_, hC⟩) z _ _ (hzf _) (ha.scale (isUnit_iff_ne_zero.2 c0))).2
      ⟨1, one_ne_zero, by simp⟩
  have ge : ∀ x y, g x = g y ↔ ∃ u : UnitarySimilitudeShimura.primeResidueField v.P, u ≠ 0 ∧ y.1 = fun l => u * x.1 l := fun x y => by
    rw [Subtype.ext_iff]; exact P.2.2 _ _ _ _ (hzf x) (hzf y)
  have hS : ∀ x (u : UnitarySimilitudeShimura.primeResidueField v.P), TwistedFermatPointEquations v Q η m x → u ^ Q = u → u ≠ 0 → TwistedFermatPointEquations v Q η m fun l => u * x l :=
    fun x u hx h1 h2 => by
      have pre := fermat_solution_smul (m := m) h2 hx.1 hx.2.1
      exact ⟨pre.1, pre.2, fun l => by rw [mul_pow, h1, hx.2.2 l]; ring⟩
  have fS : Finite {x // TwistedFermatPointEquations v Q η m x} := by
    have := fun l => fin_pow hQ1 (η l)
    exact Finite.of_injective (β := ∀ l, {a : UnitarySimilitudeShimura.primeResidueField v.P // a ^ Q = η l * a}) (fun x l => ⟨x.1 l, x.2.2.2 l⟩)
      fun x y e => Subtype.ext (funext fun l => congrArg Subtype.val (congrFun e l))
  refine ⟨Finite.of_surjective g gs, ?_⟩
  rw [card_fib Q η (TwistedFermatPointEquations v Q η m) (fun x hx => ⟨hx.1, hx.2.2⟩) hS g gs ge, card_mu p Q hdvd hQ1]

include v in
theorem one_le_Q [FiniteDimensional ℚ k] (r : ℕ) : 1 ≤ Nat.card (𝓞 k ⧸ w.asIdeal) ^ r := by
  obtain ⟨p, e, hP, hp, hq, he⟩ := EtaleCohomologyTheory.Frob.frob_data' v
  rw [hq]
  exact Nat.one_le_pow _ _ (Nat.pow_pos hP.pos)
end FermatPointCount

theorem jl : T.FermatSpecialPointsLift := FermatPointCount.jl

theorem jc : T.LefschetzNumberAffineCount := by
  intro l _ k _ w v M m X i ξ η α hα s r Q _ _ _ h hE hη _ hs hr hQ _
  subst hQ
  have hp : UnitarySimilitudeShimura.IsProj (i ≫ ProjSpace.π _ M) := ⟨M, i, by have := h.1; infer_instance, rfl⟩
  obtain ⟨hf, hc⟩ := FermatPointCount.main_card v h (fun l => (ξ l : UnitarySimilitudeShimura.LocalizedIntegers w)) (fun l => UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l))
    (fun l => FermatPointCount.inv_res v (hη l)) hE hα r hr
  have e1 : ∀ z, (gr _ α hα).cnt v (s z) (fun z' => v.Fr r z' z) =
      if v.Fr r (z.map α hα) z then 1 else 0 := fun z => FermatPointCount.cnt_eq v hp α hα _ z _ (hs z)
  simp only [e1]
  rw [FermatPointCount.finsum_ind (fun z => v.Fr r (z.map α hα) z), FermatPointCount.card_quot, hc, Nat.cast_mul,
    Nat.cast_sub (FermatPointCount.one_le_Q v r), Nat.cast_one]
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace DworkFamily.G.DworkEquationEvaluation
attribute [local instance] MvPolynomial.gradedAlgebra

theorem eval_dworkForm_eq_dw {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) (M : ℕ) (c τ : R) (a : Fin (M + 1) → B) :
    eval₂Hom φ a (dwF M c τ) = DworkFamily.dw (M + 1) (φ c) (φ τ) a := by
  simp only [dwF, DworkFamily.dw, map_sub, map_sum, map_mul, map_pow, map_prod, eval₂Hom_C, eval₂Hom_X', map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k = 0
  · simp [h]
  · have : k.val ≠ 0 := fun e => h (Fin.ext e)
    simp [h, this]

theorem map_dwork_value {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (N : ℕ) (c τ : A) (x : Fin N → A) :
    φ (DworkFamily.dw N c τ x) = DworkFamily.dw N (φ c) (φ τ) fun k => φ (x k) := by
  simp only [DworkFamily.dw, map_sub, map_sum, map_mul, map_pow, map_prod, map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem dwork_value_homogeneous {B : Type} [CommRing B] (N : ℕ) (c τ u : B) (x : Fin N → B) :
    DworkFamily.dw N c τ (fun k => u * x k) = u ^ N * DworkFamily.dw N c τ x := by
  simp only [DworkFamily.dw, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · ring

def ce {B : Type} [CommRing B] {N : ℕ} (c : B) (k : Fin N) : B := if k.val = 0 then c else 1

theorem dwork_value_update {B : Type} [CommRing B] (N : ℕ) (c τ : B) (x : Fin N → B) (j : Fin N) (y : B) :
    DworkFamily.dw N c τ (Function.update x j y) = ce c j * y ^ N +
      (-((N : B) * τ) * ∏ l ∈ Finset.univ.erase j, x l) * y + ∑ l ∈ Finset.univ.erase j, ce c l * x l ^ N := by
  have e1 : ∑ l ∈ Finset.univ.erase j, (if l.val = 0 then c else 1) * Function.update x j y l ^ N =
      ∑ l ∈ Finset.univ.erase j, ce c l * x l ^ N :=
    Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]; rfl
  have e2 : ∏ l ∈ Finset.univ.erase j, Function.update x j y l = ∏ l ∈ Finset.univ.erase j, x l :=
    Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  unfold DworkFamily.dw
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), e1, e2,
    Function.update_self]
  change ce c j * y ^ N + _ - _ = _
  ring

open UnitaryShimuraModels.AffineOrdinaryLocusAux in
theorem lift_aff (P : Ideal Zb) [P.IsMaximal] (n : ℕ) (A B C : Zb) (hA : piP P A ≠ 0) (t : UnitarySimilitudeShimura.primeResidueField P)
    (ht : piP P A * t ^ (n + 2) + piP P B * t + piP P C = 0) :
    ∃ y : UnitarySimilitudeShimura.ClosureValuationRing P, algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) A * y ^ (n + 2) + algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) B * y +
      algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) C = 0 ∧ IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P) y = t := by
  set q : Polynomial Zb := Polynomial.X ^ (n + 2) +
    (Polynomial.C (B * A ^ n) * Polynomial.X + Polynomial.C (C * A ^ (n + 1))) with hq
  have hdeg : (Polynomial.C (B * A ^ n) * Polynomial.X + Polynomial.C (C * A ^ (n + 1))).degree < ((n + 2 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_linear_le (by exact_mod_cast (by omega : 1 < n + 2))
  obtain ⟨Y, hY, hYt⟩ := FermatPointCount.lift_root P (n + 2) q (Polynomial.monic_X_pow_add hdeg)
    (by rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rw [Polynomial.degree_X_pow]; exact hdeg),
      Polynomial.natDegree_X_pow]) (piP P A * t) (by
      simp only [hq, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_mul, map_mul, map_pow]
      linear_combination (piP P A) ^ (n + 1) * ht)
  have hY' : Y ^ (n + 2) + (B * A ^ n * Y + C * A ^ (n + 1)) = 0 := by simpa [hq] using hY
  have hu : IsUnit (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) A) := by
    have : IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) A) ≠ 0 := hA
    rwa [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at this
  obtain ⟨u, hu⟩ := hu
  have hy : (u : UnitarySimilitudeShimura.ClosureValuationRing P) * (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) Y * ((u⁻¹ : (UnitarySimilitudeShimura.ClosureValuationRing P)ˣ) : UnitarySimilitudeShimura.ClosureValuationRing P)) = algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) Y := by
    rw [mul_comm, mul_assoc, Units.inv_mul, mul_one]
  set y := algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) Y * ((u⁻¹ : (UnitarySimilitudeShimura.ClosureValuationRing P)ˣ) : UnitarySimilitudeShimura.ClosureValuationRing P) with hyd
  have hz := congrArg (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P)) hY'
  simp only [map_add, map_mul, map_pow, map_zero, ← hu, ← hy] at hz
  refine ⟨y, ?_, ?_⟩
  · have hun : IsUnit ((u : UnitarySimilitudeShimura.ClosureValuationRing P) ^ (n + 1)) := u.isUnit.pow _
    apply hun.mul_right_injective
    simp only [← hu, mul_zero]
    linear_combination hz
  · have h1 := congrArg (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P)) hy
    rw [map_mul, hu] at h1
    have h2 : IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) A) = piP P A := rfl
    have h3 : IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) Y) = piP P Y := rfl
    rw [h2, h3, hYt] at h1
    exact mul_left_cancel₀ hA h1

variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {M : ℕ} {X : Scheme.{0}}
  {i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)}

theorem toO_eq_algebraMap {x : UnitarySimilitudeShimura.LocalizedIntegers w} {y : Zb} (e : UnitarySimilitudeShimura.LocalizedIntegers.toQ w x = (y : Qb)) : v.toO x = algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) y := by
  have h1 : UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) y) = (y : Qb) := IsLocalization.lift_eq _ _
  have h2 : UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P (v.toO x) = UnitarySimilitudeShimura.LocalizedIntegers.toQ w x := RingHom.congr_fun (EtaleCohomologyTheory.Van.toQ_comp v) x
  exact UnitarySimilitudeShimura.ShimuraTowerCohomology.closureValuationRing_toQ_injective v.P (by rw [h1, h2, e])

theorem red_of {F : MvPolynomial (Fin (M + 1)) (UnitarySimilitudeShimura.LocalizedIntegers w)} (h : Hyp M F i) (b : Fin (M + 1) → UnitarySimilitudeShimura.ClosureValuationRing v.P)
    (j : Fin (M + 1)) (hj : IsUnit (b j)) (hb : eval₂Hom v.toO b F = 0)
    (z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes) (a : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P)
    (ha : IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z.1 ≫ i) a) (hab : ∀ l, IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b l) = a l) :
    ∃ x, v.Red x z := by
  obtain ⟨f, hf, ef⟩ := exists_isHomogeneousCoordsInChart (B := .of (UnitarySimilitudeShimura.ClosureValuationRing v.P)) (UnitarySimilitudeShimura.spectrumMap₂ v.toO) b j hj
  obtain ⟨t₀, rfl⟩ := (h.2 _ f b (CommRingCat.ofHom v.toO) ⟨j, hf⟩ ef).2 (by
    rw [CommRingCat.hom_ofHom]; exact hb)
  let t : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toO := ⟨t₀, by simpa using ef⟩
  have ht : IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.ClosureValuationRing v.P)) (t.1 ≫ i) b := ⟨j, hf⟩
  have hc1 := ht.nat (CommRingCat.ofHom (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)))
  refine ⟨⟨UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P) ≫ t.1, ?_⟩, t, rfl, ?_⟩
  · rw [Category.assoc, t.2, EtaleCohomologyTheory.Van.spm_toQ_eq_comp v]
  · have e : (UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ≫ t.1) ≫ i ≫ ProjSpace.π _ M = UnitarySimilitudeShimura.spectrumMap₂ v.toRes := by
      rw [Category.assoc, t.2, EtaleCohomologyTheory.Van.spm_toRes_eq_residue_comp_toO v]
    have ea : (fun l => (CommRingCat.ofHom (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P))).hom (b l)) = a := funext hab
    rw [ea, ← Category.assoc] at hc1
    exact congrArg Subtype.val (((pts _ M _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes).2.2
      ⟨UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ≫ t.1, e⟩ z a a hc1 ha).2 ⟨1, one_ne_zero, by simp⟩)

open UnitaryShimuraModels.AffineOrdinaryLocusAux in
theorem exists_lift (hM : 1 ≤ M) {c' τ' : UnitarySimilitudeShimura.LocalizedIntegers w} (h : Hyp M (dwF M c' τ') i) {c₀ τ₀ : Zb}
    (hc : UnitarySimilitudeShimura.LocalizedIntegers.toQ w c' = (c₀ : Qb)) (ht : UnitarySimilitudeShimura.LocalizedIntegers.toQ w τ' = (τ₀ : Qb)) (hc0 : c₀ ∉ v.P)
    (z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes) : ∃ x, v.Red x z := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  obtain ⟨a, ha, ha0, hF⟩ := (pts _ _ _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes).1 z
  have eO : ∀ x : Zb, IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) x) = piP v.P x := fun _ => rfl
  have rc : v.toRes c' = piP v.P c₀ := by
    change IsLocalRing.residue _ (v.toO c') = _
    rw [toO_eq_algebraMap v hc]; rfl
  have rt : v.toRes τ' = piP v.P τ₀ := by
    change IsLocalRing.residue _ (v.toO τ') = _
    rw [toO_eq_algebraMap v ht]; rfl
  rw [eval_dworkForm_eq_dw, rc, rt] at hF
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ha0
  choose d hd using fun l => piP_surjective v.P (a l)
  have hpc : piP v.P c₀ ≠ 0 := by
    intro e
    apply hc0
    have := (IsLocalRing.residue_eq_zero_iff _).1 e
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at this
    by_contra hn
    exact this (IsLocalization.map_units (UnitarySimilitudeShimura.ClosureValuationRing v.P) (⟨c₀, hn⟩ : v.P.primeCompl))
  set Aa : Zb := ce c₀ j with hAa
  set Bb : Zb := -(((n + 1 + 1 : ℕ) : Zb) * τ₀) * ∏ l ∈ Finset.univ.erase j, d l with hBb
  set Cc : Zb := ∑ l ∈ Finset.univ.erase j, ce c₀ l * d l ^ (n + 1 + 1) with hCc
  have pce : ∀ l : Fin (n + 1 + 1), piP v.P (ce c₀ l) = ce (piP v.P c₀) l := fun l => by
    unfold ce; split_ifs <;> simp
  have hA : piP v.P Aa ≠ 0 := by
    rw [hAa, pce]; unfold ce; split_ifs
    · exact hpc
    · exact one_ne_zero
  have sp := dwork_value_update (n + 1 + 1) (piP v.P c₀) (piP v.P τ₀) a j (a j)
  rw [Function.update_eq_self, hF] at sp
  have hB : piP v.P Bb = -(((n + 1 + 1 : ℕ) : UnitarySimilitudeShimura.primeResidueField v.P) * piP v.P τ₀) * ∏ l ∈ Finset.univ.erase j, a l := by
    simp only [hBb, map_mul, map_neg, map_natCast, map_prod, hd]
  have hC : piP v.P Cc = ∑ l ∈ Finset.univ.erase j, ce (piP v.P c₀) l * a l ^ (n + 1 + 1) := by
    simp only [hCc, map_sum, map_mul, map_pow, hd, pce]
  obtain ⟨y, hy, hyj⟩ := lift_aff v.P n Aa Bb Cc hA (a j) (by
    rw [hB, hC, hAa, pce]; exact sp.symm)
  set ι := algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) with hι
  set b : Fin (n + 1 + 1) → UnitarySimilitudeShimura.ClosureValuationRing v.P := Function.update (fun l => ι (d l)) j y with hb
  have hab : ∀ l, IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b l) = a l := fun l => by
    by_cases e : l = j
    · subst e; rw [hb, Function.update_self, hyj]
    · rw [hb, Function.update_of_ne e, eO, hd]
  refine red_of v h b j ?_ ?_ z a ha hab
  · have : IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P) (b j) ≠ 0 := by rw [hab]; exact hj
    rwa [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at this
  · rw [eval_dworkForm_eq_dw, toO_eq_algebraMap v hc, toO_eq_algebraMap v ht, hb, dwork_value_update]
    have ice : ∀ l : Fin (n + 1 + 1), ι (ce c₀ l) = ce (ι c₀) l := fun l => by
      unfold ce; split_ifs <;> simp
    have e1 : ι Aa = ce (ι c₀) j := ice j
    have e2 : ι Bb = -(((n + 1 + 1 : ℕ) : UnitarySimilitudeShimura.ClosureValuationRing v.P) * ι τ₀) * ∏ l ∈ Finset.univ.erase j, ι (d l) := by
      simp only [hBb, map_mul, map_neg, map_natCast, map_prod]
    have e3 : ι Cc = ∑ l ∈ Finset.univ.erase j, ce (ι c₀) l * ι (d l) ^ (n + 1 + 1) := by
      simp only [hCc, map_sum, map_mul, map_pow, ice]
    rw [← e1, ← e2, ← e3]
    exact hy
end DworkFamily.G.DworkEquationEvaluation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace DworkFamily.G.DworkEquationEvaluation
attribute [local instance] MvPolynomial.gradedAlgebra
open FermatPointCount

variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {M : ℕ} {X : Scheme.{0}}
  {i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)}

def TwistedHypersurfacePointEquations (F : MvPolynomial (Fin (M + 1)) (UnitarySimilitudeShimura.LocalizedIntegers w)) (Q : ℕ) (η : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P)
    (x : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) : Prop :=
  x ≠ 0 ∧ eval₂Hom v.toRes x F = 0 ∧ ∀ l, x l ^ Q = η l * x l

theorem ne_scale {K : Type} [Field K] {x : Fin (M + 1) → K} {u : K} (hu : u ≠ 0) (h0 : x ≠ 0) :
    (fun l => u * x l) ≠ 0 := fun e => h0 (funext fun l => by
  have := congrFun e l
  simpa [hu] using this)

theorem main_card [FiniteDimensional ℚ k] {F : MvPolynomial (Fin (M + 1)) (UnitarySimilitudeShimura.LocalizedIntegers w)} (h : Hyp M F i)
    (hsc : ∀ (x : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) (u : UnitarySimilitudeShimura.primeResidueField v.P), u ≠ 0 → eval₂Hom v.toRes x F = 0 →
      eval₂Hom v.toRes (fun l => u * x l) F = 0)
    (ξ : Fin (M + 1) → UnitarySimilitudeShimura.LocalizedIntegers w) (η : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) (hξ : ∀ l, v.toRes (ξ l) * η l = 1) {α : X ⟶ X}
    (hE : Eff i i (RingHom.id _) ξ α) (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M) (r : ℕ) (hr : 1 ≤ r) :
    Finite {z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes // v.Fr r (z.map α hα) z} ∧
    Nat.card {x // TwistedHypersurfacePointEquations v F (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r) η x} =
      Nat.card {z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes // v.Fr r (z.map α hα) z} *
        (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r - 1) := by
  obtain ⟨p, e, hP, hp, hq, he⟩ := EtaleCohomologyTheory.Frob.frob_data' v
  have : CharP (UnitarySimilitudeShimura.primeResidueField v.P) p := (CharP.charP_iff_prime_eq_zero hP).2 hp
  have hQp : Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = p ^ (e * r) := by rw [hq, pow_mul]
  have hne : e * r ≠ 0 := Nat.mul_ne_zero he.ne' (by omega)
  generalize hQd : Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = Q at hQp ⊢
  have hQ1 : 1 < Q := hQp ▸ Nat.one_lt_pow hne hP.one_lt
  have hdvd : p ∣ Q := hQp ▸ dvd_pow_self p hne
  have P := pts _ M _ X i h (UnitarySimilitudeShimura.primeResidueField v.P) v.toRes
  have hres : ∀ a, v.toRes a ^ Q = v.toRes a := fun a => hQd ▸ toRes_pow_card_pow v r a
  have hpt : ∀ x : {x // TwistedHypersurfacePointEquations v F Q η x}, ∃ z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes,
      IsHomogeneousCoords (B := .of (UnitarySimilitudeShimura.primeResidueField v.P)) (z.1 ≫ i) x.1 := fun x =>
    P.2.1 x.1 x.2.1 x.2.2.1
  choose zf hzf using hpt
  have hmem : ∀ x, v.Fr r ((zf x).map α hα) (zf x) := fun x =>
    (fr_iff v h r _ _ (co_map v hE hα _ (hzf x)) (hzf x)).2 ⟨1, one_ne_zero, fun l => by
      rw [hQd, mul_pow, hres, x.2.2.2 l, one_mul, ← mul_assoc, hξ, one_mul]⟩
  let g : {x // TwistedHypersurfacePointEquations v F Q η x} → {z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes // v.Fr r (z.map α hα) z} :=
    fun x => ⟨zf x, hmem x⟩
  have gs : Function.Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha, ha0, hF⟩ := P.1 z
    obtain ⟨u, hu, e⟩ := (fr_iff v h r _ _ (co_map v hE hα _ ha) ha).1 hz
    have e1 : ∀ l, a l ^ Q = u * η l * a l := fun l => by
      have h1 := e l
      rw [hQd, mul_pow, hres] at h1
      calc a l ^ Q = η l * (v.toRes (ξ l) * a l ^ Q) := by
            rw [← mul_assoc, mul_comm (η l), hξ, one_mul]
        _ = _ := by rw [h1]; ring
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (n := Q - 1) (by omega)
    have c0 : c ≠ 0 := fun e0 => by
      rw [e0, zero_pow (by omega)] at hc
      exact inv_ne_zero hu hc.symm
    have hcu : c ^ Q * u = c := by
      obtain ⟨n, rfl⟩ : ∃ n, Q = n + 1 := ⟨Q - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hc
      rw [pow_succ, hc]
      field_simp
    have hC : TwistedHypersurfacePointEquations v F Q η (fun l => c * a l) := ⟨ne_scale c0 ha0, hsc a c c0 hF, fun l => by
      rw [mul_pow, e1]
      linear_combination (η l * a l) * hcu⟩
    refine ⟨⟨_, hC⟩, Subtype.ext ?_⟩
    exact (P.2.2 (zf ⟨_, hC⟩) z _ _ (hzf _) (ha.scale (isUnit_iff_ne_zero.2 c0))).2
      ⟨1, one_ne_zero, by simp⟩
  have ge : ∀ x y, g x = g y ↔ ∃ u : UnitarySimilitudeShimura.primeResidueField v.P, u ≠ 0 ∧ y.1 = fun l => u * x.1 l := fun x y => by
    rw [Subtype.ext_iff]; exact P.2.2 _ _ _ _ (hzf x) (hzf y)
  have hS : ∀ x (u : UnitarySimilitudeShimura.primeResidueField v.P), TwistedHypersurfacePointEquations v F Q η x → u ^ Q = u → u ≠ 0 → TwistedHypersurfacePointEquations v F Q η fun l => u * x l :=
    fun x u hx h1 h2 => ⟨ne_scale h2 hx.1, hsc x u h2 hx.2.1, fun l => by rw [mul_pow, h1, hx.2.2 l]; ring⟩
  have fS : Finite {x // TwistedHypersurfacePointEquations v F Q η x} := by
    have := fun l => fin_pow hQ1 (η l)
    exact Finite.of_injective (β := ∀ l, {a : UnitarySimilitudeShimura.primeResidueField v.P // a ^ Q = η l * a}) (fun x l => ⟨x.1 l, x.2.2.2 l⟩)
      fun x y e => Subtype.ext (funext fun l => congrArg Subtype.val (congrFun e l))
  refine ⟨Finite.of_surjective g gs, ?_⟩
  rw [card_fib Q η (TwistedHypersurfacePointEquations v F Q η) (fun x hx => ⟨hx.1, hx.2.2⟩) hS g gs ge, card_mu p Q hdvd hQ1]

theorem card_quot {c' τ' : UnitarySimilitudeShimura.LocalizedIntegers w} {c₀ τ₀ : Zb} (hc : v.toRes c' = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P c₀)
    (ht : v.toRes τ' = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P τ₀) (Q : ℕ) (η : Fin (M + 1) → Zb) :
    Nat.card {x : Fin (M + 1) → Zb ⧸ v.P // x ≠ 0 ∧
      DworkFamily.dw (M + 1) (Ideal.Quotient.mk v.P c₀) (Ideal.Quotient.mk v.P τ₀) x = 0 ∧
      ∀ i, x i ^ Q = Ideal.Quotient.mk v.P (η i) * x i} =
    Nat.card {x // TwistedHypersurfacePointEquations v (dwF M c' τ') Q (fun l => UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l)) x} := by
  let e : (Zb ⧸ v.P) ≃+* UnitarySimilitudeShimura.primeResidueField v.P := IsLocalization.AtPrime.equivQuotMaximalIdeal v.P (UnitarySimilitudeShimura.ClosureValuationRing v.P)
  have he : ∀ y, e (Ideal.Quotient.mk v.P y) = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P y := fun y =>
    IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk v.P (UnitarySimilitudeShimura.ClosureValuationRing v.P) y
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => e.toEquiv) fun x => ?_)
  unfold TwistedHypersurfacePointEquations
  have h1 : (fun l => e (x l)) ≠ 0 ↔ x ≠ 0 := by
    refine not_congr ⟨fun h => funext fun l => e.injective ?_, fun h => funext fun l => ?_⟩
    · simpa using congrFun h l
    · simp [h]
  have h2 : eval₂Hom v.toRes (fun l => e (x l)) (dwF M c' τ') = 0 ↔
      DworkFamily.dw (M + 1) (Ideal.Quotient.mk v.P c₀) (Ideal.Quotient.mk v.P τ₀) x = 0 := by
    rw [eval_dworkForm_eq_dw, hc, ht, ← he, ← he, ← map_eq_zero_iff e e.injective (x := DworkFamily.dw _ _ _ _)]
    exact iff_of_eq (congrArg (· = 0) (map_dwork_value (e : (Zb ⧸ v.P) →+* UnitarySimilitudeShimura.primeResidueField v.P) _ _ _ x).symm)
  have h3 : ∀ l, e (x l) ^ Q = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l) * e (x l) ↔ x l ^ Q = Ideal.Quotient.mk v.P (η l) * x l := fun l => by
    rw [← he, ← map_pow, ← map_mul]; exact e.injective.eq_iff
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  exact and_congr h1.symm (and_congr h2.symm (forall_congr' fun l => (h3 l).symm))

variable {l : ℕ} [Fact l.Prime]

theorem point_count_dwork_form [FiniteDimensional ℚ k] {c' τ' : UnitarySimilitudeShimura.LocalizedIntegers w} {c₀ τ₀ : Zb} (hc : v.toRes c' = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P c₀)
    (ht : v.toRes τ' = UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P τ₀) (ξ : Fin (M + 1) → (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ) (η : Fin (M + 1) → Zb) (α : X ⟶ X)
    (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M)
    (s : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes → UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (r : ℕ)
    (h : Hyp M (dwF M c' τ') i) (hE : Eff i i (RingHom.id _) (fun k => (ξ k : UnitarySimilitudeShimura.LocalizedIntegers w)) α)
    (hη : ∀ k, (η k : Qb) * UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k) = 1) (hs : ∀ z, v.Red (s z) z) (hr : 1 ≤ r) :
    (∑ᶠ z, (((gr _ α hα).cnt v (s z) (fun z' => v.Fr r z' z) : ℕ) : ℚ_[l])) *
      (((Nat.card (𝓞 k ⧸ w.asIdeal) ^ r : ℕ) : ℚ_[l]) - 1) =
    (Nat.card {x : Fin (M + 1) → Zb ⧸ v.P // x ≠ 0 ∧
      DworkFamily.dw (M + 1) (Ideal.Quotient.mk v.P c₀) (Ideal.Quotient.mk v.P τ₀) x = 0 ∧
      ∀ i, x i ^ (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r) = Ideal.Quotient.mk v.P (η i) * x i} : ℚ_[l]) := by
  have hp : UnitarySimilitudeShimura.IsProj (i ≫ ProjSpace.π _ M) := ⟨M, i, by have := h.1; infer_instance, rfl⟩
  have hsc : ∀ (x : Fin (M + 1) → UnitarySimilitudeShimura.primeResidueField v.P) (u : UnitarySimilitudeShimura.primeResidueField v.P), u ≠ 0 → eval₂Hom v.toRes x (dwF M c' τ') = 0 →
      eval₂Hom v.toRes (fun l => u * x l) (dwF M c' τ') = 0 := fun x u _ e => by
    rw [eval_dworkForm_eq_dw] at e ⊢
    rw [dwork_value_homogeneous, e, mul_zero]
  obtain ⟨hf, hc'⟩ := main_card v h hsc (fun l => (ξ l : UnitarySimilitudeShimura.LocalizedIntegers w)) (fun l => UnitaryShimuraModels.AffineOrdinaryLocusAux.piP v.P (η l))
    (fun l => FermatPointCount.inv_res v (hη l)) hE hα r hr
  have e1 : ∀ z, (gr _ α hα).cnt v (s z) (fun z' => v.Fr r z' z) =
      if v.Fr r (z.map α hα) z then 1 else 0 := fun z => FermatPointCount.cnt_eq v hp α hα _ z _ (hs z)
  simp only [e1]
  rw [FermatPointCount.finsum_ind (fun z => v.Fr r (z.map α hα) z), card_quot v hc ht, hc', Nat.cast_mul,
    Nat.cast_sub (FermatPointCount.one_le_Q v r), Nat.cast_one]
end DworkFamily.G.DworkEquationEvaluation
end
end
