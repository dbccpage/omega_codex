import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.PointStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CharacterTwists
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.TwistedPointSystem
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime ArtinGalois.Fam.HeckeAlgebraTwist
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb)

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem sc_pow (u : c.O) (j : ℕ) : sc D c n (u ^ j) = sc D c n u ^ j := by
  simp only [sc, map_pow]

theorem sc_one : sc D c n (1 : c.O) = 1 := by simp [sc]

theorem pow_fix (τ : AbstractLevelHeckeAlgebra D c n →+* AbstractLevelHeckeAlgebra D c n)
    (hS : ∀ s : LevelWeightDiamondAlgebra D c n, τ (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) :
    ∀ (r : ℕ) (s : LevelWeightDiamondAlgebra D c n), (τ ^ r) (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s := by
  intro r
  induction r with
  | zero => intro s; rfl
  | succ r ih => intro s; rw [pow_succ, RingHom.coe_mul, Function.comp_apply, hS, ih]

theorem pow_sc (τ : AbstractLevelHeckeAlgebra D c n →+* AbstractLevelHeckeAlgebra D c n)
    (hS : ∀ s : LevelWeightDiamondAlgebra D c n, τ (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) (r : ℕ) (u : c.O) :
    (τ ^ r) (sc D c n u) = sc D c n u := pow_fix τ hS r _

theorem pow_T (τ : AbstractLevelHeckeAlgebra D c n →+* AbstractLevelHeckeAlgebra D c n)
    (hS : ∀ s : LevelWeightDiamondAlgebra D c n, τ (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)
    (w : PlaceOutsideLevel D n) (u : c.O) (hT : ∀ j, τ (T D c n w j) = sc D c n (u ^ j) * T D c n w j) :
    ∀ (r j : ℕ), (τ ^ r) (T D c n w j) = sc D c n u ^ (j * r) * T D c n w j := by
  intro r
  induction r with
  | zero => intro j; simp
  | succ r ih =>
    intro j
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, hT, map_mul, ih, sc_pow, map_pow, pow_sc τ hS, ← mul_assoc, ← pow_add]
    congr 2
    ring

theorem mk_X_lastN_eq_heckeOperator (w : PlaceOutsideLevel D n) : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) = T D c n w D.N := by
  have hN : 0 < D.N := (lastIndex₂ D).pos
  unfold T
  rw [dif_pos ⟨hN, le_rfl⟩]
  rfl

theorem T_inl (w : PlaceOutsideLevel D n) (i : Fin D.N) : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, i))) = T D c n w (i.val + 1) := by
  unfold T
  rw [dif_pos ⟨Nat.succ_pos _, i.2⟩]
  rfl

theorem T_inv (w : PlaceOutsideLevel D n) : T D c n w D.N * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
  rw [← mk_X_lastN_eq_heckeOperator]
  have h : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) * MvPolynomial.X (Sum.inr w) - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨w, rfl⟩)
  unfold AbstractLevelHeckeAlgebra.mk at h ⊢
  rw [map_sub, map_one, map_mul] at h
  exact sub_eq_zero.1 h

theorem pow_id (τ : AbstractLevelHeckeAlgebra D c n →+* AbstractLevelHeckeAlgebra D c n) (m : ℕ)
    (hS : ∀ s : LevelWeightDiamondAlgebra D c n, τ (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)
    (hT : ∀ w : PlaceOutsideLevel D n, ∃ u : c.O, u ^ m = 1 ∧ ∀ j, τ (T D c n w j) = sc D c n (u ^ j) * T D c n w j) :
    τ ^ m = RingHom.id _ := by
  have hTw : ∀ (w : PlaceOutsideLevel D n) j, (τ ^ m) (T D c n w j) = T D c n w j := by
    intro w j
    obtain ⟨u, hu, hτ⟩ := hT w
    rw [pow_T τ hS w u hτ, mul_comm j, pow_mul, ← sc_pow, hu, sc_one, one_pow, one_mul]
  have key : (τ ^ m).comp (Ideal.Quotient.mk (heckeRelationIdeal D c n)) = (RingHom.id _).comp (Ideal.Quotient.mk (heckeRelationIdeal D c n)) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact pow_fix τ hS m r
    · rcases i with ⟨w, i⟩ | w
      · exact (congrArg (τ ^ m) (T_inl w i)).trans ((hTw w _).trans (T_inl w i).symm)
      · show (τ ^ m) (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))
        have h1 := T_inv (c := c) w
        have h2 := congrArg (τ ^ m) h1
        rw [map_mul, map_one, hTw] at h2
        calc (τ ^ m) (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)))
            = (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) * T D c n w D.N) * (τ ^ m) (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) := by
              rw [mul_comm _ (T D c n w D.N), h1, one_mul]
          _ = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) := by rw [mul_assoc, h2, mul_one]
  exact Ideal.Quotient.ringHom_ext key

theorem esymm_scale (s : Multiset ℂ) (c : ℂ) (k : ℕ) : (s.map (· * c)).esymm k = c ^ k * s.esymm k := by
  rw [Multiset.esymm, Multiset.esymm, ← Multiset.sum_map_mul_left, Multiset.powersetCard_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
  rw [Function.comp_apply, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate,
    (Multiset.mem_powersetCard.mp hx).2, mul_comm]

theorem unit_id {x : ℂˣ} {l : ℕ} (i : ℕ) (hl : 2 ≤ l) (hx : x ^ l = 1) :
    ((x ^ ((l - 1) * i))⁻¹) ^ (l - 1) = (x⁻¹) ^ i := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  rw [e1, ← inv_pow, ← pow_mul]
  have e2 : (m + 1) * i * (m + 1) = (m + 2) * (m * i) + i := by ring
  rw [e2, pow_add, pow_mul, inv_pow x (m + 2), hx, inv_one, one_pow, one_mul]

theorem eta_pow {K1 K2 : Fld} [NumberField K1] [NumberField K2] {l : ℕ} (cyc : ArtinGalois.Data.CycExt l K1 K2)
    (η : Gal K1 →* ℂˣ) (hη : ∀ g : Gal K1, η g = 1 ↔ g.1 ∈ Gal K2) (g : Gal K1) : η g ^ l = 1 := by
  have hker : η.ker = (Gal K2).subgroupOf (Gal K1) := by
    ext g; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hη]
  have hidx : η.ker.index = l := by rw [hker]; exact ArtinGaloisProofs.b1_b91.relIndex_cyc cyc
  rw [← map_pow, ← MonoidHom.mem_ker, ← hidx]
  exact Subgroup.pow_index_mem _ g

theorem exists_sigma {K1 K2 : Fld} [NumberField K1] [NumberField K2] {l : ℕ} (cyc : ArtinGalois.Data.CycExt l K1 K2)
    (hl : l.Prime) : ∃ σ : AbsGaloisRat, σ ∈ Gal K1 ∧ σ ∉ Gal K2 := by
  by_contra h
  push Not at h
  have h1 : (Gal K2).relIndex (Gal K1) = 1 := Subgroup.relIndex_eq_one.2 fun g hg => h g hg
  have h2 : (Gal K2).relIndex (Gal K1) = l := ArtinGaloisProofs.b1_b91.relIndex_cyc cyc
  exact hl.one_lt.ne' (h2.symm.trans h1)

end ArtinGaloisProofs.TwistedPointSystem
