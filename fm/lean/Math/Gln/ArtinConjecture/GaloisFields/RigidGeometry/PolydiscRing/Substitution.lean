import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime]

def toE (E : Cf p) : OE E →+* E where
  toFun o := ⟨o, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable (E : Cf p) {d : ℕ} (t : ℕ)

theorem integers_toField_injective : Function.Injective (toE E) := fun a b h =>
  Subtype.ext (show ((toE E a : E) : Ql p) = (toE E b : E) from congrArg Subtype.val h)

def dv (e : Fin d →₀ ℕ) : Fin d →₀ ℕ := e.mapRange (· / t) (Nat.zero_div t)

theorem exponentDiv_apply (e : Fin d →₀ ℕ) (i : Fin d) : dv t e i = e i / t := rfl

theorem le_exponentDiv_iff (ht : 0 < t) {e q : Fin d →₀ ℕ} : q ≤ dv t e ↔ t • q ≤ e := by
  simp only [Finsupp.le_def, exponentDiv_apply, Finsupp.smul_apply, smul_eq_mul]
  exact forall_congr' fun i => by rw [Nat.le_div_iff_mul_le ht, mul_comm]

def aa : Fin d ⊕ Fin d → MvPowerSeries (Fin d) E :=
  Sum.elim (fun i => X i) (fun i => ((p : E)⁻¹) • X i ^ t)

theorem hasA (ht : 0 < t) : HasSubst (aa E (d := d) t) :=
  hasSubst_of_constantCoeff_zero fun s => by
    cases s <;> simp [aa, ht.ne']

def psi (ht : 0 < t) : MvPowerSeries (Fin d ⊕ Fin d) (OE E) →+* MvPowerSeries (Fin d) E :=
  (substAlgHom (hasA E t ht)).toRingHom.comp (MvPowerSeries.map (toE E))

theorem prod_aa_pow_eq_monomial (r q : Fin d →₀ ℕ) :
    ((r.sumElim q).prod fun s e => aa E t s ^ e) =
      monomial (r + t • q) (((p : E)⁻¹) ^ q.degree) := by
  rw [Finsupp.prod_sumElim]
  have h1 : (r.prod fun i e => aa E t (Sum.inl i) ^ e) = monomial r 1 := by
    simp [aa, MvPowerSeries.monomial_one_eq]
  have h2 : (q.prod fun i e => aa E t (Sum.inr i) ^ e) = monomial (t • q) (((p : E)⁻¹) ^ q.degree) := by
    have h3 : (q.prod fun i e => (X i ^ t) ^ e : MvPowerSeries (Fin d) E) = monomial (t • q) 1 := by
      rw [MvPowerSeries.monomial_smul_eq]; simp
    calc (q.prod fun i e => aa E t (Sum.inr i) ^ e)
        = q.prod (fun i e => C ((p : E)⁻¹) ^ e * (X i ^ t) ^ e) := by
          simp [aa, smul_eq_C_mul, mul_pow]
      _ = q.prod (fun i e => C ((p : E)⁻¹) ^ e) * q.prod (fun i e => (X i ^ t) ^ e) := Finsupp.prod_mul
      _ = C ((p : E)⁻¹) ^ q.degree * monomial (t • q) 1 := by
          rw [h3, Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      _ = monomial (t • q) (((p : E)⁻¹) ^ q.degree) := by
          rw [← map_pow, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
  simp only [Function.comp_def]
  rw [h1, h2, monomial_mul_monomial, one_mul]

theorem sumElim_split (D : Fin d ⊕ Fin d →₀ ℕ) : ∃ r q : Fin d →₀ ℕ, D = r.sumElim q :=
  ⟨D.comapDomain Sum.inl Sum.inl_injective.injOn, D.comapDomain Sum.inr Sum.inr_injective.injOn, by
    ext (i | i) <;> rfl⟩

theorem psi_apply (ht : 0 < t) (g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)) :
    psi E t ht g = subst (aa E t) (MvPowerSeries.map (toE E) g) := by
  simp only [psi, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]

theorem coeff_psi (ht : 0 < t) (g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)) (e : Fin d →₀ ℕ) :
    coeff e (psi E t ht g) = ∑ q ∈ Finset.Iic (dv t e),
      toE E (coeff ((e - t • q).sumElim q) g) * ((p : E)⁻¹) ^ q.degree := by
  classical
  rw [psi_apply, coeff_subst (hasA E t ht)]
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.Iic (dv t e)).image (fun q => (e - t • q).sumElim q))
    ?sub, Finset.sum_image ?inj]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [prod_aa_pow_eq_monomial, coeff_monomial, if_pos (tsub_add_cancel_of_le ((le_exponentDiv_iff t ht).1 (Finset.mem_Iic.1 hq))).symm,
      coeff_map, smul_eq_mul]
  · intro q1 _ q2 _ h
    ext i
    simpa using congrArg (fun D => D (Sum.inr i)) h
  · intro D hD
    rw [Function.mem_support] at hD
    obtain ⟨r, q, rfl⟩ := sumElim_split D
    rw [prod_aa_pow_eq_monomial, coeff_monomial] at hD
    split_ifs at hD with h
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Iic]
      refine ⟨q, (le_exponentDiv_iff t ht).2 (h ▸ le_add_self), ?_⟩
      rw [h, add_tsub_cancel_right]
    · exact absurd (smul_zero _) hD

theorem psi_C (ht : 0 < t) (o : OE E) : psi E t ht (d := d) (C o) = C (toE E o) := by
  rw [psi_apply, map_C]
  have h := (substAlgHom (hasA E t ht (d := d))).commutes (toE E o)
  rw [coe_substAlgHom] at h
  simpa [MvPowerSeries.algebraMap_apply'] using h

theorem psi_X_inl (ht : 0 < t) (i : Fin d) : psi E t ht (X (Sum.inl i)) = X i := by
  rw [psi_apply, map_X, subst_X (hasA E t ht)]; rfl

theorem psi_X_inr (ht : 0 < t) (i : Fin d) : psi E t ht (X (Sum.inr i)) = ((p : E)⁻¹) • X i ^ t := by
  rw [psi_apply, map_X, subst_X (hasA E t ht)]; rfl

end ArtinGaloisProofs.PointPowerSeriesRing
