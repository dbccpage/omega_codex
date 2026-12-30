import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.FlagInduction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.DoubleCosetSum
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical Pointwise Matrix ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv ArtinGaloisProofs.f43
open ArtinGalois.ParahoricJacquetModule (ParahoricCongruenceSubgroup)
open ArtinGaloisProofs.JacquetOperatorsCommute (Lev LeviIntegralPoints₃ LeviDoubleCoset hfn)

variable {x : LocalCorrespondence.LF} {n i c : ℕ} {C : Fin n → (x.Kˣ →* ℂˣ)} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

theorem leviIntegralScalar_borel_mul (h : Stab (PS C)) (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {w : Shuffle₂ n i} (hadm : Adm C χ w)
    {b k : GL (Fin n) x.K} (hl : IsLev i b) (hu : b.val.BlockTriangular id) (hk : k ∈ IntegralLeviSubgroup i) :
    leviIntegralScalar C χ w (b * k) = χ (secondBlockDet i k) * DiagonalShuffleScalar C w (fun a => b.val a a) := by
  have hf := testFunction_mem_integralLeviEigenspace (C := C) hχ hc hadm
  have hv : Van i (wt w) (fw C c ϖ χ w) := testFunction_vanishes_below_weight hχ hc w
  have e1 := transversalIntegral_levi h hf w hv (g := b * k) ((TwoBlockLeviSubgroup i).mul_mem hl (mem_integralLevi_iff.1 hk).1)
  rw [map_mul, Module.End.mul_apply, rr_eq_character_smul_of_mem_Vx hf hk, map_smul, transversalIntegral_smul, transversalIntegral_borel h (testFunction_mem_principalSeries hχ hc hadm) w hv hl hu] at e1
  simp only [transversalIntegral_testFunction hχ hc hadm, mul_one] at e1
  exact e1.symm

def Phi (C : Fin n → (x.Kˣ →* ℂˣ)) (χ : x.K →*₀ ℂ) (w : Shuffle₂ n i) (g : GL (Fin n) x.K) : ℂ :=
  (χ (secondBlockDet i g))⁻¹ * leviIntegralScalar C χ w g

theorem leviScalar_borel_mul_integralLevi (h : Stab (PS C)) (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {w : Shuffle₂ n i} (hadm : Adm C χ w)
    {b k : GL (Fin n) x.K} (hl : IsLev i b) (hu : b.val.BlockTriangular id) (hk : k ∈ IntegralLeviSubgroup i) :
    Phi C χ w (b * k) = (χ (secondBlockDet i b))⁻¹ * DiagonalShuffleScalar C w (fun a => b.val a a) := by
  have : χ (secondBlockDet i k) ≠ 0 := chi_ne fun e => by
    have := valuation_secondBlockDet_parahoricCongruence hχ.1 hc (mem_parahoricCongruence_of_integralLevi (c := c) (ϖ := ϖ) hk)
    rw [e, map_zero] at this
    exact zero_ne_one this
  rw [Phi, leviIntegralScalar_borel_mul h hχ hc hadm hl hu hk, secondBlockDet_levi_mul hl, map_mul, mul_inv]
  field_simp

theorem Phi_right (h : Stab (PS C)) (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {w : Shuffle₂ n i} (hadm : Adm C χ w)
    {g k : GL (Fin n) x.K} (hg : IsLev i g) (hk : k ∈ IntegralLeviSubgroup i) : Phi C χ w (g * k) = Phi C χ w g := by
  obtain ⟨⟨b, k0⟩, hl, hu, hk0, rfl⟩ := levi_iwasawa_decomposition₂ hg
  rw [mul_assoc, leviScalar_borel_mul_integralLevi h hχ hc hadm hl hu hk0, leviScalar_borel_mul_integralLevi h hχ hc hadm hl hu (mul_mem hk0 hk)]

variable {m m' : ℕ} (e : Fin m ⊕ Fin m' ≃ Fin n)

def emb : GL (Fin m) x.K →* GL (Fin n) x.K :=
  Units.map
    { toFun := fun A => Matrix.reindex e e (Matrix.fromBlocks A 0 0 1)
      map_one' := by simp [Matrix.fromBlocks_one]
      map_mul' := fun A B => by
        simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp }

theorem emb_apply (g : GL (Fin m) x.K) (p q : Fin m ⊕ Fin m') :
    (emb e g).val (e p) (e q) = Matrix.fromBlocks g.val 0 0 1 p q := by
  simp [emb]

def Side (i : ℕ) : Prop := ∀ p q : Fin m ⊕ Fin m', (p.isLeft = q.isLeft) ↔ ((e p).val < i ↔ (e q).val < i)

variable {e} (hS : Side e i)
include hS

theorem emb_lev (g : GL (Fin m) x.K) : IsLev i (emb e g) := by
  intro a b hab
  obtain ⟨p, rfl⟩ := e.surjective a
  obtain ⟨q, rfl⟩ := e.surjective b
  rw [emb_apply]
  have := hS p q
  rcases p with p | p <;> rcases q with q | q <;> simp at this ⊢ <;> tauto

theorem lev_blk {g : GL (Fin n) x.K} (hg : IsLev i g) :
    g.val.submatrix e e = Matrix.fromBlocks (g.val.submatrix e e).toBlocks₁₁ 0 0 (g.val.submatrix e e).toBlocks₂₂ := by
  refine Matrix.ext fun p q => ?_
  have := hS p q
  rcases p with p | p <;> rcases q with q | q <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] at this ⊢ <;>
    exact hg _ _ (by tauto)

def prj : Lev x n i →* GL (Fin m) x.K := MonoidHom.toHomUnits
  { toFun := fun g => (g.1.val.submatrix e e).toBlocks₁₁
    map_one' := by
      rw [OneMemClass.coe_one, Units.val_one, Matrix.submatrix_one_equiv]
      ext a b; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    map_mul' := fun g g' => by
      rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.submatrix_mul_equiv _ _ e e e]
      conv_lhs => rw [lev_blk hS g.2, lev_blk hS g'.2, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]
      simp }

theorem prj_val (g : Lev x n i) : (prj hS g).val = (g.1.val.submatrix e e).toBlocks₁₁ := rfl

theorem prj_int {g : Lev x n i} (hg : g ∈ LeviIntegralPoints₃ x n i) : prj hS g ∈ RamanujanSelberg.KO x.v m := by
  refine mem_integralGL_iff_hasIntegralEntries.2 ⟨fun a b => (mem_integralGL_iff_hasIntegralEntries.1 (Subgroup.mem_subgroupOf.1 hg)).1 _ _, fun a b => ?_⟩
  rw [← map_inv]
  exact (mem_integralGL_iff_hasIntegralEntries.1 (Subgroup.mem_subgroupOf.1 (inv_mem hg))).1 _ _

omit hS in
theorem emb_int {g : GL (Fin m) x.K} (hg : g ∈ RamanujanSelberg.KO x.v m) : emb e g ∈ RamanujanSelberg.KO x.v n := by
  have key : ∀ g : GL (Fin m) x.K, HasIntegralEntries₃ g.val → HasIntegralEntries₃ (emb e g).val := fun g hg a b => by
    obtain ⟨p, rfl⟩ := e.surjective a
    obtain ⟨q, rfl⟩ := e.surjective b
    rw [emb_apply]
    rcases p with p | p <;> rcases q with q | q
    · exact hg p q
    · simp
    · simp
    · rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]; split_ifs <;> simp
  exact mem_integralGL_iff_hasIntegralEntries.2 ⟨key g (mem_integralGL_iff_hasIntegralEntries.1 hg).1, by rw [← map_inv]; exact key _ (mem_integralGL_iff_hasIntegralEntries.1 hg).2⟩

omit hS in
theorem emb_mem_iff {g : GL (Fin m) x.K} : emb e g ∈ RamanujanSelberg.KO x.v n ↔ g ∈ RamanujanSelberg.KO x.v m := by
  refine ⟨fun h => mem_integralGL_iff_hasIntegralEntries.2 ⟨fun a b => ?_, fun a b => ?_⟩, emb_int⟩
  · have := (mem_integralGL_iff_hasIntegralEntries.1 h).1 (e (.inl a)) (e (.inl b))
    rwa [emb_apply] at this
  · have := (mem_integralGL_iff_hasIntegralEntries.1 h).2 (e (.inl a)) (e (.inl b))
    rwa [← map_inv, emb_apply] at this

def embL : GL (Fin m) x.K →* Lev x n i := (emb e).codRestrict (Lev x n i) (emb_lev hS)

theorem rest_comm (a : Lev x n i) (g : GL (Fin m) x.K) :
    ((embL hS (prj hS a))⁻¹ * a) * embL hS g = embL hS g * ((embL hS (prj hS a))⁻¹ * a) := by
  set r := (embL hS (prj hS a))⁻¹ * a with hr
  have h1 : prj hS r = 1 := by
    have : ∀ g : GL (Fin m) x.K, prj hS (embL hS g) = g := fun g => Units.ext (Matrix.ext fun p q => by
      show (emb e g).val (e (.inl p)) (e (.inl q)) = _
      rw [emb_apply, Matrix.fromBlocks_apply₁₁])
    rw [hr, map_mul, map_inv, this, inv_mul_cancel]
  refine Subtype.ext (Units.ext ?_)
  show r.1.val * (emb e g).val = (emb e g).val * r.1.val
  apply (Matrix.reindex e.symm e.symm).injective
  simp only [Matrix.reindex_apply, Equiv.symm_symm, ← Matrix.submatrix_mul_equiv _ _ e e e]
  have eg : (emb e g).val.submatrix e e = Matrix.fromBlocks g.val 0 0 1 := Matrix.ext fun p q => emb_apply e g p q
  rw [lev_blk hS r.2, ← prj_val hS r, h1, eg, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

theorem sum_reps {g0 : GL (Fin m) x.K} {J : Finset (GL (Fin m) x.K)} (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO x.v m) g0 J)
    (F : GL (Fin n) x.K → ℂ) (hF : ∀ a k, IsLev i a → k ∈ IntegralLeviSubgroup i → F (a * k) = F a) :
    (∑ δ ∈ (hfn (embL hS g0)).2.toFinset, (((if δ.out ∈ LeviDoubleCoset (embL hS g0) then 1 else 0 : ℤ)) : ℂ) * F δ.out.1) =
      ∑ j ∈ J, F (emb e j) := by
  have hDC : ∀ δ : Lev x n i ⧸ LeviIntegralPoints₃ x n i, δ ∈ (hfn (embL hS g0)).2.toFinset ↔ δ.out ∈ LeviDoubleCoset (embL hS g0) := fun δ => by simp
  have out : ∀ g : Lev x n i, ∃ k ∈ LeviIntegralPoints₃ x n i, (QuotientGroup.mk g : Lev x n i ⧸ LeviIntegralPoints₃ x n i).out = g * k := fun g => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (LeviIntegralPoints₃ x n i) g
    exact ⟨k.1, k.2, hk⟩
  symm
  refine Finset.sum_bij (fun j _ => (QuotientGroup.mk (embL hS j) : Lev x n i ⧸ LeviIntegralPoints₃ x n i)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [hDC]
    obtain ⟨k, hk, ek⟩ := out (embL hS j)
    obtain ⟨u, hu, v, hv, rfl⟩ := hJ.1 j hj
    refine ⟨embL hS u, emb_int hu, embL hS v * k, mul_mem (emb_int hv) hk, ?_⟩
    rw [ek, map_mul, map_mul, mul_assoc]
  · intro j hj j' hj' ee
    have h1 : emb e (j⁻¹ * j') ∈ RamanujanSelberg.KO x.v n := by
      rw [map_mul, map_inv]; exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 ee)
    obtain ⟨u, hu, v, hv, e'⟩ := hJ.1 j' hj'
    obtain ⟨j0, -, uniq⟩ := hJ.2 u hu v hv
    rw [← e'] at uniq
    rw [uniq j ⟨hj, emb_mem_iff.1 h1⟩, uniq j' ⟨hj', by rw [inv_mul_cancel]; exact one_mem _⟩]
  · intro δ hδ
    obtain ⟨a, ha, b, hb, ed⟩ := (hDC δ).1 hδ
    obtain ⟨j, ⟨hj, hjk⟩, -⟩ := hJ.2 (prj hS a) (prj_int hS ha) (prj hS b) (prj_int hS hb)
    refine ⟨j, hj, ?_⟩
    rw [← QuotientGroup.out_eq' δ, ed, QuotientGroup.eq]
    have hr : ∀ {a : Lev x n i}, a ∈ LeviIntegralPoints₃ x n i → (embL hS (prj hS a))⁻¹ * a ∈ LeviIntegralPoints₃ x n i := fun {a} ha =>
      mul_mem (inv_mem (Subgroup.mem_subgroupOf.2 (emb_int (prj_int hS ha)))) ha
    have key : (embL hS j)⁻¹ * (a * embL hS g0 * b) = embL hS (j⁻¹ * (prj hS a * g0 * prj hS b)) *
        (((embL hS (prj hS a))⁻¹ * a) * ((embL hS (prj hS b))⁻¹ * b)) := by
      set r := (embL hS (prj hS a))⁻¹ * a with hr1
      set r' := (embL hS (prj hS b))⁻¹ * b with hr2
      calc (embL hS j)⁻¹ * (a * embL hS g0 * b)
          = (embL hS j)⁻¹ * (embL hS (prj hS a) * (r * embL hS g0) * (embL hS (prj hS b) * r')) := by
            rw [hr1, hr2]; group
        _ = (embL hS j)⁻¹ * (embL hS (prj hS a) * embL hS g0 * (r * embL hS (prj hS b)) * r') := by
            rw [rest_comm hS a g0]; simp only [mul_assoc, hr1]
        _ = _ := by rw [rest_comm hS a (prj hS b)]; simp only [map_mul, map_inv, mul_assoc, hr1]
    rw [key]
    exact mul_mem (Subgroup.mem_subgroupOf.2 (emb_int hjk)) (mul_mem (hr ha) (hr hb))
  · intro j hj
    obtain ⟨k, hk, ek⟩ := out (embL hS j)
    have hd : (QuotientGroup.mk (embL hS j) : Lev x n i ⧸ LeviIntegralPoints₃ x n i).out ∈ LeviDoubleCoset (embL hS g0) := by
      rw [ek]
      obtain ⟨u, hu, v, hv, rfl⟩ := hJ.1 j hj
      exact ⟨embL hS u, emb_int hu, embL hS v * k, mul_mem (emb_int hv) hk, by rw [map_mul, map_mul, mul_assoc]⟩
    rw [if_pos hd, Int.cast_one, one_mul, ek]
    exact (hF _ _ (emb_lev hS j) (mem_integralLevi_iff.2 ⟨k.2, hk⟩)).symm

end ArtinGaloisProofs.ShuffleOrbitFiltration
