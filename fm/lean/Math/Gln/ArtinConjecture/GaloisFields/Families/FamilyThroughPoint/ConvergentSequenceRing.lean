import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.IdempotentConstant
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.HenselLifting
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.RankAlongLimit
open ArtinGalois.Fam ArtinGaloisProofs.f7_74
open DworkFamily.St (Ql)

section chart
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H} {A : Type} [CommRing A]
  (πA : bT D c →+* A)

theorem chart' (h62 : SimplePointLifting) (hC : C.FamilyComplexHypotheses) (P : Ideal A) [P.IsPrime]
    (hS : C.Simple D.β ((algebraMap A P.ResidueField).comp πA)) {h : H} {k : ℕ}
    (hh : ∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h i) (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n h i)) :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* P.ResidueField)
      (E : A') (m : ℕ) (M : Matrix (Fin m) (Fin m) A'),
      ρ.comp (algebraMap A A') = algebraMap A P.ResidueField ∧ ρ E = 1 ∧
      ∀ (L : Type) [Field L] (yb : A' →+* L), yb E ≠ 0 → C.OccursInDegree D.β ((yb.comp (algebraMap A A')).comp πA) →
        (Pred C h D.β ((yb.comp (algebraMap A A')).comp πA) ↔ M.map yb ≠ 0) ∧
        M.map yb * M.map yb = (B.p : L) ^ k • M.map yb ∧
        C.hdim ((yb.comp (algebraMap A A')).comp πA) D.β = m := by
  have hy : ((algebraMap A P.ResidueField).comp πA).comp (levelwiseAlgebraMap D c) =
      (algebraMap A P.ResidueField).comp (πA.comp (levelwiseAlgebraMap D c)) := rfl
  obtain ⟨A', _, _, hA', ρ, hρ, r, I, hI, θ, e, hr, -, hlift, hsum,
    ⟨rD, dD, f, g, -, hlow, -, hfd, hgd, -, hgf, hfg, hspan, hab⟩, -⟩ :=
    h62 B D c H C hC A (πA.comp (levelwiseAlgebraMap D c)) P _ hy hS
  have hact := fun t => (hab t).1
  have hb := (hab 0).2
  refine ⟨A', inferInstance, inferInstance, hA', ρ, (e.map fun p => p.2 * algebraMap A A' (πA p.1)).sum, rD D.β,
    HeckeMatrixOnMinimalTerm C ((algebraMap A A').comp (πA.comp (levelwiseAlgebraMap D c))) f g h D.β, hρ, ?_, ?_⟩
  · have := congrArg (Ideal.Quotient.lift I ρ fun _ ha => RingHom.mem_ker.mp (hI ha)) hsum
    rw [map_one, map_list_sum, List.map_map] at this
    rw [map_list_sum, List.map_map]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun p _ => ?_)) this
    simp only [Function.comp_apply, map_mul, Ideal.Quotient.lift_mk]
    congr 1
    exact (RingHom.congr_fun hρ _).trans (RingHom.congr_fun hlift p.1).symm
  · intro L _ yb hE hocc
    let y : bT D c →+* L := (yb.comp (algebraMap A A')).comp πA
    have hσ : y.comp (levelwiseAlgebraMap D c) = yb.comp ((algebraMap A A').comp (πA.comp (levelwiseAlgebraMap D c))) := rfl
    obtain ⟨hiff, hfac⟩ := hb L y yb hσ (by
      intro h0
      apply hE
      rw [map_list_sum, List.map_map, ← h0]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      exact map_mul yb _ _)
    have hF : PointFactorsThroughQuotient θ y yb := hiff.1 hocc
    obtain ⟨ψ, hψ, hψθ⟩ := id hF
    have hmap : ∀ {a b : ℕ} (X : Matrix (Fin a) (Fin b) A'), X.map yb = (X.map (Ideal.Quotient.mk I)).map ψ := by
      intro a b X
      rw [Matrix.map_map, ← hψ]
      rfl
    have hd0 : (dD D.β).map yb = 0 := by
      rw [hmap]
      ext a b
      have : dD D.β a b ∈ I := hspan ▸ Ideal.subset_span ⟨a, b, rfl⟩
      simp [Ideal.Quotient.eq_zero_iff_mem.2 this]
    have hact' : ∀ t : bT D c, (g D.β * matrixFamilyInAlgebra ((algebraMap A A').comp (πA.comp (levelwiseAlgebraMap D c))) (r D.β) (r D.β)
        (fun n => C.opT n (t.at n) D.β) * f D.β).map yb = y t • (1 : Matrix (Fin (rD D.β)) (Fin (rD D.β)) L) := by
      intro t
      rw [hmap, hact t]
      ext a b
      simp [Matrix.one_apply, apply_ite ψ, ← RingHom.congr_fun hψθ t]
    have hm := chart_main C y _ yb dD f g e hσ (fun i => (rank_at C y _ yb r hσ hr i).1)
      (fun i => (rank_at C y _ yb r hσ hr i).2) hlow (hfd D.β) hgd hgf hfg hd0 hact' (hfac hF).2 hh
    exact ⟨hm.1, hm.2, (hfac hF).2⟩
end chart

section conv
variable (p : ℕ) [Fact p.Prime]

def ConvergentSequenceSubring : Subring (ℕ → Ql p) where
  carrier := {s | ∃ l, Tendsto s NatHyperfilter₂ (𝓝 l)}
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, ha.mul hb⟩
  one_mem' := ⟨1, tendsto_const_nhds⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, ha.add hb⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  neg_mem' := fun ⟨a, ha⟩ => ⟨-a, ha.neg⟩

def ev (n : ℕ) : ConvergentSequenceSubring p →+* Ql p := (Pi.evalRingHom (fun _ => Ql p) n).comp (ConvergentSequenceSubring p).subtype

theorem lim_spec (a : ConvergentSequenceSubring p) : Tendsto a.1 NatHyperfilter₂ (𝓝 (limUnder NatHyperfilter₂ a.1)) := tendsto_nhds_limUnder a.2

def lim : ConvergentSequenceSubring p →+* Ql p where
  toFun a := limUnder NatHyperfilter₂ a.1
  map_one' := tendsto_nhds_unique (lim_spec p 1) tendsto_const_nhds
  map_mul' a b := tendsto_nhds_unique (lim_spec p (a * b)) ((lim_spec p a).mul (lim_spec p b))
  map_zero' := tendsto_nhds_unique (lim_spec p 0) tendsto_const_nhds
  map_add' a b := tendsto_nhds_unique (lim_spec p (a + b)) ((lim_spec p a).add (lim_spec p b))

theorem ev_tendsto (a : ConvergentSequenceSubring p) : Tendsto (fun n => ev p n a) NatHyperfilter₂ (𝓝 (lim p a)) := lim_spec p a

theorem ev_sep (a : ConvergentSequenceSubring p) (h : ∀ n, ev p n a = 0) : a = 0 := Subtype.ext (funext h)

theorem ev_surj (s : ℕ → Ql p) (l : Ql p) (h : Tendsto s NatHyperfilter₂ (𝓝 l)) : ∃ a, ∀ n, ev p n a = s n :=
  ⟨⟨s, l, h⟩, fun _ => rfl⟩

theorem lim_surj (z : Ql p) : ∃ a, lim p a = z := by
  obtain ⟨a, ha⟩ := ev_surj p (fun _ => z) z tendsto_const_nhds
  refine ⟨a, tendsto_nhds_unique (ev_tendsto p a) ?_⟩
  simp only [ha]; exact tendsto_const_nhds

variable {B : Base} {D : Datum B} {c : Coef B}

def tau (fs : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (hl : ∀ t : bT D c, ∃ l, Tendsto (fun n => fs n (t n)) NatHyperfilter₂ (𝓝 l)) :
    bT D c →+* ConvergentSequenceSubring B.p :=
  (RingHom.pi fun n => (fs n).comp (evN n)).codRestrict (ConvergentSequenceSubring B.p) (fun t => hl t)

theorem ev_tau (fs : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (hl) (n : ℕ) :
    (ev B.p n).comp (tau fs hl) = (fs n).comp (prT D c n) := RingHom.ext fun _ => rfl

end conv
end ArtinGaloisProofs.RankAlongLimit
