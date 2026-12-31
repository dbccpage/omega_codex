import Gln.Functoriality.Statements.Statements.AdmissibleFields.UnramifiedLines
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.DualSubquotientProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open WeilDeligneTheory (Pt)
section abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ G V} {π' : Representation ℂ G V'} {B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ}
theorem perf_rel (sm : LocalHarmonicAnalysis.GelfandKazhdan.Small G) (hs : Smooth π) (ha : Admis π') (inv : ∀ g y y', B (π g y) (π' g y') = B y y')
    (nd : ∀ y, B y = 0 → y = 0) {C : Submodule ℂ V} (hC : Inv π C) {A : Submodule ℂ V}
    (h : ∀ y', (∀ c ∈ C, B c y' = 0) → ∀ a ∈ A, B a y' = 0) {y : V} (hy : y ∈ A) : y ∈ C := by
  obtain ⟨J, a, b, c⟩ := sm _ (smooth_iff.1 hs y)
  have := fd_adm ha a
  let r : V →ₗ[ℂ] Module.Dual ℂ (fx π' J) := (fx π' J).subtype.dualMap ∘ₗ B
  have mem : r y ∈ C.map r := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := C.map r), Submodule.mem_dualAnnihilator]
    intro x hx
    exact h x.1 (fun w hw => (Submodule.mem_dualCoannihilator _).1 hx _ ⟨w, hw, rfl⟩) y hy
  obtain ⟨w, hw, e⟩ := mem
  have av : r (ej hs b w) = r w := by
    rw [← sub_eq_zero, ← map_sub]
    exact coinvariantsKer_le₂ (S := LinearMap.ker r) (fun a ha ξ => LinearMap.ext fun x => by
      have := inv a ξ x.1
      rw [x.2 a ha] at this; simpa [r, sub_eq_zero] using this) (ej_sub_mem_cv hs b w)
  have f : ej hs b w - y ∈ fx π J := sub_mem (ej_mem_fx hs b w) c
  have : ej hs b w - y = 0 := nd _ (LinearMap.ext fun z => by
    rw [← dual_apply_ej_of_fixed ha.1 b (l := B _) fun j hj => LinearMap.ext fun x => by
      have := inv j (ej hs b w - y) (π' j⁻¹ x)
      rw [f j hj, pi_inv'] at this; exact this.symm]
    have := LinearMap.congr_fun (av.trans e) ⟨_, ej_mem_fx ha.1 b z⟩
    simpa [r, sub_eq_zero] using this)
  exact sub_eq_zero.1 this ▸ ej_mem_of_invariant hs b (fun j _ => hC j) hw
end abs
section rep
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {X : Representation ℂ (GLv ι v) V} {X' : Representation ℂ (GLv ι v) V'} {B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ}
theorem dual_quo (hs : Smooth X) (ha : Admis X') (inv : ∀ g y y', B (X g y) (X' g y') = B y y') (nd : ∀ y, B y = 0 → y = 0)
    {A C : Submodule ℂ V} (hA : Inv X A) (hC : Inv X C) {ρ : Rp (GLv ι v)} (h : ρ.Good) (T : A →ₗ[ℂ] ρ.Y)
    (sT : Function.Surjective T) (kT : ∀ a : A, T a = 0 ↔ a.1 ∈ C) (eT : ∀ k (a : A), T ⟨X k a.1, hA k _ a.2⟩ = ρ.π k (T a)) :
    ∃ ρ', Rp.Good ρ' ∧ AutomorphicRepresentationsGL.IsDual ρ ρ' ∧ ∃ (D : Submodule ℂ V') (hD : Inv X' D) (Q : D →ₗ[ℂ] ρ'.Y),
      (∀ y, ∃ w, Q w = y) ∧ ∀ k w, Q (LocalHarmonicAnalysis.Jac.sub X' D hD k w) = ρ'.π k (Q w) := by
  let D : Submodule ℂ V' := ⨅ c : C, LinearMap.ker (B c.1)
  have mD : ∀ y, y ∈ D ↔ ∀ c ∈ C, B c y = 0 := by simp [D]
  have hD : Inv X' D := fun k y hy => (mD _).2 fun c hc => by
    rw [← pi_inv' (π := X) k c, inv, (mD _).1 hy _ (hC _ c hc)]
  have hker : LinearMap.ker T ≤ LinearMap.ker ((B ∘ₗ A.subtype).compl₂ D.subtype) := fun f hf => by
    refine LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)
    exact (mD _).1 y.2 f.1 ((kT f).1 hf)
  obtain ⟨Bρ, hB⟩ : ∃ Bρ : ρ.Y →ₗ[ℂ] D →ₗ[ℂ] ℂ, ∀ f y, Bρ (T f) y = B f.1 y.1 :=
    ⟨(LinearMap.ker T).liftQ ((B ∘ₗ A.subtype).compl₂ D.subtype) hker ∘ₗ
      (T.quotKerEquivOfSurjective sT).symm.toLinearMap, fun f y => by simp⟩
  have iv : ∀ k y y', Bρ (ρ.π k y) (LocalHarmonicAnalysis.Jac.sub X' D hD k y') = Bρ y y' := fun k y y' => by
    obtain ⟨f, rfl⟩ := sT y
    rw [← eT, hB, hB]; exact inv k f.1 y'.1
  have nz : Bρ ≠ 0 := fun z => by
    obtain ⟨w, hw⟩ := @exists_ne _ h.2.1 0
    obtain ⟨f, rfl⟩ := sT w
    refine hw ((kT f).2 (perf_rel LocalHarmonicAnalysis.GelfandKazhdan.small_GL hs ha inv nd hC (A := A) (fun y' hy' a ha => ?_) f.2))
    have := hB ⟨a, ha⟩ ⟨y', (mD _).2 hy'⟩
    simpa [z] using this.symm
  obtain ⟨ρ', a, b, Q, s1, s2, -⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.exists_dual_quotient (LocalHarmonicAnalysis.Jac.smooth_sub ha.1 hD) h Bρ iv nz
  refine ⟨ρ', a, b, D, hD, Q, fun y => ?_, fun k w => s1 k w trivial⟩
  obtain ⟨w, -, e⟩ := s2.ge (Submodule.mem_top (x := y))
  exact ⟨w, e⟩
end rep
variable {x : Pt} {n : ℕ} {β : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)}
theorem sq_dual (g : ∀ i, (π i).Good) (g' : ∀ i, (π' i).Good) (d : ∀ i, AutomorphicRepresentationsGL.IsDual (π i) (π' i))
    {ρ : Rp (GLv (Fin n) x.v)} (h : ρ.Good) (s : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β π 0) ρ) :
    ∃ ρ', Rp.Good ρ' ∧ AutomorphicRepresentationsGL.IsDual ρ ρ' ∧ AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β π' 0) ρ' := by
  obtain ⟨B, inv, nd, -⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ind_pair g g' d
  obtain ⟨A, le, rA, T0, a0, b0⟩ := s
  let A1 : Submodule ℂ (ParabolicInducedSpace β π 0) := A.comap (ParabolicInducedSpace β π 0).subtype
  let C : Submodule ℂ (ParabolicInducedSpace β π 0) := (A ⊓ LinearMap.ker T0).comap (ParabolicInducedSpace β π 0).subtype
  have mC : ∀ f, f ∈ C ↔ f.1 ∈ A ∧ T0 f.1 = 0 := fun f => by simp [C]
  have hA : Inv (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.BlockInducedRepresentation π) A1 := fun k f hf => rA k _ hf
  have hC : Inv (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.BlockInducedRepresentation π) C := fun k f hf => (mC _).2
    ⟨rA k _ ((mC _).1 hf).1, (b0 k _ ((mC _).1 hf).1).trans (by rw [((mC _).1 hf).2, map_zero])⟩
  let T : A1 →ₗ[ℂ] ρ.Y := T0 ∘ₗ (ParabolicInducedSpace β π 0).subtype ∘ₗ A1.subtype
  have sT : Function.Surjective T := fun w => by
    obtain ⟨f, hf, e⟩ := a0.ge (Submodule.mem_top (x := w))
    exact ⟨⟨⟨f, le hf⟩, hf⟩, e⟩
  obtain ⟨ρ', a, b, D, hD, Q, s2, s1⟩ := dual_quo AutomorphicRepresentationsGL.Red.smooth_induced_rep (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.admissible_IX_of_good g') inv nd hA hC h T sT
    (fun f => ⟨fun e => (mC _).2 ⟨f.2, e⟩, fun e => ((mC _).1 e).2⟩) fun k f => b0 k _ f.2
  obtain ⟨Q1, e1⟩ := LinearMap.exists_extend Q
  obtain ⟨Q2, e2⟩ := LinearMap.exists_extend Q1
  have eQ : ∀ y : D, Q2 y.1.1 = Q y := fun y => by
    rw [← e1]; exact LinearMap.congr_fun e2 y.1
  refine ⟨ρ', a, b, D.map (ParabolicInducedSpace β π' 0).subtype, ?_, ?_, Q2, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩; exact y.2
  · rintro k _ ⟨y, hy, rfl⟩; exact ⟨_, hD k y hy, rfl⟩
  · refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨y, rfl⟩ := s2 w
    exact ⟨y.1.1, ⟨y.1, y.2, rfl⟩, eQ y⟩
  · rintro k _ ⟨y, hy, rfl⟩
    exact (eQ ⟨_, hD k y hy⟩).trans ((s1 k ⟨y, hy⟩).trans (congrArg _ (eQ ⟨y, hy⟩).symm))
end AdmissibleField.DualSubquotientProduct
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.DualSubquotientProduct
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc AutomorphicRepresentationsGL.Red PiTensorProduct LocalHarmonicAnalysis.SquareIntegrableExponents
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory (Pt)
open AdmissibleField.UnramifiedLineDominance (dgU XEu)
variable {x : Pt} {n : ℕ}
theorem inQ_diagUnit (β : Blocks n) (μ : Fin n → ℤ) (u : x.Kˣ) :
    β.HasLeviComponent (fun i => dgU (fun a : β.B i => μ a.1) u) (dgU μ u) := by
  refine ⟨fun a b h => ?_, fun i a b => ?_⟩
  · have : a ≠ b := fun e => h.ne (by rw [e])
    simp [dgU, this]
  · simp [dgU, diagonal_apply, Subtype.ext_iff]
theorem norm_det_diagUnit_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] (μ : ι → ℤ) (u : x.Kˣ) (hu : ‖(u : x.K)‖ = 1) :
    ‖(dgU μ u).val.det‖ = 1 := by
  simp [dgU, det_diagonal, hu]
theorem diagUnit_zero {ι : Type} [Fintype ι] [DecidableEq ι] (u : x.Kˣ) : dgU (fun _ : ι => 0) u = 1 :=
  Units.ext (by simp [dgU])
theorem act_diagUnit_eq_one {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {c : ℕ} {P : Fin β.r → Prop}
    (hi : ∀ a : Fin n, P (β.blk a) ↔ a.val < c) {u : x.Kˣ} (hu : ‖(u : x.K)‖ = 1)
    (h : ∀ i, P i → (π i).π (dgU (fun _ => 1) u) = 1) :
    act β π 0 (fun i => dgU (fun a : β.B i => om n c a.1) u) = 1 := by
  have h1 : ∀ i, (π i).π (dgU (fun a : β.B i => om n c a.1) u) = 1 := fun i => by
    by_cases p : P i
    · have e : (fun a : β.B i => om n c a.1) = fun _ => 1 := funext fun a =>
        if_pos ((hi a.1).1 (a.2.symm ▸ p))
      rw [e]; exact h i p
    · have e : (fun a : β.B i => om n c a.1) = fun _ => 0 := funext fun a =>
        if_neg fun k => p (a.2 ▸ (hi a.1).2 k)
      rw [e, diagUnit_zero, map_one]
  have h2 : ∏ i, (‖(dgU (fun a : β.B i => om n c a.1) u).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i) = 1 :=
    Finset.prod_eq_one fun i _ => by rw [norm_det_diagUnit_eq_one _ _ hu]; simp
  rw [AutomorphicRepresentationsGL.Lc.act, h2, one_smul]
  simp only [h1]
  exact PiTensorProduct.map_one
theorem up_u : AdmissibleField.UnramifiedLineDominance.UpU := by
  intro x n c β π ρ e P g d E he hi hm hU
  obtain ⟨q, q0, hq⟩ := (AutomorphicRepresentationsGL.Lc.emb_fr g).1 E
  have rf : ∀ a b, om n c a < om n c b → AutomorphicRepresentationsGL.Red.mu β a < AutomorphicRepresentationsGL.Red.mu β b := fun a b l => by
    have h1 := hi a; have h2 := hi b
    simp only [om] at l; split_ifs at l with k1 k2 <;> try omega
    have := hm _ _ (h2.2 ‹_›) (fun k => k1 (h1.1 k))
    simp only [AutomorphicRepresentationsGL.Red.mu]; have : (β.blk b).val < (β.blk a).val := this; omega
  have hx : ∀ a b, β.blk a = β.blk b → om n c a = om n c b := fun a b e => by
    have h1 := hi a; have h2 := hi b
    rw [e] at h1
    simp only [om]
    by_cases k : P (β.blk b) <;> simp [← h1, ← h2, k]
  have hκ : unipotentRadicalGL (om n c) (Fv _ x.v) ≤ unipotentRadicalGL (mu β) _ :=
    fun u hu => mem_unipotentRadicalGL.2 fun a b e => mem_unipotentRadicalGL.1 hu a b (not_lt.1 fun k => (rf _ _ k).not_ge e)
  obtain ⟨c', c1, c2⟩ := act_t (σ := π) (x := om n c)
  obtain ⟨d', d1, d2⟩ := exists_ten_lt_eq_smul_one he hx
  obtain ⟨y, hy⟩ := not_forall.1 fun e => q0 (LinearMap.ext e)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  refine ⟨c' * d', l ∘ₗ q, fun k => by simpa [hl] using LinearMap.congr_fun k y, fun u hu w => ?_, fun w => ?_, fun u hu w => ?_, ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [hq 1 u w (Blocks.hasLeviComponent_one_iff.2 (hκ hu)), act_one]
  · simp only [LinearMap.comp_apply]
    rw [hq _ _ w (lt_levi (v := x.v) (β := β) ▸ β.hasLeviComponent_levi _), c2, d2]
    simp [smul_smul]
  · simp only [LinearMap.comp_apply]
    rw [hq _ _ w (inQ_diagUnit β _ u), act_diagUnit_eq_one hi hu fun i p => hU i p u hu]
    rfl
  · rw [norm_mul, c1, d1, ← Real.rpow_add (residueCard_pos₃ _), LocalHarmonicAnalysis.SquareIntegrableExponents.modulusExponent_eq_of_refines rf (fun _ _ => id)]
    congr 1; ring
end AdmissibleField.DualSubquotientProduct
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField
theorem dualOfSubquotient_holds : AdmissibleField.UnramifiedLineDominance.DualOfSubquotient := by
  rintro x φ L ⟨n, ρ, β, π, g, rfl, d, q⟩
  obtain ⟨π', d', h⟩ := LocalHarmonicAnalysis.GeometricLemma.productDatum_map_dualClass d
  obtain ⟨ρ', g', e, q'⟩ := DualSubquotientProduct.sq_dual d.1 d'.1 h g q
  exact ⟨n, ρ', β, π', g', (LocalHarmonicAnalysis.GeometricLemma.dl_cl_eq_cl_of_isDual g g' e).symm, d', q'⟩
theorem upU : AdmissibleField.UnramifiedLineDominance.UpU := DualSubquotientProduct.up_u
end AdmissibleField
end
end
