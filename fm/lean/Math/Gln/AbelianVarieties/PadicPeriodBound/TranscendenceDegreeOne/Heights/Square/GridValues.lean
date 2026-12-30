import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.TiesFromSpanningClasses
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.ConstantMatrices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open MumfordTateTateForms.LU MvPolynomial
theorem ev_seq {α : ℕ → Type} (_ : ∀ j, Nonempty (α j)) {F : Filter ℕ} {P : ∀ j, α j → Prop} (h : ∀ q : ∀ j, α j, ∀ᶠ j in F, P j (q j)) : ∀ᶠ j in F, ∀ a, P j a :=
  (h fun j => epsilon fun a => ¬P j a).mono fun _ p a => by_contra fun e => epsilon_spec (p := fun a => ¬P _ a) ⟨a, e⟩ p
theorem grid_unit {k R U : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Fintype U] [DecidableEq U] (a : U → ℕ) (w : U → R) :
    IsUnit (of fun s x : ExponentBox₅ a => ∏ u, (w u + (s u : ℕ)) ^ (x u : ℕ)) := by
  have h : ∀ u, IsUnit (vandermonde fun s : Fin (a u) => w u + (s : ℕ)).det := fun u => by
    rw [det_vandermonde]
    refine IsUnit.prod_univ_iff.2 fun i => IsUnit.prod_iff.2 fun i' m => ?_
    have : ((i' : ℕ) - (i : ℕ) : k) ≠ 0 := sub_ne_zero.2 fun e => (Finset.mem_Ioi.1 m).ne' (Fin.ext (Nat.cast_injective e))
    simpa using this.isUnit.map (algebraMap k R)
  refine .of_mul_eq_one (of fun x s : ExponentBox₅ a => ∏ u, (vandermonde fun s : Fin (a u) => w u + (s : ℕ))⁻¹ (x u) (s u)) (Matrix.ext fun s s' => ?_)
  have e := fun u => congrFun₂ (mul_nonsing_inv _ (h u)) (s u) (s' u)
  simp only [Matrix.mul_apply, vandermonde_apply, one_apply] at e
  simp only [Matrix.mul_apply, of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun u (x : Fin (a u)) => (w u + (s u : ℕ)) ^ (x : ℕ) * (vandermonde fun s : Fin (a u) => w u + (s : ℕ))⁻¹ x (s' u)]
  simp only [e, Finset.prod_boole, one_apply, funext_iff, Finset.mem_univ, forall_const]
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι : ExponentialSizeIndexSets c.b}
def gridJetMatrix (y : Fin n → K) (w : Ax → PS n K) (o : Fin n → ℕ) (a : Ax → ℕ) (e : VariableIndexType n Ax → ℕ) : Matrix (ExponentBox₅ o × ExponentBox₅ a) (∀ v, Fin (e v)) K := fun p x =>
  MvPowerSeries.coeff (JetModuleSystems.mon p.1) ((∏ u, (w u + (p.2 u : ℕ)) ^ (x (.inr u) : ℕ)) * ∏ i, (.C (y i) + .X i : PS n K) ^ (x (.inl i) : ℕ))
theorem exists_inverse_gridJetMatrix (y : Fin n → K) (w : Ax → PS n K) {o a} {e : VariableIndexType n Ax → ℕ} (ho : o = fun i => e (.inl i)) (ha : a = fun u => e (.inr u)) :
    ∃ t : Matrix (∀ v, Fin (e v)) (ExponentBox₅ o × ExponentBox₅ a) K, gridJetMatrix y w o a e * t = 1 ∧ t * gridJetMatrix y w o a e = 1 := by
  subst ho ha
  let T : Matrix (ExponentBox₅ fun i => e (.inl i)) (ExponentBox₅ fun i => e (.inl i)) K := fun p x => MvPowerSeries.coeff (JetModuleSystems.mon p) (∏ i, (.C (y i) + .X i : PS n K) ^ (x i : ℕ))
  have u : IsUnit T := mulVec_injective_iff_isUnit.1 (mulVec_injective_iff.2 (by
    convert (mulVec_injective_iff.1 (tiling_coeff_matrix_mulVec_injective y (fun i => e (.inl i)) 1 _ fun i => (mul_one _).le)).comp (fun x => (x, fun _ => (0 : Fin 1))) fun _ _ h => (Prod.ext_iff.1 h).1 using 1
    funext x p
    exact congrArg (MvPowerSeries.coeff (R := K) (JetModuleSystems.mon p)) ((mul_one _).symm.trans (congrArg₂ (· * ·) rfl (Finset.prod_eq_one fun _ _ => pow_zero _).symm))))
  obtain ⟨B, hB⟩ := (Cx.via_unit (jH fun i => e (.inl i)) (grid_unit (k := K) (fun u => e (.inr u)) w)).mul (isUnit_one.kronecker u)
  let E : (∀ v, Fin (e v)) ≃ (ExponentBox₅ fun u => e (.inr u)) × (ExponentBox₅ fun i => e (.inl i)) := (Equiv.sumPiEquivProdPi fun v => Fin (e v)).trans (Equiv.prodComm _ _)
  have q : gridJetMatrix y w _ _ e = B.1.submatrix (Equiv.prodComm _ _) E := Matrix.ext fun p x => by
    rw [hB, submatrix_apply, Cx.mul_one_kronecker_apply, gridJetMatrix, cut_ser]; rfl
  refine ⟨B⁻¹.1.submatrix E (Equiv.prodComm _ _), ?_, ?_⟩ <;> rw [q, submatrix_mul_equiv]
  · rw [B.mul_inv]; convert submatrix_one_equiv _
  · rw [B.inv_mul]; convert submatrix_one_equiv _
namespace Cx
variable {z : Φ.T} {o : BoxSides c.b (Fin n)}
theorem shS_unit (hz : z ∈ c.Z) (o : BoxSides c.b (Fin n)) (j) : IsUnit (Sh z o (1 : (c.X j).S)) := by
  obtain ⟨D⟩ := nonempty_jetsOnAllBranches hz 0
  rw [sh_one]; exact via_unit _ (D.unit j)
theorem JD.jet_at {w} (D : JD c z w) {j} (Ψ : c.cov.CoverModuleFamily (c.Gx.mul o.ix)) (h : (∀ f : (c.X j).S, Sh z o 1 * (Ψ.ψ j (c.em j f)).map (algebraMap K ℂ) = Sh z o f) ∧
    ∀ u, Ψ.ψ j (c.cov.y j (.X (Sum.inr u))) = (1 : Matrix (c.Gx.ι j) (c.Gx.ι j) K) ⊗ₖ jm _ (w j u)) : Ψ.ψ j = (D.mo o).ψ j := by
  have u : IsUnit (Sh z o (1 : (c.X j).S)) := by rw [sh_one]; exact via_unit _ (D.unit j)
  refine c.hom_ext (fun f => ?_) (fun r => (Ψ.lin j r).trans ((D.mo o).lin j r).symm) fun u => (h.2 u).trans ?_
  · exact c.em_eq j f ▸ Matrix.map_injective (algebraMap K ℂ).injective (u.mul_left_cancel ((h.1 f).trans (by rw [D.one, D.sh o j f, sh_one, via_mul])))
  · change _ = via (jH (o.e j)) (D.Λ j (c.cov.y j _))
    rw [D.Λ_y, via_smul, (D.ev_eq j).1]; rfl
variable [Fact l.Prime] {s : c.NodeClassWithJet} {W : Set Ax} {m' h : ℕ → ℕ} {m : ℕ → ℕ} (r : s.JetGridPresentation W m m' h) {e : BoxSides c.b c.V}
abbrev NodeClassWithJet.JetGridPresentation.DD := ∀ t : Ax → ℕ, JetsOnAllBranches c s.z fun j u => r.w j u + (t u : PS n K)
variable {r} (D : r.DD)
def fullGridModule : c.cov.CoverModuleFamily ((c.β.mul r.o.ix).mul r.a.ix) where
  ψ j := (blockDiagonalRingHom _ _ K).comp (Pi.ringHom fun q : r.a.ix.ι j => ((D (q ·)).full r.o).ψ j)
  lin j x := by
    change blockDiagonal (fun q : r.a.ix.ι j => ((D (q ·)).full r.o).ψ j _) = _
    rw [← blockDiagonal_one, ← blockDiagonal_smul]
    exact congrArg _ (funext fun q => ((D (q ·)).full r.o).lin j x)
theorem psi_eq : ∀ᶠ j in c.UU, ∀ f, r.Ψ.ψ j f = blockDiagonal fun q : r.a.ix.ι j => ((D (q ·)).mo r.o).ψ j f :=
  (ev_seq r.a.ix.ne (P := fun j q => ∀ f x x' q', r.Ψ.ψ j f (x, q) (x', q') = if q' = q then ((D (q ·)).mo r.o).ψ j f x x' else 0)
    fun q => (r.blk q).1.mono fun j a f x x' q' => by rw [(r.blk q).2, (D (q j ·)).jet_at _ a]).mono fun j a f => Matrix.ext fun x y => by
      rw [blockDiagonal_apply, a x.2 f x.1 y.1 y.2]; exact if_congr eq_comm rfl rfl
def gw : Mat (fun _ => K) ((c.β.mul r.o.ix).mul r.a.ix) (one c.b) := fun j y _ => MvPowerSeries.coeff (JetModuleSystems.mon y.1.2) ((D (y.2 ·)).u j y.1.1)
theorem cyc_g (ι : ExponentialSizeIndexSets c.b) (j y x) : (fullGridModule D).cyc ι e (gw D) j y x =
    if (y.1, y.2.1.1) = x.1.1 then gridJetMatrix s.y (r.w j) _ _ (e.e j) (y.2.1.2, y.2.2) x.1.2 else 0 := by
  let D' := D (y.2.2 ·)
  have y₀ : ∀ i, D'.ev j (.X (.inl i)) = .C (s.y i) + .X i := fun i => toC_inj (by
    rw [(D'.ev_eq j).2, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, ← s.eq.1]; rfl)
  have m : D'.ev j (monomial (JetModuleSystems.mon x.1.2) 1) = (∏ u, (r.w j u + (y.2.2 u : ℕ)) ^ (x.1.2 (.inr u) : ℕ)) * ∏ i, (.C (s.y i) + .X i : PS n K) ^ (x.1.2 (.inl i) : ℕ) := by
    have e : ∀ v d, D'.ev j (.X v ^ d) = D'.ev j (.X v) ^ d := fun _ _ => map_pow _ _ _
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_prod, Finset.prod_congr rfl fun v _ => e v _, prod_V, mul_comm]
    exact congrArg₂ _ (Finset.prod_congr rfl fun u _ => congrArg (· ^ _) ((D'.ev_eq j).1 u)) (Finset.prod_congr rfl fun i _ => congrArg (· ^ _) (y₀ i))
  have q : ∀ f, ((fullGridModule D).ψ j f * gw D j) y.2 x.2 = MvPowerSeries.coeff (JetModuleSystems.mon y.2.1.2) ((D'.M j f *ᵥ D'.u j) y.2.1.1) := fun f => by
    rw [Matrix.mul_apply, sum_prod_type, sum_prod_type, mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cut_ser]
    refine Finset.sum_congr rfl fun p _ => (Finset.sum_eq_single y.2.2 (fun q _ h => mul_eq_zero_of_left (if_neg h.symm) _) (by simp)).trans ?_
    exact congrArg (· * _) (if_pos rfl)
  rw [Cov.CoverModuleFamily.cyc]
  refine (if_congr Iff.rfl (q _) rfl).trans ?_
  rw [(D'.M j).map_mul, D'.M_y, Matrix.mul_smul, Matrix.mul_one, smul_mulVec, D'.M_u, m]
  simp only [Prod.ext_iff (y := x.1.1), ite_and]
  by_cases h : y.2.1.1 = x.1.1.2 <;> simp [h, gridJetMatrix]
theorem cyclic_fullGridModule_admissible (d : Sid e m) (ι : ExponentialSizeIndexSets c.b) : c.S.AsymptoticMatrixCondition ((fullGridModule D).cyc ι e (gw D)) := by
  have L := moduleSystemLawsStatement_holds _ _ _ c.S
  have q : c.S.AsymptoticMatrixCondition (ι := e.ix) (κ := r.o.ix.mul r.a.ix) fun j => gridJetMatrix s.y (r.w j) _ _ (e.e j) := L.quasiIso_of_unit _ (fun j => epsilon _)
    ((d.and (r.side.1.and r.side.2)).mono fun j a => epsilon_spec (p := fun t : Matrix (e.ix.ι j) ((r.o.ix.mul r.a.ix).ι j) K =>
      gridJetMatrix s.y (r.w j) _ _ (e.e j) * t = 1 ∧ t * gridJetMatrix s.y (r.w j) _ _ (e.e j) = 1) (by
      convert exists_inverse_gridJetMatrix s.y (r.w j) (funext fun i => (a.2.1 i).trans (a.1 (.inl i)).symm) (funext fun u => (a.2.2 u).trans (a.1 (.inr u)).symm)))
  exact (((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := (ι.mul c.β).mul (r.o.ix.mul r.a.ix)) (κ := ι.mul ((c.β.mul r.o.ix).mul r.a.ix)) fun _ =>
    (Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr (Equiv.prodAssoc ..).symm)).mul (L.quasiIso_kronecker _ _ (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := ι.mul c.β)) q)).mul
    (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ((ι.mul c.β).mul e.ix).mul (one c.b)) (κ := (ι.mul c.β).mul e.ix) fun _ => Equiv.prodUnique ..)).nr
    (UltrafilterModuleSystem.AreNearMatrices.of_eq (.of_forall fun j => Matrix.ext fun y x => by rw [cyc_g, MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]; simp [one_apply]))
theorem hom_g : ∀ᶠ j in c.UU, card (((c.β.mul r.o.ix).mul r.a.ix).ι j) ≤ c.d₀ * card (((c.Gx.mul r.o.ix).mul r.a.ix).ι j) ∧
    ∃ u u', (fullGridModule D).Hom r.Ψ j u ∧ r.Ψ.Hom (fullGridModule D) j u' ∧ u * u' = 1 := ((psi_eq D).mono fun j a => ⟨by
    rw [card_prod, card_prod (c.Gx.ι j × _), ← mul_assoc, ← (card_β c.β r.o.ix j).1], blockDiagonal fun q => via (jH (r.o.e j)) ((D (q ·)).s j),
    blockDiagonal fun q => via (jH (r.o.e j)) ((D (q ·)).s' j), fun f => by
      rw [a, ← blockDiagonal_mul]
      exact (blockDiagonal_mul ..).symm.trans (congrArg _ (funext fun q => ((via_mul ..).symm.trans (congrArg _ (((D _).ss j).2 f).1)).trans (via_mul ..))), fun f => by
      rw [a, ← blockDiagonal_mul]
      exact .trans (congrArg _ (funext fun q => ((via_mul ..).symm.trans (congrArg _ (((D _).ss j).2 f).2)).trans (via_mul ..))) (blockDiagonal_mul ..), by
      rw [← blockDiagonal_mul, ← blockDiagonal_one]
      exact congrArg _ (funext fun q => by rw [← via_mul, ((D _).ss j).1]; exact via_one _)⟩)
variable (r) in
theorem NodeClassWithJet.JetGridPresentation.val (d : Sid e m) (y y' : c.S.X ((ι.mul c.β).mul e.ix)) (f : Fam e y) (f' : Fam e y') :
    ∃ x x', c.bk.Val r.Ψ y x ∧ c.bk.Val r.Ψ y' x' ∧ dist x x' = dist y y' := by
  let D : r.DD := fun t => (nonempty_jetsOnAllBranches s.mem _).some
  have v := fun y (f : Fam (ι := ι) e y) => (c.bk.fam _ _ y _ f.1 (cyclic_fullGridModule_admissible D d ι) f.2.1 rfl).2 f
  have p := fun y (f : Fam (ι := ι) e y) => c.bk.part _ r.Ψ c.d₀ y _ (v y f) (hom_g D)
  obtain ⟨x, a⟩ := (p y f).1
  obtain ⟨x', a'⟩ := (p y' f').1
  exact ⟨x, x', a, a', (p y f).2 _ _ _ _ (v y' f') a a' ((((moduleSystemLawsStatement_holds _ _ _ c.S).op_iso _ (cyclic_fullGridModule_admissible D d ι)).1.dist_eq _ _).trans (((moduleSystemLawsStatement_holds _ _ _ c.S).cp_iso 1).dist_eq _ _))⟩
end Cx

end TranscendenceDegreeOne.E
