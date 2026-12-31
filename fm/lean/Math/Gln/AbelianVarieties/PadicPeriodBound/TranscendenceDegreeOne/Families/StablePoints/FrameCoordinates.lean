import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.BlockMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.IntegralCoordinates

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lx
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De Tf
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx)
open JetTheory (NameSampleSpace Ren nm)
open MumfordTateTateForms.AW (VI)
open MumfordTateTateForms.AS (hd)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {j : ℕ}
open Lf (yS fS co_eq)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (c.cov.S j)} {θ θ' : Matrix (ι × c.β.ι j) (ι × c.β.ι j) (MvPolynomial c.V (𝓞 K))} {f : c.cov.S j}
variable (t θ) in
def FrameCoordinateCondition : Prop := ∀ a x i, t a i * c.cov.fr j x = ∑ x', c.yo j (θ (a, x') (i, x)) * c.cov.fr j x'
theorem FrameCoordinateCondition.eq (h : FrameCoordinateCondition t θ) (h' : FrameCoordinateCondition t θ') : θ = θ' := Matrix.ext fun y x =>
  co_eq c (p := fun z => θ (y.1, z) x) (p' := fun z => θ' (y.1, z) x) ((h _ _ _).symm.trans (h' _ _ _)) y.2
theorem FrameCoordinateCondition.mul (h : FrameCoordinateCondition t θ) (h' : FrameCoordinateCondition t' θ') : FrameCoordinateCondition (t * t') (θ * θ') := fun a x i => by
  simp only [mul_apply, Finset.sum_mul, mul_assoc, h' _ x i, Finset.mul_sum, mul_left_comm (t a _), h a _ _, sum_prod_type, yo, map_sum, map_mul]
  rw [Finset.sum_comm (γ := c.β.ι j)]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
theorem FrameCoordinateCondition.comm (h : FrameCoordinateCondition (f • 1) θ) (h' : FrameCoordinateCondition t θ') : θ * θ' = θ' * θ := (h.mul h').eq (by simpa using h'.mul h)
theorem coordinates_smul_one_of_frame {u : Matrix _ _ (MvPolynomial c.V (𝓞 K))} (h : ∀ x, f * c.cov.fr j x = ∑ x', c.yo j (u x' x) * c.cov.fr j x') : FrameCoordinateCondition (f • (1 : Matrix ι ι _)) (Vl.oneKronecker ι u) := fun a x i => by
  by_cases o : a = i <;> simp [one_apply, o, h, yo]
theorem FrameCoordinateCondition.exists_eq_of_frameCoordinateCondition_smul_one [Nonempty ι] (h : FrameCoordinateCondition (f • 1) θ) : ∃ u, θ = Vl.oneKronecker ι u :=
  ⟨.of fun x' x => θ (Classical.arbitrary _, x') (Classical.arbitrary _, x), h.eq (coordinates_smul_one_of_frame fun x => by simpa using h (Classical.arbitrary _) x (Classical.arbitrary _))⟩
variable {R R' : Type} [CommRing R] [CommRing R'] {D : c.NodeFrameData j R}
theorem ev_map (f : R →+* R') (s P) : mA f (D.ev s P) = (D.map f).ev s (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C => simp [NodeFrameData.ev]
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X _ _ a => simp only [map_mul, a]; simp [NodeFrameData.ev, pt_map]
variable (D) in
structure IsFramedModulePart (s : Ax → ℕ) (κ : 𝓞 K →+* R) (ε : RegK Φ K →+* PS n R) (ψ : c.IntegralFunctionSubring j →+* Matrix (c.β.ι j) (c.β.ι j) (Aj Ax n R)) (ω : c.β.ι j → Aj Ax n R) : Prop where
  y : ∀ P, ψ (yS c j P) = D.ev s (P.map κ) • 1
  fr : ∀ x x', (ψ (fS j x) *ᵥ ω) x' = .C (D.U x' x)
  blk : ∀ f x x', ¬(br x ↔ br x') → ψ f x x' = 0
  reg : ∀ (f : RegK Φ K) h x x', br x → ψ ⟨c.em j f, h⟩ x x' = if x = x' then .C (ε f) else 0
  idm : ∀ h f x x', ∑ z, .C (D.e h x z) * ψ f z x' = ∑ z, ψ f x z * .C (D.e h z x')
theorem is_map {κ ε ψ ω} (I : D.IsSplitFramedModule (c.IntegralFunctionSubring j) κ ε ψ ω) (f : R →+* R') (s) : IsFramedModulePart (D.map f) s (f.comp κ) ((MvPowerSeries.map f).comp ε) ((mA f).mapMatrix.comp (ψ s))
    (mA f ∘ MvPolynomial.C ∘ ω) := by
  refine ⟨fun P => Matrix.ext fun y x => (congrArg (mA f) (congrFun₂ (I.y s P _) y x)).trans ?_, fun x y => ?_, fun F x x' h => (congrArg (mA f) (I.blk s F x x' h)).trans (map_zero _),
    fun F h x x' b => (congrArg (mA f) (I.reg s F h x x' b)).trans ?_, fun h F x x' => ?_⟩
  · by_cases e : y = x <;> simp [one_apply, e, ev_map, MvPolynomial.map_map]
  · exact (RingHom.map_mulVec _ _ _ _).symm.trans ((congrArg (mA f) (congrFun (I.fr.2 s x _) y)).trans (MvPolynomial.map_C _ _))
  · split_ifs; exacts [MvPolynomial.map_C _ _, map_zero _]
  · have := congrArg (mA f) (congrFun₂ ((I.idm.2 h).2.1 s F).eq x x')
    simp only [mul_apply, map_sum, map_mul, map_apply, MvPolynomial.map_C] at this
    exact this
variable (D) in
abbrev Uθ (s : Ax → ℕ) (κ : 𝓞 K →+* R) (θ : Matrix (ι × c.β.ι j) (ι × c.β.ι j) (MvPolynomial c.V (𝓞 K))) : Matrix (ι × c.β.ι j) (ι × c.β.ι j) (Aj Ax n R) :=
  Vl.oneKronecker ι (D.U.map MvPolynomial.C) * (θ.map (MvPolynomial.map κ)).map (D.ev s)
variable {s κ ε ψ ω} (I : IsFramedModulePart D s κ ε ψ ω)
include I
theorem U_col (θ : Matrix (ι × c.β.ι j) (ι × c.β.ι j) _) (y x) : Uθ D s κ θ y x = (ψ (∑ z, yS c j (θ (y.1, z) x) * fS j z) *ᵥ ω) y.2 := by
  simp only [map_sum, map_mul, I.y, smul_mul, Matrix.one_mul, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, I.fr]
  simp [mul_apply, sum_prod_type, one_apply, mul_comm]
theorem U_rel {t : Matrix ι ι (c.IntegralFunctionSubring j)} (h : FrameCoordinateCondition (f • 1) θ) (h' : FrameCoordinateCondition (f • t.map (↑)) θ') : Uθ D s κ θ' = via ψ t * Uθ D s κ θ := by
  ext1 y x
  have e : ∑ z, yS c j (θ' (y.1, z) x) * fS j z = ∑ b, t y.1 b * ∑ z, yS c j (θ (b, z) x) * fS j z := Subtype.ext (by
    push_cast
    refine (h' _ _ _).symm.trans (Eq.trans ?_ (Finset.sum_congr rfl fun b _ => congrArg _ (h b x.2 x.1)))
    simp [one_apply]; ring)
  rw [U_col I, e, mul_apply, sum_prod_type]
  simp only [U_col I, map_sum ψ _ (Finset.univ : Finset ι), map_mul ψ (t _ _), sum_mulVec, ← mulVec_mulVec, Finset.sum_apply]
  rfl
theorem datumMatrix_one_commute_via {P : Type} [Fintype P] (T : Matrix P P (c.IntegralFunctionSubring j)) :
    sI D 1 * via ψ ((1 : Matrix (c.Fx.ι j) (c.Fx.ι j) (c.IntegralFunctionSubring j)) ⊗ₖ T) = via ψ ((1 : Matrix (c.Fx.ι j) (c.Fx.ι j) (c.IntegralFunctionSubring j)) ⊗ₖ T) * sI D 1 := by
  ext1 y x
  have := I.idm ((c.eF j x.1.1)⁻¹ * c.eF j y.1.1) (T y.1.2 x.1.2) y.2 x.2
  rw [mul_apply, mul_apply, sum_prod_type (α₂ := c.β.ι j), sum_prod_type (α₂ := c.β.ι j), Finset.sum_eq_single (x.1.1, y.1.2) (fun z _ e => Finset.sum_eq_zero fun b _ => ?_) (by simp),
    Finset.sum_eq_single (y.1.1, x.1.2) (fun z _ e => Finset.sum_eq_zero fun b _ => ?_) (by simp)]
  · simpa [sI, via, mul_apply] using this
  · by_cases u : y.1.1 = z.1
    · simp [sI, one_apply_ne fun a : z.2 = x.1.2 => e (Prod.ext u.symm a)]
    · simp [via, one_apply_ne u]
  · by_cases u : z.1 = x.1.1
    · simp [sI, one_apply_ne fun a : y.1.2 = z.2 => e (Prod.ext u a.symm)]
    · simp [via, one_apply_ne u]
theorem datumMatrix_intertwine_via_map {P : Type} [Fintype P] {χ : RegK Φ K →+* c.IntegralFunctionSubring j} (e : ∀ x, (χ x).1 = c.em j x) (G : Matrix P P (RegK Φ K)) {τ τ' : Matrix P P (Aj Ax n R)}
    (h : τ * G.map (MvPolynomial.C.comp ε) = G.map (MvPolynomial.C.comp ε) * τ') :
    sI D τ * via ψ ((1 : Matrix (c.Fx.ι j) (c.Fx.ι j) (c.IntegralFunctionSubring j)) ⊗ₖ G.map χ) = via ψ ((1 : Matrix (c.Fx.ι j) (c.Fx.ι j) (c.IntegralFunctionSubring j)) ⊗ₖ G.map χ) * sI D τ' := by
  rw [← Matrix.one_mul τ, ← Matrix.one_mul τ', ← sheetInclusion_mul_piecewiseDiagonal, ← sheetInclusion_mul_piecewiseDiagonal, Matrix.mul_assoc, ← Matrix.mul_assoc _ (sI D 1), ← datumMatrix_one_commute_via I, Matrix.mul_assoc]
  refine congrArg _ (piecewiseDiagonal_comm br (G := (1 : Matrix (c.Fx.ι j) (c.Fx.ι j) (Aj Ax n R)) ⊗ₖ G.map (MvPolynomial.C.comp ε)) (f := 1) (fun y x => I.blk _ _ _) (fun y x b => ?_)
    (by rw [← mul_kronecker_mul, ← mul_kronecker_mul, h]))
  by_cases u : br y.2
  · have := I.reg (G y.1.2 x.1.2) (e _ ▸ (χ _).2) _ x.2 u
    simp only [← e] at this
    by_cases w : y.1.1 = x.1.1 <;> simp [via, one_apply, w, this]
  · rw [one_apply_ne fun z : y.2 = x.2 => u (z ▸ b), zero_mul]; exact I.blk _ _ _ (by simp [u, b])
end
variable {R R' : Type} [CommRing R] [CommRing R']
variable (j) in
def nb (D : TaylorIndex₂ k c.V c.σU → c.σU → R) : c.LevelAffineMap j R := .lin (1 - ∑ x, ∑ α, if lex x.2 = 0 then 0 else single (rw 0 j x) ((Uz δ).at _ α) (D x α))
theorem affine_map_frame_auxiliary (f : R →+* R') (D) : Aff.map f (nb (c := c) j D) = nb j fun x α => f (D x α) := (lin_map f).trans (congrArg _ (Matrix.ext fun y z => by
  simp only [map_apply, Matrix.sub_apply, Matrix.sum_apply, map_sub, map_sum]
  refine congrArg₂ _ (by simp [one_apply]) (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun α _ => ?_)
  split_ifs <;> simp [single_apply, apply_ite f]))
theorem frame_row_of_injective (i : Function.Injective (rw (c := c) 0 j)) (D) (b : c.LevelRowIndex j → R) {x} (h : lex x.2 ≠ 0) :
    ((nb j D).a *ᵥ b) (rw 0 j x) = b (rw 0 j x) - ∑ α, D x α * b ((Uz δ).at _ α) := by
  show ((1 - _) *ᵥ b) _ = _
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, sum_mulVec, Finset.sum_apply, Finset.sum_eq_single x (fun y _ e => ?_) (by simp)]
  · simp [h, sum_mulVec, single_mulVec]
  · by_cases u : lex y.2 = 0 <;> simp [u, sum_mulVec, single_mulVec, (i.ne e).symm]
variable (c j) in
def tc (i : ℕ) (b : c.LevelRowIndex j → R) : c.LevelAffineMap j R := ⟨1, fun x y => if y = ((), Fin.ofNat _ i) then b x else 0⟩
theorem affine_map_frameCoordinate (f : R →+* R') (i b) : Aff.map f (tc c j i b) = tc c j i (f ∘ b) :=
  Aff.ext (Matrix.map_one _ f.map_zero f.map_one) (Matrix.ext fun _ _ => (apply_ite f _ _ _).trans (by rw [map_zero]; rfl))
theorem affineTranslation_mul (i) (b b' : c.LevelRowIndex j → R) : tc c j i b * tc c j i b' = tc c j i (b' + b) :=
  Aff.ext (Matrix.one_mul _) (Matrix.ext fun x y => by simp only [tc, Aff.mul_b, Matrix.one_mul, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp)
theorem isUnit_affineTranslation (i) (b : c.LevelRowIndex j → R) : IsUnit (tc c j i b) := (Aff.tr _).isUnit
theorem linear_mul_affineTranslation (i) (b : c.LevelRowIndex j → R) (u) : .lin u * tc c j i b = tc c j i (u *ᵥ b) * .lin u :=
  Aff.ext ((Matrix.mul_one _).trans (Matrix.one_mul _).symm) (Matrix.ext fun x y => by
    show (u * _ + 0 : Matrix _ _ _) x y = (1 * 0 + _ : Matrix _ _ _) x y
    by_cases e : y = ((), Fin.ofNat _ i) <;> simp [tc, e, mul_apply, mulVec, dotProduct])
theorem frameCoordinates_single_eq_single (i) (y : c.LevelRowIndex j) (u : R) : (tc c j i (Pi.single y u)).b = single y ((), Fin.ofNat _ i) u := Matrix.ext fun x z => by
  rw [single_apply, tc]; dsimp only; rw [Pi.single_apply, ← ite_and]; exact if_congr ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩ rfl rfl
theorem affineTranslation_sum (i) {I : Type} [Fintype I] (b : I → c.LevelRowIndex j → R) : (tc c j i (∑ y, b y)).b = ∑ y, (tc c j i (b y)).b := Matrix.ext fun x z => by
  simp only [tc, Matrix.sum_apply, Finset.sum_apply]; split_ifs <;> simp
theorem rw_z (α : c.σU) : rw 0 j (α, fun _ => ⟨0, by have := c.pos; omega⟩) = (Uz δ).at _ α := by simp [rw, lex, finPiFinEquiv_apply, Lt.at]
variable {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {i : ℕ} {D₀ : NodeJetData Φ K s.z} {𝒥 : BranchDataOverField r i D₀}
theorem eval_hasseDeriv_eq_wittJet (D : c.NodeFrameData j (v j).k) (t x) : WittVector.map (D.ev t) (MvPolynomial.aeval (WittPointCoordinate v j) (hd (mon x.2) (r.AuxiliaryBranchFamily j t x.1))) = bW r v D t x := by
  rw [bW, ← RingHom.toIntAlgHom_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp [WittVector.map_teichmuller, WittPointCoordinate, NodeFrameData.ev]
variable (v j) in
abbrev Nl (M : ℕ) : Ideal (Wt v j (Aj Ax n (v j).k)) := Ideal.span (Set.range fun u => WittVector.teichmuller _ (auxiliaryJetCoordinate (c := c) (v j).k M u))
theorem lev {L : Lcl (K := K) (v j)} {E : JetsIntegralAt L D₀} (o : IntegralFormWithFrobenius 𝒥 j E) {T D} (w : ChartAndConnectionAlongPresentation v o T D) (I : Function.Injective (rw (c := c) 0 j)) {π : c.LevelRowIndex j → Option _}
    (p : ∀ x, π (rw 0 j x) = some x) {f : c.cov.S j} {θ θ' : Matrix ((FrameProductIndex v).ι j × _) ((FrameProductIndex v).ι j × _) _} (a : FrameCoordinateCondition (f • 1) θ) (a' : FrameCoordinateCondition (f • (1 : Matrix (c.Fx.ι j) (c.Fx.ι j) (c.cov.S j)) ⊗ₖ tauM v j (nb j D)) θ') (t) :
    ∃ z : Matrix ((FrameProductIndex v).ι j × c.β.ι j) ((FrameProductIndex v).ι j × c.β.ι j) (Aj Ax n (v j).k) × (c.LevelRowIndex j → Wt v j (Aj Ax n (v j).k)),
      Uθ (o.D.map L.ρ) t (ρq v j) θ' = z.1 * Uθ (o.D.map L.ρ) t (ρq v j) θ ∧
      (∀ y x, ¬(br y.2 ↔ br x.2) → z.1 y x = 0) ∧ sI (o.D.map L.ρ) (tauM v j (tc c j i fun x => (π x).elim 0 (bW r v (o.D.map L.ρ) t))) * z.1 =
        z.1 * sI (o.D.map L.ρ) (tauM v j (tc c j i z.2)) ∧ ∀ x, z.2 (rw 0 j x) ∈ VI _ _ (dw k true x) ⊔ Nl v j (m j / 2) := by
  obtain ⟨ε, D', _, _, _, e, d, -, -, w⟩ := w
  have J := is_map o.is.1 L.ρ t
  rw [show L.ρ.comp o.κ = ρq v j from RingHom.ext fun x => (congrArg L.ρ (Subtype.ext (o.up.2.2.1 x))).trans (L.ρ_eq x (o.up.2.2.1 x ▸ (o.κ x).2))] at J
  let χ := ε.codRestrict (c.IntegralFunctionSubring j) fun x => e x ▸ Subring.subset_closure (.inl ⟨⟨x, (c.X j).le x.2⟩, rfl⟩)
  refine ⟨(_, (nb j fun x α => WittVector.map (MvPolynomial.C.comp (L.dn.comp E.s)) (D' x α)).a *ᵥ fun x => (π x).elim 0 (bW r v (o.D.map L.ρ) t)),
    U_rel J (t := (1 : Matrix (c.Fx.ι j) (c.Fx.ι j) (c.IntegralFunctionSubring j)) ⊗ₖ (tauM v j (nb j D')).map χ) a ?_, fun y x => J.blk _ _ _, datumMatrix_intertwine_via_map J e _ ?_, fun x => ?_⟩
  · rw [funext₂ d, ← affine_map_frame_auxiliary, ← tauM_map] at a'
    convert a' using 2
    ext y x; by_cases u : y.1 = x.1 <;> simp [one_apply, u, χ]
  · rw [tauM_map, affine_map_frame_auxiliary, ← tauM_mul, ← tauM_mul]; exact congrArg _ (linear_mul_affineTranslation _ _ _)
  · by_cases u : lex x.2 = 0
    · have : x.2 = fun _ => ⟨0, by have := c.pos; omega⟩ := Vl.lex_inj.1 (u.trans (by simp [lex, finPiFinEquiv_apply]))
      rw [show dw k true x = 0 from if_pos (by simp [this])]
      exact Ideal.mem_sup_left (Subsingleton.elim (α := Fin 0 → _) _ _)
    · dsimp only
      rw [frame_row_of_injective I _ _ u]
      simp only [← rw_z, p]
      exact (w t _ fun _ => rfl).1 x u

end TranscendenceDegreeOne.E.Lx
