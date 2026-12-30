import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.LettersAndNames
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.ReductionAndCopies

open Filter Topology Matrix Fintype NumberField
open MvPolynomial hiding funext
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.De
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
open JetTheory (NameSampleSpace Ren coord iv nm)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {a : BoxSides c.b c.V} {ι κ ν μ : ExponentialSizeIndexSets c.b} {y : Lt} {w : c.S.X (P v)} {x : c.S.X (c.SideAuxiliaryType (P v) a)} {T T' : Mat c.cov.S (P v) (P v)}
variable (a y T) in
structure ChartModuleData where
  𝔞 : ℕ → Type
  [ring : ∀ j, CommRing (𝔞 j)]
  Ψ : c.cov.CoverModuleFamily (c.β.mul a.ix)
  full : Full a Ψ
  r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) (c.β.mul a.ix)
  φ : ∀ j, c.cov.S j →+* 𝔞 j
  ψ_eq : Ψ.ψ = fun j => (r j).comp (φ j)
  f : ∀ j, 𝔞 j
  m : ∀ j, ℕ → LetterRow g δ → LetterRow g δ → 𝔞 j
  unit : ∀ᶠ j in c.UU, ∀ i < 2 * k, IsUnit (1 + arr (J := c.J j) y y (m j i))
  eq : ∀ᶠ j in c.UU, (T j).map (φ j) = f j • ta v (γZ v) (fun j i => .lin (1 + arr y y (m j i))) j
attribute [instance] ChartModuleData.ring
theorem map_smul_gamma_mul_affine {j} {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (f : R) {m : ℕ → Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) R} {m' : ℕ → Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) R'} (e : ∀ i < 2 * k, (m i).map φ = m' i) :
    φ f • (gamM v j R' * affM v j fun i => .lin (m' i)) = (f • ((γZ v j).map (Int.castRingHom R) * affM v j fun i => .lin (m i))).map φ := by
  rw [Matrix.map_smul' _ _ _ (map_mul _), gamM_map, Matrix.map_mul, gamM_map, affM_map]
  exact congrArg (fun s => φ f • (gamM v j R' * s)) (affM_congr v j fun i l => by rw [lin_map, e i l])
theorem nonempty_chartData₂ (G : c.cov.Good a) (h : IsGhostChartMultiple v a y T) : Nonempty (ChartModuleData a y T) := by
  have := fun j => (G.2 j).1
  obtain ⟨f, h⟩ := eventually_exists_choice h.2
  obtain ⟨m, h⟩ := eventually_exists_choice h
  choose ψ w B s Λ b d d' u using fun j => MumfordTateTateForms.LU.genMod (c.cov.y j) (c.cover_coordinateHom_finiteType j) (c.cov.fr j) (G.2 j).2.2.2.1 (G.2 j).2.2.2.2 (RingHom.id _) Function.injective_id
    (algebraMap _ (FractionRing (c.cov.S j))) (IsFractionRing.injective _ _) (insert (f j) (Set.range (fun p : Fin (2 * k) × _ × _ => m j p.1 p.2.1 p.2.2) ∪
      Set.range fun p : Fin (2 * k) × _ × _ => (1 + arr (J := c.J j) y y (m j p.1))⁻¹ p.2.1 p.2.2)) (((Set.finite_range _).union (Set.finite_range _)).insert _)
    (fun x _ => let ⟨_, _, _, e⟩ := IsFractionRing.div_surjective (A := c.cov.S j) x; e ▸ div_mem (Subfield.subset_closure ⟨_, rfl⟩) (Subfield.subset_closure ⟨_, rfl⟩)) (a.e j)
  let m' : ∀ j, ℕ → LetterRow g δ → LetterRow g δ → B j := fun j i p q => if l : i < 2 * k then ⟨_, b j (.inr (.inl ⟨(⟨i, l⟩, p, q), rfl⟩))⟩ else 0
  have e : ∀ j, ∀ i < 2 * k, (1 + arr (J := c.J j) y y (m' j i)).map (B j).subtype = 1 + arr y y (m j i) := fun j i l => by rw [map_one_add_arrowMatrix]; simp only [m', dif_pos l]; rfl
  refine ⟨⟨fun j => B j, ⟨ψ, d⟩, ⟨one _, fun j z _ => w j z, fun ι => ?_⟩, Λ, fun j => (algebraMap _ _).codRestrict _ (s j), funext fun j => RingHom.ext fun x => (d' j x).symm,
    fun j => ⟨_, b j (.inl rfl)⟩, m', h.mono fun j h i l => .of_mul_eq_one (of fun p q => ⟨_, b j (.inr (.inr ⟨(⟨i, l⟩, p, q), rfl⟩))⟩) (Matrix.map_injective (B j).subtype_injective ?_),
    h.mono fun j h => Matrix.map_injective (B j).subtype_injective (h.2.2.trans ?_)⟩⟩
  · convert (qU (S := c.S) (ι := ι.mul (c.β.mul a.ix)) (.of_forall fun j => (isUnit_one (M := Matrix (ι.ι j) (ι.ι j) K)).kronecker (u j))).mul
      (quasiInvertible_of_equiv (ι := ((ι.mul c.β).mul a.ix).mul (one _)) fun j => (Equiv.prodPUnit _).trans (Equiv.prodAssoc _ _ _)) using 1
    ext j z s
    rw [Vl.mul_functionMatrix]; by_cases o : z.1 = s.1.1.1 <;> simp [Cov.CoverModuleFamily.cyc, o, one_apply, mon, Matrix.mul_apply, mulVec, dotProduct]
  · exact Matrix.map_mul.trans ((congrArg (· * _) (e j i l)).trans ((mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (h.2.1 i))).trans (Matrix.map_one _ rfl rfl).symm))
  · exact map_smul_gamma_mul_affine (B j).subtype ⟨_, b j (.inl rfl)⟩ (e j)
theorem affineProduct_mul {𝔞 : ℕ → Type} [∀ j, CommRing (𝔞 j)] (t t' : IntegerMatrixFamily (P v) (P v)) (u : GroupElementFamily₂ c 𝔞) : ta v (ml t t') u = ml (ci 𝔞 t) (ta v t' u) :=
  funext fun j => by rw [ta, intCast_mul_matrixFamily]; exact Matrix.mul_assoc _ _ _
theorem kroneckerOne_apply_move_eq (J : c.Jets) {t} (h : FX x t) (q : c.S.AsymptoticMatrixCondition t) {θ} (R : Rep a (onP v T) θ) (f : Fam a x) : o₂ c.S a (k1 (P v) t) (mv a (onP v T) x) = mv a (onP v T) x := by
  obtain ⟨Ψ, F⟩ := full_ex' f.1
  obtain ⟨z, V⟩ := F.ex f
  have p := (R.val f.1 F).1
  refine F.inj (val_o J (R.mv_val F V) (qk q)) ?_
  rw [De.sq (qk (qk q)) p p (qk (qk q)) (nrE (.of_forall fun j => ?_)), h _ _ _ V]
  · exact R.mv_val F V
  have e : k1 _ (k1 (P v) t) j = via (Ψ.ψ j) ((t j).map (c.oK j) ⊗ₖ (1 : Matrix ((P v).ι j) _ _)) := by
    ext y x; by_cases b : y.1.2 = x.1.2 <;> simp [via, one_apply, b, Ψ.lin]
  simp only [e, onM, ← via_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
namespace ChartModuleData
variable (D : ChartModuleData a y T) {z}
abbrev G : GroupElementFamily₂ c D.𝔞 := fun j i => .lin (1 + arr y y (D.m j i))
theorem cm (j b f) : Commute (D.r j b) (D.Ψ.ψ j f) := D.ψ_eq ▸ (Commute.all _ _).map (D.r j)
theorem val {θ} (R : Rep a (onP v T') θ) {u} (e : ∀ᶠ j in c.UU, (T' j).map (D.φ j) = D.f j • ta v (γZ v) u j) (V : c.bk.Val D.Ψ x z) :
    c.S.AsymptoticMatrixCondition (vi D.r (o1 c.Fx (ta v (γZ v) u))) ∧ c.bk.Val D.Ψ (mv a (onP v T') x) (c.S.op (vi D.r (o1 c.Fx (ta v (γZ v) u))) z) := by
  obtain ⟨q, p⟩ := qC (θ' := vi D.r (sm D.f (o1 c.Fx (ta v (γZ v) u)))) (R.val (c.bk.into _ _ _ V).1.1 D.full).1 (e.mono fun j e => by
    rw [onM, D.ψ_eq]; exact (congrFun (o1_map D.r D.φ T') j).trans (congrArg _ (by rw [o1, e, kronecker_smul])))
  obtain ⟨q', p'⟩ := (module_property_of_commute V D.cm).smul q
  exact ⟨q', p' ▸ p ▸ R.mv_val D.full V⟩
theorem pre {u} (q : c.S.AsymptoticMatrixCondition (vi D.r (o1 c.Fx (ta v (γZ v) u)))) {t t' : IntegerMatrixFamily (P v) (P v)} {s} (e' : t' = ml t (γZ v)) (e : ci (ConstantFieldFamily K) t = s) (p : c.S.AsymptoticMatrixCondition s) : c.S.AsymptoticMatrixCondition (vi D.r (o1 c.Fx (ta v t' u))) ∧
    ∀ z, c.S.op (vi D.r (o1 c.Fx (ta v t' u))) z = c.S.op (k1 _ (o1 c.Fx s)) (c.S.op (vi D.r (o1 c.Fx (ta v (γZ v) u))) z) := by
  subst e e'
  have p' := qk (ν := c.β.mul a.ix) (qo (ι := c.Fx) p)
  rw [← substitution_intMatrix_eq_kronecker_one D.r] at p' ⊢
  rw [affineProduct_mul, o1_mul]; exact quasiInvertible_via_mul p' q
theorem spl (J : c.Jets) (h : CarrierPropertyBundle x) {θ} (R : Rep a (onP v T') θ) : Spl c.S a (mv a (onP v T') x) := (gr_iff fun _ => two_ne_zero.isUnit).2 fun s => by
  have : c.S.op (k1 a.ix (k1 c.β (k1 (P v) (De.sg _ (dF c) s)))) _ = _ := kroneckerOne_apply_move_eq J (h.sg s) quasiIso_signMatrix R h.fam
  rwa [kroneckerOne_signMatrix, kroneckerOne_signMatrix, kroneckerOne_signMatrix] at this
theorem sp (J : c.Jets) (al : Alg v) (h : CarrierPropertyBundle x) {θ} (R : Rep a (onP v T') θ) {u} (e : ∀ᶠ j in c.UU, (T' j).map (D.φ j) = D.f j • ta v (γZ v) u j) : Sp v a (mv a (onP v T') x) := by
  obtain ⟨z, V⟩ := D.full.ex h.fam
  obtain ⟨q, V'⟩ := D.val R e V
  refine ⟨(c.bk.into _ _ _ V').1.2.1, spl J h R, fun r b => h.rz.op R.eps.2.1 r (isAdmissibleRenamingSequence_of_base b), fun s => ?_⟩
  have e₁ : ci (ι := P v) (κ := P v) (ConstantFieldFamily K) (fun j => jet v j ℤ) = fun j => jet v j K := funext fun j => jet_map v j _
  have e₂ : ci (ConstantFieldFamily K) (ml (ι := P v) (sgn v s ℤ) fun j => jet v j ℤ) = fun j => sgn v s K j * jet v j K := by rw [intCast_mul_matrixFamily, e₁, ci_sgn]
  have p₁ : c.S.AsymptoticMatrixCondition (ι := P v) (κ := P v) fun j => jet v j K := al.jetK
  have p₀ : c.S.AsymptoticMatrixCondition (sgn v s K) := qU (.of_forall fun j => isUnit_diagonal_signs _)
  have f₁ := D.pre (t' := jg v) q rfl e₁ p₁
  have f₂ := D.pre (t' := sj v s) q (funext fun j => (Matrix.mul_assoc _ _ _).symm) e₂ (p₀.mul p₁)
  exact (val_iff J V' (qo (p₀.mul p₁)) (qo p₁)).2 (fun _ _ _ _ => D.full.inj) ((f₂.2 z).symm.trans ((h.fs _ _ D.r u z ⟨_, V, D.cm⟩ f₁.1 s).trans (f₁.2 z)))
theorem tw (h : Cx.ChartAuxiliaryType v) : ∀ᶠ j in c.UU, (tauM v j (h j) * T j).map (D.φ j) = D.f j • ta v (γZ v) (fun j => D.G j * gh v (Aff.map (WittVector.map (D.φ j)) (h j))) j := D.eq.mono fun j e => by
  rw [Matrix.map_mul, e, tauM_map, Matrix.mul_smul, ta, ta, ci_γ, ml, ml, ← Matrix.mul_assoc, tauM_gamM, Matrix.mul_assoc, ← affM_mul]
end ChartModuleData

end TranscendenceDegreeOne.E.De
