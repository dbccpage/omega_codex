import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CommonEigenfunctional
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.JacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
section

open scoped Matrix Classical NumberField
open IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)

namespace TameTaylorWilesSystems
noncomputable section
namespace ParahoricBlocks
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅
open SymplecticTransfer.LB (cv fx action_sub_mem_coinvariantsKer action_mem_coinvariantsKer_of_conj)
variable {x : Pt} {a : ℕ}

abbrev pc {ι : Type} [Fintype ι] [DecidableEq ι] (ξ : BaseChangeAndInduction.Chr x) : Rp (GLv ι x.v) :=
  twC (triv _) (ξ.comp Matrix.GeneralLinearGroup.det)

theorem class_character_of_card_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] (h : Fintype.card ι = 1) (ξ : BaseChangeAndInduction.Chr x) :
    cl (x := x) (pc (ι := ι) ξ) = BaseChangeAndInduction.ch ξ := by
  refine LocalHarmonicAnalysis.LinkedSegments.cl_eq.2 ⟨(Fintype.equivFinOfCardEq h).symm, LinearEquiv.refl ℂ _, fun g y => ?_⟩
  have e : Matrix.GeneralLinearGroup.det (Units.map (Matrix.reindexAlgEquiv (Fv x.v) (Fv x.v) (Fintype.equivFinOfCardEq h).symm).toMulEquiv.toMonoidHom g)
      = Matrix.GeneralLinearGroup.det g := Units.ext (by
    simp [Matrix.GeneralLinearGroup.det])
  show ((ξ (Matrix.GeneralLinearGroup.det (Units.map (Matrix.reindexAlgEquiv (Fv x.v) (Fv x.v) (Fintype.equivFinOfCardEq h).symm).toMulEquiv.toMonoidHom g)) : ℂˣ) : ℂ) • y
    = ((ξ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) • y
  rw [e]

theorem supp_of_subquotient_principalSeries {ρ : Rp (GLv (Fin a) x.v)} (g : ρ.Good) (ξ : Fin a → BaseChangeAndInduction.Chr x) (hξ : ∀ i, Continuous (ξ i))
    (h : AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel a) (fun i => pc (ξ i)) 0) ρ) :
    supp (cl ρ) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξ i) := by
  have hq : LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct (cl ρ) (List.ofFn fun i : Fin a => BaseChangeAndInduction.ch (ξ i)) :=
    ⟨a, ρ, borel a, _, g, rfl, ⟨fun i => LocalHarmonicAnalysis.LinkedSegments.good_cl (class_character_of_card_eq_one (BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel i) (ξ i)).symm (BaseChangeAndInduction.good_chr (hξ i)),
      congrArg List.ofFn (funext fun i => class_character_of_card_eq_one (BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel i) (ξ i))⟩, h⟩
  have key : ∀ L : List (LocalHarmonicAnalysis.LinkedSegments.Cl x), (∀ a ∈ L, LocalHarmonicAnalysis.LinkedSegments.Cu a) → (L.map supp).sum = (L : Multiset (LocalHarmonicAnalysis.LinkedSegments.Cl x)) := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro h
      rw [List.map_cons, List.sum_cons, ih fun b hb => h b (by simp [hb]), (h a (by simp)).supp]
      simp [Multiset.singleton_add]
  rw [hq.supp, key _ (fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact BaseChangeAndInduction.cuspidal_charClass (hξ i)), Fin.univ_val_map]

def nh (v : HeightOneSpectrum (𝓞 x.k)) (z : ℂ) : (Fv v)ˣ →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun t => ((‖(t : Fv v)‖ : ℝ) : ℂ) ^ z
      map_one' := by simp
      map_mul' := fun s t => by
        simp only [Units.val_mul, norm_mul, Complex.ofReal_mul]
        exact Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _) _ }

theorem normCharacter_val (v : HeightOneSpectrum (𝓞 x.k)) (z : ℂ) (t : (Fv v)ˣ) : (nh v z t : ℂ) = ((‖(t : Fv v)‖ : ℝ) : ℂ) ^ z := rfl
end ParahoricBlocks
end
end TameTaylorWilesSystems
end
section

open scoped Matrix NumberField
open IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)

namespace TameTaylorWilesSystems
noncomputable section
namespace ParahoricBlocks
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅
open SymplecticTransfer.LB (cv fx action_sub_mem_coinvariantsKer action_mem_coinvariantsKer_of_conj)
variable {x : Pt} {a : ℕ}

theorem subquotient_principalSeries_of_eigenfunctional {ρ : Rp (GLv (Fin a) x.v)} (g : ρ.Good) (ξ : Fin a → BaseChangeAndInduction.Chr x) (l : ρ.Y →ₗ[ℂ] ℂ) (l0 : l ≠ 0)
    (h1 : ∀ u ∈ UpperUnipotentGroup₃ x.v a, ∀ z, l (ρ.π u z) = l z)
    (h2 : ∀ (d : Fin a → (Fv x.v)ˣ) z, l (ρ.π (dgU d) z) =
      ((∏ i, (ξ i * nh x.v (SymplecticTransfer.Blocks.rho (borel a) i)) (d i) : ℂˣ) : ℂ) * l z) :
    AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel a) (fun i => pc (ξ i)) 0) ρ := by
  refine AutomorphicRepresentationsGL.Lc.Emb.subquotient_of_embedding ((AutomorphicRepresentationsGL.Lc.emb_fr g).2 ?_)
  let e0 : ∀ i, (pc (ι := (borel a).B i) (ξ i)).Y := fun _ => (1 : ℂ)
  have nz : PiTensorProduct.tprod ℂ e0 ≠ 0 := fun e => by
    let Φ : MultilinearMap ℂ (fun i => (pc (ι := (borel a).B i) (ξ i)).Y) ℂ := MultilinearMap.mkPiAlgebra ℂ (Fin (borel a).r) ℂ
    have := congrArg (PiTensorProduct.lift Φ) e
    rw [PiTensorProduct.lift.tprod, map_zero] at this
    have e1 : Φ e0 = 1 := by
      show (∏ _i : Fin (borel a).r, (1 : ℂ)) = 1
      simp
    rw [e1] at this
    exact one_ne_zero this
  refine ⟨l.smulRight (PiTensorProduct.tprod ℂ e0), fun e => l0 (LinearMap.ext fun z => ?_), fun L p z hp => ?_⟩
  · have := LinearMap.congr_fun e z
    simpa [nz] using this
  · let d : Fin (borel a).r → (Fv x.v)ˣ := fun i => Matrix.GeneralLinearGroup.det (L i)
    have hdv : ∀ i : Fin (borel a).r, (d i : Fv x.v) = p.val i i := fun i => by
      have : Subsingleton ((borel a).B i) := ⟨fun p q => Subtype.ext (p.2.trans q.2.symm)⟩
      show ((L i).val).det = _
      rw [Matrix.det_eq_elem_of_subsingleton _ (⟨i, rfl⟩ : (borel a).B i)]
      exact (hp.2 i _ _).symm
    let d' : Fin a → (Fv x.v)ˣ := d
    have hu : (dgU d')⁻¹ * p ∈ UpperUnipotentGroup₃ x.v a := SymplecticTransfer.mem_unipotentRadicalGL.2 fun i k hik => by
      have hki : k ≤ i := by
        by_contra c
        exact absurd (ns_add_one_le_of_lt (not_le.1 c)) (by omega)
      have e1 : ((dgU d')⁻¹ * p).val i k = (((d' i)⁻¹ : (Fv x.v)ˣ) : Fv x.v) * p.val i k := by
        rw [Units.val_mul, localDiagonal_inv_val, Matrix.diagonal_mul]
      rw [e1]
      rcases hki.lt_or_eq with h | h
      · rw [hp.1 i k h, mul_zero, Matrix.one_apply_ne h.ne']
      · subst h
        rw [show p.val k k = d' k from (hdv k).symm, Matrix.one_apply_eq]; simp
    have e2 : l (ρ.π p z) = ((∏ i, (ξ i * nh x.v (SymplecticTransfer.Blocks.rho (borel a) i)) (d' i) : ℂˣ) : ℂ) * l z := by
      have : p = dgU d' * ((dgU d')⁻¹ * p) := by group
      rw [this, map_mul, Module.End.mul_apply, h2, h1 _ hu]
    have e3 : PiTensorProduct.map (fun i => (pc (ι := (borel a).B i) (ξ i)).π (L i)) (PiTensorProduct.tprod ℂ e0) =
        (∏ i : Fin (borel a).r, ((ξ i (d i) : ℂˣ) : ℂ)) • PiTensorProduct.tprod ℂ e0 := by
      rw [PiTensorProduct.map_tprod]
      have e5 : (fun i => (pc (ι := (borel a).B i) (ξ i)).π (L i) (e0 i)) =
          fun i : Fin (borel a).r => ((ξ i (d i) : ℂˣ) : ℂ) • e0 i := funext fun i => rfl
      rw [e5]
      exact (PiTensorProduct.tprod ℂ).map_smul_univ (fun i : Fin (borel a).r => ((ξ i (d i) : ℂˣ) : ℂ)) e0
    rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, e2, AutomorphicRepresentationsGL.Lc.act, LinearMap.smul_apply, map_smul, e3,
      smul_smul, smul_smul]
    congr 1
    have e4 : ((∏ i, (ξ i * nh x.v (SymplecticTransfer.Blocks.rho (borel a) i)) (d' i) : ℂˣ) : ℂ) =
        (∏ i : Fin (borel a).r, ((‖(L i).val.det‖ : ℝ) : ℂ) ^ ((0 : Fin (borel a).r → ℂ) i + (borel a).rho i)) *
          ∏ i : Fin (borel a).r, ((ξ i (d i) : ℂˣ) : ℂ) := by
      rw [Units.coe_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun (i : Fin (borel a).r) _ => ?_
      show ((ξ i (d i) : ℂˣ) : ℂ) * (nh x.v (SymplecticTransfer.Blocks.rho (borel a) i) (d i) : ℂ) =
        ((‖(L i).val.det‖ : ℝ) : ℂ) ^ ((0 : ℂ) + (borel a).rho i) * _
      rw [mul_comm, normCharacter_val, zero_add]
      rfl
    rw [e4]; ring

end ParahoricBlocks
end
end TameTaylorWilesSystems
end
section

open scoped Matrix NumberField
open IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)

namespace TameTaylorWilesSystems
noncomputable section
open ParahoricBlocks IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅
open SymplecticTransfer.LB (cv fx action_sub_mem_coinvariantsKer action_mem_coinvariantsKer_of_conj)

theorem ParahoricBlocks.sub_scale {V : Type} [AddCommGroup V] [Module ℂ V] {S : Submodule ℂ V} {u Q : ℂ} (hQ : Q ≠ 0) {y t : V}
    (h : u • y - Q • t ∈ S) : t - (u / Q) • y ∈ S := by
  have := S.smul_mem (-Q⁻¹) h
  convert this using 1
  rw [smul_sub, smul_smul, smul_smul, neg_mul, neg_mul, inv_mul_cancel₀ hQ, neg_smul, neg_smul, one_smul,
    div_eq_inv_mul]
  abel

theorem ParahoricBlocks.exponent {a i : ℕ} (h : i < a) : i * (a - i) + (a - 1 - i) = (i + 1) * (a - (i + 1)) + i := by
  obtain ⟨b, rfl⟩ : ∃ b, a = i + 1 + b := ⟨a - (i + 1), by omega⟩
  have e1 : i + 1 + b - i = b + 1 := by omega
  have e2 : i + 1 + b - 1 - i = b := by omega
  have e3 : i + 1 + b - (i + 1) = b := by omega
  rw [e1, e2, e3]; ring

theorem jac' (hF : T.FinIdx) : T.Jac := by
  intro x a ρ χ ϖ u hg hχ hϖ y hy y0 hu
  have hq0 : (Ideal.absNorm x.v.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  set q : ℂ := (Ideal.absNorm x.v.asIdeal : ℂ) with hq
  let τ : ℕ → ℂ := fun j => u j / q ^ (j * (a - j))
  have h0 : ∀ j ≤ a, τ j ≠ 0 := fun j hj => div_ne_zero (hu j hj).1 (pow_ne_zero _ hq0)
  have hτ : ∀ j ≤ a, ρ.π (uniformiserDiagonal₂ ϖ (nj a j)) y - τ j • y ∈ cv ρ.π (UpperUnipotentGroup₃ x.v a) := fun j hj =>
    sub_scale (pow_ne_zero _ hq0) (eigen_sub_mem_coinvariantKernel (ρ := ρ.π) hF hχ hϖ hj hy (hu j hj).2)
  have hnc := not_mem_coinvariantKernel_of_eigen (ρ := ρ.π) hF hg.1 hχ hϖ hy y0 (exists_ne_zero_hecke_eigenvalue_nsmul hF hχ hϖ hy hu)
  let c : Fin a → ℂ := fun i => τ (i.val + 1) / τ i.val
  have c0 : ∀ i, c i ≠ 0 := fun i => div_ne_zero (h0 _ i.2) (h0 _ i.2.le)
  have hs := Q_single (ρ := ρ.π) h0 hτ
  let rr : Fin a → ℂ := fun i => SymplecticTransfer.Blocks.rho (borel a) i
  have hrr : ∀ i, q ^ rr i ≠ 0 := fun i => by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hq0 h.1
  let b : Fin a → ℂ := fun i => c i * q ^ rr i
  have b0 : ∀ i, b i ≠ 0 := fun i => mul_ne_zero (c0 i) (hrr i)
  choose ξ ξc ξ1 ξ2 using fun i => mkChr (hχ i) hϖ (b0 i)
  let Ξ : Fin a → (Fv x.v)ˣ →* ℂˣ := fun i => ξ i * nh x.v (rr i)
  have nm1 : ∀ t : (Fv x.v)ˣ, Valued.v (t : Fv x.v) = 1 → ‖(t : Fv x.v)‖ = 1 := fun t h => by
    have := SymplecticTransfer.norm_of_val x.v (x := (t : Fv x.v)) (k := 0) (by rw [h]; rfl)
    simpa using this
  have nmϖ : ‖(ϖ : Fv x.v)‖ = SymplecticTransfer.qv x.v ^ (-1 : ℤ) := SymplecticTransfer.norm_of_val x.v hϖ
  have h1 : ∀ i (t : (Fv x.v)ˣ), Valued.v (t : Fv x.v) = 1 → (Ξ i t : ℂ) = χ i t := fun i t ht => by
    show ((ξ i t : ℂˣ) : ℂ) * (nh x.v (rr i) t : ℂ) = _
    rw [ξ1 i t ht, normCharacter_val, nm1 t ht]; simp
  have h2 : ∀ i, (Ξ i ϖ : ℂ) = c i := fun i => by
    show ((ξ i ϖ : ℂˣ) : ℂ) * (nh x.v (rr i) ϖ : ℂ) = _
    rw [ξ2 i, normCharacter_val, nmϖ, AutomorphicRepresentationsGL.Lc.zpow_cpow (SymplecticTransfer.residueCard_pos₃ x.v)]
    have e : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) = q := by simp [SymplecticTransfer.qv, hq]
    rw [e]
    show c i * q ^ rr i * q ^ (((-1 : ℤ) : ℂ) * rr i) = _
    rw [mul_assoc, ← Complex.cpow_add _ _ hq0]; simp
  have diag := diag_all (ρ := ρ.π) hF hχ hϖ hy c0 hs Ξ h1 h2
  have hsm : ∀ d : Fin a → (Fv x.v)ˣ, (∀ i, Valued.v ((d i : Fv x.v) - 1) < 1) → ρ.π (dgU d) y = y := fun d hd => by
    have hv : ∀ i, Valued.v (d i : Fv x.v) = 1 := fun i => by
      have := Valuation.map_one_add_of_lt (v := Valued.v) (hd i)
      simpa using this
    rw [(mem_Iso ρ.π).1 hy _ (localDiagonal_mem_iwahoriSubgroup hF hv), blockCharacter_localDiagonal, Finset.prod_eq_one fun i _ => (hχ i).2.2 _ (hd i), one_smul]
  obtain ⟨l, l0, l1, l2⟩ := ex_fun hg.1 hg.2 hnc _ diag hsm
  have hE := subquotient_principalSeries_of_eigenfunctional hg ξ l l0 l1 l2
  refine ⟨ξ, ξc, supp_of_subquotient_principalSeries hg ξ ξc hE, fun i t ht => ξ1 i _ ht, fun i => ?_⟩
  rw [ξ2 i]
  have hi := i.2
  have e1 : rr i = ((a : ℂ) - 1) / 2 - (i.val : ℂ) := AutomorphicRepresentationsGL.Lc.rho_borel i
  have e2 : q ^ rr i * q ^ (((a : ℂ) - 1) / 2) = q ^ (a - 1 - i.val) := by
    rw [← Complex.cpow_add _ _ hq0, ← Complex.cpow_natCast]
    congr 1
    rw [e1, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  show τ (i.val + 1) / τ i.val * q ^ rr i * q ^ (((a : ℂ) - 1) / 2) = _
  rw [mul_assoc, e2]
  have e3 := congrArg (fun n : ℕ => q ^ n) (ParahoricBlocks.exponent hi)
  simp only [pow_add] at e3
  have u0 := (hu i.val hi.le).1
  have q1 : q ^ ((i.val + 1) * (a - (i.val + 1))) ≠ 0 := pow_ne_zero _ hq0
  have q2 : q ^ (i.val * (a - i.val)) ≠ 0 := pow_ne_zero _ hq0
  simp only [τ]
  field_simp
  linear_combination (u (i.val + 1)) * e3

theorem jac : T.Jac := jac' ParahoricHeckeTheory.finIdx
end
end TameTaylorWilesSystems
end
section

open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory
open PiTensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)

namespace TameTaylorWilesSystems
noncomputable section
namespace ParahoricBlocks
open SymplecticTransfer SymplecticTransfer.LB AutomorphicRepresentationsGL.Lc AutomorphicRepresentationsGL.Red LocalHarmonicAnalysis.Jac
variable {x : Pt} {n : ℕ}

theorem exists_borel_of_spherical {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (s : ρ.Sph) : ∃ w, HasBorelExponent ρ w := by
  obtain ⟨β, σ, c0, m⟩ := emb_cusp g
  have c : ∀ i, (σ i).Good ∧ SCusp (σ i) := fun i => ⟨(c0 i).1, fun c ⟨b, hb⟩ y =>
    ((c0 i).2 (fun a => if a ≤ c then 1 else 0) trivial fun e => by
      simpa [hb.not_ge] using e c b trivial).ge (Submodule.mem_top (x := y))⟩
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 m
  obtain ⟨y, y0, hy⟩ := s
  have qy : q y ≠ 0 := fun e => q0 (by
    have top : Submodule.span ℂ (Set.range fun h => ρ.π h y) = ⊤ := by
      refine (g.2.2 _ fun h z hz => ?_).resolve_left fun e' => y0 ?_
      · induction hz using Submodule.span_induction with
        | mem z hz => obtain ⟨k, rfl⟩ := hz; exact Submodule.subset_span ⟨h * k, by simp⟩
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
        | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
      · have : y ∈ Submodule.span ℂ (Set.range fun h => ρ.π h y) := Submodule.subset_span ⟨1, by simp⟩
        rw [e'] at this
        simpa using this
    refine LinearMap.ext fun z => ?_
    have hz : z ∈ Submodule.span ℂ (Set.range fun h => ρ.π h y) := top ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨h, rfl⟩ := hz
      obtain ⟨p, k, hp, hk, rfl⟩ := iwasawa_parabolicGL (fun a => -(β.blk a : ℤ)) h
      obtain ⟨l, hl⟩ := β.exists_hasLeviComponent (p := p) fun a b e => hp a b (by simpa using e)
      show q (ρ.π (p * k) y) = 0
      rw [map_mul, Module.End.mul_apply, hy k hk, hq l p y hl, e, map_zero]
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha])
  have sp : ∀ i, (σ i).Sph := fun i => tensor_vector_fixed_by_integralGL_block (fun i => (c i).1) i (fun k hk => by
    have hl : ∀ j, Pi.mulSingle (M := fun j => GL (β.B j) (AdelicSymplecticBasics.Fv x.k x.v)) i k j ∈ IntegralGLSubgroup x.v _ := fun j => by
      by_cases e : j = i
      · subst e; simpa using hk
      · simp [e]
    have hk' : β.levi (Pi.mulSingle i k) ∈ IntegralGLSubgroup x.v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩
    · have e := hq _ _ y (β.hasLeviComponent_levi (Pi.mulSingle i k))
      rw [hy _ hk', AutomorphicRepresentationsGL.Lc.act, Finset.prod_eq_one fun j _ => by simp [norm_det_integralGLSubgroup (hl j)], one_smul] at e
      exact e.symm
    · simp only [Blocks.levi_val, Blocks.leviMatrix]; split_ifs
      exacts [(mem_integralGLSubgroup.1 (hl _)).1 _ _, by simp]
    · rw [(β.hasLeviComponent_levi _).det, norm_prod]; exact Finset.prod_eq_one fun j _ => norm_det_integralGLSubgroup (hl j)) qy
  have ex : ∀ i, ∃ z : ℂ, Fintype.card (β.B i) = 1 ∧ ∀ h, (σ i).π h = (‖h.val.det‖ : ℂ) ^ z • 1 := fun i => by
    have := ne_B β i
    obtain ⟨cd, z, e, he⟩ := sph_sc (c i).1 (c i).2 (sp i)
    refine ⟨z, cd, fun h => LinearMap.ext fun w => ?_⟩
    obtain ⟨w, rfl⟩ := e.surjective w
    rw [← he]
    show e ((‖h.val.det‖ : ℂ) ^ z • w) = (‖h.val.det‖ : ℂ) ^ z • e w
    exact map_smul e _ w
  choose z k1 k2 using ex
  have k : ∀ i, Fintype.card (β.B i) = 1 ∧ ∀ h, (σ i).π h = (‖h.val.det‖ : ℂ) ^ z i • 1 := fun i => ⟨k1 i, k2 i⟩
  obtain ⟨l0, h0⟩ := Module.Projective.exists_dual_eq_one ℂ qy
  refine ⟨fun a => β.rho (β.blk a) + z (β.blk a), l0 ∘ₗ q, fun e => ?_, fun b hb y => ?_⟩
  · simpa [h0] using LinearMap.congr_fun e y
  · obtain ⟨l, hl⟩ := β.exists_hasLeviComponent (p := b) fun a c h => hb a c (β.mono.reflect_lt h)
    have bi : Function.Bijective β.blk := ⟨fun a c h => congrArg Subtype.val
      (Fintype.card_le_one_iff.1 (k _).1.le (⟨a, h⟩ : β.B (β.blk c)) ⟨c, rfl⟩), β.surj⟩
    rw [LinearMap.comp_apply, hq l b y hl, AutomorphicRepresentationsGL.Lc.act]
    simp only [(k _).2, Lc.map_smul', PiTensorProduct.map_one, LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine (Fintype.prod_bijective _ bi _ _ fun a => ?_).symm
    rw [det_eq_elem_of_card_eq_one (k _).1 ⟨a, rfl⟩, ← hl.2, Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hb.ne a)))]; simp

theorem exists_hecke {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (s : ρ.Sph) :
    ∃ z : Fin n → ℂ, HeckeM ρ (fun i => (SymplecticTransfer.qv x.v : ℂ) ^ (- z i)) := by
  obtain ⟨w, h⟩ := exists_borel_of_spherical g s
  exact ⟨_, s, _, (h.emb g rho_borel).subquotient_of_embedding, fun _ => rfl⟩
end ParahoricBlocks
end
end TameTaylorWilesSystems
end
