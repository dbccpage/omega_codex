import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Dictionary
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.BasicCase
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelWeights.Places
noncomputable section
open scoped Matrix Classical
namespace ArtinAllFields.EF.MC.ParallelDensity.PointIntegrality
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri frob)
open RankInduction₂ LocalAtP
variable {p n : ℕ} [hp : Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : ParallelDensity.Mark D S} {O R κ : Type} [CommRing O] [IsScal p O] [CommRing R] [IsCNL R] [Field κ]
  {A : D.Cls} {X : Set (RankInduction₂.WildPrime D.K)} {𝔭 : Ideal (LocalAtP.PlainUniversalRing O D Empty n)} {P : LocalAtP.Pl D Empty n R} {Z : MC.Rep p n R} {Y : ParallelSolutionData M n R} {g a : 𝔾 p}

variable (D) in
theorem K_le : D.K.G ≤ D.k.toSubgroup := fun _ m => ⟨D.K_le_F m, D.K.le m⟩

theorem charpoly_toMat_eq_of_frame {t} {x j b : Mat n R} (h : Near j) (e : triangularAlgebraMul t x j = triangularAlgebraMul t j b) : (toMat t x).charpoly = (toMat t b).charpoly := by
  obtain ⟨J, hJ⟩ : IsUnit (toMat t j) := (Matrix.isUnit_iff_isUnit_det _).2 <| .of_map (residue R) _ <| by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Gal.map_toMat, DensityLemmas.near_iff.1 h]; simp
  replace e := congrArg (toMat t) e
  rw [Gal.toMat_orderMul, Gal.toMat_orderMul, ← hJ, ← Units.eq_mul_inv_iff_mul_eq] at e
  rw [e, Matrix.charpoly_mul_comm, Units.inv_mul_cancel_left]

variable (Y) in
abbrev cp (g : 𝔾 p) : Polynomial R := (toMat Y.t (Y.x g)).charpoly

theorem charpoly_conj_of_atLim (sl : Y.AtLim) (ma : a ∈ D.k.toSubgroup) (m : g ∈ D.k.toSubgroup) : cp Y (a * g * a⁻¹) = cp Y g :=
  charpoly_toMat_eq_of_frame (sl.near a ma) (by rw [← sl.mul _ (mul_mem (mul_mem ma m) (inv_mem ma)) _ ma, ← sl.mul _ ma _ m, inv_mul_cancel_right])

theorem cp_conj_eq_or_eq_charpoly_transpose_inv (sl : Y.AtLim) (ma : a ∈ D.F) (m : g ∈ D.k.toSubgroup) : cp Y (a * g * a⁻¹) = cp Y g ∨ cp Y (a * g * a⁻¹) = (toMat Y.t (Y.x g⁻¹)ᵀ).charpoly := by
  by_cases e : a ∈ D.E.E
  · exact .inl (charpoly_conj_of_atLim sl ⟨ma, e⟩ m)
  right
  rw [← DensityLemmas.transpose_complexConjugation_conj_eq_inv sl.toIsPr m, Matrix.transpose_transpose]
  exact .trans (congrArg _ (by group)) (charpoly_conj_of_atLim sl (ChartTransfer₂.mul_c ma e) (D.galois_k.conj_mem _ D.c_mem _ m))

theorem wt_mem [PComplete p R] [Finite (ResidueField R)] (sl : Y.AtLim) {U : Submonoid R} (cl : ∀ r, (∀ e : ℕ, ∃ y ∈ U, r - y ∈ maximalIdeal R ^ e) → r ∈ U)
    (h : ∀ v a i, Y.c v (M.u v a) i i ∈ U) {w} (hw : w ∈ pPlaces p) (m : g ∈ w.I ⊓ D.k.toSubgroup) : ∃ δ : Fin (n + 1) → R, (∀ i, δ i ∈ U) ∧ cp Y g = ∏ i, (.X - .C (δ i)) := by
  obtain ⟨v, a, ma, rfl⟩ := M.wild.surj w hw
  obtain ⟨g, rfl⟩ : ∃ k, a * k * a⁻¹ = g := ⟨a⁻¹ * g * a, by group⟩
  have m : g ∈ (M.w v).I ⊓ D.k.toSubgroup := ⟨by simpa [mul_assoc] using Place.mem_I_smul.1 m.1, by simpa [mul_assoc] using D.galois_k.conj_mem _ (inv_mem ma) _ m.2⟩
  have le : (M.w v).I ⊓ D.k.toSubgroup ≤ (M.w v).D ⊓ D.k.toSubgroup := inf_le_inf_right _ (M.w v).I_le_D
  have L := sl.loc v
  have all {g} (m : g ∈ (M.w v).I ⊓ D.k.toSubgroup) (i) : Y.c v g i i ∈ U := cl _ fun e =>
    ((M.units v).gen R ⟨⟨fun g => Y.c v g i i, by simp [DensityLemmas.apply_one_of_isResiduallyTrivialRep L.1]⟩, fun a b => by
        simp only [Subgroup.coe_mul, L.mul _ a.2 _ b.2]; exact (Gal.triangularAlgebraMul_mem_triangular (t := Y.t) (L.upper _ a.2) (L.upper _ b.2)).2 i⟩
      (L.cont i i) (fun g => by simpa using L.near _ g.2 i i) (fun g t => L.tors _ g.2 t i) ⟨g, le m⟩ m.1 e).imp fun y k =>
      ⟨Submonoid.closure_le.2 (by rintro _ ⟨⟨g, _⟩, ⟨a, rfl⟩, rfl⟩; exact h v a i) k.1, k.2⟩
  rcases cp_conj_eq_or_eq_charpoly_transpose_inv sl ma m.2 with e | e
  · exact ⟨_, all m, e.trans ((charpoly_toMat_eq_of_frame (sl.j_near v) (sl.frame v _ (le m))).trans (Gal.charpoly_tri (t := Y.t) (L.upper _ (le m))))⟩
  · have fr := congrArg Matrix.transpose (sl.frame v _ (le (inv_mem m)))
    rw [Gal.orderMul_transpose, Gal.orderMul_transpose] at fr
    exact ⟨_, all (inv_mem m), e.trans ((charpoly_toMat_eq_of_frame (PlainSolution.near_tr (sl.j_near v)) fr.symm).symm.trans
      (Gal.charpoly_tri (t := Y.t) (up := false) fun i k o => L.upper _ (le (inv_mem m)) k i o))⟩

variable [Algebra ℤ_[p] R]

theorem δ_mem (h : Hyp S A X 𝔭 P Z) (k : IsMarkingDictionary P Y) {Λ : Type} [CommRing Λ] [IsCNL Λ] (f : Λ →+* R) [IsLocalHom f] (H : ∀ v a i, Y.c v (M.u v a) i i ∈ f.range)
    (v : WildPrime D.K) (g : Gal.Dec v.1) (i) (m : g.1.1 ∈ v.1.place.I) : P.δ v g i ∈ f.range := by
  obtain ⟨_, -, _, _, -⟩ := h.ring
  obtain ⟨δ, mem, e⟩ := wt_mem k.sl (U := f.range.toSubmonoid) (fun r ap => chevalley_closed f (fun e : ℕ => maximalIdeal R ^ e) (Antitone.directed_ge fun _ _ => Ideal.pow_le_pow_right)
    (Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top') (fun e => ⟨e, fun a m => by simpa using DensityLemmas.map_cong f (e := e) (a := a) (b := 0) (by simpa)⟩) r
    fun e => let ⟨_, ⟨a, q⟩, c⟩ := ap e; ⟨a, q ▸ c⟩) H v.2 ⟨m, K_le D g.1.2⟩
  obtain ⟨b, tr, eb, d⟩ := h.isRep.flag _ v.2 _ g.1.2
  rw [show g.1.1 • v.1.place = _ from v.1.place.I_le_D m] at eb
  rw [cp, k.t, k.x, ← h.t, ← h.x, charpoly_toMat_eq_of_frame (h.isRep.j_mem _ v.2) eb, Gal.charpoly_tri (hy := tr)] at e
  replace e := congrArg (Polynomial.eval (b i i) · = 0) e
  simp only [Polynomial.eval_prod, Finset.prod_eq_zero_iff, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at e
  obtain ⟨j, -, e⟩ := e.mp ⟨i, Finset.mem_univ _, rfl⟩
  rw [← (h.j v).2, ← d (v.1.place.I_le_D m), e]; exact mem j

theorem integral [IsDomain R] (sl : Y.AtLim) {Λ : Type} [CommRing Λ] [Algebra Λ R]
    (H : ∀ (v : TamePrime D.K) (i : Fin (n + 1)), IsIntegral Λ ((toMat Y.t (Y.x (frob v.1)) - 1).charpoly.coeff i)) (m : g ∈ D.k.toSubgroup) (i) : IsIntegral Λ ((cp Y g).coeff i) := by
  obtain ⟨Ω, _, _, φ, inj⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (φ : R →+* Ω), Function.Injective φ :=
    ⟨AlgebraicClosure (FractionRing R), _, inferInstance, (algebraMap (FractionRing R) _).comp (algebraMap R _), (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _)⟩
  let := (φ.comp (algebraMap Λ R)).toAlgebra
  have tr {r} : IsIntegral Λ (φ r) ↔ IsIntegral Λ r := isIntegral_algHom_iff (⟨φ, fun _ => rfl⟩ : R →ₐ[Λ] Ω) inj
  let x : D.k.toSubgroup →* Gal.Ot Y.t := ⟨⟨fun g => Gal.Ot.of _ (Y.x g), DensityLemmas.apply_one_of_isResiduallyTrivialRep sl.toIsResiduallyTrivialRep⟩, fun a b => sl.mul _ a.2 _ b.2⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : D.k.toSubgroup →* Mat n Ω, ∀ g, ρ g = (toMat Y.t (Y.x g)).map φ := ⟨(φ.mapMatrix.comp (Gal.Ot.mat _).toRingHom).toMonoidHom.comp x, fun _ => rfl⟩
  have sp (g r) : r ∈ spectrum Ω (ρ g) ↔ ((cp Y g).map φ).IsRoot r := by rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hρ, Matrix.charpoly_map]
  obtain ⟨e, pos, -, mK⟩ := D.K.G.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  obtain ⟨v, a, k, j, hk, ⟨w, nw, hj⟩, ev⟩ := ParallelLoci.ParallelWeights.exists_frob_conj S ⟨_, mK⟩
  have le : D.K.G ≤ D.k.toSubgroup := K_le D
  have k1 : Y.x k = 1 := mem_of_mem_ramKer S.isLevel.stable (H := (x.comp (Subgroup.inclusion le)).ker)
    (by
      convert isClosed_iInter fun i => isClosed_iInter fun k => ((DensityLemmas.isResiduallyTrivialRep_mono sl.toIsResiduallyTrivialRep le).cont i k).isClosed_eq (.const ((1 : Mat n R) i k))
      ext g; simp only [Set.mem_iInter]; exact (Matrix.ext_iff (M := Y.x g.1) (N := 1)).symm) (fun g ⟨w, a, b⟩ => sl.unr w a _ ⟨b, le g.2⟩) hk
  have ec : cp Y (frob v.1) = cp Y (g ^ e) := by
    rw [ev]
    refine (charpoly_conj_of_atLim sl (le a.2) (le (mul_mem (mul_mem mK k.2) j.2))).trans ?_
    rw [cp, sl.mul _ (le (mul_mem mK k.2)) _ (le j.2), sl.mul _ (le mK) _ (le k.2), k1, sl.unr w nw j ⟨hj, le j.2⟩, Gal.orderMul_one, Gal.orderMul_one]
  rw [← tr, ← Polynomial.coeff_map]
  refine Polynomial.isIntegral_coeff_of_factors _ (by rw [((Matrix.charpoly_monic _).map φ).leadingCoeff]; exact isIntegral_one) (IsAlgClosed.splits _) (fun r z => .of_pow pos ?_) i
  have z := (sp ⟨_, le (frob v.1).2⟩ _).2 (ec ▸ (sp _ _).1 (map_pow ρ _ e ▸ spectrum.pow_mem_pow _ e ((sp ⟨g, m⟩ r).2 z)))
  have z : ((toMat Y.t (Y.x (frob v.1)) - 1).charpoly.map φ).IsRoot (r ^ e - 1) := by
    rw [← Matrix.charpoly_map, ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← RingHom.mapMatrix_apply, map_sub, map_one, spectrum.mem_iff, map_sub, map_one, sub_sub_sub_cancel_right]
    rwa [hρ] at z
  have mo := (toMat Y.t (Y.x (frob v.1)) - 1).charpoly_monic
  have dg : (toMat Y.t (Y.x (frob v.1)) - 1).charpoly.natDegree = n + 1 := by simp
  rw [← sub_add_cancel (r ^ e) 1]
  refine .add (.of_aeval_monic_of_isIntegral_coeff (mo.map φ) (by rw [mo.natDegree_map, dg]; omega) (z ▸ isIntegral_zero) fun i => ?_) isIntegral_one
  rw [Polynomial.coeff_map, tr]
  rcases lt_trichotomy i (n + 1) with l | l | l
  · exact H v ⟨i, l⟩
  · rw [l.trans dg.symm, mo.coeff_natDegree]; exact isIntegral_one
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (dg.trans_lt l)]; exact isIntegral_zero

end ArtinAllFields.EF.MC.ParallelDensity.PointIntegrality
