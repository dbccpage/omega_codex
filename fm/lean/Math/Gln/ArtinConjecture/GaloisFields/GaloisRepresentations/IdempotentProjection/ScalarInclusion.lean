import Gln.ArtinConjecture.GaloisFields.Statements.Germs.Projector
import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.MarkedPrimeProjector
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.IdempotentProjection.ProjectionFromBasis
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Family
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG
noncomputable section
namespace ArtinGaloisProofs.ProjectorPolynomial

theorem aeval_conj {n : ℕ} {A : Type} [CommRing A] (P : GL (Fin n) A) (M : Matrix (Fin n) (Fin n) A) (q : A[X]) :
    aeval (P.val * M * (P⁻¹).val) q = P.val * aeval M q * (P⁻¹).val := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, Units.conj_pow, ← Algebra.smul_def, ← Algebra.smul_def, Matrix.mul_smul,
      Matrix.smul_mul]

theorem map_aeval {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) (M : Matrix (Fin n) (Fin n) R)
    (q : R[X]) : (aeval M q).map h = aeval (M.map h) (q.map h) := by
  have hcomm : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp h =
      h.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := RingHom.ext fun a => by
    ext i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  exact map_aeval_eq_aeval_map hcomm q M

theorem aeval_diagonal {n : ℕ} {R : Type} [CommRing R] (d : Fin n → R) (q : R[X]) :
    aeval (Matrix.diagonal d) q = Matrix.diagonal fun i => q.eval (d i) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    ext i j
    simp only [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply, eval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, eval_add]
    split_ifs <;> simp
  | monomial k a h =>
    rw [pow_succ, ← mul_assoc, map_mul, h, aeval_X, Matrix.diagonal_mul_diagonal]
    simp only [eval_mul, eval_X]

theorem map_eq_of_res {T S : Type} [CommRing T] [IsLocalRing T] [CommRing S] (χ : T →+* S)
    (hχ : ∀ x ∈ IsLocalRing.maximalIdeal T, χ x = 0) {H P : T[X]}
    (h : H.map (IsLocalRing.residue T) = P.map (IsLocalRing.residue T)) : H.map χ = P.map χ := by
  ext i
  have := congrArg (fun F => F.coeff i) h
  simp only [coeff_map] at this ⊢
  rw [← sub_eq_zero, ← map_sub]
  apply hχ
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, this, sub_self]

variable (U : At)

def th : U.M.Y.O →+* OE U.S.E :=
  (Subring.inclusion (fun x hx => mem_coefficientRing_iff.2 ⟨U.hcS (mem_coefficientRing_iff.1 (show x ∈ OE U.c.Ep from hx)).1,
    (mem_coefficientRing_iff.1 (show x ∈ OE U.c.Ep from hx)).2⟩ : ArtinGalois.Fam.Oof U.B U.c.Ep ≤ OE U.S.E)).comp U.M.eO.toRingHom

theorem origin_scalarEmbedding (a : U.M.Y.O) : U.M.Y.origin (ArtinSoluble.Main.CrystallineBoundaryPoints.ofO U.M a) = a := by
  simp [ArtinSoluble.R.Family.origin, ArtinSoluble.Main.CrystallineBoundaryPoints.axis_ofO_eq_algebraMap]

theorem origin_local {x : U.M.Y.𝕋} (hx : x ∈ IsLocalRing.maximalIdeal U.M.Y.𝕋) :
    U.M.Y.origin x ∈ IsLocalRing.maximalIdeal U.M.Y.O := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  set t := ArtinSoluble.Main.CrystallineBoundaryPoints.ofO U.M (↑u⁻¹ : U.M.Y.O)
  have h1 : U.M.Y.origin (1 - x * t) = 0 := by
    rw [map_sub, map_one, map_mul, origin_scalarEmbedding, ← hu, Units.mul_inv, sub_self]
  have h2 : IsUnit (1 - x * t) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (Ideal.mul_mem_right t _ hx)
  have h3 := h2.map U.M.Y.origin
  rw [h1] at h3
  exact not_isUnit_zero h3

theorem th_local {y : U.M.Y.O} (hy : y ∈ IsLocalRing.maximalIdeal U.M.Y.O) :
    th U y ∈ IsLocalRing.maximalIdeal (OE U.S.E) := by
  rw [mem_lam]
  set z : OE U.c.Ep := ⟨((U.M.eO y : U.c.O) : Ql U.B.p), (U.M.eO y).2⟩ with hz
  have e : z ∈ IsLocalRing.maximalIdeal (OE U.c.Ep) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
    rintro ⟨u, hu⟩
    apply hy
    rw [← isUnit_map_iff U.M.eO y]
    refine IsUnit.of_mul_eq_one (⟨((u⁻¹ : (OE U.c.Ep)ˣ) : OE U.c.Ep).1,
      ((u⁻¹ : (OE U.c.Ep)ˣ) : OE U.c.Ep).2⟩ : U.c.O) ?_
    apply Subtype.ext
    have h1 := congrArg Subtype.val u.mul_inv
    rw [hu] at h1
    simpa [hz] using h1
  have h2 := mem_lam.1 e
  exact h2

theorem f_ofO (V : GermData U) {A : Type} [CommRing A] [Algebra U.S.E A] (π : (GermOf U V).O →ₐ[U.S.E] A)
    (f' : U.M.Y.𝕋 →+* A) (hf : f' = π.toRingHom.comp (V.j.comp (V.g.comp U.M.e.toRingHom))) (a : U.M.Y.O) :
    f' (ArtinSoluble.Main.CrystallineBoundaryPoints.ofO U.M a) = ArtinGaloisProofs.NewtonIdempotentProjection.io A (th U a) := by
  obtain ⟨x, -, hTG⟩ := V.toGerm
  subst hf
  show π.toRingHom (V.j (V.g (U.M.e (ArtinSoluble.Main.CrystallineBoundaryPoints.ofO U.M a)))) = _
  rw [ArtinSoluble.Main.CrystallineBoundaryPoints.e_ofO_eq_algebraMap, hTG.1, V.scal]
  have hC : ∀ s : U.S.E, π.toRingHom (MvPowerSeries.C s) = algebraMap U.S.E A s := fun s => by
    rw [← π.commutes s]
    congr 1
  rw [hC]
  rfl

open ArtinGaloisProofs.GermInertiaProjector in
theorem projB_at (V : GermData U) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A]
    (π : (GermOf U V).O →ₐ[U.S.E] A) (ρ : (ℕ → G) → GL (Fin U.B.p) A) (hρ : IsRhoOf U V π ρ)
    (hRed : ArtinGalois.JetResidueLattice.RedAt U ρ) (q : U.Δ.d11.gs) : ∃ Q : A[X],
    aeval (ρ fun n => (U.Q n).φ q).val Q * aeval (ρ fun n => (U.Q n).φ q).val Q =
      aeval (ρ fun n => (U.Q n).φ q).val Q ∧
    (ρ fun n => (U.Q n).τ q).val = 1 + (π ((GermOf U V).δ q) - 1) • aeval (ρ fun n => (U.Q n).φ q).val Q ∧
    ∃ E₁ : Matrix (Fin U.B.p) (Fin U.B.p) (OE U.S.E),
      (∀ x y, aeval (ρ fun n => (U.Q n).φ q).val Q x y - algebraMap U.S.E A ⟨(E₁ x y : Ql U.B.p), (E₁ x y).2.1⟩ ∈
        IsLocalRing.maximalIdeal A) ∧ Cong (IsLocalRing.maximalIdeal (OE U.S.E)) E₁ (eb U.B.p (OE U.S.E)) := by
  have := charZero_res U (A := A)
  obtain ⟨hR, hover, hτK, hφK⟩ := ArtinGaloisProofs.GermInertiaProjector.marks U q
  unfold IsRhoOf at hρ
  let f' : U.M.Y.𝕋 →+* A := π.toRingHom.comp (V.j.comp (V.g.comp U.M.e.toRingHom))
  let _ : Algebra U.M.Y.𝕋 A := f'.toAlgebra
  obtain ⟨ρY, hY, r, hmap, -, ⟨κ, _, πκ, jκ, hsurj, hinj, hcomm, -⟩, P, hP⟩ := hρ
  have hmap' : ρY.map f' = .of (r.res U.M.S.K_le_kF) := hmap
  have hcomm' : πκ.comp f' = jκ.comp U.M.Y.origin := hcomm
  obtain ⟨hpoly, hB2⟩ := U.hasRho.b ρY hY _ hR ⟨_, hτK⟩ ⟨_, hφK⟩ hover
  obtain ⟨i0, w0, τ0, Φ0, -, -, hblk, -⟩ := U.M.blocks (markedPrimeAt U q) hR hover
  obtain ⟨dp', dm', sp, sm, -⟩ := hblk
  have hb := U.B.hp
  have dp : (U.M.Y.Hplus (markedPrimeAt U q)).natDegree = U.B.b + 1 := by
    rwa [natDegree_map_eq_of_injective U.M.e.injective] at dp'
  have dm : (U.M.Y.Hminus (markedPrimeAt U q)).natDegree = U.B.b := by
    rwa [natDegree_map_eq_of_injective U.M.e.injective] at dm'
  have rpT : (U.M.Y.Hplus (markedPrimeAt U q)).map (IsLocalRing.residue _) =
      ((1 - C 1 * X) ^ (U.B.b + 1) : U.M.Y.𝕋[X]).map (IsLocalRing.residue _) :=
    map_residue_eq U.M.e fun i => by
      have h := sp i
      simp only [ArtinGalois.Fam.FamilyThroughAnchor.IsInMaximalIdeal] at h
      convert h using 4
      simp
  have rmT : (U.M.Y.Hminus (markedPrimeAt U q)).map (IsLocalRing.residue _) =
      ((1 - C (-1) * X) ^ U.B.b : U.M.Y.𝕋[X]).map (IsLocalRing.residue _) :=
    map_residue_eq U.M.e fun i => by
      have h := sm i
      simp only [ArtinGalois.Fam.FamilyThroughAnchor.IsInMaximalIdeal] at h
      convert h using 4
      simp
  have rp : (U.M.Y.Hplus (markedPrimeAt U q)).map (IsLocalRing.residue _) = (1 - C 1 * X) ^ (U.B.b + 1) := by
    rw [rpT]
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_X, map_one]
  have rm : (U.M.Y.Hminus (markedPrimeAt U q)).map (IsLocalRing.residue _) = (1 - C (-1) * X) ^ U.B.b := by
    rw [rmT]
    simp
  obtain ⟨a, b', hab⟩ := isCoprime_reverse (T := U.M.Y.𝕋) (p := U.B.p) Fact.out hb dp dm rp rm
  set Hp := U.M.Y.Hplus (markedPrimeAt U q) with hHp
  set Hm := U.M.Y.Hminus (markedPrimeAt U q) with hHm
  set eT := a * Hp.reverse with heT
  have hfe : Hp.reverse ∣ eT := dvd_mul_left _ _
  have hge : Hm.reverse ∣ 1 - eT := ⟨b', by rw [heT, ← hab]; ring⟩
  have hirr := irr_map U.M.Y ρY (U.hasRho.e ρY hY) f' πκ jκ hsurj hinj hcomm'
  have hτeq := (hB2 eT hfe hge).2 A f' (r.res U.M.S.K_le_kF) hmap' hirr
  have hδ : f' (U.M.Y.δ (markedPrimeAt U q)) = π ((GermOf U V).δ q) := by
    have h := V.diamondCondition q (systemPlaceAt U q) (fun n => rfl)
    exact congrArg (⇑π) h
  have hτkF : ArtinSoluble.ofSeq U.B.p (fun n => (U.Q n).τ q) ∈ U.M.S.kF := U.M.S.K_le_kF hτK
  have hφkF : ArtinSoluble.ofSeq U.B.p (fun n => (U.Q n).φ q) ∈ U.M.S.kF := U.M.S.K_le_kF hφK
  set Mz := r ⟨_, hφkF⟩ with hMz
  have hφ := hP _ hφkF
  have hτ := hP _ hτkF
  rw [of_natCast_eq_reindexZMod] at hφ hτ
  have hτ' : rd U.B.p A (r ⟨_, hτkF⟩) = 1 + (π ((GermOf U V).δ q) - 1) • aeval (rd U.B.p A Mz) (eT.map f') := by
    have h1 : r ⟨_, hτkF⟩ = 1 + (π ((GermOf U V).δ q) - 1) • aeval Mz (eT.map f') := by
      rw [← hδ]; exact hτeq
    rw [h1, map_add, map_one, map_smul,
      show rd U.B.p A (aeval Mz (eT.map f')) = aeval (rd U.B.p A Mz) (eT.map f') from
        (aeval_algHom_apply (rd U.B.p A).toAlgHom Mz _).symm]
  rw [hτ'] at hτ
  have hprod : Hp.map f' * Hm.map f' = (rd U.B.p A Mz).charpolyRev := by
    have h1 := congrArg (fun d : ArtinSoluble.Det U.M.S.GK (ZMod U.B.p) A => d.poly ⟨_, hφK⟩) hmap'
    simp only [ArtinSoluble.Det.map_poly, ArtinSoluble.Det.of_poly] at h1
    rw [← Polynomial.map_mul, ← hpoly, h1, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, rd,
      Matrix.reindexAlgEquiv_apply, Matrix.charpoly_reindex]
    rfl
  have hfg : (rd U.B.p A Mz).charpoly = Hp.reverse.map f' * Hm.reverse.map f' := by
    rw [charpoly_eq hb _ (natDegree_map_le.trans dp.le) (natDegree_map_le.trans dm.le) hprod,
      reverse_map_of f' dp, reverse_map_of f' dm]
  have hunit : IsUnit (Hm.coeff 0) := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
    rw [← coeff_map, rm]; simp [coeff_zero_eq_eval_zero])
  have hdeg : ((Hm.reverse.map f').map (IsLocalRing.residue A)).natDegree = U.B.b := by
    rw [Polynomial.map_map, reverse_map_of _ dm]
    exact natDegree_reflect_of_unit (natDegree_map_le.trans dm.le) (by rw [coeff_map]; exact hunit.map _)
  have hc : IsCoprime (Hp.reverse.map f') (Hm.reverse.map f') :=
    (show IsCoprime Hp.reverse Hm.reverse from ⟨a, b', hab⟩).map (Polynomial.mapRingHom f')
  obtain ⟨hid, -, -⟩ := conj_aeval hb (rd U.B.p A Mz) hfg hc (Polynomial.map_dvd f' hfe)
    (by simpa using Polynomial.map_dvd f' hge) hdeg
  set Mφ := rd U.B.p A Mz with hMφ
  set Q := eT.map f' with hQ
  have hN : aeval (ρ fun n => (U.Q n).φ q).val Q = P.val * aeval Mφ Q * (P⁻¹).val := by rw [hφ, aeval_conj]
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [hN]
    calc P.val * aeval Mφ Q * (P⁻¹).val * (P.val * aeval Mφ Q * (P⁻¹).val)
        = P.val * (aeval Mφ Q * ((P⁻¹).val * P.val) * aeval Mφ Q) * (P⁻¹).val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Units.inv_mul, Matrix.mul_one, hid]
  · rw [hτ, hN, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Units.mul_inv, Matrix.mul_smul, Matrix.smul_mul]
  set ψ := (th U).comp U.M.Y.origin with hψ
  have hkerκ : ∀ z, πκ z = 0 → z ∈ IsLocalRing.maximalIdeal A := by
    intro z hz
    have hk : RingHom.ker πκ = IsLocalRing.maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective πκ hsurj)
    rw [← hk]; exact hz
  have hstar : ∀ t, f' t - ArtinGaloisProofs.NewtonIdempotentProjection.io A (ψ t) ∈ IsLocalRing.maximalIdeal A := by
    intro t
    apply hkerκ
    have h1 : f' t - ArtinGaloisProofs.NewtonIdempotentProjection.io A (ψ t) = f' (t - ArtinSoluble.Main.CrystallineBoundaryPoints.ofO U.M (U.M.Y.origin t)) := by
      rw [map_sub, f_ofO U V π f' rfl]
      rfl
    rw [h1, ← RingHom.comp_apply πκ f', hcomm', RingHom.comp_apply, map_sub, origin_scalarEmbedding, sub_self, map_zero]
  obtain ⟨hφGU, hχ⟩ := ArtinGaloisProofs.NewtonIdempotentProjection.projPhi U q
  have hev := hRed _ hφGU 1
  have hF : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (U.Q n).φ q ∈ Gal U.S.F :=
    hφGU.mono fun n hn => (ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.1 hn).1
  have hns : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (U.Q n).φ q U.S.s ≠ U.S.s := by
    rw [Ultrafilter.eventually_not]
    intro h
    unfold ultralimitQuadraticCharacter at hχ
    rw [if_pos h] at hχ
    exact absurd hχ (by decide)
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev.and (hF.and hns)).exists
  choose M₀' hM₀1 hM₀2 using hn1
  set M₀ : Matrix (Fin U.B.p) (Fin U.B.p) (OE U.S.E) := M₀' with hM₀
  have hr0 := U.hAt.l0.red ((U.Q n).φ q) hn2
  have hchi : chi U.S.s ((U.Q n).φ q) = -1 := by unfold chi; rw [if_neg hn3]
  rw [hchi] at hr0
  have hM₀c : ∀ x y, M₀ x y - sg U.B.p (OE U.S.E) (-1) x y ∈ IsLocalRing.maximalIdeal (OE U.S.E) := by
    intro x y
    have h1 : M₀ x y - (U.r₀ ((U.Q n).φ q)).val x y ∈ IsLocalRing.maximalIdeal (OE U.S.E) := by
      have := hM₀1 x y
      rw [pow_one] at this
      exact (Ideal.span_singleton_le_iff_mem _).2 (mem_lam.2 norm_natCast_coefficientRing_lt_one) this
    have h2 := hr0 x y
    rw [jac_eq] at h2
    have := add_mem h1 h2
    rwa [sub_add_sub_cancel] at this
  set res := IsLocalRing.residue A with hres
  set ιr := res.comp (ArtinGaloisProofs.NewtonIdempotentProjection.ioH (E := U.S.E) A) with hιr
  have hρφ : (ρ fun n => (U.Q n).φ q).val.map res = M₀.map ιr := by
    ext x y
    simp only [Matrix.map_apply, hιr, RingHom.comp_apply]
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hM₀2 x y
  have hQres : Q.map res = (eT.map ψ).map ιr := by
    rw [hQ, Polynomial.map_map, Polynomial.map_map]
    refine congrArg (fun h => eT.map h) (RingHom.ext fun t => ?_)
    simp only [RingHom.comp_apply, hιr]
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hstar t
  set E₁ := aeval M₀ (eT.map ψ) with hE₁def
  refine ⟨E₁, fun x y => ?_, ?_⟩
  · have h := congrArg (fun Z => Z x y) (show (aeval (ρ fun n => (U.Q n).φ q).val Q).map res = E₁.map ιr by
      rw [map_aeval, map_aeval, hρφ, hQres])
    simp only [Matrix.map_apply, hιr, RingHom.comp_apply] at h
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, h, sub_eq_zero]
    rfl
  set ro := IsLocalRing.residue (OE U.S.E) with hro
  set χ := ro.comp ψ with hχdef
  have hχm : ∀ x ∈ IsLocalRing.maximalIdeal U.M.Y.𝕋, χ x = 0 := fun x hx => by
    show ro (th U (U.M.Y.origin x)) = 0
    rw [hro, IsLocalRing.residue_eq_zero_iff]
    exact th_local U (origin_local U hx)
  have hM₀r : M₀.map ro = Matrix.diagonal (fun i : Fin U.B.p =>
      if i.val ≤ U.B.p / 2 then (1 : IsLocalRing.ResidueField (OE U.S.E)) else -1) := by
    ext x y
    rw [Matrix.map_apply]
    have e1 : ro (M₀ x y) = ro (sg U.B.p (OE U.S.E) (-1) x y) := by
      rw [← sub_eq_zero, ← map_sub, hro, IsLocalRing.residue_eq_zero_iff]; exact hM₀c x y
    rw [e1]
    simp only [sg, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hHp1 : (Hp.reverse.map χ).eval 1 = 0 := by
    rw [reverse_map_of χ dp, map_eq_of_res χ hχm rpT, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, reflect_one_sub_pow]
    simp
  have hHm1 : U.B.b ≠ 0 → (Hm.reverse.map χ).eval (-1) = 0 := by
    intro hb0
    rw [reverse_map_of χ dm, map_eq_of_res χ hχm rmT, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, reflect_one_sub_pow]
    simp [hb0]
  have hev1 : (eT.map χ).eval 1 = 0 := by
    rw [heT, Polynomial.map_mul, eval_mul, hHp1, mul_zero]
  have hevm : U.B.b ≠ 0 → (eT.map χ).eval (-1) = 1 := by
    intro hb0
    have e : eT = 1 - Hm.reverse * b' := by rw [heT, ← hab]; ring
    rw [e, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, eval_sub, eval_one, eval_mul, hHm1 hb0,
      zero_mul, sub_zero]
  have hE : E₁.map ro = (eb U.B.p (OE U.S.E)).map ro := by
    rw [hE₁def, map_aeval, hM₀r, Polynomial.map_map, aeval_diagonal, ArtinGaloisProofs.NewtonIdempotentProjection.idempotentMatrix_map]
    unfold eb
    congr 1
    funext i
    by_cases h : i.val ≤ U.B.p / 2
    · simp only [h, if_true]; exact hev1
    · simp only [h, if_false]
      exact hevm (by have := i.isLt; omega)
  intro x y
  have := congrArg (fun Z => Z x y) hE
  simp only [Matrix.map_apply] at this
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, this, sub_self]

end ArtinGaloisProofs.ProjectorPolynomial
