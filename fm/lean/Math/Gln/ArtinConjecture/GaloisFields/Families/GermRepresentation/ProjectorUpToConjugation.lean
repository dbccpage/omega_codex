import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.ProjectorAlgebra
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG
noncomputable section
namespace ArtinGaloisProofs.GermInertiaProjector

def systemPlaceAt (U : At) (q : U.Δ.d11.gs) (n : ℕ) : ArtinSoluble.QPlace := ⟨(U.Q n).P q, ((U.auxDataAdmissible n).max q).1⟩

def markedPrimeAt (U : At) (q : U.Δ.d11.gs) : ArtinSoluble.Marked U.B.p :=
  ⟨ArtinSoluble.Place.ofSeq U.B.p (systemPlaceAt U q), ArtinSoluble.ofSeq U.B.p fun n => (U.Q n).τ q, ArtinSoluble.ofSeq U.B.p fun n => (U.Q n).φ q⟩

def Marks (U : At) : Prop := ∀ q : U.Δ.d11.gs, (markedPrimeAt U q).w ∈ U.M.S.R ∧ (markedPrimeAt U q).IsOver U.M.S.K ∧
  (markedPrimeAt U q).τ ∈ U.M.S.K ∧ (markedPrimeAt U q).φ ∈ U.M.S.K

def rd (p : ℕ) [NeZero p] (A : Type) [CommRing A] : Matrix (ZMod p) (ZMod p) A ≃ₐ[A] Matrix (Fin p) (Fin p) A :=
  Matrix.reindexAlgEquiv A A (ZMod.finEquiv p).toEquiv.symm

theorem of_natCast_eq_reindexZMod {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (N : Matrix (ZMod p) (ZMod p) A) :
    Matrix.of (fun a b : Fin p => N (a : ℕ) (b : ℕ)) = rd p A N := by
  ext a b
  have key : ∀ i : Fin p, ZMod.finEquiv p i = ((i : ℕ) : ZMod p) := fun i => by
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
    exact (Fin.cast_val_eq_self i).symm
  simp [rd, key]

theorem charZero_res (U : At) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A] :
    CharZero (IsLocalRing.ResidueField A) :=
  charZero_of_injective_algebraMap (R := U.S.E) (algebraMap U.S.E (IsLocalRing.ResidueField A)).injective

theorem irr_map {p : ℕ} [Fact p.Prime] {D : ArtinSoluble.R.Setting p} (Y : ArtinSoluble.R.Family D) (ρ : ArtinSoluble.Det D.GK (ZMod p) Y.𝕋)
    (hE : ArtinSoluble.R.IrreducibleAndUniqueUpToConjugacy Y ρ) {A : Type} [CommRing A] [IsLocalRing A] (f : Y.𝕋 →+* A) {κ : Type} [Field κ]
    (πκ : A →+* κ) (jκ : Y.O →+* κ) (hs : Function.Surjective πκ) (hi : Function.Injective jκ)
    (hc : πκ.comp f = jκ.comp Y.origin) : (ρ.map f).Irreducible := by
  intro 𝔪 h𝔪
  obtain ⟨e, -, hdet⟩ := hE.irreducible_seed
  refine ⟨e, fun _ => Subgroup.mem_top _, ?_⟩
  have hg : (ρ.map f).gram e = (ρ.gram e).map f := by
    ext i k; simp [ArtinSoluble.Det.gram, ArtinSoluble.Det.trace, Polynomial.coeff_map]
  rw [hg, show ((ρ.gram e).map f).det = f (ρ.gram e).det from (RingHom.map_det f _).symm,
    IsLocalRing.eq_maximalIdeal h𝔪]
  intro hm
  have hk : RingHom.ker πκ = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective πκ hs)
  have h1 : πκ (f ((ρ.gram e).det)) = 0 := by rw [← RingHom.mem_ker, hk]; exact hm
  have h2 : jκ (Y.origin ((ρ.gram e).det)) = 0 := by rw [← RingHom.comp_apply, ← hc, RingHom.comp_apply, h1]
  exact hdet (RingHom.mem_ker.2 (hi (by rw [h2, map_zero])))

theorem main (U : At) (hU : Marks U) (V : GermData U) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A]
    (π : (GermOf U V).O →ₐ[U.S.E] A) (ρ : (ℕ → G) → GL (Fin U.B.p) A) (hρ : IsRhoOf U V π ρ) :
    ArtinGalois.InertiaProjectorUpToConjugation.InertiaProjectorFormConjugate U V π ρ := by
  intro q
  have := charZero_res U (A := A)
  obtain ⟨hR, hover, hτK, hφK⟩ := hU q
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
  have rp : (U.M.Y.Hplus (markedPrimeAt U q)).map (IsLocalRing.residue _) = (1 - C 1 * X) ^ (U.B.b + 1) := by
    rw [map_residue_eq U.M.e (P := (1 - C 1 * X) ^ (U.B.b + 1)) fun i => ?_]
    · simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_X, map_one]
    · have h := sp i
      simp only [ArtinGalois.Fam.FamilyThroughAnchor.IsInMaximalIdeal] at h
      convert h using 4
      simp
  have rm : (U.M.Y.Hminus (markedPrimeAt U q)).map (IsLocalRing.residue _) = (1 - C (-1) * X) ^ U.B.b := by
    rw [map_residue_eq U.M.e (P := (1 - C (-1) * X) ^ U.B.b) fun i => ?_]
    · simp
    · have h := sm i
      simp only [ArtinGalois.Fam.FamilyThroughAnchor.IsInMaximalIdeal] at h
      convert h using 4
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
  exact fin_alg hb (rd U.B.p A Mz) _ P _ _ hφ hτ hfg ((show IsCoprime Hp.reverse Hm.reverse from ⟨a, b', hab⟩).map (Polynomial.mapRingHom f'))
    (Polynomial.map_dvd f' hfe) (by simpa using Polynomial.map_dvd f' hge) hdeg

end ArtinGaloisProofs.GermInertiaProjector
