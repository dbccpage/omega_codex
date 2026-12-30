import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.TrivialMonodromy
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8T_tower
open ArtinGalois.Fam
open DworkFamily.St (Fld Gal AbsGaloisRat Qb)
open LocalCorrespondence (lf WD)

theorem res_iso {x y : LocalCorrespondence.LF} {n : ℕ} {e : LocalCorrespondence.Ext x y} {V : WD x n} {U U' : WD y n} (h : WD.IsRes e V U)
    (h' : WD.Iso U U') : WD.IsRes e V U' := by
  obtain ⟨X, hN, hr⟩ := h
  obtain ⟨Y, hN', hr'⟩ := h'
  refine ⟨Y * X, ?_, fun w' w hw => ?_⟩
  · rw [Units.val_mul, ← mul_assoc, hN', mul_assoc, hN, mul_assoc]
  · rw [Units.val_mul, ← mul_assoc, hr', mul_assoc, hr w' w hw, mul_assoc]

theorem sum_n {x : LocalCorrespondence.LF} {n : ℕ} {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) : V.N = 0 := by
  obtain ⟨-, j, ht, hc⟩ := h
  have h0 := cols_mul V.N j (fun _ => 0) fun i => by rw [(hc i).1, n_one]; simp
  rw [Matrix.diagonal_zero, mul_zero] at h0
  exact (cols_unit ht).mul_left_eq_zero.1 h0

variable {K A C : Fld} [NumberField K] [NumberField A] [NumberField C] {n : ℕ}

theorem step_gal {l : ℕ} (hc : ArtinGalois.Data.CycExt l A C) : letI := alg hc.1
    FiniteDimensional A C ∧ IsGalois A C ∧ Module.finrank A C = l := by
  obtain ⟨h, fd, hdeg, hinv, σ, hσ, hgen⟩ := hc
  letI := alg h
  let E : IntermediateField A Qb := IntermediateField.extendScalars h
  haveI : FiniteDimensional ℚ E := fd
  haveI : FiniteDimensional A E := Module.Finite.of_restrictScalars_finite ℚ A E
  haveI : Normal A E := IntermediateField.normal_iff_forall_map_le'.2 fun g x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact hinv (g.restrictScalars ℚ) (fun a => g.commutes ⟨a.1, a.2⟩) y hy
  haveI : IsGalois A E := ⟨⟩
  let i : E ≃ₐ[A] C :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨Module.Finite.equiv i.toLinearEquiv, IsGalois.of_algEquiv i, ?_⟩
  rw [← i.toLinearEquiv.finrank_eq]
  refine Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := A)) ?_
  rw [Module.finrank_mul_finrank ℚ A E, mul_comm]
  exact hdeg

def T3 (h : K ≤ C) (φ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G C n → ℂ) : Prop :=
  ∀ (v : RamanujanSelberg.Pl K) (w : RamanujanSelberg.Pl C), v = pu h w → Toral v φ → Toral w φ' ∧ ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r →
    ∀ e : LocalCorrespondence.Ext (lf v) (lf w), EOv h e → ∀ V V2, ArtinGalois.Aut.HasFiniteLocalParameter r v φ V → ArtinGalois.Aut.HasFiniteLocalParameter r w φ' V2 → WD.IsRes e V V2

theorem t3_refl (hs : StrongMultiplicityOneHypothesis) (hn : 0 < n) {φ φ' : RamanujanSelberg.G K n → ℂ} (hb : IsCuspidalBaseChange₃ φ φ') : T3 le_rfl φ φ' := by
  intro v w hv hT
  rw [(placeUnder_refl_and_residueDegree_refl w).1] at hv
  subst hv
  obtain ⟨hc, hc'⟩ := cu_and_cu_of_baseChange hb
  have hsae := sameSatakeAE_of_baseChange hb
  have hback : ∀ {r} {V : WD (lf v) n}, ArtinGalois.Aut.HasFiniteLocalParameter r v φ' V → ArtinGalois.Aut.HasFiniteLocalParameter r v φ V := fun hV =>
    localParameter_of_sameSatakeAE (hsae.mono fun w hw a => (hw a).symm) hc.2 hV
  refine ⟨fun ar ε r hL V hV => hT ar ε r hL V (hback hV), fun ar ε r hL e he V V2 hV hV2 => ?_⟩
  obtain ⟨U, hU⟩ := hT ar ε r hL V hV
  have hf : (e.f : (lf v).K → (lf v).K) = fun c => c :=
    ArtinGaloisProofs.e_deg.eq_on e.cont continuous_id fun a => (he a).trans rfl
  exact res_iso (res_self hL.1 (congrFun hf) (sum_n hU))
    (((hs K n φ hn hc).1 ar ε r hL v).2.1 V V2 hV (hback hV2))

theorem t3_step (hI : AutomorphicInputs) (hn : 0 < n) {l : ℕ} (hl : l.Prime) (hc : ArtinGalois.Data.CycExt l A C)
    {φ1 : RamanujanSelberg.G A n → ℂ} {φ2 : RamanujanSelberg.G C n → ℂ} (hb : IsCuspidalBaseChange₃ φ1 φ2) : T3 hc.1 φ1 φ2 := by
  intro v w hv hT
  subst hv
  obtain ⟨hc1, hc2⟩ := cu_and_cu_of_baseChange hb
  obtain ⟨hfd, hgal, hdeg⟩ := step_gal hc
  have hW : letI := alg hc.1
      ArtinGalois.Aut.WeakBC (mkF hn φ1 hb.1) ⟨1, fun _ => mkF hn φ2 hb.2.1, fun _ => 0⟩ := by
    refine ⟨hc1.2, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, mkF], ?_⟩
    filter_upwards [eventually_satake_pow_of_baseChange hc.1 hb] with w hw a ha
    exact ⟨fun _ => a.map (· ^ dg hc.1 w), fun _ => hw a ha, by simp [dg]⟩
  have hTF : IsToralAt (pu hc.1 w) φ1 := hI.tor A n φ1 (pu hc.1 w) hc1 hT
  refine ⟨?_, fun ar ε r hL e he V V2 hV hV2 => ?_⟩
  · obtain ⟨e, he⟩ := exists_over_ext hc.1 w
    have key := (hI.l3a A C hc.1 n hn φ1 φ2 hb.1 hb.2.1 hfd hgal (hdeg.symm ▸ hl) hW w e he).1
    intro ar ε r hL V hV
    obtain ⟨U, hU, -⟩ := (key.1 hTF).1 ar ε r hL V hV
    exact ⟨U, hU⟩
  · have key := hI.l3a A C hc.1 n hn φ1 φ2 hb.1 hb.2.1 hfd hgal (hdeg.symm ▸ hl) hW w e he
    obtain ⟨U1, hU1, -⟩ := hTF ar ε r hL V hV
    obtain ⟨U2, hU2, -⟩ := (key.1.1 hTF).1 ar ε r hL V2 hV2
    obtain ⟨σ, hσ⟩ := key.2 hTF ar ε r hL V V2 hV hV2 U1 U2 hU1 hU2
    exact res_of_sum hU1 hU2 σ hσ

theorem t3_trans (hs : StrongMultiplicityOneHypothesis) (hn : 0 < n) (h : K ≤ A) (h' : A ≤ C) {φ : RamanujanSelberg.G K n → ℂ} {φ1 : RamanujanSelberg.G A n → ℂ}
    {φ2 : RamanujanSelberg.G C n → ℂ} (hc1 : IsAlmostSphericalCuspForm φ1) (H1 : T3 h φ φ1) (H2 : T3 h' φ1 φ2) : T3 (h.trans h') φ φ2 := by
  intro v w hv hT
  have hv' : v = pu h (pu h' w) := hv.trans (pu_pu_and_dg_mul_dg h h' w).1.symm
  obtain ⟨hT1, H1'⟩ := H1 v _ hv' hT
  obtain ⟨hT2, H2'⟩ := H2 _ w rfl hT1
  refine ⟨hT2, fun ar ε r hL e he V V2 hV hV2 => ?_⟩
  obtain ⟨e2, he2⟩ := exists_over_ext h' w
  obtain ⟨e1, he1, hbb⟩ := ext_cut h h' e he hv' e2 he2
  obtain ⟨V1, hV1⟩ := ((hs A n φ1 hn hc1).1 ar ε r hL (pu h' w)).1
  exact res_comp hbb (exists_weilImage_placeUnder hL.1 h' w e2) (H1' ar ε r hL e1 he1 V V1 hV hV1) (H2' ar ε r hL e2 he2 V1 V2 hV1 hV2)

def IsExactBaseChange₃ (h : K ≤ C) (φ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G C n → ℂ) : Prop :=
  (∀ w' w f a, LiesOverWithResidueDegree w' w f → SatAt w φ a → SatAt w' φ' (a.map (· ^ f))) ∧
  (∀ (e' : C →+* ℂ) P, HasEmbeddingParameter (rs h e') φ P ↔ HasEmbeddingParameter e' φ' P) ∧ T3 h φ φ'

theorem ex_tower (hI : AutomorphicInputs) [IsTotallyComplex K] (hn : 0 < n) {C : Fld} (ht : PrimeDegreeTower K C) (φ : RamanujanSelberg.G K n → ℂ) :
    ∀ [NumberField C], ∀ φ' : RamanujanSelberg.G C n → ℂ, IsCuspidalBaseChange₃ φ φ' → IsExactBaseChange₃ ht.le φ φ' := by
  induction ht with
  | refl =>
    intro _ φ' hb
    have hsae := sameSatakeAE_of_baseChange hb
    refine ⟨fun w' w f a ho ha => ?_, fun e' P => ?_, t3_refl hI.smo hn hb⟩
    · obtain ⟨rfl, rfl⟩ := ovDeg_eq le_rfl ho
      rw [(placeUnder_refl_and_residueDegree_refl w').1] at ha
      rw [(placeUnder_refl_and_residueDegree_refl w').2]
      simpa using (satakeAt_iff_of_sameSatakeAE hsae w' a).1 ha
    · exact embeddingParameter_iff_of_sameSatakeAE hsae e' P
  | @tail A C hA hs ih =>
    intro _ φ' hb
    haveI := numberField_of hA.fd
    obtain ⟨l, hl, hc⟩ := hs
    haveI := isTotallyComplex_of_le₉ hA.le
    obtain ⟨φ1, hb1, hb2⟩ := exists_baseChange_factorization hI.iso hI.js hl hA hc hn hb
    obtain ⟨i1, i2, i3⟩ := ih φ1 hb1
    obtain ⟨σ, η, h1, h2, h3⟩ := step_data hl hc
    obtain ⟨j1, j2⟩ := (hI.loc A C hc.1 l σ η hl hc h1 h2 h3 n).1 φ1 φ' hb2
    refine ⟨fun w' w f a ho ha => ?_, fun e' P => ?_, ?_⟩
    · obtain ⟨rfl, rfl⟩ := ovDeg_eq (hA.le.trans hc.1) ho
      rw [← (pu_pu_and_dg_mul_dg hA.le hc.1 w').1] at ha
      have h12 := j1 w' _ _ _ (liesOverWithResidueDegree_pu hc.1 w') (i1 _ _ _ a (liesOverWithResidueDegree_pu hA.le (pu hc.1 w')) ha)
      rw [Multiset.map_map] at h12
      rw [← (pu_pu_and_dg_mul_dg hA.le hc.1 w').2]
      simpa [Function.comp_def, pow_mul] using h12
    · exact (i2 (rs hc.1 e') P).trans (j2 e' P)
    · exact t3_trans hI.smo hn hA.le hc.1 (cu_and_cu_of_baseChange hb1).2 i3 (t3_step hI hn hl hc hb2)

end ArtinGaloisProofs.F8T_tower
end
