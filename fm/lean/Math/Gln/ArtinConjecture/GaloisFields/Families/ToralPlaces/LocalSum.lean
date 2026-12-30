import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilParameters.RestrictedKernelOpen
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.UnramifiedExtensions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.RestrictionOfSums
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Conclusion
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField Filter
open DworkFamily.St (Fld)
namespace ArtinGaloisProofs.PlacewiseTorality
open ArtinGalois.Fam (Base)
open LocalCorrespondence (lf WD)

abbrev wpl (K : Fld) [NumberField K] (v : ArtinSoluble.QPlace) : RamanujanSelberg.Pl K := (WeilDeligneTheory.ptP K inferInstance v.ideal v.isMaximal).v

def Good {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {x : LocalCorrespondence.LF} (U : WD x 1) : Prop :=
  (∀ u, LocalCorrespondence.LF.deg u = 0 → ‖ι (U.ρ u 0 0) - 1‖ < 1) ∧ ∀ u, ‖ι (U.ρ u 0 0) ^ 2 - 1‖ < 1

theorem one_mul_apply {x : LocalCorrespondence.LF} (U : WD x 1) (a b : x.W) : U.ρ (a * b) 0 0 = U.ρ a 0 0 * U.ρ b 0 0 := by
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_one]

theorem good_of {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {x : LocalCorrespondence.LF} (U : WD x 1) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    (h0 : ∀ u, LocalCorrespondence.LF.deg u = 0 → ‖ι (U.ρ u 0 0) - 1‖ < 1) (h : ‖ι (U.ρ Φ 0 0) ^ 2 - 1‖ < 1) : Good ι U := by
  refine ⟨h0, fun u => ?_⟩
  obtain ⟨i, n, di, rfl⟩ := ArtinSoluble.Z.Weil.decomp hΦ u
  let f : x.W →* ℂ_[p] :=
    { toFun := fun u => ι (U.ρ u 0 0) ^ 2, map_one' := by simp,
      map_mul' := fun a b => by rw [one_mul_apply, map_mul, mul_pow] }
  have a1 : ‖f i - 1‖ < 1 := lt_of_le_of_lt (ArtinSoluble.Z.Weil.norm_pow_sub (z := ι (U.ρ i 0 0)) (h0 i di) 2) (h0 i di)
  have a2 : ‖f (Φ ^ n) - 1‖ < 1 := by
    rw [map_zpow]; exact lt_of_le_of_lt (ArtinSoluble.Z.Weil.norm_zpow_sub h n) h
  show ‖f (i * Φ ^ n) - 1‖ < 1
  rw [map_mul, show f i * f (Φ ^ n) - 1 = f i * (f (Φ ^ n) - 1) + (f i - 1) by ring]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ a1)
  rwa [norm_mul, ArtinSoluble.Z.Weil.norm_eq a1, one_mul]

theorem sumAt {K : Fld} [NumberField K] {n : ℕ} {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (v : ArtinSoluble.QPlace)
    {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (τ : ArtinSoluble.GQ)
    (hτ : τ ∈ v.I ⊓ K.fixingSubgroup) :
    ∃ u : (lf (wpl K v)).W, LocalCorrespondence.LF.deg u = 0 ∧ ∀ (φ : RamanujanSelberg.G K n → ℂ) (π : ArtinSoluble.Z.Form), ArtinGalois.ZW.IsOf π φ →
      ∀ (U : Fin n → WD (lf (wpl K v)) 1) (V : WD (lf (wpl K v)) n), ArtinGalois.Aut.HasFiniteLocalParameter r (wpl K v) φ V → WD.IsSum U 0 V →
      (∀ j, Good ι (U j)) →
      ∀ (m : ℕ) (e : Fin n ≃ Fin m), ∃ γ : Fin m → ArtinSoluble.GQ → ℂ_[p],
        (π.IsSumAt ι v γ ∧ ∃ k, ∀ i, ∀ g ∈ v.I ⊓ π.G, γ i g ^ p ^ k = 1) ∧
        ∀ i, γ i τ = ι ((U (e.symm i)).ρ u 0 0) := by
  obtain ⟨W⟩ := ArtinSoluble.Z.Weil.nonempty K v
  obtain ⟨u, du, eu⟩ := W.inertia τ hτ
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (lf (wpl K v)).W, LocalCorrespondence.LF.deg Φ = -1 := ArtinSoluble.Z.Form.FC.exists_frob _
  refine ⟨u, du, ?_⟩
  rintro φ _ ⟨pos, cusp, odd, sph, kk, inf, rfl⟩ U V ⟨σ, hσ, hiso⟩ hsum hg m e
  obtain ⟨V', hV', hN, hdiag⟩ := ArtinSoluble.Z.Weil.exists_diagonal hsum
  choose c hc hc' using fun j => W.exists_char_pro ι (U j) hΦ (a := 2) two_pos ((hg j).2 Φ)
  refine ⟨fun i => c (e.symm i), ⟨⟨fun i => (hc (e.symm i)).1, V', W.i, e, ?_, W.isOver, hN, fun w g hwg => ?_⟩, ?_⟩,
    fun i => ?_⟩
  · exact ⟨ar, ε, r, σ, hL, hσ.2, ArtinSoluble.Z.Form.FC.iso_trans hiso hV'⟩
  · obtain rfl := W.eq_θ hwg
    refine ⟨(W.mem w).1, ?_⟩
    refine Matrix.ext fun (a b : Fin n) => ?_
    show ι (LocalCorrespondence.LF.nrm (0 : ℂ) w • V'.ρ w a b) =
      Matrix.diagonal (fun j : Fin n => c (e.symm (e j)) (W.θ w)) a b
    rw [show V'.ρ w a b = _ from congrFun₂ (hdiag w) a b]
    rcases eq_or_ne a b with rfl | hab
    · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, e.symm_apply_apply, (hc a).2 w]
      simp [LocalCorrespondence.LF.nrm]
    · simp [Matrix.diagonal_apply_ne _ hab]
  · obtain ⟨k, hk⟩ := (eventually_all.2 fun j => hc' j (hg j).1).exists
    exact ⟨k, fun i g hg' => hk (e.symm i) g hg'⟩
  · show c (e.symm i) τ = _
    rw [← eu]
    exact (hc (e.symm i)).2 u

theorem res_sum {x y : LocalCorrespondence.LF} {n : ℕ} (e : LocalCorrespondence.Ext x y) {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) :
    ∃ (U' : Fin n → WD y 1) (V' : WD y n), WD.IsRes e V V' ∧ WD.IsSum U' 0 V' ∧
      ∀ j u, (U' j).ρ u 0 0 = (U j).ρ (ArtinGaloisProofs.resChar.img e u) 0 0 := by
  obtain ⟨hn, J, top, hJ⟩ := h
  choose U' X' hN' hρ' using fun j => ArtinGaloisProofs.WeilGroupInducedCharacters.res_ex e (U j)
  obtain ⟨V', X, hN, hρ⟩ := ArtinGaloisProofs.WeilGroupInducedCharacters.res_ex e V
  have ev : ∀ j u, (U' j).ρ u 0 0 = (U j).ρ (ArtinGaloisProofs.resChar.img e u) 0 0 := fun j u => by
    have q := congrFun₂ (hρ' j u _ (ArtinGaloisProofs.resChar.img_spec e u)) 0 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one, mul_comm] at q
    refine mul_left_cancel₀ ?_ q
    intro h0
    have := (Matrix.isUnit_iff_isUnit_det _).1 (X' j).isUnit
    simp [h0] at this
  refine ⟨U', V', ⟨X, hN, hρ⟩, ⟨hn, fun j => X.val * J j, ?_, fun j => ⟨?_, fun u => ?_⟩⟩, ev⟩
  · simp only [Matrix.mulVecLin_mul, LinearMap.range_comp, ← Submodule.map_iSup, top, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (Matrix.mulVec_surjective_iff_isUnit.2 X.isUnit)
  · have z : ∀ {z : LocalCorrespondence.LF} (T : WD z 1), T.N = 0 := fun T => by
      ext a b
      have := Matrix.isNilpotent_trace_of_isNilpotent T.nil
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      simpa [Matrix.trace] using this
    rw [z (U' j), Matrix.mul_zero, ← Matrix.mul_assoc, hN, Matrix.mul_assoc, (hJ j).1, z (U j), Matrix.mul_zero,
      Matrix.mul_zero]
  · have hU : (U' j).ρ u = (U j).ρ (ArtinGaloisProofs.resChar.img e u) := by
      ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; exact ev j u
    rw [← Matrix.mul_assoc, hρ u _ (ArtinGaloisProofs.resChar.img_spec e u), Matrix.mul_assoc, (hJ j).2, hU]
    simp [LocalCorrespondence.LF.nrm, Matrix.mul_assoc]

theorem pu_wpl_eq_wpl {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') (v : ArtinSoluble.QPlace) :
    ArtinGaloisProofs.F8T_tower.pu h (wpl K' v) = wpl K v := by
  letI := ArtinGalois.alg h
  haveI : IsScalarTower (𝓞 K) (𝓞 K') DworkFamily.St.Zb := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  ext1
  exact Ideal.under_under _

theorem ext_ex {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') (v : ArtinSoluble.QPlace) :
    ∃ e : LocalCorrespondence.Ext (lf (wpl K v)) (lf (wpl K' v)), ArtinGalois.Fam.EOv h e := by
  have := ArtinGaloisProofs.F8T_tower.exists_over_ext h (wpl K' v)
  rw [pu_wpl_eq_wpl] at this
  exact this

theorem sumAtBC (hA : ArtinGalois.Fam.BaseChangeTowerProperties) {B : Base} {K K' : Fld} [NumberField K] [NumberField K'] [IsTotallyComplex K]
    {n : ℕ} (hn : 0 < n) (hR : ArtinGalois.Fam.Reach K K') (ι : ℂ →+* ℂ_[B.p]) (v : ArtinSoluble.QPlace)
    {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (τ : ArtinSoluble.GQ)
    (hτ : τ ∈ v.I ⊓ K'.fixingSubgroup) :
    ∃ u : (lf (wpl K v)).W, LocalCorrespondence.LF.deg u = 0 ∧ ∀ (φ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G K' n → ℂ) (π' : ArtinSoluble.Z.Form),
      ArtinGalois.Fam.IsCuspidalBaseChange₃ φ φ' → ArtinGalois.ZW.IsOf π' φ' → ArtinGalois.Fam.Toral (wpl K v) φ →
      ∀ (U : Fin n → WD (lf (wpl K v)) 1) (V : WD (lf (wpl K v)) n), ArtinGalois.Aut.HasFiniteLocalParameter r (wpl K v) φ V → WD.IsSum U 0 V →
      (∀ j, Good ι (U j)) →
      ∀ (m : ℕ) (e : Fin n ≃ Fin m), ∃ γ : Fin m → ArtinSoluble.GQ → ℂ_[B.p],
        (π'.IsSumAt ι v γ ∧ ∃ k, ∀ i, ∀ g ∈ v.I ⊓ π'.G, γ i g ^ B.p ^ k = 1) ∧
        ∀ i, γ i τ = ι ((U (e.symm i)).ρ u 0 0) := by
  have h : K ≤ K' := ArtinGaloisProofs.HeckePolysInterpolate.reach_le hR
  obtain ⟨ex, hex⟩ := ext_ex h v
  obtain ⟨u', du', H⟩ := sumAt (n := n) ι v hL τ hτ
  refine ⟨ArtinGaloisProofs.resChar.img ex u', ArtinGaloisProofs.resChar.deg0 ex (ArtinGaloisProofs.resChar.img_spec ex u') du', ?_⟩
  intro φ φ' π' hbc hof htor U V hV hsum hg m e
  obtain ⟨U', V', hres, hsum', ev⟩ := res_sum ex hsum
  have hov : ArtinGalois.Fam.PlaceLiesAbove (wpl K' v) (wpl K v) := ⟨v.ideal, v.isMaximal, rfl, rfl⟩
  have hV' := ((hA B K K' n hn hR φ φ' hbc).2.2.1 h _ _ hov htor).2 ar ε r hL ex V V' hex hV hres
  have hg' : ∀ j, Good ι (U' j) := fun j =>
    ⟨fun w dw => by rw [ev]; exact (hg j).1 _ (ArtinGaloisProofs.resChar.deg0 ex (ArtinGaloisProofs.resChar.img_spec ex w) dw),
      fun w => by rw [ev]; exact (hg j).2 _⟩
  obtain ⟨γ, hγ, hτγ⟩ := H φ' π' hof U' V' hV' hsum' hg' m e
  exact ⟨γ, hγ, fun i => by rw [hτγ i, ev]⟩

end ArtinGaloisProofs.PlacewiseTorality
