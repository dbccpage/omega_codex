import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.UnipotentTameInertia
section
open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts)
open PolarisedDeformation.mk1 (cs aM)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.H.y
open g j
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma rs_wE_eq_residue {w : G → (Ol l)ˣ} {g : G} (h : ((w g : Ol l) : Ql l) ∈ E) :
    rs E (Q.wE w E g) = residue (Ol l) (w g : Ol l) := by
  rw [Q.wE, dif_pos h]
  exact congrArg (residue (Ol l)) (Subtype.ext rfl)

lemma residue_twistedCyclotomic {w : G → (Ol l)ˣ} {g : G} (h : ((w g : Ol l) : Ql l) ∈ E) : rs E (Q.eO w E g) = Q.eK w g := by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  rw [Q.eO, Q.eK, map_mul, rs_wE_eq_residue h, residue_cyclotomic_eq_map (ZMod.castHom (dvd_refl l) (kl l)) g, G.ek, ZMod.castHom_apply, ZMod.natCast_val]

lemma twistedCyclotomic_of_eq_one {w : G → (Ol l)ˣ} {g : G} (h : w g = 1) : Q.eO w E g = integralCyclotomicChar E g := by
  have : Q.wE w E g = 1 := by
    unfold Q.wE
    split_ifs with c
    · exact Subtype.ext (by simp [h])
    · rfl
  rw [Q.eO, this, mul_one]

lemma teichmullerCharacter_local {w : G → (Ol l)ˣ} {F : Fld} {P : Ideal Zb} (h : Q.IsPrimeToLOrderCharacter (Gal F) w) : Q.IsPrimeToLOrderCharacter (loc F P) w := by
  obtain ⟨⟨a, N, b, c⟩, d⟩ := h
  exact ⟨⟨a.mono inf_le_right, N, b, fun g hg => c g ⟨hg.1.2, hg.2⟩⟩, d.imp fun m h => ⟨h.1, fun g hg => h.2 g hg.2⟩⟩

lemma det_eq {w : G → (Ol l)ˣ} {F : Fld} {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} (h : IsHom (Gal F) r) (d : Q.Det w E (Gal F) r) {g : G}
    (hg : g ∈ Gal F) : (r g).val.det = algebraMap _ A.R (Q.eO w E g⁻¹) := by
  have a := d g⁻¹ (inv_mem hg)
  have b : (r g⁻¹).val.det * (r g).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, ← h _ (inv_mem hg) _ hg, inv_mul_cancel, hom_one h]
    simp
  calc (r g).val.det = (algebraMap _ A.R (Q.eO w E g⁻¹) * (r g⁻¹).val.det) * (r g).val.det := by rw [a, one_mul]
    _ = _ := by rw [mul_assoc, b, mul_one]

lemma fw0 {w : G → (Ol l)ˣ} {F : Fld} (tr : TR F) (t : Q.IsPrimeToLOrderCharacter (Gal F) w) (ev : ∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) :
    ∃ F₀ : Fld, SolStep F F₀ ∧ TR F₀ ∧ ∀ g, g ∈ Gal F₀ ↔ g ∈ Gal F ∧ w g = 1 := by
  obtain ⟨hw, N, fN, hN⟩ := t.fz
  have fF := tr.1
  let wK : Gal F →* (Ol l)ˣ := MonoidHom.mk' (fun g => w g) fun a b => hw a a.2 b b.2
  let H : Subgroup G := wK.ker.map (Gal F).subtype
  have mH : ∀ g, g ∈ H ↔ g ∈ Gal F ∧ w g = 1 := fun g => ⟨by
    rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩, fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩⟩
  have fS := fd_sup fF fN
  obtain ⟨F₀, f0, e0⟩ := SLTwoPerfect.fix (L := F ⊔ N) H fun g hg => by
    have := mem_Gal_sup.1 hg
    exact (mH g).2 ⟨this.1, hN g ⟨this.1, this.2⟩⟩
  have m0 : ∀ g, g ∈ Gal F₀ ↔ g ∈ Gal F ∧ w g = 1 := fun g => by rw [e0, mH]
  have HF : Gal F₀ ≤ Gal F := fun g hg => ((m0 g).1 hg).1
  have ek : (Gal F₀).subgroupOf (Gal F) = wK.ker := by
    ext x; rw [Subgroup.mem_subgroupOf, m0]; exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  have com : ∀ x y : Gal F, ⁅x, y⁆ ∈ wK.ker := fun x y => by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  have nm : ((Gal F₀).subgroupOf (Gal F)).Normal := ek ▸ wK.normal_ker
  have key : derivedSeries (Gal F) 1 ≤ (Gal F₀).subgroupOf (Gal F) := by
    rw [ek, derivedSeries_succ]
    exact Subgroup.commutator_le.2 fun a _ b _ => com a b
  exact ⟨F₀, ⟨SLTwoPerfect.gal_le HF, f0, nm, SLTwoPerfect.sol_of _ key⟩, SLTwoPerfect.tr_of f0 fun c cc => (m0 c).2
      ⟨SLTwoPerfect.cc_mem tr cc, ev c (SLTwoPerfect.cc_mem tr cc) cc⟩, m0⟩

lemma exists_finite_coefficientField_character {w : G → (Ol l)ˣ} {H : Subgroup G} (t : Q.IsPrimeToLOrderCharacter H w) :
    ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ Q.InE w E H := by
  obtain ⟨m, hm, h⟩ := t.ord
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => hm (e ▸ dvd_zero l)
  let S : Finset (Ql l) := Polynomial.nthRootsFinset m (1 : Ql l)
  have hS : ∀ x ∈ S, IsIntegral ℚ_[l] x := fun x hx => by
    have hx' : x ^ m = 1 := (Polynomial.mem_nthRootsFinset m0 1).1 hx
    exact IsIntegral.of_pow m0 (hx' ▸ isIntegral_one)
  refine ⟨IntermediateField.adjoin ℚ_[l] (S : Set (Ql l)), IntermediateField.finiteDimensional_adjoin hS, fun g hg => ?_⟩
  refine IntermediateField.subset_adjoin _ _ ((Polynomial.mem_nthRootsFinset m0 1).2 ?_)
  have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (h g hg)
  simpa using this

lemma sup_ex (T : Finset (Ideal Zb)) (E₀ : Ideal Zb → Cf l) (h : ∀ P ∈ T, FiniteDimensional ℚ_[l] (E₀ P)) :
    ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ P ∈ T, E₀ P ≤ E := by
  induction T using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | insert P T _ ih =>
    obtain ⟨E, a, b⟩ := ih fun Q hQ => h Q (Finset.mem_insert_of_mem hQ)
    have := h P (Finset.mem_insert_self _ _)
    refine ⟨E ⊔ E₀ P, IntermediateField.finiteDimensional_sup _ _, fun Q hQ => ?_⟩
    rcases Finset.mem_insert.1 hQ with rfl | c
    · exact le_sup_right
    · exact (b Q c).trans le_sup_left

theorem finite_of_finite_over_extension_fixedDet {w : G → (Ol l)ˣ} {F F₀ L N₁ N : Fld} {T T₀ : Finset (Ideal Zb)} {B : Finset ℕ} {ρb : Rep 2 (kl l)}
    (fd : FiniteDimensional ℚ_[l] E) (fL : FiniteDimensional ℚ L) (fN : FiniteDimensional ℚ N) (hFF : F ≤ F₀) (hL : F₀ ≤ kp L)
    (w₀ : ∀ g ∈ Gal F₀, w g = 1) (hb : IsHom (Gal F) ρb) (hX : ∀ g ∈ Gal F, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g)
    (covB : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → ¬ PolarisedDeformation.GreenbergWilesCohomology.Out F T P)
    (outB : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Off B P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P)
    (nN : ∀ s g, g ∈ Gal N₁ → s * g * s⁻¹ ∈ Gal N₁) {σ : Ideal Zb → Rep 2 (Ol l)} {Nv : Ideal Zb → Fld}
    (hN : ∀ P ∈ T, (l : Zb) ∉ P → ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), (l : A.R) = 0 →
      IsHom (Ine P ⊓ Gal F) r → Cont (Ine P ⊓ Gal F) (maximalIdeal A.R) r →
      (∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal (Nv P) → ((r g).val - 1) ^ 2 = 0) → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N₁ → r g = 1)
    {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {Z : ∀ P, Set (Pt (Rv P))} (lo : AreUniversalLocalLifts F ρb Rv ρv)
    (sim : ∀ P : T, (l : Zb) ∈ P.1 → ∀ y ∈ Z P, ∀ τ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) τ →
      simB PadicHodge.D 2 l F P.1 τ (σ P.1))
    (un : ∀ P : T, (l : Zb) ∉ P.1 → ∀ g ∈ Ine P.1 ⊓ Gal F, g ∈ Gal (Nv P.1) → ∀ i j, (((ρv P g).val - 1 : Matrix (Fin 2) (Fin 2) (Rv P).R) ^ 2) i j ∈ van _ (Z P))
    {x : Ideal Zb → Rep 2 (Ol l)}
    (hx : ∀ P₀ ∈ T₀, ∃ P₁ ∈ T, (l : Zb) ∈ P₁ ∧ ∃ s ∈ Gal F, ∃ Y : GL (Fin 2) (Ol l), P₀ = s • P₁ ∧
      ∀ g ∈ loc L P₀, x P₀ g = Y * σ P₁ (s⁻¹ * g * s) * Y⁻¹)
    (fu : ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), IsDomain A.R → (l : A.R) = 0 → IsLift E (Gal L) ρb (IsLocalRing.maximalIdeal A.R) r →
      Pol (kp L) L (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (Off B P → Unram L P r) ∧ ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal N₁, ¬ Off B P → r g = 1) →
      (∀ P ∈ T₀, Lim (loc L P) ρb A r fun τ => simB PadicHodge.D 2 l L P τ (x P)) →
      ∀ g ∈ Gal L ⊓ Gal N, IsIntegral (OE E) (r g).val.trace) :
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) (γ : T → GL (Fin 2) A.R) f, IsDomain A.R → (l : A.R) = 0 → Q.IsFixedDetGlobalLift w F T ρb A r →
      (∀ P, One A (γ P)) → Cls F ρv r γ f → (∀ P, van _ (Z P) ≤ RingHom.ker (f P)) →
      ∀ g ∈ Gal F, IsIntegral (OE E) (r g).val.trace := by
  intro A r γ f dom l0 gl one cl kf g hg
  have hFL : F ≤ L := hFF.trans (hL.trans inf_le_left)
  have le := Gal_anti hFL
  have hom := gl.lift.hom
  have kF : Gal (kp L) ≤ Gal F₀ := Gal_anti hL
  have key := fu A r dom l0 (lift_mono gl.lift le)
    (pol_of A (hom.mono (kF.trans (Gal_anti hFF))) (Gal_anti inf_le_left) fun x hx => by
      have := gl.det x (Gal_anti hFF (kF hx))
      rwa [twistedCyclotomic_of_eq_one (w₀ x (kF hx))] at this)
    (fun P m nl => ⟨fun o x hx => gl.unr P m (outB P m nl o) x ⟨hx.1, le hx.2⟩, fun x hx nO => by
      have hO := covB P m nO
      simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
      obtain ⟨P₀, a, s, hs, rfl⟩ := hO
      have nl₀ : (l : Zb) ∉ P₀ := fun h => nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
      have x₁ := conj_mem_inertia₇ hFL hs hx.1
      have x₂ : s⁻¹ * x * s ∈ Gal N₁ := by simpa using nN s⁻¹ x hx.2
      have h3 : r (s⁻¹ * x * s) = 1 := hN P₀ a nl₀ A r l0 (hom.mono inf_le_right)
        (fun n => (gl.lift.cont n).imp fun U h => ⟨h.1, fun y hy hH => h.2 y hy hH.2⟩)
        (fun y hy hy' => sub_one_sq_eq_zero_of_conj (cl ⟨P₀, a⟩ y (mem_local_of_mem_inertia hy)) (by
          refine (sq_map (f ⟨P₀, a⟩ : (Rv ⟨P₀, a⟩).R →+* A.R) _).trans ?_
          ext i j
          exact kf ⟨P₀, a⟩ (un ⟨P₀, a⟩ nl₀ y hy hy' i j))) _ x₁ x₂
      have xF := le hx.1.2
      rw [hom _ (mul_mem (inv_mem hs) xF) _ hs, hom _ (inv_mem hs) _ xF, AutomorphyLiftingStatement.IsHom.inv hom hs] at h3
      have : r x = r s * ((r s)⁻¹ * r x * r s) * (r s)⁻¹ := by group
      rw [this, h3]; simp⟩)
    (fun P₀ hP₀ => by
      obtain ⟨P₁, a, lP₁, s, hs, Y, e, hY⟩ := hx P₀ hP₀
      subst e
      obtain ⟨X, eX⟩ := hX s hs
      refine lim_tr hFL hs hb eX (lo ⟨P₁, a⟩).1 gl.lift (f ⟨P₁, a⟩) (γ ⟨P₁, a⟩) (one _) (cl ⟨P₁, a⟩) (kf ⟨P₁, a⟩)
        (Z := Z ⟨P₁, a⟩) fun y hy σ' hp => ?_
      have hc : ∀ z ∈ loc L (s • P₁), s⁻¹ * z * s ∈ loc F P₁ := fun z hz => conj_mem hFL hs hz
      obtain ⟨⟨σ₀, h₀⟩, -⟩ := (LocalLiftingRing.ptInt l E (Rv ⟨P₁, a⟩) y fd).2.2 2 _ ρb (ρv ⟨P₁, a⟩) (lo ⟨P₁, a⟩).1
      exact sim_tr fL hc (sim ⟨P₁, a⟩ lP₁ y hy σ₀ h₀) (pt_tr hc hp h₀) hY)
  obtain ⟨m, hm, hgm⟩ := power_mem_aux (fd_sup fL fN) g
  refine tr_int _ _ (det_eq hom gl.det hg) hm ?_
  have := key _ (mem_Gal_sup.1 hgm)
  rwa [hom_pow hom (hom_one hom) hg, Units.val_pow_eq_pow_val] at this
end TotallyRealModularity.H.y
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts IsGeometricallyIrreducibleSet quotientKrullDim)
open TotallyRealModularity.G (IsResiduallyAutomorphicOverCM LargeResidualData HasLargeImage₂ ResidualPotentialAutomorphy LgK ek cT)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.H.y
variable {l : ℕ} [Fact l.Prime]
def LocalLiftSecondCase (w : G → (Ol l)ˣ) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (E₀ : Cf l) : Prop :=
  ∀ E, E₀ ≤ E → FiniteDimensional ℚ_[l] E → ∀ (R : CompleteNoetherianLocalAlgebra E) ρ, IsUniv E (loc F P) ρb R ρ → ∃ Z : Set (Pt R), IsGeometricallyIrreducibleSet R Z ∧
    (4 : ℕ) ≤ quotientKrullDim R (van R Z) ∧ Q.dI w (loc F P) R ρ ≤ van R Z ∧
    ∀ y ∈ Z, ∀ g ∈ Ine P ⊓ Gal F, ρb g = 1 → ((ρ g).val.map y - 1) ^ 2 = 0
end TotallyRealModularity.H.y
namespace TotallyRealModularity.Q
open H.g H.j
variable {l : ℕ} [Fact l.Prime]

theorem liftOf : LiftOf := by
  intro kw fS fW pL lV fC lgk rpa l _ w F ρb k₀ Y hl tF rs' tw ev hdet nst
  have lp : l.Prime := Fact.out
  have l7 : 7 ≤ l := by omega
  have l2 : l ≠ 2 := by omega
  have fF := tF.1
  obtain ⟨F₀, sF, tF₀, m0⟩ := H.y.fw0 tF tw ev
  have fF₀ := tF₀.1
  have le0 : F ≤ F₀ := sF.1
  have G0 : Gal F₀ ≤ Gal F := Gal_anti le0
  have w₀ : ∀ g ∈ Gal F₀, w g = 1 := fun g hg => ((m0 g).1 hg).2
  obtain ⟨hb, Nr, fNr, kr⟩ := id rs'.fz
  have lgF := lgk l F ρb k₀ Y l7 fF rs'.fz rs'.lg
  have fzM : ∀ H : Subgroup G, H ≤ Gal F → EllipticTateModule.IsOpenKernelHom H ρb := fun H h => ⟨hb.mono h, Nr, fNr, fun g hg => kr g ⟨h hg.1, hg.2⟩⟩
  have rs₀ : LargeResidualData cT F₀ ρb k₀ Y := ⟨fzM _ G0, lgF.2.1 F₀ sF, fun g hg => rs'.cnd g (G0 hg)⟩
  have ek₀ : ∀ g ∈ Gal F₀, ek l g * (ρb g).val.det = 1 := fun g hg => by
    have := hdet g (G0 hg)
    simpa [eK, w₀ g hg] using this
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨K, E₀, L, nL, cL, eL, gK, tK, iE, lgL, ra, -⟩ := rpa l F₀ F₀ ι ρb k₀ Y hl tF₀ fF₀ ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ rs₀ ek₀
  have fL : FiniteDimensional ℚ L := inferInstance
  have h0L : F₀ ≤ L := gK.1.trans (eL ▸ le_sup_left)
  have hFL : F ≤ L := le0.trans h0L
  have GLF := Gal_anti hFL
  have bigL : PolarisedDeformation.Big L ρb := (lgk l L ρb k₀ Y l7 fL (fzM _ GLF) lgL).1.2 fun g hg => ek₀ g (Gal_anti h0L hg)
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fNr
  have unrF : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P ρb := fun P m o g hg => kr g ⟨hg.2, hB P m o hg.1⟩
  obtain ⟨T, rT, nT, mem, cov⟩ := T_ex (l := l) fF B
  have outB : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Off B P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P := fun P m nl o P' a sm => by
    obtain ⟨x, -, rfl⟩ := sm
    rcases mem P' a with h | h
    · exact nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
    · exact h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 o)
  have rl : ∀ P : Ideal Zb, P.IsMaximal → TeichmullerResidualLocalData w F P ρb := fun P m =>
    ⟨by omega, fF, m, H.y.teichmullerCharacter_local tw, fzM _ inf_le_right, fun g hg => hdet g hg.2⟩
  have pts' : ∀ P : Ideal Zb, ∃ (σ : Rep 2 (Ol l)) (Ev : Cf l), P.IsMaximal → FiniteDimensional ℚ_[l] Ev ∧ IsRep (loc F P) σ ∧
      (IsTeichmullerDetLocalLift w F P ρb σ ∨ ((l : Zb) ∉ P ∧ H.y.LocalLiftSecondCase w F P ρb Ev)) := fun P => by
    by_cases m : P.IsMaximal
    swap
    · exact ⟨fun _ => 1, ⊥, fun h => absurd h m⟩
    by_cases lP : (l : Zb) ∈ P
    · obtain ⟨σ, h⟩ := pL l w F P ρb (rl P m) lP (nst P m lP)
      exact ⟨σ, ⊥, fun _ => ⟨inferInstance, h.lift.1, .inl h⟩⟩
    · rcases lV l w F P ρb (rl P m) lP with ⟨σ, h⟩ | ⟨Ev, f₀, st⟩
      · exact ⟨σ, ⊥, fun _ => ⟨inferInstance, h.lift.1, .inl h⟩⟩
      · exact ⟨fun _ => 1, Ev, fun _ => ⟨f₀, H.j.rep_one _, .inr ⟨lP, st⟩⟩⟩
  choose σ Ev hσ using pts'
  have pnl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsTeichmullerDetLocalLift w F P ρb (σ P) := fun P m lP =>
    (hσ P m).2.2.resolve_right fun h => h.1 lP
  have nv : ∀ P : Ideal Zb, ∃ N : Fld, FiniteDimensional ℚ N ∧ (P.IsMaximal → (l : Zb) ∉ P →
      (IsTeichmullerDetLocalLift w F P ρb (σ P) ∧ ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N → σ P g = 1) ∨
      (H.y.LocalLiftSecondCase w F P ρb (Ev P) ∧ ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N → ρb g = 1)) := fun P => by
    by_cases c : P.IsMaximal ∧ (l : Zb) ∉ P
    · rcases (hσ P c.1).2.2 with h | h
      · obtain ⟨e, he, hh⟩ := h.off c.2
        obtain ⟨N, fN, hN⟩ := exists_open_trivial_of_torsion h.lift.1 (fun g hg => mem_local_of_mem_inertia hg) l2 he hh
        exact ⟨N, fN, fun _ _ => .inl ⟨h, fun g a b => hN g ⟨a, b⟩⟩⟩
      · exact ⟨Nr, fNr, fun _ _ => .inr ⟨h.2, fun g a b => kr g ⟨a.2, b⟩⟩⟩
    · exact ⟨⊥, inferInstance, fun a b => absurd ⟨a, b⟩ c⟩
  choose Nv fNv hNv using nv
  have nk : ∀ P : Ideal Zb, ∃ M : Fld, FiniteDimensional ℚ M ∧ (P.IsMaximal → (l : Zb) ∉ P →
      ∀ (E : LocalLiftingRing.Cf l) (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), (l : A.R) = 0 →
      IsHom (Ine P ⊓ Gal F) r → Cont (Ine P ⊓ Gal F) (maximalIdeal A.R) r →
      (∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal (Nv P) → ((r g).val - 1) ^ 2 = 0) → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal M → r g = 1) := fun P => by
    by_cases c : P.IsMaximal ∧ (l : Zb) ∉ P
    · obtain ⟨M, fM, -, h⟩ := N_kill ⟨fF, c.1, c.2⟩ (fNv P)
      exact ⟨M, fM, fun _ _ => h⟩
    · exact ⟨⊥, inferInstance, fun a b => absurd ⟨a, b⟩ c⟩
  choose Nk fNk hNk using nk
  obtain ⟨N₁, fN₁, leN, nN⟩ := N_ex T Nk fun P _ => fNk P
  obtain ⟨T₀, h1, -, h3⟩ := AutomorphyLiftingStatement.reps fL (fun P => P.IsMaximal ∧ (l : Zb) ∈ P) {l} fun P h =>
    ⟨h.1, fun o => o l (Finset.mem_singleton_self _) lp h.2⟩
  have sY : ∀ P₀ : Ideal Zb, ∃ (P₁ : Ideal Zb) (t : G) (Y : GL (Fin 2) (Ol l)), P₀ ∈ T₀ →
      P₁ ∈ T ∧ (l : Zb) ∈ P₁ ∧ t ∈ Gal F ∧ P₀ = t • P₁ ∧ map (residue (Ol l)) Y = ρb t := fun P₀ => by
    by_cases c : P₀ ∈ T₀
    · have a := h1 P₀ c
      have hO := cov P₀ a.1 (.inl a.2)
      simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
      obtain ⟨P₁, b, t, ht, e⟩ := hO
      obtain ⟨Y, hY⟩ := exists_map_residue_eq (ρb t)
      exact ⟨P₁, t, Y, fun _ => ⟨b, (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 (e ▸ a.2), ht, e, hY⟩⟩
    · exact ⟨⊥, 1, 1, fun h => absurd h c⟩
  choose P₁ st Y' hst using sY
  let x : Ideal Zb → Rep 2 (Ol l) := fun P₀ g => Y' P₀ * σ (P₁ P₀) ((st P₀)⁻¹ * g * st P₀) * (Y' P₀)⁻¹
  obtain ⟨E₂, N, f₂, fN, fin⟩ := fC l L N₁ ι ρb B T₀ x l2 ra bigL fN₁
    (fun P m lP => by
      obtain ⟨P', a, t, ht, e⟩ := h3 P ⟨m, lP⟩
      exact ⟨P', a, t, ht, e⟩)
    (fun P hP => by
      obtain ⟨a, b, c, e, f⟩ := hst P hP
      have m := rT.1 _ a
      have pn := pnl _ m b
      exact ⟨(h1 P hP).1, (h1 P hP).2, x_all fL hFL c hb m b e f pn.lift (pn.ell b).1 (pn.ell b).2 fun _ _ => rfl⟩)
  obtain ⟨Ew, fEw, iEw⟩ := H.y.exists_finite_coefficientField_character tw
  obtain ⟨Es, fEs, hEs⟩ := H.y.sup_ex T Ev fun P a => (hσ P (rT.1 P a)).1
  have f₃ : FiniteDimensional ℚ_[l] (E₂ ⊔ (Ew ⊔ Es) : Cf l) := by
    have : FiniteDimensional ℚ_[l] (Ew ⊔ Es : Cf l) := IntermediateField.finiteDimensional_sup _ _
    exact IntermediateField.finiteDimensional_sup _ _
  obtain ⟨E, le₃, fE, lar, ent, ovE⟩ := exists_large_coefficientField fF T σ (fun P a => ⟨rT.1 P a, (hσ P (rT.1 P a)).2.1⟩) (E₂ ⊔ (Ew ⊔ Es)) f₃ hb
    ⟨Nr, fNr, fun g hg hN => kr g ⟨hg, hN⟩⟩
  have le₂ : E₂ ≤ E := le_sup_left.trans le₃
  have iE' : InE w E (Gal F) := fun g hg => (le_sup_left.trans (le_sup_right.trans le₃) : Ew ≤ E) (iEw g hg)
  have lEv : ∀ P ∈ T, Ev P ≤ E := fun P a => (hEs P a).trans (le_sup_right.trans (le_sup_right.trans le₃))
  have hX : ∀ g ∈ Gal F, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g := fun g hg => exists_map_residue_eq_of_mem_range fE _ (ovE g hg)
  have ovr : ∀ H : Subgroup G, H ≤ Gal F → Over E H ρb := fun H h => ⟨hb.mono h, ⟨Nr, fNr, fun g hg hN => kr g ⟨h hg, hN⟩⟩,
    fun g hg a b => ovE g (h hg) a b⟩
  have dE : ∀ g ∈ Gal F, LocalLiftingRing.rs E (eO w E g) * (ρb g).val.det = 1 := fun g hg => by
    rw [H.y.residue_twistedCyclotomic (iE' g hg)]
    exact hdet g hg
  have rd : TeichmullerResidualData w F T E ρb := ⟨l2, tw, iE', ev, tF, fE, rT, nT, fun P m o h => cov P m (.inl h) o, ovr _ le_rfl, dE,
    fun P m o => unrF P m (by
      by_contra c
      exact cov P m (.inr c) o), Pg.irr_mono bigL.1 (inf_le_inf_right _ GLF)⟩
  choose Rv ρv hU using fun P : T => LocalLiftingRing.univEx l 2 E (loc F P.1) ρb fE (LocalLiftingRing.goodLoc l F P.1 lp fF (rT.1 _ P.2)) (ovr _ inf_le_right)
  let e : T → ℕ := fun P => if (l : Zb) ∈ P.1 then 3 + PerfectRingCohomology.deg l F P.1 else 3
  have ld : ∀ P : T, IsTeichmullerDetLocalLift w F P.1 ρb (σ P.1) → TeichmullerLocalProblemData w E F P.1 ρb (Rv P) (ρv P) (σ P.1) := fun P pn => ⟨l2, fF, rT.1 _ P.2, fE, H.y.teichmullerCharacter_local tw,
    fun g hg => iE' g hg.2, hU P, fun g hg => dE g hg.2, pn, fun g hg a b => ent _ P.2 g hg a b⟩
  have fam : ∀ P : T, ∃ Z : Set (Pt (Rv P)), (IsGeometricallyIrreducibleSet _ Z ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (PolarisedDeformation.van _ Z) ∧ dI w (loc F P.1) (Rv P) (ρv P) ≤ PolarisedDeformation.van _ Z) ∧
      ((l : Zb) ∈ P.1 → ∀ y ∈ PolarisedDeformation.V _ (PolarisedDeformation.van _ Z), ∀ τ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) τ → simB PadicHodge.D 2 l F P.1 τ (σ P.1)) ∧
      ((l : Zb) ∉ P.1 → ∀ g ∈ Ine P.1 ⊓ Gal F, g ∈ Gal (Nv P.1) → ∀ a b,
        (((ρv P g).val - 1 : Matrix (Fin 2) (Fin 2) (Rv P).R) ^ 2) a b ∈ PolarisedDeformation.van _ Z) := fun P => by
    have m := rT.1 _ P.2
    by_cases lP : (l : Zb) ∈ P.1
    · obtain ⟨Z, a, b, c, d⟩ := fS l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P (pnl _ m lP)) lP (lar _ P.2)
      have he : e P = 3 + PerfectRingCohomology.deg l F P.1 := if_pos lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun _ => d, fun h => absurd lP h⟩
    · have he : e P = 3 := if_neg lP
      rcases hNv P.1 m lP with ⟨pn, h⟩ | ⟨st', h⟩
      · obtain ⟨Z, a, b, c, d⟩ := fW l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P pn) lP
        exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun h => absurd h lP, fun _ g x y => sq_mem (d g x (h g x y))⟩
      · obtain ⟨Z, a, b, c, d⟩ := st' E (lEv _ P.2) fE (Rv P) (ρv P) (hU P)
        refine ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun h => absurd h lP, fun _ g x y p q => PolarisedDeformation.ca1.mem_van.2 fun t ht => ?_⟩
        exact congrFun₂ ((sq_map (t : (Rv P).R →+* Ql l) (ρv P g).val).symm.trans (d t ht g x (h g x y))) p q
  choose Z z1 z2 z3 using fam
  obtain ⟨σ', hσ', dσ, uσ, pσ⟩ := kw l w E F T ρb rd Rv ρv Z e hU z1 (cnt_T fF tF fun P m h => cov P m (.inl h))
    (H.y.finite_of_finite_over_extension_fixedDet fE fL fN le0 (le_maximalRealSubfield_of_totallyReal₂ tF₀ h0L) w₀ hb hX (fun P m c => cov P m (.inr c)) outB nN (Nv := Nv)
      (fun P a nl A r l0 hr hc hs g hg hg' => hNk P (rT.1 P a) nl E A r l0 hr hc hs g hg (Gal_anti (leN P a) hg')) hU
      (fun P lP y hy τ p => z2 P lP y (fun a ha => PolarisedDeformation.ca1.mem_van.1 ha y hy) τ p) z3 (x := x)
      (fun P hP => by
        obtain ⟨a, b, c, d, -⟩ := hst P hP
        exact ⟨_, a, b, _, c, _, d, fun _ _ => rfl⟩)
      (fin E le₂ fE))
  have hom := hσ'.1.1
  have tr : ∀ (γ : GL (Fin 2) (Ol l)) (t : G), t ∈ Gal F → ∀ g ∈ Gal F,
      σ' g = (σ' t * γ⁻¹) * cj γ σ' (t⁻¹ * g * t) * (σ' t * γ⁻¹)⁻¹ := fun γ t ht g hg => by
    simp only [cj]
    rw [hom _ (mul_mem (inv_mem ht) hg) _ ht, hom _ (inv_mem ht) _ hg, AutomorphyLiftingStatement.IsHom.inv hom ht]
    group
  refine ⟨σ', ⟨hσ'.1, ⟨insert l B, fun P m o => uσ P m (outB P m (o l (Finset.mem_insert_self _ _) lp)
      fun p hp pp => o p (Finset.mem_insert_of_mem hp) pp)⟩, fun P m lP => ?_⟩, dσ, hσ'.2⟩
  have hO := cov P m (.inl lP)
  simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
  obtain ⟨P₀, a, t, ht, rfl⟩ := hO
  have lP₀ : (l : Zb) ∈ P₀ := (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 lP
  obtain ⟨γ, y, hy, hp⟩ := pσ ⟨P₀, a⟩
  have m₀ := rT.1 _ a
  have S := z2 ⟨P₀, a⟩ lP₀ y hy _ hp
  obtain ⟨X, -, c1, c2, h, d1, d2, -⟩ := S.2.2.2.2.2 lP₀
  have at₀ : At l F P₀ := ⟨fF, m₀, lP₀⟩
  have pn := pnl _ m₀ lP₀
  have u := (BreuilKisin.deformationRing_hypotheses_holds.L.uniq 2 l F P₀ (σ P₀) h (eta l 2) at₀ pn.lift.1 d2).1 (pn.ell lP₀).2
  have d3 : PadicHodge.D.dR 2 l F P₀ (cj γ σ') (eta l 2) := (BreuilKisin.deformationRing_hypotheses_holds.L.uniq 2 l F P₀ _ h (eta l 2) at₀ S.2.2.1 d1).2 u
  have hτ : ∀ g ∈ loc F (t • P₀), σ' g = (σ' t * γ⁻¹) * cj γ σ' (t⁻¹ * g * t) * (σ' t * γ⁻¹)⁻¹ :=
    fun g hg => tr γ t ht g hg.2
  exact ⟨Pcr_smul_of_conj fF m₀ lP₀ c1 hτ, deRham_smul_of_conj fF m₀ lP₀ (fun g hg => conj_mem le_rfl ht hg) d3 hτ⟩
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts IsGeometricallyIrreducibleSet quotientKrullDim)
open TotallyRealModularity.G (IsResiduallyAutomorphicOverCM LargeResidualData HasLargeImage₂ ResidualPotentialAutomorphy LgK ek cT PotCrystallineOddWeightRep)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.Q
open H.g H.j
variable {l : ℕ} [Fact l.Prime]

theorem liftTOf : LiftTOf := by
  intro kw fS fW pL pT pV fC lgk rpa l _ w F ρb k₀ Y hl tF rs' tw ev hdet tame
  have lp : l.Prime := Fact.out
  have l7 : 7 ≤ l := by omega
  have l2 : l ≠ 2 := by omega
  have fF := tF.1
  obtain ⟨F₀, sF, tF₀, m0⟩ := H.y.fw0 tF tw ev
  have fF₀ := tF₀.1
  have le0 : F ≤ F₀ := sF.1
  have G0 : Gal F₀ ≤ Gal F := Gal_anti le0
  have w₀ : ∀ g ∈ Gal F₀, w g = 1 := fun g hg => ((m0 g).1 hg).2
  obtain ⟨hb, Nr, fNr, kr⟩ := id rs'.fz
  have lgF := lgk l F ρb k₀ Y l7 fF rs'.fz rs'.lg
  have fzM : ∀ H : Subgroup G, H ≤ Gal F → EllipticTateModule.IsOpenKernelHom H ρb := fun H h => ⟨hb.mono h, Nr, fNr, fun g hg => kr g ⟨h hg.1, hg.2⟩⟩
  have rs₀ : LargeResidualData cT F₀ ρb k₀ Y := ⟨fzM _ G0, lgF.2.1 F₀ sF, fun g hg => rs'.cnd g (G0 hg)⟩
  have ek₀ : ∀ g ∈ Gal F₀, ek l g * (ρb g).val.det = 1 := fun g hg => by
    have := hdet g (G0 hg)
    simpa [eK, w₀ g hg] using this
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨K, E₀, L, nL, cL, eL, gK, tK, iE, lgL, ra, -⟩ := rpa l F₀ F₀ ι ρb k₀ Y hl tF₀ fF₀ ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ rs₀ ek₀
  have fL : FiniteDimensional ℚ L := inferInstance
  have h0L : F₀ ≤ L := gK.1.trans (eL ▸ le_sup_left)
  have hFL : F ≤ L := le0.trans h0L
  have GLF := Gal_anti hFL
  have bigL : PolarisedDeformation.Big L ρb := (lgk l L ρb k₀ Y l7 fL (fzM _ GLF) lgL).1.2 fun g hg => ek₀ g (Gal_anti h0L hg)
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fNr
  have unrF : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P ρb := fun P m o g hg => kr g ⟨hg.2, hB P m o hg.1⟩
  obtain ⟨T, rT, nT, mem, cov⟩ := T_ex (l := l) fF B
  have outB : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Off B P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P := fun P m nl o P' a sm => by
    obtain ⟨x, -, rfl⟩ := sm
    rcases mem P' a with h | h
    · exact nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
    · exact h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 o)
  have rl : ∀ P : Ideal Zb, P.IsMaximal → TeichmullerResidualLocalData w F P ρb := fun P m =>
    ⟨by omega, fF, m, H.y.teichmullerCharacter_local tw, fzM _ inf_le_right, fun g hg => hdet g hg.2⟩
  have pts' : ∀ P : Ideal Zb, ∃ σ, P.IsMaximal → IsTeichmullerDetLocalLift w F P ρb σ := fun P => by
    by_cases m : P.IsMaximal
    swap
    · exact ⟨fun _ => 1, fun h => absurd h m⟩
    have : ∃ σ, IsTeichmullerDetLocalLift w F P ρb σ := by
      by_cases lP : (l : Zb) ∈ P
      · by_cases ns : NSt (loc F P) ρb
        · exact pL l w F P ρb (rl P m) lP ns
        · exact pT l w F P ρb (rl P m) lP (by_contra fun c => ns fun X h => absurd ⟨X, h⟩ c)
      · exact pV l w F P ρb (rl P m) lP (tame P m lP)
    exact this.imp fun _ h _ => h
  choose σ hσ using pts'
  have nv : ∀ P : Ideal Zb, ∃ N : Fld, FiniteDimensional ℚ N ∧ (P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, σ P g = 1) := fun P => by
    by_cases c : P.IsMaximal ∧ (l : Zb) ∉ P
    · obtain ⟨e, he, h⟩ := (hσ P c.1).off c.2
      obtain ⟨N, fN, hN⟩ := exists_open_trivial_of_torsion (hσ P c.1).lift.1 (fun g hg => mem_local_of_mem_inertia hg) l2 he h
      exact ⟨N, fN, fun _ _ => hN⟩
    · exact ⟨⊥, inferInstance, fun a b => absurd ⟨a, b⟩ c⟩
  choose Nv fNv hNv using nv
  have nk : ∀ P : Ideal Zb, ∃ M : Fld, FiniteDimensional ℚ M ∧ (P.IsMaximal → (l : Zb) ∉ P → Nv P ≤ M ∧
      ∀ (E : LocalLiftingRing.Cf l) (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), (l : A.R) = 0 →
      IsHom (Ine P ⊓ Gal F) r → Cont (Ine P ⊓ Gal F) (maximalIdeal A.R) r →
      (∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal (Nv P) → ((r g).val - 1) ^ 2 = 0) → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal M → r g = 1) := fun P => by
    by_cases c : P.IsMaximal ∧ (l : Zb) ∉ P
    · obtain ⟨M, fM, le, h⟩ := N_kill ⟨fF, c.1, c.2⟩ (fNv P)
      exact ⟨M, fM, fun _ _ => ⟨le, h⟩⟩
    · exact ⟨⊥, inferInstance, fun a b => absurd ⟨a, b⟩ c⟩
  choose Nk fNk hNk using nk
  obtain ⟨N₁, fN₁, leN, nN⟩ := N_ex T Nk fun P _ => fNk P
  have hV : ∀ P ∈ T, (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal (Nv P) → σ P g = 1 := fun P a nl g hg hg' =>
    hNv P (rT.1 P a) nl g ⟨hg, hg'⟩
  have hN : ∀ P ∈ T, (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N₁ → σ P g = 1 := fun P a nl g hg hg' =>
    hV P a nl g hg (Gal_anti (((hNk P (rT.1 P a) nl).1).trans (leN P a)) hg')
  obtain ⟨T₀, h1, -, h3⟩ := AutomorphyLiftingStatement.reps fL (fun P => P.IsMaximal ∧ (l : Zb) ∈ P) {l} fun P h =>
    ⟨h.1, fun o => o l (Finset.mem_singleton_self _) lp h.2⟩
  have sY : ∀ P₀ : Ideal Zb, ∃ (P₁ : Ideal Zb) (t : G) (Y : GL (Fin 2) (Ol l)), P₀ ∈ T₀ →
      P₁ ∈ T ∧ (l : Zb) ∈ P₁ ∧ t ∈ Gal F ∧ P₀ = t • P₁ ∧ map (residue (Ol l)) Y = ρb t := fun P₀ => by
    by_cases c : P₀ ∈ T₀
    · have a := h1 P₀ c
      have hO := cov P₀ a.1 (.inl a.2)
      simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
      obtain ⟨P₁, b, t, ht, e⟩ := hO
      obtain ⟨Y, hY⟩ := exists_map_residue_eq (ρb t)
      exact ⟨P₁, t, Y, fun _ => ⟨b, (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 (e ▸ a.2), ht, e, hY⟩⟩
    · exact ⟨⊥, 1, 1, fun h => absurd h c⟩
  choose P₁ st Y' hst using sY
  let x : Ideal Zb → Rep 2 (Ol l) := fun P₀ g => Y' P₀ * σ (P₁ P₀) ((st P₀)⁻¹ * g * st P₀) * (Y' P₀)⁻¹
  obtain ⟨E₂, N, f₂, fN, fin⟩ := fC l L N₁ ι ρb B T₀ x l2 ra bigL fN₁
    (fun P m lP => by
      obtain ⟨P', a, t, ht, e⟩ := h3 P ⟨m, lP⟩
      exact ⟨P', a, t, ht, e⟩)
    (fun P hP => by
      obtain ⟨a, b, c, e, f⟩ := hst P hP
      have m := rT.1 _ a
      have pn := hσ _ m
      exact ⟨(h1 P hP).1, (h1 P hP).2, x_all fL hFL c hb m b e f pn.lift (pn.ell b).1 (pn.ell b).2 fun _ _ => rfl⟩)
  obtain ⟨Ew, fEw, iEw⟩ := H.y.exists_finite_coefficientField_character tw
  have f₃ : FiniteDimensional ℚ_[l] (E₂ ⊔ Ew : Cf l) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨E, le₃, fE, lar, ent, ovE⟩ := exists_large_coefficientField fF T σ (fun P a => ⟨rT.1 P a, (hσ P (rT.1 P a)).lift.1⟩) (E₂ ⊔ Ew) f₃ hb
    ⟨Nr, fNr, fun g hg hN => kr g ⟨hg, hN⟩⟩
  have le₂ : E₂ ≤ E := le_sup_left.trans le₃
  have iE' : InE w E (Gal F) := fun g hg => (le_sup_right.trans le₃ : Ew ≤ E) (iEw g hg)
  have hX : ∀ g ∈ Gal F, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g := fun g hg => exists_map_residue_eq_of_mem_range fE _ (ovE g hg)
  have ovr : ∀ H : Subgroup G, H ≤ Gal F → Over E H ρb := fun H h => ⟨hb.mono h, ⟨Nr, fNr, fun g hg hN => kr g ⟨h hg, hN⟩⟩,
    fun g hg a b => ovE g (h hg) a b⟩
  have dE : ∀ g ∈ Gal F, LocalLiftingRing.rs E (eO w E g) * (ρb g).val.det = 1 := fun g hg => by
    rw [H.y.residue_twistedCyclotomic (iE' g hg)]
    exact hdet g hg
  have rd : TeichmullerResidualData w F T E ρb := ⟨l2, tw, iE', ev, tF, fE, rT, nT, fun P m o h => cov P m (.inl h) o, ovr _ le_rfl, dE,
    fun P m o => unrF P m (by
      by_contra c
      exact cov P m (.inr c) o), Pg.irr_mono bigL.1 (inf_le_inf_right _ GLF)⟩
  choose Rv ρv hU using fun P : T => LocalLiftingRing.univEx l 2 E (loc F P.1) ρb fE (LocalLiftingRing.goodLoc l F P.1 lp fF (rT.1 _ P.2)) (ovr _ inf_le_right)
  let e : T → ℕ := fun P => if (l : Zb) ∈ P.1 then 3 + PerfectRingCohomology.deg l F P.1 else 3
  have ld : ∀ P : T, TeichmullerLocalProblemData w E F P.1 ρb (Rv P) (ρv P) (σ P.1) := fun P => ⟨l2, fF, rT.1 _ P.2, fE, H.y.teichmullerCharacter_local tw,
    fun g hg => iE' g hg.2, hU P, fun g hg => dE g hg.2, hσ _ (rT.1 _ P.2), fun g hg a b => ent _ P.2 g hg a b⟩
  have fam : ∀ P : T, ∃ Z : Set (Pt (Rv P)), (IsGeometricallyIrreducibleSet _ Z ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ Z) ∧ dI w (loc F P.1) (Rv P) (ρv P) ≤ van _ Z) ∧
      ((l : Zb) ∈ P.1 → ∀ y ∈ V _ (van _ Z), ∀ τ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) τ → simB PadicHodge.D 2 l F P.1 τ (σ P.1)) ∧
      ((l : Zb) ∉ P.1 → ∀ g ∈ Ine P.1 ⊓ Gal F, σ P.1 g = 1 → ∀ a b, ((ρv P g).val - 1) a b ∈ van _ Z) := fun P => by
    by_cases lP : (l : Zb) ∈ P.1
    · obtain ⟨Z, a, b, c, d⟩ := fS l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P) lP (lar _ P.2)
      have he : e P = 3 + PerfectRingCohomology.deg l F P.1 := if_pos lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun _ => d, fun h => absurd lP h⟩
    · obtain ⟨Z, a, b, c, d⟩ := fW l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P) lP
      have he : e P = 3 := if_neg lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun h => absurd h lP, fun _ => d⟩
  choose Z z1 z2 z3 using fam
  obtain ⟨σ', hσ', dσ, uσ, pσ⟩ := kw l w E F T ρb rd Rv ρv Z e hU z1 (cnt_T fF tF fun P m h => cov P m (.inl h))
    (H.y.finite_of_finite_over_extension_fixedDet fE fL fN le0 (le_maximalRealSubfield_of_totallyReal₂ tF₀ h0L) w₀ hb hX (fun P m c => cov P m (.inr c)) outB nN (Nv := Nv)
      (fun P a nl A r l0 hr hc hs g hg hg' => (hNk P (rT.1 P a) nl).2 E A r l0 hr hc hs g hg (Gal_anti (leN P a) hg')) hU
      (fun P lP y hy τ p => z2 P lP y (fun a ha => PolarisedDeformation.ca1.mem_van.1 ha y hy) τ p)
      (fun P nl g hg hg' => sq_mem (z3 P nl g hg (hV P.1 P.2 nl g hg hg'))) (x := x)
      (fun P hP => by
        obtain ⟨a, b, c, d, -⟩ := hst P hP
        exact ⟨_, a, b, _, c, _, d, fun _ _ => rfl⟩)
      (fin E le₂ fE))
  have hom := hσ'.1.1
  have tr : ∀ (γ : GL (Fin 2) (Ol l)) (t : G), t ∈ Gal F → ∀ g ∈ Gal F,
      σ' g = (σ' t * γ⁻¹) * cj γ σ' (t⁻¹ * g * t) * (σ' t * γ⁻¹)⁻¹ := fun γ t ht g hg => by
    simp only [cj]
    rw [hom _ (mul_mem (inv_mem ht) hg) _ ht, hom _ (inv_mem ht) _ hg, AutomorphyLiftingStatement.IsHom.inv hom ht]
    group
  refine ⟨σ', ⟨hσ'.1, ⟨insert l B, fun P m o => uσ P m (outB P m (o l (Finset.mem_insert_self _ _) lp)
      fun p hp pp => o p (Finset.mem_insert_of_mem hp) pp)⟩, fun P m nl => ?_, ⟨F₀, tF₀, sF, fun g hg => ?_⟩, fun P m lP => ?_⟩, dσ, hσ'.2⟩
  · by_cases hO : PolarisedDeformation.GreenbergWilesCohomology.Out F T P
    · exact ⟨⊥, inferInstance, fun g hg => uσ P m hO g hg.1⟩
    · simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
      obtain ⟨P₀, a, t, ht, rfl⟩ := hO
      have nl₀ : (l : Zb) ∉ P₀ := fun h => nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
      obtain ⟨γ, y, hy, hp⟩ := pσ ⟨P₀, a⟩
      refine ⟨N₁, fN₁, fun g hg => ?_⟩
      have x₁ := conj_mem_inertia₇ le_rfl ht hg.1
      have x₂ : t⁻¹ * g * t ∈ Gal N₁ := by simpa using nN t⁻¹ g hg.2
      have h1 := z3 ⟨P₀, a⟩ nl₀ _ x₁ (hN P₀ a nl₀ _ x₁ x₂)
      have h2 : push (y : (Rv ⟨P₀, a⟩).R →+* Ql l) (ρv ⟨P₀, a⟩) (t⁻¹ * g * t) = 1 := push_one _ fun i j => hy (h1 i j)
      rw [hp _ (mem_local_of_mem_inertia x₁)] at h2
      have h3 : cj γ σ' (t⁻¹ * g * t) = 1 := gen_inj (by simpa [gen] using h2)
      rw [tr γ t ht g hg.1.2, h3]; simp
  · have := dσ g (G0 hg)
    simpa [eQ, w₀ g hg] using this
  · have hO := cov P m (.inl lP)
    simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
    obtain ⟨P₀, a, t, ht, rfl⟩ := hO
    have lP₀ : (l : Zb) ∈ P₀ := (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 lP
    obtain ⟨γ, y, hy, hp⟩ := pσ ⟨P₀, a⟩
    have m₀ := rT.1 _ a
    have S := z2 ⟨P₀, a⟩ lP₀ y hy _ hp
    obtain ⟨X, -, c1, c2, h, d1, d2, -⟩ := S.2.2.2.2.2 lP₀
    have at₀ : At l F P₀ := ⟨fF, m₀, lP₀⟩
    have pn := hσ _ m₀
    have u := (BreuilKisin.deformationRing_hypotheses_holds.L.uniq 2 l F P₀ (σ P₀) h (eta l 2) at₀ pn.lift.1 d2).1 (pn.ell lP₀).2
    have d3 : PadicHodge.D.dR 2 l F P₀ (cj γ σ') (eta l 2) := (BreuilKisin.deformationRing_hypotheses_holds.L.uniq 2 l F P₀ _ h (eta l 2) at₀ S.2.2.1 d1).2 u
    have hτ : ∀ g ∈ loc F (t • P₀), σ' g = (σ' t * γ⁻¹) * cj γ σ' (t⁻¹ * g * t) * (σ' t * γ⁻¹)⁻¹ :=
      fun g hg => tr γ t ht g hg.2
    have e : eta l 2 = fun _ => (Multiset.range 2).map fun j : ℕ => ((0 : ℤ) + ((1 : ℕ) : ℤ) * (j : ℤ)) := by
      funext _
      simp [eta]
      exact Multiset.cons_swap 0 1 0
    exact ⟨Pcr_smul_of_conj fF m₀ lP₀ c1 hτ, e ▸ deRham_smul_of_conj fF m₀ lP₀ (fun g hg => conj_mem le_rfl ht hg) d3 hτ⟩
end TotallyRealModularity.Q
namespace TotallyRealModularity.H
theorem liftTOf : Q.LiftTOf := Q.liftTOf
end TotallyRealModularity.H
end
end
