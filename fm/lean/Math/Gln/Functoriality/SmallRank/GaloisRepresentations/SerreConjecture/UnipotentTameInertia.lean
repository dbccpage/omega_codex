import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugationTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts)
open PolarisedDeformation.mk1 (cs aM)
open TotallyRealModularity.SerreNebentypus (eQ IsTeichmullerCharacter)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.H.j
open g
variable {l : ℕ} [Fact l.Prime]

lemma pow_sq {B : Type} [Ring B] {x : B} (h : x ^ 2 = 0) (n : ℕ) : (1 + x) ^ n = 1 + n • x := by
  have xx : x * x = 0 := by rwa [← sq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, xx, smul_zero, add_zero, add_smul, one_smul]
    abel

lemma pow_l {A : Type} [CommRing A] (l0 : (l : A) = 0) {u : GL (Fin 2) A} (h : (u.val - 1) ^ 2 = 0) : u ^ l = 1 := Units.ext (by
  have e := pow_sq h l
  rw [add_sub_cancel] at e
  have : l • (u.val - 1) = 0 := by
    ext i j
    simp [nsmul_eq_mul, l0]
  rw [Units.val_pow_eq_pow_val, e, this, add_zero]; rfl)

lemma sq_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (Fin 2) (Fin 2) A) :
    (M.map f - 1) ^ 2 = ((M - 1) ^ 2).map f := by
  have := map_pow f.mapMatrix (M - 1) 2
  simp only [RingHom.mapMatrix_apply] at this
  have e : M.map f - 1 = (M - 1).map f := by
    ext i j
    by_cases c : i = j <;> simp [c]
  rw [e, this]

lemma sq_mem {A : Type} [CommRing A] {I : Ideal A} {M : Matrix (Fin 2) (Fin 2) A} (h : ∀ i j, M i j ∈ I) (i j : Fin 2) :
    (M ^ 2) i j ∈ I := by
  rw [sq, Matrix.mul_apply]
  exact sum_mem fun k _ => I.mul_mem_left _ (h k j)

lemma sub_one_sq_eq_zero_of_conj {A : Type} [CommRing A] {γ u v : GL (Fin 2) A} (e : v = γ * u * γ⁻¹) (h : (v.val - 1) ^ 2 = 0) :
    (u.val - 1) ^ 2 = 0 := by
  have a : v.val - 1 = γ.val * (u.val - 1) * (γ⁻¹).val := by
    rw [e, mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl
  rw [a, sq, mul_assoc, mul_assoc, ← mul_assoc (γ⁻¹).val, ← mul_assoc (γ⁻¹).val, Units.inv_mul, one_mul, ← mul_assoc, ← mul_assoc] at h
  have b := congrArg (fun z => (γ⁻¹).val * z * γ.val) h
  simp only [mul_assoc, Units.inv_mul, mul_zero, zero_mul, mul_one] at b
  simp only [← mul_assoc, Units.inv_mul, one_mul] at b
  rwa [sq]

variable {E : Cf l}

lemma kill {k : Fld} {P : Ideal Zb} {τ : G} {t : G → ℤ_[l]} (A : CompleteNoetherianLocalAlgebra E) (K : TotallyRealModularity.Kb.IsEquivariantInertiaCharacter k P t) (hτ : TameTaylorWilesSystems.GeneratesProLInertia l k P τ)
    (t1 : t τ = 1) {r : Rep 2 A.R} (l0 : (l : A.R) = 0) (hr : IsHom (Ine P ⊓ Gal k) r)
    (hc : Cont (Ine P ⊓ Gal k) (maximalIdeal A.R) r) (hs : ∀ g ∈ Ine P ⊓ Gal k, ((r g).val - 1) ^ 2 = 0) {g : G}
    (hg : g ∈ Ine P ⊓ Gal k) (hd : (l : ℤ_[l]) ∣ t g) : r g = 1 := by
  have z0 : PadicInt.toZMod (t g) = 0 := by
    obtain ⟨w, hw⟩ := hd
    rw [hw, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have key : ∀ n, ∀ i j, ((r g).val - 1) i j ∈ maximalIdeal A.R ^ n := fun n i j => by
    let q : A.R →+* A.R ⧸ maximalIdeal A.R ^ n := Ideal.Quotient.mk _
    let f : G → Multiplicative (ZMod l) × GL (Fin 2) (A.R ⧸ maximalIdeal A.R ^ n) :=
      fun x => (.ofAdd (PadicInt.toZMod (t x)), map q (r x))
    have hom : IsHom (Ine P ⊓ Gal k) f := fun a x b y => by
      refine Prod.ext ?_ ?_
      · simp [f, K.add a x b y, ofAdd_add]
      · simp [f, hr a x b y]
    have sm : Sm (Ine P ⊓ Gal k) f := by
      obtain ⟨N₁, f₁, h₁⟩ := K.sm 1
      obtain ⟨U, hU, hU'⟩ := hc n
      obtain ⟨N₂, f₂, h₂⟩ := nhds_Gal hU
      refine ⟨N₁ ⊔ N₂, fd_sup f₁ f₂, fun x hx hN => ?_⟩
      have m := mem_Gal_sup.1 hN
      refine Prod.ext ?_ (push_one q fun i j => Ideal.Quotient.eq_zero_iff_mem.2 (hU' x (h₂ m.2) hx i j))
      obtain ⟨w, hw⟩ := h₁ x hx m.1
      have : PadicInt.toZMod (t x) = 0 := by
        rw [hw, pow_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      simp [f, this]
    have tor : ∀ x ∈ Ine P ⊓ Gal k, ∃ b : ℕ, f x ^ l ^ b = 1 := fun x hx => ⟨1, by
      rw [pow_one]
      refine Prod.ext ?_ ?_
      · simp only [f, Prod.pow_fst, Prod.fst_one, ← ofAdd_nsmul]
        simp
      · simp only [f, Prod.pow_snd, Prod.snd_one, ← map_pow, pow_l l0 (hs x hx), map_one]⟩
    obtain ⟨a, ha⟩ := hτ.2 _ f hom sm tor g hg
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    simp only [f, Prod.pow_fst, Prod.pow_snd, t1, z0, map_one] at h1 h2
    have h3 : ((a : ℤ) : ZMod l) = 0 := by
      rw [← ofAdd_zsmul] at h1
      simpa using Multiplicative.ofAdd.injective h1
    obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a l).1 h3
    have h4 : map q (r g) = 1 := by
      rw [← h2, zpow_mul, zpow_natCast, ← map_pow, pow_l l0 (hs τ hτ.1), map_one, one_zpow]
    have h5 : q ((r g).val i j) = (1 : Matrix (Fin 2) (Fin 2) _) i j := congrArg (fun u : GL (Fin 2) _ => u.val i j) h4
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [Matrix.sub_apply, map_sub, sub_eq_zero]
    change q _ = q _
    rw [h5]
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
  refine Units.ext ?_
  ext i j
  have : ((r g).val - 1) i j = 0 := by
    have b := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A.R) (Ideal.IsPrime.ne_top inferInstance)
    exact (Ideal.mem_bot.1 (b ▸ Ideal.mem_iInf.2 fun n => key n i j))
  exact sub_eq_zero.1 this

lemma N_kill {F N : Fld} {P : Ideal Zb} (K : TameTaylorWilesSystems.Away l F P) (fN : FiniteDimensional ℚ N) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ N ≤ M ∧ ∀ (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), (l : A.R) = 0 →
      IsHom (Ine P ⊓ Gal F) r → Cont (Ine P ⊓ Gal F) (maximalIdeal A.R) r →
      (∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N → ((r g).val - 1) ^ 2 = 0) → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal M → r g = 1 := by
  have K' : TameTaylorWilesSystems.Away l (F ⊔ N) P := ⟨fd_sup K.1 fN, K.2⟩
  obtain ⟨τ, hτ⟩ := TameTaylorWilesSystems.TameRingComponents.exists_inertia_generator K'
  obtain ⟨t, ht, t1⟩ := TotallyRealModularity.Kb.tch K' hτ
  obtain ⟨M, fM, hM⟩ := ht.sm 1
  have le : Ine P ⊓ Gal (F ⊔ N) ≤ Ine P ⊓ Gal F := inf_le_inf_left _ (Gal_anti le_sup_left)
  refine ⟨N ⊔ M, fd_sup fN fM, le_sup_left, fun E A r l0 hr hc hs g hg hgM => ?_⟩
  have m := mem_Gal_sup.1 hgM
  have hg' : g ∈ Ine P ⊓ Gal (F ⊔ N) := ⟨hg.1, mem_Gal_sup.2 ⟨hg.2, m.1⟩⟩
  refine kill A ht hτ t1 l0 (hr.mono le) (fun n => (hc n).imp fun U h => ⟨h.1, fun x hx hH => h.2 x hx (le hH)⟩)
    (fun x hx => hs x (le hx) (mem_Gal_sup.1 hx.2).2) hg' ?_
  simpa using hM g hg' m.2

theorem finite_of_finite_over_extension₂ {w : G → ℤ_[l]ˣ} {F F₀ L N₁ N : Fld} {T T₀ : Finset (Ideal Zb)} {B : Finset ℕ} {ρb : Rep 2 (kl l)}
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
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) (γ : T → GL (Fin 2) A.R) f, IsDomain A.R → (l : A.R) = 0 → SerreNebentypus.IsNebentypusGlobalLift w F T ρb A r →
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
      rwa [NebentypusFiniteness.twistedCyclotomic_of_apply_eq_one (w₀ x (kF hx))] at this)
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
  refine tr_int _ _ (NebentypusFiniteness.det_eq hom gl.det hg) hm ?_
  have := key _ (mem_Gal_sup.1 hgm)
  rwa [hom_pow hom (hom_one hom) hg, Units.val_pow_eq_pow_val] at this
end TotallyRealModularity.H.j
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts IsGeometricallyIrreducibleSet quotientKrullDim)
open TotallyRealModularity.SerreNebentypus (eQ eO IsTeichmullerCharacter dI)
open TotallyRealModularity.G (IsResiduallyAutomorphicOverCM LargeResidualData HasLargeImage₂ PotCrystallineOddWeightRep ResidualPotentialAutomorphy LgK ek)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.H
open g j
variable {l : ℕ} [Fact l.Prime]

lemma j.rep_one (H : Subgroup G) : IsRep H (fun _ => 1 : Rep 2 (Ol l)) :=
  ⟨fun _ _ _ _ => (mul_one _).symm, by simpa [gen] using continuousOn_const⟩

theorem potCrystallineLiftOfLocalPoints_holds : PotCrystallineLiftOfLocalPoints := by
  intro kw fS fW lB dich fC lgk rpa pI pR pV l _ w F i s k₀ hl tF fzs rs' tw ev hdet
  have lp : l.Prime := Fact.out
  have l7 : 7 ≤ l := by omega
  have l2 : l ≠ 2 := by omega
  have fF := tF.1
  set ρb : Rep 2 (kl l) := push i s with eρ
  have hiv : ∀ x : ZMod l, i x = ((x.val : ℕ) : kl l) := fun x => by
    rw [← map_natCast i, ZMod.natCast_zmod_val]
  have hdet' : ∀ g ∈ Gal F, ((SerreNebentypus.eZ w g).val : kl l) * (ρb g).val.det = 1 := fun g hg => by
    have := congrArg i (hdet g hg)
    rw [map_mul, map_one, RingHom.map_det, hiv] at this
    exact this
  obtain ⟨F₀, sF, tF₀, m0⟩ := fw0 tF tw ev
  have fF₀ := tF₀.1
  have le0 : F ≤ F₀ := sF.1
  have G0 : Gal F₀ ≤ Gal F := Gal_anti le0
  have w₀ : ∀ g ∈ Gal F₀, w g = 1 := fun g hg => ((m0 g).1 hg).2
  obtain ⟨hb, Nr, fNr, kr⟩ := id rs'.fz
  obtain ⟨hsh, Ns, fNs, ks⟩ := id fzs
  have lgF := lgk l F ρb k₀ 1 l7 fF rs'.fz rs'.lg
  have fzM : ∀ H : Subgroup G, H ≤ Gal F → EllipticTateModule.IsOpenKernelHom H ρb := fun H h => ⟨hb.mono h, Nr, fNr, fun g hg => kr g ⟨h hg.1, hg.2⟩⟩
  have fzS : ∀ H : Subgroup G, H ≤ Gal F → EllipticTateModule.IsOpenKernelHom H s := fun H h => ⟨hsh.mono h, Ns, fNs, fun g hg => ks g ⟨h hg.1, hg.2⟩⟩
  have rs₀ : LargeResidualData G.entriesInPrimeField F₀ ρb k₀ 1 := ⟨fzM _ G0, lgF.2.1 F₀ sF, fun g hg => rs'.cnd g (G0 hg)⟩
  have ek₀ : ∀ g ∈ Gal F₀, ek l g * (ρb g).val.det = 1 := fun g hg => by
    have := hdet' g (G0 hg)
    simpa [SerreNebentypus.eZ, w₀ g hg, ek] using this
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨K, E₀, L, nL, cL, eL, gK, tK, iE, lgL, ra, -⟩ := rpa l F₀ F₀ ι ρb k₀ 1 hl tF₀ fF₀ ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ rs₀ ek₀
  have fL : FiniteDimensional ℚ L := inferInstance
  have h0L : F₀ ≤ L := gK.1.trans (eL ▸ le_sup_left)
  have hFL : F ≤ L := le0.trans h0L
  have GLF := Gal_anti hFL
  have bigL : PolarisedDeformation.Big L ρb := (lgk l L ρb k₀ 1 l7 fL (fzM _ GLF) lgL).1.2 fun g hg => ek₀ g (Gal_anti h0L hg)
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fNr
  have unrF : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P ρb := fun P m o g hg => kr g ⟨hg.2, hB P m o hg.1⟩
  obtain ⟨T, rT, nT, mem, cov⟩ := T_ex (l := l) fF B
  have outB : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Off B P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P := fun P m nl o P' a sm => by
    obtain ⟨x, -, rfl⟩ := sm
    rcases mem P' a with h | h
    · exact nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
    · exact h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 o)
  have rl : ∀ P : Ideal Zb, P.IsMaximal → ResidualLocalData w F P ρb := fun P m =>
    ⟨by omega, fF, m, NebentypusFiniteness.teichmuller_restrict_decomposition tw, fzM _ inf_le_right, fun g hg => hdet' g hg.2⟩
  have ov : ∀ H : Subgroup G, H ≤ Gal F → OvP H ρb := fun H h => ⟨1, fun g hg => rs'.cnd g (h hg)⟩
  have pts' : ∀ P : Ideal Zb, ∃ σ : Rep 2 (Ol l), P.IsMaximal → IsRep (loc F P) σ ∧
      (IsPotCrystallineLocalLift w F P ρb σ ∨ ((l : Zb) ∉ P ∧ SerreNebentypus.T.StSh F P s)) := fun P => by
    by_cases m : P.IsMaximal
    swap
    · exact ⟨fun _ => 1, fun h => absurd h m⟩
    by_cases lP : (l : Zb) ∈ P
    · have : ∃ σ, IsPotCrystallineLocalLift w F P ρb σ := by
        by_cases c : Irr (loc F P) ρb
        · exact pI l w F P ρb (rl P m) lP c
        · exact pR l w F P ρb (rl P m) lP c (ov _ inf_le_right)
      obtain ⟨σ, h⟩ := this
      exact ⟨σ, fun _ => ⟨h.lift.1, .inl h⟩⟩
    · rcases dich l F P s (by omega) ⟨fF, m, lP⟩ (fzS _ inf_le_right) with ⟨e, he, h⟩ | st
      · obtain ⟨σ, h'⟩ := pV l w F P ρb (rl P m) lP (ov _ inf_le_right) (.inl ⟨e, he, fun g hg => by
          change map i (s g) ^ e = 1
          rw [← map_pow, h g hg, map_one]⟩)
        exact ⟨σ, fun _ => ⟨h'.lift.1, .inl h'⟩⟩
      · exact ⟨fun _ => 1, fun _ => ⟨j.rep_one _, .inr ⟨lP, st⟩⟩⟩
  choose σ hσ using pts'
  have pnl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsPotCrystallineLocalLift w F P ρb (σ P) := fun P m lP =>
    (hσ P m).2.resolve_right fun h => h.1 lP
  have nv : ∀ P : Ideal Zb, ∃ N : Fld, FiniteDimensional ℚ N ∧ (P.IsMaximal → (l : Zb) ∉ P →
      (IsPotCrystallineLocalLift w F P ρb (σ P) ∧ ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N → σ P g = 1) ∨
      (SerreNebentypus.T.StSh F P s ∧ ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N → s g = 1)) := fun P => by
    by_cases c : P.IsMaximal ∧ (l : Zb) ∉ P
    · rcases (hσ P c.1).2 with h | h
      · obtain ⟨e, he, hh⟩ := h.off c.2
        obtain ⟨N, fN, hN⟩ := exists_open_trivial_of_torsion h.lift.1 (fun g hg => mem_local_of_mem_inertia hg) l2 he hh
        exact ⟨N, fN, fun _ _ => .inl ⟨h, fun g a b => hN g ⟨a, b⟩⟩⟩
      · exact ⟨Ns, fNs, fun _ _ => .inr ⟨h.2, fun g a b => ks g ⟨a.2, b⟩⟩⟩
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
  choose P₁ st Y hst using sY
  let x : Ideal Zb → Rep 2 (Ol l) := fun P₀ g => Y P₀ * σ (P₁ P₀) ((st P₀)⁻¹ * g * st P₀) * (Y P₀)⁻¹
  obtain ⟨E₂, N, f₂, fN, fin⟩ := fC l L N₁ ι ρb B T₀ x l2 ra bigL fN₁
    (fun P m lP => by
      obtain ⟨P', a, t, ht, e⟩ := h3 P ⟨m, lP⟩
      exact ⟨P', a, t, ht, e⟩)
    (fun P hP => by
      obtain ⟨a, b, c, e, f⟩ := hst P hP
      have m := rT.1 _ a
      have pn := pnl _ m b
      exact ⟨(h1 P hP).1, (h1 P hP).2, x_all fL hFL c hb m b e f pn.lift (pn.ell b).1 (pn.ell b).2 fun _ _ => rfl⟩)
  obtain ⟨E, le₂, fE, lar, ent, ovE⟩ := exists_large_coefficientField fF T σ (fun P a => ⟨rT.1 P a, (hσ P (rT.1 P a)).1⟩) E₂ f₂ hb ⟨Nr, fNr, fun g hg hN => kr g ⟨hg, hN⟩⟩
  have hX : ∀ g ∈ Gal F, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g := fun g hg => exists_map_residue_eq_of_mem_range fE _ (ovE g hg)
  have ovr : ∀ H : Subgroup G, H ≤ Gal F → Over E H ρb := fun H h => ⟨hb.mono h, ⟨Nr, fNr, fun g hg hN => kr g ⟨h hg, hN⟩⟩,
    fun g hg a b => ovE g (h hg) a b⟩
  have dE : ∀ g ∈ Gal F, LocalLiftingRing.rs E (SerreNebentypus.eO w E g) * (ρb g).val.det = 1 := fun g hg => by
    rw [NebentypusFiniteness.residue_twistedCyclotomic₂ i w g, hiv]
    exact hdet' g hg
  have rd : SerreNebentypus.NebentypusResidualData w F T E ρb := ⟨l2, tw, ev, tF, fE, rT, nT, fun P m o h => cov P m (.inl h) o, ovr _ le_rfl, dE,
    fun P m o => unrF P m (by
      by_contra c
      exact cov P m (.inr c) o), Pg.irr_mono bigL.1 (inf_le_inf_right _ GLF)⟩
  choose Rv ρv hU using fun P : T => LocalLiftingRing.univEx l 2 E (loc F P.1) ρb fE (LocalLiftingRing.goodLoc l F P.1 lp fF (rT.1 _ P.2)) (ovr _ inf_le_right)
  let e : T → ℕ := fun P => if (l : Zb) ∈ P.1 then 3 + PerfectRingCohomology.deg l F P.1 else 3
  have ld : ∀ P : T, IsPotCrystallineLocalLift w F P.1 ρb (σ P.1) → LocalLiftingProblemData w E F P.1 ρb (Rv P) (ρv P) (σ P.1) := fun P pn => ⟨l2, fF, rT.1 _ P.2, fE, NebentypusFiniteness.teichmuller_restrict_decomposition tw, hU P,
    fun g hg => dE g hg.2, pn, fun g hg a b => ent _ P.2 g hg a b⟩
  have fam : ∀ P : T, ∃ Z : Set (Pt (Rv P)), (IsGeometricallyIrreducibleSet _ Z ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ Z) ∧ dI w (loc F P.1) (Rv P) (ρv P) ≤ van _ Z) ∧
      ((l : Zb) ∈ P.1 → ∀ y ∈ V _ (van _ Z), ∀ τ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) τ → simB PadicHodge.D 2 l F P.1 τ (σ P.1)) ∧
      ((l : Zb) ∉ P.1 → ∀ g ∈ Ine P.1 ⊓ Gal F, g ∈ Gal (Nv P.1) → ∀ a b,
        (((ρv P g).val - 1 : Matrix (Fin 2) (Fin 2) (Rv P).R) ^ 2) a b ∈ van _ Z) := fun P => by
    have m := rT.1 _ P.2
    by_cases lP : (l : Zb) ∈ P.1
    · obtain ⟨Z, a, b, c, d⟩ := fS l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P (pnl _ m lP)) lP (lar _ P.2)
      have he : e P = 3 + PerfectRingCohomology.deg l F P.1 := if_pos lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun _ => d, fun h => absurd lP h⟩
    · have he : e P = 3 := if_neg lP
      rcases hNv P.1 m lP with ⟨pn, h⟩ | ⟨st', h⟩
      · obtain ⟨Z, a, b, c, d⟩ := fW l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P pn) lP
        exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun h => absurd h lP, fun _ g x y => sq_mem (d g x (h g x y))⟩
      · obtain ⟨Z, a, b, c, d⟩ := lB l w E F P.1 i s (Rv P) (ρv P) (by omega) (NebentypusFiniteness.teichmuller_restrict_decomposition tw) ⟨fF, m, lP⟩ fE (fzS _ inf_le_right)
          (fun g hg => hdet g hg.2) (hU P) st'
        refine ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun h => absurd h lP, fun _ g x y p q => PolarisedDeformation.ca1.mem_van.2 fun t ht => ?_⟩
        exact congrFun₂ ((sq_map (t : (Rv P).R →+* Ql l) (ρv P g).val).symm.trans (d t ht g x (h g x y))) p q
  choose Z z1 z2 z3 using fam
  obtain ⟨σ', hσ', dσ, uσ, pσ⟩ := kw l w E F T ρb rd Rv ρv Z e hU z1 (cnt_T fF tF fun P m h => cov P m (.inl h))
    (finite_of_finite_over_extension₂ fE fL fN le0 (le_maximalRealSubfield_of_totallyReal₂ tF₀ h0L) w₀ hb hX (fun P m c => cov P m (.inr c)) outB nN (Nv := Nv)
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
end TotallyRealModularity.H
end
end
