import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.FlatLift
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open PolarisedDeformation (Lim Pt van V One Cls AreUniversalLocalLifts)
open PolarisedDeformation.mk1 (cs hom_cs cont_cs cont_conj₂ lift_iff aM)
open LocalLiftingRing.A (rr residueMap_algebraMap₃ mvPowerSeriesCompleteLocal)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.KhareWintenbergerLifts (Uni)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.NebentypusFiniteness
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma rs_zE_eq_map_toZMod (i : ZMod l →+* kl l) (z : ℤ_[l]) : rs E (SerreNebentypus.zE E z) = i (PadicInt.toZMod z) := by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have h := PadicInt.toZMod_spec z
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨y, hy⟩ := h
  rw [← ZMod.natCast_val] at hy
  set n := (PadicInt.toZMod z).val with hn
  have hz : z = (n : ℤ_[l]) + l * y := by rw [← hy]; ring
  have e : SerreNebentypus.zE E z = (n : OE E) + (l : OE E) * SerreNebentypus.zE E y := Subtype.ext (by
    rw [hz]
    simp [SerreNebentypus.zE])
  rw [e, map_add, map_mul, map_natCast, map_natCast, CharP.cast_eq_zero (kl l) l, zero_mul, add_zero,
    ← map_natCast i, hn, ZMod.natCast_zmod_val]

lemma residue_twistedCyclotomic₂ (i : ZMod l →+* kl l) (w : G → ℤ_[l]ˣ) (g : G) : rs E (SerreNebentypus.eO w E g) = i (SerreNebentypus.eZ w g) := by
  rw [SerreNebentypus.eO, SerreNebentypus.eZ, map_mul, map_mul, residue_cyclotomic_eq_map i g, rs_zE_eq_map_toZMod i]

lemma twistedCyclotomic_of_apply_eq_one {w : G → ℤ_[l]ˣ} {g : G} (h : w g = 1) : SerreNebentypus.eO w E g = PolarisedDeformation.integralCyclotomicChar E g := by
  have : SerreNebentypus.zE E 1 = 1 := Subtype.ext (by simp [SerreNebentypus.zE])
  rw [SerreNebentypus.eO, h, Units.val_one, this, mul_one]

lemma teichmuller_restrict_decomposition {w : G → ℤ_[l]ˣ} {F : Fld} {P : Ideal Zb} (h : SerreNebentypus.IsTeichmullerCharacter (Gal F) w) : SerreNebentypus.IsTeichmullerCharacter (loc F P) w := by
  obtain ⟨⟨a, N, b, c⟩, d⟩ := h
  exact ⟨⟨a.mono inf_le_right, N, b, fun g hg => c g ⟨hg.1.2, hg.2⟩⟩, fun g hg => d g hg.2⟩

lemma det_eq {w : G → ℤ_[l]ˣ} {F : Fld} {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} (h : IsHom (Gal F) r) (d : SerreNebentypus.Det w E (Gal F) r) {g : G}
    (hg : g ∈ Gal F) : (r g).val.det = algebraMap _ A.R (SerreNebentypus.eO w E g⁻¹) := by
  have a := d g⁻¹ (inv_mem hg)
  have b : (r g⁻¹).val.det * (r g).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, ← h _ (inv_mem hg) _ hg, inv_mul_cancel, hom_one h]
    simp
  calc (r g).val.det = (algebraMap _ A.R (SerreNebentypus.eO w E g⁻¹) * (r g⁻¹).val.det) * (r g).val.det := by rw [a, one_mul]
    _ = _ := by rw [mul_assoc, b, mul_one]

theorem fin_F {w : G → ℤ_[l]ˣ} {F K L : Fld} {T : Finset (Ideal Zb)} {U : Set (Ideal Zb)} {s : Rep 2 (ZMod l)} {ρb : Rep 2 (kl l)}
    (fd : FiniteDimensional ℚ_[l] E) (fK : FiniteDimensional ℚ K) (fL : FiniteDimensional ℚ L) (hFK : F ≤ K)
    (hw : ∀ g ∈ Gal K, w g = 1)
    (hs : IsHom (Gal F) s) (hb : IsHom (Gal F) ρb) (hX : ∀ g ∈ Gal F, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g)
    (h1 : ∀ g ∈ Gal F, s g = 1 → ρb g = 1) (mT : ∀ P ∈ T, P.IsMaximal) (mU : ∀ P ∈ U, P.IsMaximal) (lU : ∀ P ∈ U, (l : Zb) ∉ P)
    (cov : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ¬ PolarisedDeformation.GreenbergWilesCohomology.Out F T P)
    (cov2 : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P)
    (triv : ∀ P ∈ U, ∀ g ∈ loc K P, s g = 1) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {Z : ∀ P, Set (Pt (Rv P))}
    (lo : AreUniversalLocalLifts F ρb Rv ρv)
    (bx : ∀ P : T, (l : Zb) ∈ P.1 → ∀ y ∈ Z P, ∀ σ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) σ → TameTaylorWilesSystems.Box 2 1 F P.1 σ)
    (un : ∀ P : T, (l : Zb) ∉ P.1 → ∀ y ∈ Z P, ∀ g ∈ Ine P.1 ⊓ Gal F, s g = 1 → ((ρv P g).val.map y - 1) ^ 2 = 0)
    (fu : ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), IsDomain A.R → (l : A.R) = 0 → IsLift E (Gal K) ρb (maximalIdeal A.R) r →
      KhareWintenbergerLifts.Det E (Gal K) r → (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram K P r) →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lim (loc K P) ρb A r (TameTaylorWilesSystems.Box 2 1 K P)) →
      (∀ P ∈ U, Lim (loc K P) ρb A r (Uni K P)) → ∀ g ∈ Gal L, IsIntegral (OE E) (r g).val.trace) :
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) (γ : T → GL (Fin 2) A.R) f, IsDomain A.R → (l : A.R) = 0 → SerreNebentypus.IsNebentypusGlobalLift w F T ρb A r →
      (∀ P, One A (γ P)) → Cls F ρv r γ f → (∀ P, van _ (Z P) ≤ RingHom.ker (f P)) →
      ∀ g ∈ Gal F, IsIntegral (OE E) (r g).val.trace := by
  intro A r γ f dom l0 gl one cl kf g hg
  have le := Gal_anti hFK
  have tr : ∀ (P' : Ideal Zb) (S : Rep 2 (Ol l) → Prop), ¬ PolarisedDeformation.GreenbergWilesCohomology.Out F T P' →
      (∀ (P₀ : T) (x : G), x ∈ Gal F → P' = x • P₀.1 → ∀ X : GL (Fin 2) (OE E), ∀ y ∈ Z P₀, ∀ σ',
        IsPt (loc K P') (cj (map (aM (Rv P₀).R) X) (cs x (ρv P₀))) (y : (Rv P₀).R →+* Ql l) σ' → S σ') →
      Lim (loc K P') ρb A r S := fun P' S hO h => by
    simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
    obtain ⟨P₀, a, x, hx, rfl⟩ := hO
    obtain ⟨X, eX⟩ := hX x hx
    exact lim_tr hFK hx hb eX (lo ⟨P₀, a⟩).1 gl.lift (f ⟨P₀, a⟩) (γ ⟨P₀, a⟩) (one _) (cl ⟨P₀, a⟩) (kf ⟨P₀, a⟩)
      (h ⟨P₀, a⟩ x hx rfl X)
  have key : ∀ g ∈ Gal L, IsIntegral (OE E) (r g).val.trace := fu A r dom l0 (lift_mono gl.lift le)
    (fun x hx => by
      have := gl.det x (le hx)
      rwa [twistedCyclotomic_of_apply_eq_one (hw x hx)] at this)
    (fun P m nU nl x hx => gl.unr P m (cov2 P m nU nl) x ⟨hx.1, le hx.2⟩)
    (fun P m lP => tr P _ (cov P m lP) fun P₀ x hx e X y hy σ' hp => by
      subst e
      have lP₀ : (l : Zb) ∈ P₀.1 := (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 lP
      have hc : ∀ z ∈ loc K (x • P₀.1), x⁻¹ * z * x ∈ loc F P₀.1 := fun z hz => conj_mem hFK hx hz
      obtain ⟨⟨σ₀, h₀⟩, -⟩ := (LocalLiftingRing.ptInt l E (Rv P₀) y fd).2.2 2 _ ρb (ρv P₀) (lo P₀).1
      exact box_tr fK (mT _ P₀.2) lP₀ hc (bx P₀ lP₀ y hy σ₀ h₀) (pt_tr hc hp h₀))
    fun P hU => by
      by_cases hO : PolarisedDeformation.GreenbergWilesCohomology.Out F T P
      · exact lim_unr ⟨fK, mU P hU, lU P hU⟩ fd (fun x hx => h1 x (le hx.2) (triv P hU x hx))
          (lift_mono gl.lift (inf_le_right.trans le)) fun x hx => gl.unr P (mU P hU) hO x ⟨hx.1, le hx.2⟩
      · refine tr P _ hO fun P₀ x hx e X y hy σ' hp => uni_tr hp fun z hz => ?_
        subst e
        have lP₀ : (l : Zb) ∉ P₀.1 := fun h => lU _ hU ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
        have zF := le hz.2
        refine un P₀ lP₀ y hy _ (conj_mem_inertia₇ hFK hx hz) ?_
        rw [hs _ (mul_mem (inv_mem hx) zF) _ hx, hs _ (inv_mem hx) _ zF, triv _ hU z (mem_local_of_mem_inertia hz), mul_one, AutomorphyLiftingStatement.IsHom.inv hs hx,
          inv_mul_cancel]
  obtain ⟨m, hm, hgm⟩ := power_mem_aux fL g
  refine tr_int _ _ (det_eq gl.lift.hom gl.det hg) hm ?_
  have := key _ hgm
  rwa [hom_pow gl.lift.hom (hom_one gl.lift.hom) hg, Units.val_pow_eq_pow_val] at this
end TotallyRealModularity.NebentypusFiniteness
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open PolarisedDeformation (Lim Pt van V One Cls AreUniversalLocalLifts IsGeometricallyIrreducibleSet quotientKrullDim)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.SerreNebentypus

theorem liftOf : T.LiftOf := by
  rintro fw Sh ⟨C₁, hPMR⟩ keep ⟨C₂, hBig⟩ kw lA lB dich ⟨C₃, hLL⟩ ⟨C₄, hFU⟩
  refine ⟨C₁ + C₂ + C₃ + C₄ + 5, ?_⟩
  intro l _ w F r tF hC spl nb res ord
  have lp : l.Prime := Fact.out
  have l5 : 5 ≤ l := by omega
  have fF := tF.1
  have uF : UnramIn l F := Pg.unramIn_of_SplC spl
  obtain ⟨F₀, sF, tF₀, uF₀, w₀, res₀⟩ := fw l w F r l5 tF uF nb res
  have fF₀ := tF₀.1
  have pp : IsPotentiallyFlat F₀ r := Sh l F₀ r l5 fF₀ uF₀ res₀.fz res₀.det ord
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  let i : ZMod l →+* kl l := ZMod.castHom (dvd_refl l) (kl l)
  obtain ⟨hr, Nr, fNr, kr⟩ := res.fz
  obtain ⟨B₁, hB₁⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fNr
  have unrF : ∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → Unram F P r := fun P m o g hg => kr g ⟨hg.2, hB₁ P m o hg.1⟩
  let B₀ := B₁.erase l
  obtain ⟨K, E₀, nK, U, π, hM, hU1, hU2, -⟩ := hPMR l F₀ F₀ F₀ ι r B₀ tF₀ (by omega) uF₀ res₀ pp (by simp [B₀]) fF₀ fF₀
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  have hFK : F ≤ K := sF.1.trans hM.gal.1
  let s : Rep 2 (ZMod l) := dual r
  let ρb : Rep 2 (kl l) := push i s
  have hs : IsHom (Gal F) s := LocalLiftingRing.IsHom.dual hr
  have hb : IsHom (Gal F) ρb := LocalLiftingRing.IsHom.push i hs
  have s1 : ∀ g, r g = 1 → s g = 1 := fun g => DecompositionGroupFamilies.dual_one
  have hb1 : ∀ g, s g = 1 → ρb g = 1 := fun g h => by simp [ρb, push, h]
  have hd : ∀ g ∈ Gal F, eZ w g * (s g).val.det = 1 := fun g hg => by rw [← res.det g hg]; exact dual_det g
  choose R₀ hR₀ using fun g => exists_map_residue_eq (ρb g)
  have hR : red R₀ = ρb := funext hR₀
  have dualL : ∀ H, DualRed H R₀ r := fun H => ⟨i, 1, fun g _ => by
    rw [hR]; simp only [inv_one, Units.val_one, one_mul, mul_one]; rfl⟩
  have bs := hM.bs
  have imaginaryQuadratic₂ : ImaginaryQuadratic E₀ := by
    obtain ⟨-, ⟨d, δ, hd, h2, e⟩, -⟩ := bs
    exact ⟨d, δ, by omega, h2, e⟩
  have fE := imaginaryQuadratic₂.fd
  have gL : GalOver F₀ (K ⊔ E₀) := Pg.go_sup hM.gal fun g _ h hh => Pg.conj_mem_galois_imaginaryQuadratic imaginaryQuadratic₂ g hh
  have uL := Pg.unramIn_sup hM.unr (Pg.unramIn_of_SplC hM.spl)
  obtain ⟨rL, -, c, hc, e1, e2⟩ := keep l F₀ (K ⊔ E₀) r l5 inferInstance gL uL res₀
  obtain ⟨bg, -⟩ := hBig l (K ⊔ E₀) R₀ r (by omega) rL (dualL _)
  rw [hR] at bg
  have cg := hM.cg R₀ (dualL _)
  rw [hR] at cg
  have tr0 : (ρb c).val.trace = 0 := by
    have := Pg.red_tr (dualL (Gal (K ⊔ E₀))) hc e2
    rwa [hR] at this
  obtain ⟨E₁, f₁, hE₁⟩ := hFU l K E₀ ι U π ρb bs (by omega) hM.unr hM.spl hM.lv hM.lev cg (hb.mono (Gal_anti hFK)) bg
    ⟨c, hc, Pg.eps_neg e1, tr0⟩ fun P h g hg => hb1 _ (s1 _ (hM.triv P h g hg))
  obtain ⟨T, rT, nT, mem, cov⟩ := T_ex (l := l) fF B₀
  obtain ⟨E, le1, fE', lg⟩ := E_ex fF E₁ f₁ T
  have hX : ∀ g, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g := fun g => exists_map_residue_eq_map fE' i (s g)
  have ovr : ∀ H : Subgroup G, H ≤ Gal F → Over E H ρb := fun H h => ⟨hb.mono h, ⟨Nr, fNr, fun g hg hN => hb1 _ (s1 _ (kr g ⟨h hg, hN⟩))⟩,
    fun g _ a b => by
      obtain ⟨X, e⟩ := hX g
      exact ⟨X.val a b, by rw [← e]; rfl⟩⟩
  have out : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P ∧ Off B₁ P := fun P m o => by
    have nl : (l : Zb) ∉ P := fun h => cov P m (.inl h) o
    refine ⟨nl, fun p hp pp h => ?_⟩
    by_cases e : p = l
    · exact nl (e ▸ h)
    · exact cov P m (.inr fun o' => o' p (Finset.mem_erase.2 ⟨e, hp⟩) pp h) o
  have rd : NebentypusResidualData w F T E ρb := ⟨by omega, nb.tch, nb.even, tF, fE', rT, nT, fun P m o => (out P m o).1, ovr _ le_rfl, fun g hg => by
      have e : (ρb g).val.det = i (s g).val.det := (RingHom.map_det i (s g).val).symm
      rw [e, NebentypusFiniteness.residue_twistedCyclotomic₂ i w g, ← map_mul, hd g hg, map_one],
    fun P m o g hg => hb1 _ (s1 _ (unrF P m (out P m o).2 g hg)),
    Pg.irr_mono bg.1 (inf_le_inf_right _ (Gal_anti (sF.1.trans gL.1)))⟩
  choose Rv ρv hU using fun P : T => LocalLiftingRing.univEx l 2 E (loc F P.1) ρb fE' (LocalLiftingRing.goodLoc l F P.1 lp fF (rT.1 _ P.2)) (ovr _ inf_le_right)
  let e : T → ℕ := fun P => if (l : Zb) ∈ P.1 then 4 else 3
  have fam : ∀ P : T, ∃ Z : Set (Pt (Rv P)), (IsGeometricallyIrreducibleSet _ Z ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ Z) ∧ dI w (loc F P.1) (Rv P) (ρv P) ≤ van _ Z) ∧
      ((l : Zb) ∈ P.1 → ∀ y ∈ V _ (van _ Z), ∀ σ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) σ → TameTaylorWilesSystems.Box 2 1 F P.1 σ) ∧
      ((l : Zb) ∉ P.1 → ∀ y ∈ Z, ∀ g ∈ Ine P.1 ⊓ Gal F, s g = 1 → ((ρv P g).val.map y - 1) ^ 2 = 0) := fun P => by
    have m := rT.1 _ P.2
    have tl : IsTeichmullerCharacter (loc F P.1) w := NebentypusFiniteness.teichmuller_restrict_decomposition nb.tch
    by_cases lP : (l : Zb) ∈ P.1
    · have dp := spl P m lP
      obtain ⟨Z, a, b, c', d⟩ := hLL l w E F P.1 i r (Rv P) (ρv P) (by omega) fF m lP dp fE' (lg P P.2) tl
        (fun g hg => nb.unr P.1 m lP g ⟨hg, dp (Ine_le_Dec P.1 hg)⟩)
        ⟨hr.mono inf_le_right, Nr, fNr, fun g hg => kr g ⟨hg.1.2, hg.2⟩⟩ (fun g hg => res.det g hg.2) (ord P m lP) (hU P)
      have he : e P = 4 := if_pos lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c'⟩, fun _ => d, fun h => absurd lP h⟩
    · have away : TameTaylorWilesSystems.Away l F P.1 := ⟨fF, m, lP⟩
      have fz : EllipticTateModule.IsOpenKernelHom (loc F P.1) s := ⟨hs.mono inf_le_right, Nr, fNr, fun g hg => s1 _ (kr g ⟨hg.1.2, hg.2⟩)⟩
      have dh : ∀ g ∈ loc F P.1, eZ w g * (s g).val.det = 1 := fun g hg => hd g hg.2
      have fm : TotallyRealModularity.SerreNebentypus.T.Fam w F P.1 s (Rv P) (ρv P) := (dich l F P.1 s l5 away fz).elim
        (fun h => lA l w E F P.1 i s _ _ l5 tl away fE' fz dh (hU P) h) (fun h => lB l w E F P.1 i s _ _ l5 tl away fE' fz dh (hU P) h)
      obtain ⟨Z, a, b, c', d⟩ := fm
      have he : e P = 3 := if_neg lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c'⟩, fun h => absurd h lP, fun _ => d⟩
  choose Z h1 h2 h3 using fam
  have fK : FiniteDimensional ℚ K := inferInstance
  have cnt : 3 * T.card + Module.finrank ℚ F ≤ ∑ P, e P := by
    have a := card_T fF rT (fun P m h => cov P m (.inl h)) spl
    have b : ∑ P, e P = _ := sum_e (l := l) T
    omega
  obtain ⟨σ, hσ, dσ, uσ, pσ⟩ := kw l w E F T ρb rd Rv ρv Z e hU h1 cnt
    (NebentypusFiniteness.fin_F fE' fK inferInstance hFK (fun g hg => w₀ g (Gal_anti hM.gal.1 hg)) hs hb (fun g _ => hX g) (fun g _ => hb1 g) rT.1
      hM.lv.max hM.lv.ne (fun P m h => cov P m (.inl h))
      (fun P m nU nl P' a sm => by
        obtain ⟨x, -, rfl⟩ := sm
        rcases mem P' a with h | h
        · exact nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
        · exact nU (hU1 _ m fun o => h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 o)))
      (fun P h g hg => s1 _ (hM.triv P h g hg)) hU
      (fun P lP y hy σ p => h2 P lP y (fun a ha => PolarisedDeformation.ca1.mem_van.1 ha y hy) σ p) h3 (hE₁ E le1 fE'))
  refine ⟨σ, hσ.1, ⟨insert l B₀, fun P m o => uσ P m fun P' a sm => ?_⟩, dσ, fun P m lP => ?_, ⟨i, 1, fun g hg => ?_⟩⟩
  · obtain ⟨x, -, rfl⟩ := sm
    rcases mem P' a with h | h
    · exact o l (Finset.mem_insert_self _ _) lp ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
    · exact h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 fun p hp pp => o p (Finset.mem_insert_of_mem hp) pp)
  · have hO := cov P m (.inl lP)
    simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
    obtain ⟨P₀, a, x, hx, rfl⟩ := hO
    obtain ⟨γ, y, hy, hp⟩ := pσ ⟨P₀, a⟩
    have lP₀ : (l : Zb) ∈ P₀ := (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 lP
    have hom := hσ.1.1
    refine box_tr fF (rT.1 _ a) lP₀ (fun z hz => conj_mem le_rfl hx hz) (h2 ⟨P₀, a⟩ lP₀ y hy _ hp) (X := σ x * γ⁻¹) fun z hz => ?_
    have zF : z ∈ Gal F := hz.2
    simp only [cj]
    rw [hom _ (mul_mem (inv_mem hx) zF) _ hx, hom _ (inv_mem hx) _ zF, AutomorphyLiftingStatement.IsHom.inv hom hx]
    group
  · rw [hσ.2 g hg]
    simp only [inv_one, Units.val_one, one_mul, mul_one]
    rfl
end TotallyRealModularity.SerreNebentypus
end
end
