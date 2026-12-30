import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ChainOfCongruences
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial Module PolarisedDeformation PolarisedDeformation.th1 Filter

noncomputable section
namespace DerivedPatching.LiftingTheoremHelpers
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem norm_gt {F : Fld} [NumberField F] (w : TameTaylorWilesSystems.Pl F) : 1 < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem not_mod {n N : ℕ} (h1 : 1 < n) (hN : n ≤ N) : ¬ n ≡ 1 [MOD l ^ N] := by
  intro h
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  have h2 : N < l ^ N := Nat.lt_pow_self hl
  have h3 : n % l ^ N = 1 % l ^ N := h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  omega

theorem ev_out {W : Type} (nm : W → ℕ) (hn : ∀ w, 1 < nm w) (Z : ℕ → Set W)
    (far : ∀ N, ∀ w ∈ Z N, nm w ≡ 1 [MOD l ^ N]) (w : W) : ∀ᶠ N in atTop, w ∉ Z N :=
  (eventually_ge_atTop (nm w)).mono fun _ h hw => not_mod (hn w) h (far _ _ hw)

theorem ev_supp {W R : Type} [CommRing R] (Z : ℕ → Set W) (h : ∀ w, ∀ᶠ N in atTop, w ∉ Z N)
    (f : MvPolynomial W R) : ∀ᶠ N in atTop, f ∈ supported R (Z N)ᶜ := by
  have h1 := (eventually_all_finset f.vars).2 fun w _ => h w
  exact h1.mono fun N hN => mem_supported.2 fun w hw => hN w (by simpa using hw)

def zO {A : CompleteNoetherianLocalAlgebra E} (z : Pt A) : A.R →+* Ol l :=
  (z : A.R →+* Ql l).codRestrict (Ol l) fun r => mem_padicClosureIntegers_iff_norm_le_one₂.2 (pt_le A z r)

theorem pt_loc {H H' : Subgroup G} (hH : H ≤ H') {Rv R₀ : CompleteNoetherianLocalAlgebra E} {ρv : Rep 2 Rv.R} {r₀ : Rep 2 R₀.R}
    {y : Pt Rv} {z : Pt R₀} {β : GL (Fin 2) R₀.R} {γ : GL (Fin 2) (Ol l)} {σ : Rep 2 (Ol l)}
    (hy : ∀ g ∈ H, ∀ i j, y ((ρv g).val i j) = z ((cj β r₀ g).val i j))
    (hz : IsPt H' r₀ (z : R₀.R →+* Ql l) (cj γ σ)) :
    IsPt H ρv (y : Rv.R →+* Ql l) (cj (Matrix.GeneralLinearGroup.map (zO z) β * γ) σ) := by
  intro g hg
  have e1 : Matrix.GeneralLinearGroup.map (z : R₀.R →+* Ql l) β = Matrix.GeneralLinearGroup.map
      (algebraMap (Ol l) (Ql l)) (Matrix.GeneralLinearGroup.map (zO z) β) := by
    ext i j; rfl
  have e2 : push (y : Rv.R →+* Ql l) ρv g = push (z : R₀.R →+* Ql l) (cj β r₀) g := by
    ext i j; exact hy g hg i j
  have e3 := hz g (hH hg)
  have e4 : push (z : R₀.R →+* Ql l) (cj β r₀) g = Matrix.GeneralLinearGroup.map (z : R₀.R →+* Ql l) β *
      push (z : R₀.R →+* Ql l) r₀ g * (Matrix.GeneralLinearGroup.map (z : R₀.R →+* Ql l) β)⁻¹ := by
    simp [push, cj, map_mul, map_inv]
  rw [e2, e4, e3, e1]
  simp [gen, cj, map_mul, map_inv, mul_assoc]

theorem lcP_cj_of_lcP {F : Fld} [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) {τ : G} {σ : Rep 2 (Ol l)}
    (X : GL (Fin 2) (Ol l)) (hr : IsRep (loc F P) σ) (h : LcP F P τ σ) : LcP F P τ (cj X σ) := by
  unfold LcP at h ⊢
  split_ifs at h ⊢ with hl
  · exact th3.box_iso ⟨inferInstance, hP, hl⟩ hr (isRep_conjRep₂ hr X)
      ⟨Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X, fun g _ => by
        simp [gen, cj, map_mul, map_inv]⟩ h
  · show ((X * σ τ * X⁻¹).val - 1) ^ 2 = 0
    have e : (X * σ τ * X⁻¹).val - 1 = X.val * ((σ τ).val - 1) * X⁻¹.val := by
      simp [mul_sub, sub_mul]
    have u : X⁻¹.val * X.val = 1 := by simp
    have e2 : (X.val * ((σ τ).val - 1) * X⁻¹.val) ^ 2 = X.val * ((σ τ).val - 1) ^ 2 * X⁻¹.val := by
      rw [sq, sq]
      simp only [mul_assoc]
      rw [← mul_assoc X⁻¹.val X.val, u, one_mul]
    rw [e, e2, h]; simp

theorem over_mono {H H' : Subgroup G} (h : H ≤ H') {ρb : Rep 2 (kl l)} (o : Over E H' ρb) : Over E H ρb := by
  obtain ⟨N, a, b⟩ := o.2.1
  exact ⟨fun x hx y hy => o.1 x (h hx) y (h hy), ⟨N, a, fun g hg => b g (h hg)⟩, fun g hg => o.2.2 g (h hg)⟩

theorem rep_mono {H H' : Subgroup G} (h : H ≤ H') {ρ : Rep 2 (Ol l)} (r : IsRep H' ρ) : IsRep H ρ :=
  ⟨fun x hx y hy => r.1 x (h hx) y (h hy), r.2.mono h⟩

theorem lam_eq {π : OE E} (h1 : ‖(π : Ql l)‖ < 1) (h2 : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → π ∣ o) :
    maximalIdealExtension₂ E (OE E) = Ideal.span {π} := by
  refine le_antisymm (Ideal.span_le.2 ?_) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span ⟨π, h1, rfl⟩))
  rintro s ⟨o, ho, e⟩
  have e' : s = o := e
  rw [e']
  exact Ideal.mem_span_singleton.2 (h2 o ho)

theorem fin_lam (fd : FiniteDimensional ℚ_[l] E) (r : ℕ) : Finite (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) := by
  obtain ⟨π, -, h1, h2⟩ := unif fd
  have hk : maximalIdealExtension₂ E (OE E) = RingHom.ker (rs E) := by
    rw [lam_eq h1 h2]
    refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 (residue_eq_zero_iff_norm_lt_one₃.2 h1))) fun o ho => ?_
    exact Ideal.mem_span_singleton.2 (h2 o (residue_eq_zero_iff_norm_lt_one₃.1 (RingHom.mem_ker.1 ho)))
  have := (oEx l E fd).1
  have h3 : Finite (OE E ⧸ maximalIdealExtension₂ E (OE E)) := by
    rw [hk]; exact Finite.of_equiv _ (RingHom.quotientKerEquivRange (rs E)).symm.toEquiv
  have := noethO fd
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) r

theorem tors_lam (r : ℕ) (x : OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) : l ^ r • x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
    (show (l : OE E) ∈ maximalIdealExtension₂ E (OE E) from Ideal.subset_span ⟨l, norm_natCast_coefficientRing_lt_one, rfl⟩) r))

omit [Fact l.Prime] in
theorem sum_le {T : Finset (Ideal Zb)} (e : T → ℕ) {m : ℕ}
    (he : ∀ P : T, e P ≤ 4 + if (l : Zb) ∈ P.1 then 1 else 0)
    (hc : (T.filter fun P => (l : Zb) ∈ P).card ≤ m) : ∑ v, e v ≤ 4 * T.card + m := by
  calc ∑ v, e v ≤ ∑ v : T, (4 + if (l : Zb) ∈ v.1 then 1 else 0) := Finset.sum_le_sum fun v _ => he v
    _ = ∑ P ∈ T, (4 + if (l : Zb) ∈ P then 1 else 0) :=
      Finset.sum_coe_sort T fun P => 4 + if (l : Zb) ∈ P then 1 else 0
    _ = 4 * T.card + (T.filter fun P => (l : Zb) ∈ P).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_filter]; simp [mul_comm]
    _ ≤ _ := by omega

theorem point_vanishes_on_sum_of_local_ideals {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {Ri : CompleteNoetherianLocalAlgebra E} (f : ∀ v, (Rv v).R →ₐ[OE E] Ri.R)
    (I : ∀ v, Ideal (Rv v).R) (Ψ : Pt Ri) (h : ∀ v, Ψ.comp (f v) ∈ V _ (I v)) :
    ∀ x ∈ loI f I, Ψ x = 0 := by
  have h1 : loI f I ≤ RingHom.ker Ψ := iSup_le fun v => Ideal.map_le_iff_le_comap.2 fun a ha =>
    Ideal.mem_comap.2 (RingHom.mem_ker.2 (RingHom.mem_ker.1 (h v ha)))
  exact fun x hx => RingHom.mem_ker.1 (h1 hx)

def pointThroughLevel {RN R₀ Ri : CompleteNoetherianLocalAlgebra E} {h₀ : ℕ} (p : Ri.R →ₐ[OE E] (psC RN h₀).R) (a : RN.R →ₐ[OE E] R₀.R) (z : Pt R₀) : Pt Ri :=
  { toRingHom := (z : R₀.R →+* Ql l).comp ((a : RN.R →+* R₀.R).comp
      ((MvPowerSeries.constantCoeff (R := RN.R) (σ := Fin h₀)).comp (p : Ri.R →+* (psC RN h₀).R)))
    commutes' := fun o => by
      show z (a (MvPowerSeries.constantCoeff (R := RN.R) (p (algebraMap _ _ o)))) = _
      rw [p.commutes]
      erw [MvPowerSeries.algebraMap_apply]
      simp [a.commutes, z.commutes] }

section su
variable {F : Fld} [NumberField F] {B : Finset ℕ} {U : Set (Ideal Zb)} {D : Finset (TameTaylorWilesSystems.Pl F)}
  {T : Finset (Ideal Zb)} {R : Rep 2 (Ol l)} {τ : Ideal Zb → G} {ζ : (OE E)ˣ}
  {cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} {a₀ : HeckePolynomialComparisonPlaces l F B U → OE E}

theorem liftingSetup_mem_of_not_over_l (S : LiftingSetup F B U D T E R τ ζ cU ϖ a₀) {P : Ideal Zb} (hP : P ∈ T) (hl : (l : Zb) ∉ P) : P ∈ U := by
  by_contra h
  exact ((S.cov P (S.residualCondition.reps.1 P hP)).2 ⟨h, hl⟩) P hP ⟨1, one_mem _, by simp⟩

theorem liftingSetup_local_condition (S : LiftingSetup F B U D T E R τ ζ cU ϖ a₀) {P : Ideal Zb} (hP : P ∈ T) : LcP F P (τ P) R := by
  have m := S.residualCondition.reps.1 P hP
  unfold LcP; split_ifs with hl
  · exact S.tg.box P m hl
  · exact S.tg.uni P (liftingSetup_mem_of_not_over_l S hP hl) _ (S.gen P hP hl).1

theorem liftingSetup_tame_properties (S : LiftingSetup F B U D T E R τ ζ cU ϖ a₀) {P : Ideal Zb} (hP : P ∈ T) (hl : (l : Zb) ∉ P) :
    loc F P ≤ Gal (cyc l) ∧ (∀ g ∈ loc F P, red R g = 1) ∧ TameTaylorWilesSystems.GeneratesProLInertia l F P (τ P) ∧ ζ ^ l = 1 ∧ ζ ≠ 1 := by
  have u := liftingSetup_mem_of_not_over_l S hP hl
  exact ⟨(S.lv.q P u).trans (IntermediateField.fixingSubgroup_antitone
    (mk2.cyc_mono (dvd_pow_self l two_ne_zero))), S.tg.triv P u, S.gen P hP hl, S.zeta⟩

theorem c_one (hf : A1f) (S : LiftingSetup F B U D T E R τ ζ cU ϖ a₀) (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) {j : ℕ}
    (hj : 3 * finrank ℚ (kp F) < j) :
    Nat.card (PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ 1) j)) = 1 := by
  have := fin_lam S.residualCondition.fd 1
  have h := (hf l F (OE E) D 1 _ ϖ Y₀ (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ 1) j Fact.out S.bs
    ⟨by have := S.lrg.1; omega, S.lrg.2⟩ inferInstance ⟨1, tors_lam 1⟩).2 hj
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨0⟩⟩

theorem frob_ex (w : TameTaylorWilesSystems.Pl F) : ∃ P φ, TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ := by
  obtain ⟨P, o⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ w
  have := o.1
  obtain ⟨φ, hφ⟩ := exists_frob F P
  exact ⟨P, φ, o, hφ⟩

end su
end DerivedPatching.LiftingTheoremHelpers
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial Module PolarisedDeformation PolarisedDeformation.th1 Filter
open DerivedPatching DerivedPatching.LiftingTheoremHelpers

theorem DerivedPatching.A.lifting_theorem_core_of_components (hAT : C.TowerPatching₂) (hI : C.IharaCompletedTensor) (hL : G.Loc) (hU : G.Univ) (hA : G.AdEx) (hW : G.GWc)
    (hf : A1f) (hZ : B.Zpt) (hP : A.Pts) (hLev : A.Lev) (hB : A.Bas) : A.Core := by
  obtain ⟨C₀, hC⟩ := hL
  refine ⟨C₀, ?_⟩
  intro l _ E F _ B U D T R τ ζ cU ϖ a₀ δ Y₀ u₀ u hLg S h2 hu₀ hO2 hAmp hu
  have residualCondition := S.residualCondition
  have fd := residualCondition.fd
  have hloc := fun P : T => hC l E F P.1 (red R) (τ P.1) ζ R hLg inferInstance fd (residualCondition.reps.1 _ P.2)
    (S.large _ P.2) (over_mono inf_le_right residualCondition.ovr) ⟨rep_mono inf_le_right S.tg.rep, fun _ _ => rfl⟩
    (liftingSetup_local_condition S P.2) (liftingSetup_tame_properties S P.2)
  choose Rv ρv I e hun hkd hirr hvan hia hle hpts hcut using hloc
  have cut : Cut F (red R) τ ζ ρv (fun k P => I P k) := fun P k A B σ j γ t f a b c d e' =>
    hcut P k A B σ j γ t f a b c d e'
  obtain ⟨⟨R₀, r₀, un⟩, -⟩ := hU l E F T (red R) 0 0 emptyPrimeFamily residualCondition (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨⟨Da⟩, hDa⟩ := hA l E F T (red R) residualCondition
  have gw := hW l (kp F) F Da.k _ _ Da.a Da.a' Da.B T ∅ (fun _ => 0) (hDa Da).1 ⟨by simp, by simp⟩
    (by simp) (by simp) (by simp) (by simp)
  have e0 : (fun P : Ideal Zb => Da.B ((fun _ => (0 : sl2 Da.k)) P)) = fun _ => 0 := by
    funext P; exact map_zero _
  rw [e0] at gw
  obtain ⟨-, gfin, -⟩ := gw
  obtain ⟨q, hq1, hq2⟩ : ∃ q, finrank Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T ∅ fun _ => 0)) ≤ q ∧
    3 * finrank ℚ (kp F) ≤ q := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨g, hg⟩ : ∃ g, q = g + 3 * finrank ℚ (kp F) := ⟨q - 3 * finrank ℚ (kp F), by omega⟩
  obtain ⟨⟨Ri, f, x, cop⟩, -⟩ := PolarisedDeformation.C.cop l E T Rv g fd
  have iha := hI l E T Rv g Ri f x (fun k P => I P k) e fd cop (fun k v => hkd v k) hirr hvan hia
  have hsum := sum_le (l := l) e hle S.card
  choose Pw φw hov hfr using fun w : HeckePolynomialComparisonPlaces l F B U => frob_ex (F := F) w.1
  obtain ⟨t, ht⟩ : ∃ t : HeckePolynomialComparisonPlaces l F B U → R₀.R, ∀ w, t w = (r₀ (φw w)⁻¹).val.trace := ⟨_, fun _ => rfl⟩
  obtain ⟨hDn, hJ⟩ := hB l E F B U D T R τ ζ cU ϖ a₀ δ R₀ r₀ Y₀ t S h2 un
    fun w => ⟨Pw w, φw w, hov w, hfr w, ht w⟩
  let 𝔞 : ℕ → ℕ → Set (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (OE E)) :=
    fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j
  obtain ⟨j₀, hj₀⟩ := hO2
  obtain ⟨occ, z₀, hz₀⟩ := hZ l E R₀ _ t (δ + 1) j₀ 𝔞 u₀ fd hDn hu₀ (fun r => hJ j₀ r) hj₀
  have hz₀' : (fun w => z₀ (t w)) = u₀ := funext hz₀
  obtain ⟨z, γ, hz⟩ := hP l E F T R R₀ r₀ residualCondition S.tg.rep S.tg.det
    (fun P m o => S.tg.unr P m ((S.cov P m).1 o).1 ((S.cov P m).1 o).2) un
  have hzt : (fun w => z (t w)) = u := funext fun w => by
    rw [ht w]
    exact (th1.tr_pt hz (inv_mem (hfr w).1)).trans (hu w _ _ (hov w) (hfr w)).symm
  have hlev := fun N => hLev l E F B U D T R τ ζ cU ϖ a₀ q N g δ Rv ρv Ri f x R₀ r₀ (fun k P => I P k) Y₀ Da
    S h2 gfin hq1 hg.le hun cut cop un
  choose L Z hLZ using hlev
  have hout : ∀ w, ∀ᶠ N in atTop, w ∉ Z N :=
    ev_out (l := l) (fun w : HeckePolynomialComparisonPlaces l F B U => Ideal.absNorm w.1.asIdeal) (fun w => norm_gt w.1) Z
      fun N => (hLZ N).far
  have res : ∃ j, EigensystemOccurs₂ 𝔞 (fun w => z (t w)) j := by
    refine hAT l E Ri R₀ _ q (4 * T.card) δ (g + ∑ v, e v) (finrank ℚ (kp F)) (finrank ℚ (kp F))
      (3 * finrank ℚ (kp F)) _ _ t 𝔞 L z₀ z fd (by omega) iha hDn (fun j hj => c_one hf S Y₀ hj) ?_ ?_ ?_ ?_
    · intro w
      exact (hout w).mono fun N hN => ((hLZ N).tr w hN _ _ (hov w) (hfr w)).trans (ht w).symm
    · intro y j r
      filter_upwards [ev_supp Z hout y, eventually_ge_atTop r] with N h1 h3
      exact (hLZ N).ann y h1 j r h3
    · rw [hz₀']
      exact ⟨⟨j₀, occ⟩, fun j h => by have := hAmp j h; omega⟩
    · intro N y hy
      obtain ⟨β, -, hβ⟩ := (hLZ N).lc
      refine point_vanishes_on_sum_of_local_ideals f _ (pointThroughLevel (L N).p (L N).a z) (fun P => ?_) y hy
      have hp := pt_loc (inf_le_right : loc F P.1 ≤ Gal F) (ρv := ρv P)
        (y := (pointThroughLevel (L N).p (L N).a z).comp (f P)) (fun g hg i j => congrArg z (hβ P g hg i j)) hz
      exact hpts P _ _ hp (lcP_cj_of_lcP (residualCondition.reps.1 _ P.2) _ (rep_mono inf_le_right S.tg.rep) (liftingSetup_local_condition S P.2))
  rw [hzt] at res
  exact res

end
