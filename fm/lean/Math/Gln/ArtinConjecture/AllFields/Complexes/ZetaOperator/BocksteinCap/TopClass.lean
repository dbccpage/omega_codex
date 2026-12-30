import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.BocksteinCap.WordCocycle
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Coordinates
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.EndMap
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.BocksteinCap
open Matrix Ch ArtinAllFields.Cx AmalgamFibre
open scoped RankOneChains.RankOneCoordinates
open RankOneChains (Pic)
open ArtinSoluble.Z.K (map_cob cob_map cob_cons cob_mul)
variable {p q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)}
  {σ : Fin (r + 1)} {τ : Fin (r + 1) → Chr q K} {χ : (Af K)ˣ →* Rˣ}

theorem toOne_of (ok : RankOneChains.Ok p S χ) (h s c) : (unitSys X S χ).map (X.one S χ) .plain (· • point (n := 0) X S χ (1, h)) (Sys.of _ s c) =
    c • RankOneChains.gen X S χ h (s.map .plain) :=
  ((AmalgamCycle.isMap_toOne ok h).map_of (s := s) (a := c) trivial).trans (((X.one S χ).isCo_of.lin _).smul c _ (AmalgamCycle.point_mem (n := 0) ok (1, h)))

theorem exists_proj (ok : RankOneChains.Ok p S χ) : ∃ F : (X.one S χ).Ch →ₗ[R] (unitSys X S χ).Ch, IsHom 0 F ∧
    ∀ (c : Pic X S) s, F (RankOneChains.gen X S χ c.out s) = Sys.of _ (s.map Vx.g) 1 := by
  have v : (unitSys X S χ).Valid := by apply AmalgamCycle.valid_units
  obtain ⟨F, hF⟩ := RankOneChains.gen_lift X ok (fun _ s => (LinearMap.toSpanSingleton R _ ((unitSys X S χ).of (s.map Vx.g) 1)).toAddMonoidHom)
    (fun _ => by ext; simp) fun γ m _ s a => by
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, AmalgamCycle.of_one]
      rw [← v.of_act ⟨γ, m⟩ (s := s.map Vx.g) (a := a) trivial, List.map_map, List.map_map]; rfl
  obtain ⟨F, hF⟩ : ∃ F : (X.one S χ).Ch →ₗ[R] (unitSys X S χ).Ch, ∀ (c : Pic X S) s, F (RankOneChains.gen X S χ c.out s) = Sys.of _ (s.map Vx.g) 1 :=
    ⟨⟨⟨F, map_add F⟩, fun a => RankOneChains.gen_ind X ok (by simp [smul_smul, hF]) (by simp +contextual)⟩, fun c s => by simpa using hF c s 1⟩
  have D := RankOneChains.RankOneCoordinates.isDifferentialGraded_one (S := S) (χ := χ) X
  refine ⟨F, ⟨fun n x m => ?_, RankOneChains.gen_ind X ok (fun a c s => ?_) (by simp +contextual)⟩, hF⟩
  · rw [← D.part_self m]; clear m; revert x
    refine RankOneChains.gen_ind X ok (fun a c s => ?_) fun _ _ a b => by rw [map_add, map_add]; exact add_mem a b
    rw [map_smul, map_smul, D.part_apply n (i := s.length - 1) (x := RankOneChains.gen X S χ c.out s) (Sys.of_mem (by omega))]
    split_ifs
    · exact v.isDifferentialGraded₂.smul_mem _ (hF c s ▸ Sys.of_mem (by rw [List.length_map]; omega))
    · simp
  · simp only [Sys.d_smul, map_smul, RankOneChains.d_gen X ok, map_cob, hF, v.d_of (s := s.map Vx.g) (a := 1) trivial, cob_map]

theorem fix_map_apply {M N : Type} [AddCommGroup M] [Module (Cyc R q) M] [AddCommGroup N] [Module (Cyc R q) N] (F : M →ₗ[Cyc R q] N) (y k) :
    Fix.map F y k = F (y k) := rfl

theorem mem_of_hom {M N : Type} [AddCommGroup M] [DifferentialGrading M] [AddCommGroup N] [DifferentialGrading N] {f : M → N} (h : IsHom 0 f) {n x} (m : x ∈ DifferentialGrading.X n) : f x ∈ DifferentialGrading.X n := by
  simpa using h.deg m

theorem top_add (x y) : top (R := R) X S σ τ (x + y) = top X S σ τ x + top X S σ τ y := by simp only [top, map_add]

theorem top_of (s c) : top (R := R) X S σ τ (Sys.of _ s c) = wordCo S σ τ (.ofFn (some ∘ σ.succAbove)) s * Cyc.aug R q c := by
  let _ := Module.compHom R (Cyc.aug R q).toRingHom
  refine Sys.IsCo.desc_of (Φ := unitSys X S (univ R (τ σ))) ⟨by simp [wordCo_nil], fun s => ⟨by simp [mul_add], fun a b _ => ?_⟩,
    fun _ a _ (z : a = 0) => by simp [z], fun γ s a _ _ => congrArg₂ (· * ·) (congrArg Int.cast (wordCo_mul γ.1 _ s)) ?_⟩ trivial
  · rw [smul_eq_mul, map_mul, mul_left_comm]; rfl
  · simp [RankOneChains.RankOneCoordinates.val_univ]

theorem cl_eq [NeZero q] (ρ : ZMod q →+* ZMod p) {ι : Type} (e : ι → Fin (r + 1)) (t : ι → Kˣ →* Multiplicative (ZMod p))
    (ht : ∀ a (γ : GeneralLinearOver K 1), (t a γ.det).toAdd = ρ (τ (e a) (toH S γ)).toAdd) (η s) :
    RankOneChains.Wang.cl RankOneChains.RankOneCoordinates.fr t η s = wordCo S σ τ (η.map (some ∘ e)) (s.map Vx.g) := by
  induction η generalizing s with
  | nil => rcases s with _ | ⟨u, _ | ⟨v, s⟩⟩ <;> simp [wordCo, RankOneChains.Wang.cl]
  | cons a η ih =>
    change cob (fun s : List (SubspaceFlagVertex K 1) => (t a s.headI.g.det).toAdd * RankOneChains.Wang.cl RankOneChains.RankOneCoordinates.fr t η s) s = _
    rcases s with _ | ⟨u, s⟩
    · simp [wordCo]
    have z : cob (RankOneChains.Wang.cl RankOneChains.RankOneCoordinates.fr t η) (u :: s) = 0 := congrFun (RankOneChains.Wang.δ_cl (fr := RankOneChains.RankOneCoordinates.fr) (t := t) η) (u :: s)
    have val (x : ZMod q) : (x.val : ZMod p) = ρ x := by rw [← map_natCast ρ, ZMod.natCast_zmod_val]
    rw [cob_cons, sub_eq_zero] at z
    simp only [cob_cons, List.headI_cons, cob_mul, ← z]
    cases s <;> simp [ih, wordCo, ht, val, -ZMod.natCast_val, sub_mul]

theorem not_dvd_pic (lev : IsLev p S) (pic : ∃ m, ¬ p ∣ m ∧ ∀ x : (Af K)ˣ, ∃ a, IsSUnit S (x ^ m * princ a)) : ¬ p ∣ Nat.card (Pic X S) := fun h => by
  have := RankOneChains.finite_pic X S
  obtain ⟨m, nd, k⟩ := pic
  obtain ⟨x, o⟩ := exists_prime_orderOf_dvd_card' p h
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, k⟩ := k (X.cls x)
  refine nd (o.symm.dvd.trans (orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (x ^ m)).2 ?_)))
  refine (Subgroup.mul_mem_cancel_right _ (Subgroup.mem_sup_right (T := X.emb.range) ⟨GeneralLinearGroup.scalar (Fin 1) a, rfl⟩)).1 (Subgroup.mem_sup_left ?_)
  rwa [RankOneChains.mem_latOne X lev, map_mul, map_pow, X.cls_emb, RankOneChains.RankOneCoordinates.det_scalar]

variable (ch : (p : R) = 0) {u : Fin (r + 1) → Kˣ} {ψ : Fin (r + 1) → Chr p K} (hτ : IsBasis S u σ τ ψ) (lev : IsLev p S)
include ch hτ lev

theorem exists_degree : ∃ E : (X.one S (univ R (τ σ))).Ch →+ Pic X S → R,
    (∀ a (ℓ : GA K 1) s, E (a • RankOneChains.gen X S _ ℓ s) = Pi.single (ℓ : Pic X S) (top X S σ τ (Sys.of _ (s.map Vx.g) a))) ∧ (∀ x, E (d x) = 0) ∧
    (∀ g c x, E (RankOneChains.tr X S _ g x) c = E x (g • c)) ∧
    (∀ ω : Fix R q (X.one S (univ R (τ σ))).Ch, ω ∈ DifferentialGrading.X r → d ω = 0 → E (ω 0) = 0 → ∃ y, d y = ω) ∧
    ∀ f, ∃ ω : Fix R q (X.one S (univ R (τ σ))).Ch, ω ∈ DifferentialGrading.X r ∧ d ω = 0 ∧ E (ω 0) = f := by
  obtain ⟨_⟩ := RankOneChains.RankOneCoordinates.nonempty_algebra ch
  have cy : IsCyc R q := ⟨p, Fact.out, ch, hτ.pow⟩
  have := neZero cy
  have re : IsRetr p S (τ σ) := ⟨hτ.pow, hτ.smooth σ, u σ, hτ.root, by simp [hτ.dual]⟩
  have ok := RankOneChains.RankOneCoordinates.ok_univ_of_isLocallyConstant R lev re.smooth
  have ρ : ZMod q →+* ZMod p := ZMod.castHom (m := p) (by obtain ⟨e, rfl⟩ := hτ.pow; simp) _
  let t (a : Fin r) : Kˣ →* Multiplicative (ZMod p) := ρ.toAddMonoidHom.toMultiplicative.comp (RankOneChains.onK S (τ (σ.succAbove a)))
  have du : RankOneChains.Wang.IsDual (S.unit K ⊓ (RankOneChains.onK S (τ σ)).ker) (u ∘ σ.succAbove) t := by
    obtain rfl := hτ.card
    apply RankOneChains.isDual <;> first | exact X | exact lev.finite | exact re | skip
    · exact fun a => ⟨RankOneChains.sUnit_princ.1 (hτ.unit _), by simp [RankOneChains.onK, hτ.dual]⟩
    · simp [t, RankOneChains.onK, hτ.dual]
  have co := RankOneChains.RankOneCoordinates.coords R X lev re du
  obtain ⟨E, hE⟩ : ∃ E : (X.one S (univ R (τ σ))).Ch →+ Pic X S → R,
    ∀ x, E x = (RankOneChains.RankOneCoordinates.eval R X S (RankOneChains.Wang.cl RankOneChains.RankOneCoordinates.fr t (.finRange r)) ∘ₗ RankOneChains.RankOneCoordinates.red R X S (τ σ)) x := by
    generalize RankOneChains.RankOneCoordinates.eval R X S (RankOneChains.Wang.cl RankOneChains.RankOneCoordinates.fr t (.finRange r)) ∘ₗ RankOneChains.RankOneCoordinates.red R X S (τ σ) = F
    exact ⟨F.toAddMonoidHom, fun _ => rfl⟩
  have sm (a : Cyc R q) (x) : E (a • x) = Cyc.aug R q a • E x := by simp only [hE, LinearMap.comp_apply, RankOneChains.RankOneCoordinates.red_smul, map_smul]
  have gen (a : Cyc R q) (ℓ : GA K 1) (s) : E (a • RankOneChains.gen X S _ ℓ s) = Pi.single (ℓ : Pic X S) (top X S σ τ (Sys.of _ (s.map Vx.g) a)) := by
    rw [sm, hE, LinearMap.comp_apply, RankOneChains.RankOneCoordinates.red_gen X lev re, RankOneChains.RankOneCoordinates.cl_gen X lev, cl_eq (S := S) (σ := σ) (τ := τ) ρ σ.succAbove t fun _ _ => rfl,
      top_of, List.ofFn_eq_map, Int.cast_smul_eq_zsmul]
    ext; simp [Pi.single_apply, mul_comm]
  have ex : ∀ m > (r : ℤ), ExactAt (X.one S (univ R (τ σ))).Ch m := fun m l => co.exact (by simpa using l)
  have inj {x} (m : x ∈ DifferentialGrading.X r) (c : d x = 0) (z : E x = 0) : ∃ y, d y = x := co.inj_top (by simpa using m) c ((hE x).symm.trans z)
  have D := RankOneChains.RankOneCoordinates.isDifferentialGraded_one (S := S) (χ := univ R (τ σ)) X
  refine ⟨E, gen, fun x => (hE _).trans (co.co_d _ x), fun g c => RankOneChains.gen_ind X ok (fun a c' s => ?_) (by simp +contextual),
    fun ω m c z => Fix.top_inj D cy ex m c (inj (Fix.mem_iff.1 m 0) (by rw [← Fix.d_zero, c]; rfl) z), fun f => ?_⟩
  · have : c = ((g⁻¹ * c'.out : GA K 1) : Pic X S) ↔ g • c = (c'.out : Pic X S) := eq_inv_smul_iff (g := g) (b := (c'.out : Pic X S))
    simp only [map_smul, RankOneChains.tr_gen X ok, gen, Pi.single_apply, this]
  · obtain ⟨x, m, c, e⟩ := co.surj_deg r fun _ => f
    obtain ⟨ω, a, b, rfl⟩ := Fix.top_surj D cy ex m c (inj (D.smul_mem _ m) (by simp [c]) (by rw [sm, cy.aug_per, zero_smul]))
    exact ⟨ω, a, b, (hE _).trans (e _ (.refl _) (by simp))⟩

set_option maxHeartbeats 500000 in
theorem exists_top : ∃ (ω : Fix R q (unitSys X S (univ R (τ σ))).Ch) (T : Finset (GA K 1)), ω ∈ DifferentialGrading.X r ∧ d ω = 0 ∧
    top X S σ τ (ω 0) = 1 ∧ IsUnit (T.card : R) ∧
    IsTop X S (τ σ) (∑ h ∈ T, Fix.map (Sys.map _ _ .plain (· • point (n := 0) X S (univ R (τ σ)) (1, h))) ω) := by
  obtain ⟨_⟩ := RankOneChains.RankOneCoordinates.nonempty_algebra ch
  have ok := RankOneChains.RankOneCoordinates.ok_univ_of_isLocallyConstant R lev (hτ.smooth σ)
  have _ := @Fintype.ofFinite _ (RankOneChains.finite_pic X S)
  obtain ⟨E, gen, Ed, tr, inj, surj⟩ := exists_degree X ch hτ lev
  obtain ⟨ω, m, c, one⟩ : ∃ ω : Fix R q (unitSys X S (univ R (τ σ))).Ch, ω ∈ DifferentialGrading.X r ∧ d ω = 0 ∧ top X S σ τ (ω 0) = 1 := by
    obtain ⟨F, hom, hF⟩ := exists_proj X ok
    obtain ⟨ω, m, c, e⟩ := surj (Pi.single 1 1)
    have : ∀ x, top X S σ τ (F x) = ∑ c, E x c := RankOneChains.gen_ind X ok (by simp [gen, hF, AmalgamCycle.of_one]) (by simp +contextual [top_add, Finset.sum_add_distrib])
    exact ⟨Fix.map F ω, mem_of_hom (Fix.isHom_map hom) m, by rw [(Fix.isHom_map hom).comm, c, map_zero], by rw [fix_map_apply, this]; simp [e]⟩
  refine ⟨ω, Finset.univ.map ⟨fun c : Pic X S => c.out, Quotient.out_injective⟩, m, c, one, ?_, ?_⟩
  · simpa using (Ne.isUnit (mt (ZMod.natCast_eq_zero_iff _ p).1 (not_dvd_pic X lev hτ.pic))).map (algebraMap (ZMod p) R)
  obtain ⟨V, hV⟩ : ∃ V : Fix R q (X.one S (univ R (τ σ))).Ch →ₗ[R] Pic X S → R, ∀ y, E (y 0) = V y := by
    have (a : R) : ∀ x, E (algebraMap R (Cyc R q) a • x) = a • E x := RankOneChains.gen_ind X ok (fun b c s => by
      rw [smul_smul, gen, gen, top_of, top_of, map_mul, AlgHom.commutes, ← Pi.single_smul, mul_left_comm]; rfl)
      fun _ _ a b => by simp only [smul_add, map_add, a, b]
    exact ⟨⟨⟨fun y => E (y 0), fun _ _ => E.map_add _ _⟩, fun a y => this a _⟩, fun _ => rfl⟩
  have eq {x y} (a : x ∈ DifferentialGrading.X r ∧ d x = 0) (b : y ∈ DifferentialGrading.X r ∧ d y = 0) (e : V x = V y) : ∃ z, x = y + d z :=
    (inj (x - y) (sub_mem a.1 b.1) (by simp [a.2, b.2]) (by rw [hV, map_sub, e, sub_self])).imp fun _ e => by rw [e, add_sub_cancel]
  have Vtr (g c y) : V (Fix.map (RankOneChains.tr X S _ g) y) c = V y (g • c) := by rw [← hV, ← hV]; exact tr g c _
  have D := RankOneChains.RankOneCoordinates.isDifferentialGraded_one (S := S) (χ := univ R (τ σ)) X
  have crit (Ω) (m : Ω ∈ DifferentialGrading.X r) (c : d Ω = 0) (one : V Ω = 1) : IsTop X S (τ σ) Ω := by
    refine ⟨⟨by rwa [← hτ.card], c, fun g => ?_⟩, fun y i => ⟨V y 1, eq ⟨by simpa only [← hτ.card] using i.deg, i.cycle⟩
      ⟨Fix.smul_mem D _ m, by rw [Fix.d_smul D, c, smul_zero]⟩ (funext fun c => ?_)⟩⟩
    · have k := Fix.isHom_map (RankOneChains.isHom_tr X ok g)
      exact eq ⟨mem_of_hom k m, by rw [k.comm, c, map_zero]⟩ ⟨m, c⟩ (funext fun _ => by rw [Vtr, one]; rfl)
    · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GA K 1) 1 c
      obtain ⟨z, e⟩ := i.inv g
      rw [← Vtr, e, map_add, ← hV (d z), Fix.d_zero, Ed]
      simp [one]
  have hom (h) := Fix.isHom_map ((AmalgamCycle.isMap_toOne (X := X) ok h).isHom (by apply AmalgamCycle.valid_units) X.valid_sys)
  refine crit _ (sum_mem fun h _ => mem_of_hom (hom h) m) (by simp only [map_sum, (hom _).comm, c, map_zero, Finset.sum_const_zero]) ?_
  have (h : GA K 1) (z) : E (Sys.map _ _ .plain (· • point (n := 0) X S (univ R (τ σ)) (1, h)) z) = Pi.single (h : Pic X S) (top X S σ τ z) := by
    induction z using Sys.Ch.ind with
    | add x y a b => simp only [map_add, top_add, Pi.single_add, a, b]
    | of s c _ => rw [toOne_of X ok, gen]; simp [Function.comp_def]
  rw [map_sum, Finset.sum_map, ← Finset.univ_sum_single (1 : Pic X S → R)]
  exact Finset.sum_congr rfl fun c _ => by rw [← hV, fix_map_apply, this, one]; simp

end ArtinAllFields.Zeta.BocksteinCap
