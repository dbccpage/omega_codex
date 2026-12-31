import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.SimplexFamilies
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamResidueFormula
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.AmalgamCycle
open Ch ArtinAllFields.Cx AmalgamFibre Shuffle
open ArtinSoluble.Z.K (map_cob cob_map cob_smul cob_congr cob_mem cob_sub cob_cob cob_cons)
attribute [-simp] Subgroup.coe_subtype
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S}

variable (H) in
def Part (τ : Chr q K) (b : Bool) (a : GA K n × GA K 1) (ω : Fix R q (X.one S (univ R τ)).Ch) (f : (src H a).Ch → (H.high 1 {b}).Ch) : Prop :=
  ∃ e : (src H a).Ch →ₗ[R] Fix R q ((H.ext q).edge (univ R τ) b).Ch, IsHom (deg K * n + rk S : ℕ) e ∧
    Htpy R (deg K * n + rk S : ℕ) (fun y => (if b then 1 else -1 : ℤ) • Fix.map (inc _ _) (e y)) (fun y => norm R q (H.red τ {b}) (f y)) ∧
    Htpy R (rk S) (fun y => Fix.map ((H.ext q).endMap _ b) (e y)) fun y => times (change (H.upW q) H.low _) ω (Sys.map _ _ Prod.fst id y)

theorem top_smul {σ} {τ : Fin (r + 1) → Chr q K} (c : Cyc R q) (x) : top X S σ τ (c • x) = Cyc.aug R q c * top X S σ τ x := by
  let _ := Module.compHom R (Cyc.aug R q).toRingHom
  unfold top; rw [LinearMap.map_smul]; rfl

theorem chain_htpy {P L A B T : Type} [AddCommGroup P] [Module R P] [DifferentialGrading P] [AddCommGroup L] [Module R L] [DifferentialGrading L] [AddCommGroup A] [Module (Cyc R q) A] [DifferentialGrading A]
    [AddCommGroup B] [Module (Cyc R q) B] [AddCommGroup T] [Module (Cyc R q) T] [DifferentialGrading T] {g i : ℤ} {M : P →ₗ[R] Fix R q A} (hom : IsHom (g + i) M)
    {m : A →ₗ[Cyc R q] B} {E : B →ₗ[Cyc R q] T} {G : A →ₗ[Cyc R q] T} (hG : Htpy (Cyc R q) (-g) (E ∘ₗ m) G) {F : Module.End (Cyc R q) T}
    (hF : Htpy (Cyc R q) 0 F id) {t : L →ₗ[R] Fix R q T} (ht : IsHom (i + 0) t) {ι : P →ₗ[R] L} (hι : IsHom 0 ι)
    (eq : Fix.map G ∘ₗ M = Fix.map F ∘ₗ t ∘ₗ ι) : Htpy R i (fun y => Fix.map E (Fix.map m (M y))) fun y => t (ι y) :=
  (((htpy_map hG).right hom).cast (by omega)).trans (.trans (.of_eq (LinearMap.congr_fun eq)) ((((htpy_map (g := .id) hF).right ht).right hι).cast (by omega)))

theorem end_htpy {χ} (h : (H.ext q).Ok χ) (κ : X.KroneckerData (Cyc R q)) (b) {i : ℤ} {ω : Fix R q (unitSys X S χ).Ch} (m : ω ∈ DifferentialGrading.X i) (cy : d ω = 0) :
    ∃ c : (Cyc R q)ˣ, ∀ a e, IsSec S χ a {endPos n b} κ e → ∀ ω' : Fix R q (unitSys X S χ).Ch, ω' ∈ DifferentialGrading.X i → d ω' = 0 → (∀ k, ω' k = c.val • ω k) →
      ∃ M : (src H a).Ch →ₗ[R] Fix R q ((H.ext q).mir χ a {endPos n b}).Ch, IsHom ((deg K * n : ℕ) + i) M ∧
        (∀ s, ∀ f ∈ H.atLat a, M (Sys.of _ s f) = Fix.map (pg _ (H.upW q ∘ f)) (fam e ω' (s.map Prod.fst))) ∧
        Htpy R i (fun y => Fix.map ((H.ext q).endMap χ b) (Fix.map ((H.ext q).mirrorChainMap χ a _ _) (M y)))
          fun y => times (change (H.upW q) H.low _) (Fix.map (toOne a.2) ω) (Sys.map _ _ Prod.fst id y) := by
  have lev := h.lev
  obtain ⟨c, F, hF, hG⟩ := exists_endMap h κ b
  refine ⟨c, fun a e he ω' m' cy' hω => ?_⟩
  obtain ⟨M, dg, hM⟩ := (sec_fam lev he m').exists_map H lev
  obtain ⟨G, hG, val⟩ := hG a
  have hom : IsHom _ M := ⟨dg, fun y => by
    induction y using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of s f k =>
      rw [(hM s f k).1, (hM s f k).2, ← (sec_uInv lev he).d_fam (valid_cov lev).isDifferentialGraded₂ he.closed cy']
      exact (isHom_map ((isMap_pairing (up_mem k)).isHom (valid_cov lev) (Hyp.mir_valid_of_isLev _ _ _ _ lev))).comm _⟩
  have o : IsHom 0 (Fix.map (toOne (X := X) (S := S) (χ := χ) a.2)) := isHom_map ((isMap_toOne h.toIsChar a.2).isHom valid_units X.valid_sys)
  have t := isHom_times (Φ := H.low) (M := (H.ext q).low.Ch) (N := (X.one S χ).Ch) X.valid_sys X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂
    (isChange_up.isHom X.valid_sys X.valid_sys) (o.deg m) (by rw [o.comm, cy, map_zero])
  refine ⟨M, hom, fun s f k => (hM s f k).1, chain_htpy hom hG hF t ((H.base_isMap_low a _).isHom valid_src X.valid_sys) (Sys.hom_ext fun s ne f k => ext fun j => ?_)⟩
  obtain ⟨v, s, rfl⟩ := List.exists_cons_of_ne_nil ne
  have sg : ((-1 : ℤ) ^ j) ^ (((v :: s).map Prod.fst).length + 1) = ((-1) ^ j) ^ s.length := by rcases neg_one_pow_eq_or ℤ j with a | a <;> simp [pow_succ, a]
  simp only [LinearMap.comp_apply, (hM _ f k).1, map_at, fam, map_zsmul, hω, sg]
  rw [(H.base_isMap_low a _).map_of k, times_at (i := s.length) (Sys.of_mem (by simp)), map_zsmul F, val _ he _ (up_mem k), id, isChange_up.of k.1, map_at]

theorem cob_one {J M : Type} [AddCommGroup M] (F : List J → M) (j) : cob F [j] = F [] := by simp [cob_cons]

section
variable {M A B J : Type} [AddCommGroup M] [Module (Cyc R q) M] [DifferentialGrading M] [AddCommGroup A] [Module (Cyc R q) A] [AddCommGroup B] [Module (Cyc R q) B]

theorem exists_smul (D : IsDifferentialGraded (Cyc R q) M) {i} {ω : Fix R q M} (m : ω ∈ DifferentialGrading.X i) (cy : d ω = 0) (c : Cyc R q) :
    ∃ ω' : Fix R q M, ω' ∈ DifferentialGrading.X i ∧ d ω' = 0 ∧ ∀ k, ω' k = c • ω k :=
  have k := isHom_map (f := c • (LinearMap.id : M →ₗ[Cyc R q] M)) (IsHom.id.smul D c)
  ⟨Fix.map (c • LinearMap.id) ω, by simpa using k.deg m, by rw [k.comm, cy, map_zero], fun _ => rfl⟩

theorem at_vertex {w : List J → Fix R q M} (nil : w [] = 0) {f : A →ₗ[Cyc R q] M} {g : B →ₗ[Cyc R q] M} {u v x j}
    (h : Fix.map f u - Fix.map g v - cob w [j] = Fix.of x + d (w [j])) : f (u 0) - g (v 0) = x + d (w [j] 0) := by
  simpa only [cob_one, nil, zero_at, sub_zero, sub_at, add_at, map_at, Fix.of, if_true, d_zero] using congrFun h 0

end

theorem fam_vertex (lev : IsLev p S) {a : GA K n × GA K 1} {χ T e} {κ : X.KroneckerData (Cyc R q)} (he : IsSec S χ a T κ e) {i} {ω : Fix R q (unitSys X S χ).Ch}
    (m : ω ∈ DifferentialGrading.X i) (cy : d ω = 0) (v) : d (fam e ω [v] 0) = 0 ∧ AmalgamFibre.toUnits S χ a T κ (fam e ω [v] 0) = ω 0 := by
  constructor
  · rw [← d_zero, (sec_uInv lev he).d_fam (valid_cov lev).isDifferentialGraded₂ he.closed cy, cob_one, (sec_fam lev he m).nil, zero_at]
  have k s : AmalgamFibre.toUnits S χ a T κ (e s) = gen X S χ s := by rw [toUnits_eq]; exact he.sec _ _ uInv_gen.nil uInv_gen.inv s
  simp only [fam, pow_zero, one_pow, one_smul, (sec_uInv lev he).post_sl, k]; rw [sl_gen]

theorem lattice (κ : X.KroneckerData R) (h : H.Ok 1) (ch : (p : R) = 0) {u σ ψ} {τ : Fin (rk S + 1) → Chr q K} (hτ : IsBasis (p := p) S u σ τ ψ) {b}
    (rd : IsRed R q (H.red (τ σ) {b})) {ω : Fix R q (unitSys X S (univ R (τ σ))).Ch} (m : ω ∈ DifferentialGrading.X (rk S)) (cy : d ω = 0) (one : top X S σ τ (ω 0) = 1) :
    ∃ c : Rˣ, ∀ a, ∃ ζ, IsCycles X S 1 a (autGrp X S a) (deg K * n + rk S : ℕ) ζ ∧
      Part H (τ σ) b a (Fix.map (toOne a.2) ω) (fun y => H.mirrorChainMap 1 a .univ _ (H.sweep 1 a .univ _ ζ y)) ∧
      ∀ j η, CyclicPatchedModules.deg η = rk S → ∀ a₁, SubLat S a₁ a.1 →
        num S a σ τ κ η a₁ (ζ [j]) = c * ∑ i, (CyclicPatchedModules.alt (some i :: η) : R) * (ψ i (X.cls (part Sᶜ (a₁ / a.1)))).toAdd.val := by
  have lev := h.lev
  have re : IsRetr p S (τ σ) := ⟨hτ.pow, hτ.smooth σ, u σ, hτ.root, by rw [hτ.dual, if_pos rfl]⟩
  have h' := ext_admissible h re
  obtain ⟨κ', up⟩ := exists_up (q := q) κ
  obtain ⟨c, hG⟩ := end_htpy h' κ' b m cy
  obtain ⟨c', res⟩ := residue lev ch hτ h.pos up
  obtain ⟨ω', m', cy', hω⟩ := exists_smul valid_units.isDifferentialGraded₂ m cy c.val
  refine ⟨c' * c.map (Cyc.aug R q), fun a => ?_⟩
  choose e he using exists_sec lev h'.nil h.pos (univ R (τ σ)) a κ'
  obtain ⟨x, w, hx, hw, ker, dx, eq⟩ := exists_cycle lev ch re h.pos up he m' cy'
  have ζ := isCycles_red lev ch re hx dx
  refine ⟨fun s => red R X S a _ (τ σ) (x (s.map Prod.fst)), by rwa [Nat.cast_add], ?_, fun j η dg a₁ le => ?_⟩
  · obtain ⟨M, hom, hM, k⟩ := hG a _ (he b) ω' m' cy' hω
    have A := norm_sweep (F := fun b => fam (e b) ω') h ch re rd hw ζ eq M hM
    have B := ((isHom_map (mirrorChainMap_end h' a b).1).comp hom).cast (add_zero _)
    refine ⟨Fix.map ((H.ext q).mirrorChainMap (univ R (τ σ)) a {endPos n b} ((H.ext q).edge (univ R (τ σ)) b)) ∘ₗ M, ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Nat.cast_add]
    exact ⟨B, A, k⟩
  · have k := res a (x [j.1]) (w [j.1] 0) (fun b => fam (e b) ω' [j.1] 0) (fun b => (fam_vertex lev (he b) m' cy' j.1).1) (at_vertex hw.nil (eq [j.1]))
      (ker _) η dg a₁ le
    simp only [(fam_vertex lev (he false) m' cy' j.1).2, hω, top_smul, one, mul_one] at k
    simpa only [List.map_cons, List.map_nil, Units.val_mul, Units.coe_map, MonoidHom.coe_coe] using k

theorem fromEnd_sum {τ : Chr q K} {b} (lin : IsLinearMap R (norm R q (H.red τ {b}))) {ω : GA K 1 → _} {f : ∀ a, (src H a).Ch → (H.high 1 {b}).Ch}
    (h : ∀ a, Part H τ b a (ω a.2) (f a)) (U : Finset (GA K 1)) {T : GA K 1 → Finset (GA K n)} {s : ∀ a₂ a₁, H.low.Ch →ₗ[R] (src H (a₁, a₂)).Ch}
    (hom : ∀ a₂ a₁, IsHom 0 (s a₂ a₁)) (sum : ∀ a₂ x, ∑ a₁ ∈ T a₂, Sys.map _ H.low Prod.fst id (s a₂ a₁ x) = x) :
    H.FromEnd τ b (∑ a ∈ U, ω a) id fun x => norm R q (H.red τ {b}) ((if b then 1 else -1 : ℤ) • ∑ a₂ ∈ U, ∑ a₁ ∈ T a₂, f _ (s a₂ a₁ x)) := by
  choose e he A B using h
  obtain ⟨E, hE⟩ : ∃ E : H.low.Ch →ₗ[R] _, ⇑E = fun x => ∑ a₂ ∈ U, ∑ a₁ ∈ T a₂, e _ (s a₂ a₁ x) :=
    ⟨∑ a₂ ∈ U, ∑ a₁ ∈ T a₂, e _ ∘ₗ s a₂ a₁, by ext1; simp only [LinearMap.sum_apply, LinearMap.comp_apply]⟩
  use E; rw [hE]
  refine ⟨.sum fun _ _ => .sum fun _ _ => ((he _).comp (hom _ _)).cast (zero_add _),
    (((Htpy.sum (s := U) fun a₂ _ => .sum (s := T a₂) fun a₁ _ => (A _).right (hom a₂ a₁)).symm.zsmul (if b then 1 else -1)).cast (zero_add _)).congr fun x => ?_,
    ((Htpy.sum (s := U) fun a₂ _ => .sum (s := T a₂) fun a₁ _ => (B _).right (hom a₂ a₁)).cast (zero_add _)).congr fun x => ?_⟩
  · obtain ⟨N, hN⟩ : ∃ N : _ →ₗ[R] _, norm R q (H.red τ {b}) = N := ⟨lin.mk', rfl⟩
    simp only [hN, Function.comp_apply, map_zsmul, map_sum, ← Finset.smul_sum, smul_smul,
      show (if b then 1 else -1 : ℤ) * (if b then 1 else -1) = 1 by cases b <;> rfl, one_smul]
  · simp only [Function.comp_apply, ← map_sum, sum]
    refine congrArg (_ - ·) (ext fun k => ?_)
    simp only [Hyp.times, sum_at, TensorProduct.tmul_sum]; rfl

end ArtinAllFields.Zeta.AmalgamCycle
