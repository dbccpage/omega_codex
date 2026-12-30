import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.EndMap
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.Cycle
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.AmalgamCycle
open Ch ArtinAllFields.Cx AmalgamFibre Shuffle
open ArtinSoluble.Z.K (map_cob cob_map cob_smul cob_congr cob_mem cob_sub cob_cob cob_cons)
attribute [-simp] Subgroup.coe_subtype
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* (Cyc R q)ˣ} {a : GA K n × GA K 1} {T : Set (Fin (n + 1))} {f : GA K n → H.W} {i : ℤ} {τ : Chr q K}

theorem up_mem (m : f ∈ H.atLat a) : H.upW q ∘ f ∈ (H.ext q).atLat a := ⟨isChange_up.sub [] f m.1, fun x h => by simp [show f x = 0 from m.2 x h]⟩

variable (H a) in
abbrev src := H.base a (autGrp X S a)

theorem valid_src : (src H a).Valid := H.base_valid a _ inf_le_left

variable (H) in
theorem Fam.exists_map {F : _ → Fix R q (cover X S χ a T).Ch} (h : Fam i F) (lev : IsLev p S) :
    ∃ M : (src H a).Ch →ₗ[R] Fix R q ((H.ext q).mir χ a T).Ch, Deg i M ∧ ∀ s, ∀ f ∈ H.atLat a,
      M (Sys.of _ s f) = Fix.map (pg _ (H.upW q ∘ f)) (F (s.map Prod.fst)) ∧ M (d (Sys.of _ s f)) = Fix.map (pg _ (H.upW q ∘ f)) (cob F (s.map Prod.fst)) := by
  have c : (src H a).IsCo fun s f => Fix.map (pg (H.ext q) (H.upW q ∘ f)) (F (s.map Prod.fst)) := by
    refine ⟨by simp [h.nil], fun s => .of_comb fun r f m g k => ext fun j => ?_,
      fun s f m z => ext fun j => pg_eq_zero_of_mem_null (up_mem m) (h.mem _ j) (isChange_up.null _ f z), fun g s f m _ => ext fun j => ?_⟩
    · rw [show H.upW q ∘ (r • f + g) = algebraMap R (Cyc R q) r • H.upW q ∘ f + H.upW q ∘ g by
        ext1; simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, map_add, LinearMap.map_smulₛₗ]]
      exact (linOn_atLat_pg _).comb _ (up_mem m) (up_mem k)
    · rw [map_at, map_at, ← pg_deck_invariant lev (up_mem m) g, ← h.eqv, List.map_map, List.map_map]; rfl
  refine ⟨_, fun j _ => Sys.mem_of_deg _ fun s f m l => ?_, fun s f m => ⟨c.desc_of m, by rw [c.desc_d valid_src m, cob_map, map_cob]⟩⟩
  rw [c.desc_of m]
  convert (isHom_map ((isMap_pairing (up_mem m)).isHom (valid_cov lev) (Hyp.mir_valid_of_isLev _ _ _ _ lev))).deg (h.deg (s.map Prod.fst)) using 2
  · rw [List.length_map]; omega
  all_goals rfl

theorem sweep_of {ζ} (lev : IsLev p S) (h : IsCycles (R := R) X S 1 a (autGrp X S a) i ζ) (s) (m : f ∈ H.atLat a) :
    H.sweep 1 a .univ (autGrp X S a) ζ (Sys.of _ s f) = pg H f (ζ s) :=
  Sys.IsCo.desc_of (Φ := src H a) (η := fun s f => pg H f (ζ s)) ⟨by simp [h.nil], fun _ => linOn_atLat_pg _,
    fun s f m z => pg_eq_zero_of_mem_null m (by rw [car, List.map_map]; exact h.mem s) z, fun g s f m _ => by rw [← pg_deck_invariant lev m g, ← h.eqv g g.2]; rfl⟩ m

theorem isCycles_red (lev : IsLev p S) (ch : (p : R) = 0) (hτ : IsRetr p S τ) {x : _ → (cover X S (univ R τ) a .univ).Ch}
    (h : Fam i fun s => .of (x s)) (c : ∀ s, per R q 1 • (d (x s) - cob x s) = 0) :
    IsCycles X S 1 a (autGrp X S a) i fun s => red R X S a _ τ (x (s.map Prod.fst)) := by
  have k := isRed (X := X) lev ch a hτ .univ
  have cy : IsCyc R q := ⟨p, Fact.out, ch, hτ.pow⟩
  have u := isChange_red (X := X) (S := S) (R := R) (τ := τ) (a := a) (T := .univ)
  have v : IsChange _ (cover X S (univ R τ) a .univ) (cover (R := R) X S 1 a .univ) := ⟨rfl, fun g => u.eqv g, u.sub, u.null⟩
  refine ⟨fun _ m => m.1, by rw [List.map_nil, show x [] = 0 from congrFun h.nil 0, map_zero], fun s => by simpa [Fix.of] using k.hom.deg (mem_iff.1 (h.deg (s.map Prod.fst)) 0),
    fun s => Submodule.mem_comap.1 (Submodule.mem_span.1 (show x _ ∈ car _ _ _ _ from h.mem (s.map Prod.fst) 0) _ ?_), fun g m s => ?_, fun s => ?_⟩
  · rintro _ ⟨t, φ, l, rfl⟩
    by_cases m : φ ∈ (cover X S (univ R τ) a .univ).sub t; exact Submodule.subset_span ⟨t, _, by rw [List.map_map] at l; exact l, (v.of m).symm⟩
    rw [Sys.of_eq_zero (.inr (.inl m))]; exact zero_mem _
  · rw [show x ((s.map (Prod.map (g.1.m.1 • ·) (g.1.m.2 • ·))).map Prod.fst) = Sys.deck _ _ g (x (s.map Prod.fst)) by
      simpa [Fix.of, Function.comp_def] using h.eqv ⟨g, m⟩ (s.map Prod.fst) 0]
    induction x (s.map Prod.fst) using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of t φ m => rw [red, v.of m, deck_of lev, deck_of lev, ← u.eqv]; exact v.of ((valid_uni _ a _ lev).sub_act g _ _ m)
  · have := k.proj
    obtain ⟨y, e⟩ := cy.exact (c (s.map Prod.fst))
    rw [k.hom.comm, ← map_cob, ← cob_map, ← sub_eq_zero, ← map_sub, e, k.smul, cy.aug_per, zero_smul]

theorem push_norm {M N P : Type} [AddCommGroup M] [Module (Cyc R q) M] [DifferentialGrading M] [AddCommGroup N] [Module (Cyc R q) N] [DifferentialGrading N]
    [AddCommGroup P] [Module (Cyc R q) P] [DifferentialGrading P] {f : M →ₗ[Cyc R q] N} {g : N →ₗ[Cyc R q] P} (hf : IsHom 0 (Fix.map f)) (hg : IsHom 0 (Fix.map g))
    {u v c w : Fix R q M} {x} (e : u - v - c = Fix.of (per R q 1 • x) + d w) {y : Fix R q P} {b : Bool}
    (hu : ∀ k, g (f (u k)) = if b then y k else 0) (hv : ∀ k, g (f (v k)) = if b then 0 else y k) :
    (if b then 1 else -1 : ℤ) • y - Fix.of (per R q 1 • g (f x)) = d (Fix.map g (Fix.map f w)) + Fix.map g (Fix.map f c) := by
  rw [hg.comm, hf.comm, ← map_add, ← map_add, eq_sub_of_add_eq' e.symm, sub_right_comm, sub_add_cancel, map_sub, map_sub, map_of, map_of, map_smul, map_smul]
  exact congrArg (· - _) (ext fun k => by cases b <;> simp [hu, hv])

theorem norm_sweep (h : H.Ok 1) (ch : (p : R) = 0) (hτ : IsRetr p S τ) {b} (rd : IsRed R q (H.red τ {b})) {x : _ → (cover X S (univ R τ) a .univ).Ch}
    {w : _ → Fix R q (cover X S (univ R τ) a .univ).Ch} {F : ∀ b, _ → Fix R q (cover X S (univ R τ) a {endPos n b}).Ch} (hw : Fam (i + 1) w)
    (hx : IsCycles X S 1 a (autGrp X S a) i fun s => red R X S a _ τ (x (s.map Prod.fst)))
    (eq : ∀ s, Fix.map (inc _ _) (F true s) - Fix.map (inc _ _) (F false s) - cob w s = Fix.of (per R q 1 • x s) + d (w s))
    (M : (src H a).Ch →ₗ[R] Fix R q ((H.ext q).mir (univ R τ) a {endPos n b}).Ch)
    (hM : ∀ s, ∀ f ∈ H.atLat a, M (Sys.of _ s f) = Fix.map (pg _ (H.upW q ∘ f)) (F b (s.map Prod.fst))) :
    Htpy R i (fun y => (if b then 1 else -1 : ℤ) • Fix.map (inc _ _) (Fix.map ((H.ext q).mirrorChainMap _ a _ ((H.ext q).edge (univ R τ) b)) (M y)))
      fun y => norm R q (H.red τ {b}) (H.mirrorChainMap 1 a .univ _ (H.sweep 1 a .univ _ (fun s => red R X S a _ τ (x (s.map Prod.fst))) y)) := by
  have cy : IsCyc R q := ⟨p, Fact.out, ch, hτ.pow⟩
  have Q := isHom_map (isHom_mirrorChainMap (ext_admissible h hτ) a .univ {b}).2
  obtain ⟨W, dg, hW⟩ := hw.exists_map H h.lev
  refine ⟨Fix.map ((H.ext q).mirrorChainMap _ a _ _) ∘ₗ W, fun _ _ m => by simpa only [add_zero] using! Q.deg (dg m), fun y => ?_⟩
  induction y using Sys.Ch.ind with
  | add x y a b => simp only [map_add, (rd.linear_norm cy).map_add, smul_add] at a b ⊢; rw [add_sub_add_comm, a, b, add_add_add_comm]
  | of s f m =>
    have P : IsHom 0 (Fix.map (pg (χ := univ R τ) (a := a) (T := .univ) _ (H.upW q ∘ f))) :=
      isHom_map ((isMap_pairing (up_mem m)).isHom (valid_cov h.lev) (Hyp.mir_valid_of_isLev _ _ _ _ h.lev))
    simp only [LinearMap.comp_apply]
    rw [(hW s f m).1, (hW s f m).2, hM s f m, sweep_of h.lev hx s m, ← reduction_pairing h hτ m, rd.norm_red cy]
    refine push_norm P Q (eq _) (fun k => ?_) fun k => ?_ <;> rw [map_at, pg_inc_comm (up_mem m), (mirrorChainMap_end (ext_admissible h hτ) a _).2.2] <;> cases b <;>
      simp only [map_at, reduceCtorEq, if_true, if_false]

end ArtinAllFields.Zeta.AmalgamCycle
