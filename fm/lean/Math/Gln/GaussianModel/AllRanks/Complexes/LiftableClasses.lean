import Gln.GaussianModel.AllRanks.Complexes.ExactFunctorLength

noncomputable section
namespace Grand
open CategoryTheory RamanujanBound RamanujanBound.Axes Toric Finset GradedComplexes
open Sign (IsEffective)
open MvPolynomial (rename)

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] (𝒜 : ToricAlg E)

namespace GradedComplexes

theorem exists_under {ι : Type} (f : ι → E' →+ E) (g : E →+ E') (e : ∀ i, (f i).comp g = .id E) {Δ} (h : ExactFrom 𝒜.sec Δ) :
    ∃ ℬ : ToricAlg E', ExactFrom ℬ.sec (fun v => Δ (v.comp g)) ∧ ∀ i, Nonempty (ℬ.Hom 𝒜 (f i)) := by
  have w i (P : Val E' → ℝ) : 𝒜.sec (fun v : Val E => ((fun v : Val E' => Δ (v.comp g)) + P) (v.comp (f i))) = 𝒜.sec (Δ + fun v : Val E => P (v.comp (f i))) :=
    congrArg _ (funext fun v => congr(Δ (v.comp $(e i)) + _))
  have ex : ExactFrom (fun P => Submodule.pi .univ fun i => 𝒜.sec fun v => P (v.comp (f i))) fun v : Val E' => Δ (v.comp g) := by
    refine ⟨h.polytope.comp g, fun p q l => Submodule.pi_mono fun i _ => h.mono (p.comp _) (q.comp _) fun _ => l _, fun p q r x m => ?_,
      fun p q r x m i t => (w i _).ge (h.inf (p.comp (f i)) (q.comp (f i)) (r.comp _) ⟨(w i _).le (m.1 i t), (w i _).le (m.2 i t)⟩)⟩
    choose a ha b hb k using fun i => Submodule.mem_sup.1 (h.sup (p.comp (f i)) (q.comp (f i)) (r.comp _) ((w i _).le (m i trivial)))
    exact Submodule.mem_sup.2 ⟨a, fun i _ => (w i _).ge (ha i), b, fun i _ => (w i _).ge (hb i), funext k⟩
  exact ⟨⟨ι → 𝒜.A, ⟨fun φ i => 𝒜.unit (f i φ), by ext; simp, fun _ _ => by ext; simp [AddChar.map_add_eq_mul]⟩, fun _ _ => funext fun _ => 𝒜.central ..,
    fun P => .pi .univ fun i => 𝒜.sec fun v => P (v.comp (f i)), fun _ _ _ => 𝒜.unit_mem _, fun p q a b i t => 𝒜.mul_mem (p.comp _) (q.comp _) (a i t) (b i t), _, ex⟩,
    ex, fun i => ⟨Pi.evalRingHom _ i, fun _ => rfl, fun _ m => m i trivial⟩⟩

variable {𝒜}

theorem exists_hom {ℬ : ToricAlg E'} {f : E' →+ E} (u : ℬ.Hom 𝒜 f) (X : Fan E') : ∃ G h le ex mem, let Y : Fan E := ⟨G, X.r, f ∘ X.x, h, le, ex, mem⟩
    ∃ φ : Hom (axes ℬ X) (axes 𝒜 Y), (∀ D v, (φ.deg D).1 v = D.1 (v.comp f)) ∧ ∀ x, Rees.val _ (φ.ring x) = u.ring (Rees.val _ x) := by
  obtain ⟨Y, e⟩ := Fan.exists_h_eq (X.polytope.comp f)
  let Y : Fan E := ⟨Y.G, X.r, f ∘ X.x, Y.h, fun i => le_of_le_of_eq (fun v => X.le i (v.comp f)) e.symm, fun v => e ▸ X.exists_eq (v.comp f), Y.mem_iff⟩
  obtain ⟨F, d, val⟩ := exists_axesMap (X := X) (Y := Y) u (e ▸ Y.h.2)
  have w : F.deg X.h = Y.h := Subtype.ext ((funext (d _)).trans e.symm)
  exact ⟨Y.G, Y.h, Y.le, Y.exists_eq, Y.mem_iff, ⟨F.deg, F.ring, F.mem, w, fun i =>
    Rees.ext ((congrArg (graded 𝒜 Y.G) w).le (F.mem _ _ (Rees.of_mem ..))) (Rees.of_mem ..) (by simp [val, u.map_unit])⟩, d, val⟩

theorem prod_X_nsmul {G ι : Type} [AddCommGroup G] (s : Finset ι) (g : ι → G) (n : ℕ) (P : PolyFun G) :
    (∏ j ∈ s, .X (n • g j) : MvPolynomial G ℝ) • P = (n : ℝ) ^ #s • (∏ j ∈ s, .X (g j) : MvPolynomial G ℝ) • P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih =>
    rw [prod_cons, mul_smul, ← PolyFun.derivs_apply, map_nsmul, PolyFun.derivs_apply, ih, card_cons, pow_succ', prod_cons, mul_smul, mul_smul,
      Nat.cast_smul_eq_nsmul, smul_comm _ ((n : ℝ) ^ #s)]

theorem liftable_of_fan {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → E) (i : ι) (X : Fan E) (m : ∀ j, seg (τ j) ∈ X.G) {D : X.G} (pos : 0 ≤ D.1) (le : D.1 ≤ seg (τ i))
    (q : MvPolynomial X.G ℝ) (null : (∏ j ∈ {i}ᶜ, .X ⟨_, m j⟩) * (q * .X D) ∈ nullOn (axes 𝒜 X) {oneForm 𝒜 ⟨_, m i⟩ (seg_nonneg _)}) :
    Lift.Liftable 𝒜 τ (X.cls ((∏ j ∈ {i}ᶜ, .X ⟨_, m j⟩) * (q * .X D))) := by
  obtain ⟨Δ, ex⟩ := 𝒜.exact
  obtain ⟨f, left, right⟩ : ∃ f : ℕ → E × E →+ E, (∀ Λ, (f Λ).comp (.inl E E) = .id E) ∧ ∀ Λ φ, f Λ (0, φ) = Λ • φ :=
    ⟨fun Λ => .coprod (.id E) (Λ • .id E), by simp, by simp⟩
  obtain ⟨ℬ, ex', hom⟩ := exists_under 𝒜 f _ left ex
  have H := ex.polytope.add X.polytope
  have F : IsPolytope (∑ j, seg ((0 : E), τ j)) := .sum (by simp)
  obtain ⟨W, w⟩ := Fan.exists_h_eq ((H.comp (.inl E E)).add F)
  have base := W.mem_of_sub W.h.2 (H.comp (.inl E E)) (by rwa [w, add_sub_cancel_left])
  have := fineAxes ℬ W ex' (W.mem_of_sub base (ex.polytope.comp _) (by simpa [Pi.sub_def] using X.polytope.comp (.inl E E)))
  obtain ⟨l, el⟩ := X.exists_deg W (.inl E E) (W.mem_of_sub base (X.polytope.comp _) (by simpa [Pi.sub_def] using ex.polytope.comp (.inl E E)))
  have big j : seg (0, τ j) ∈ W.G := W.mem_of_sub (W.mem_of_sub W.h.2 F (by rw [w, add_sub_cancel_right]; exact H.comp _)) (by simp)
    (by rw [← sum_erase_eq_sub (f := fun j => seg ((0 : E), τ j)) (mem_univ j)]; exact .sum (by simp))
  have nonneg {D : X.G} (h : 0 ≤ D.1) : 0 ≤ (l D).1 := fun v => (h _).trans (el D v).ge
  obtain ⟨s, b, c, c0, est⟩ := exists_estimate (axes ℬ W) ⟨_, (oneForm_mul (nonneg pos) (nonneg (D := ⟨_, m i⟩ - D) (sub_nonneg.2 le))
    (nonneg (D := ⟨_, m i⟩) (seg_nonneg _)) (by simp)).symm⟩ ((∏ j ∈ {i}ᶜ, .X ⟨_, big j⟩) * rename l q) ⟨_, big i⟩
  refine ⟨_, s.b₁.toNat, (2 * c) • charge s, H, by simpa [c0] using charge_pos b, fun Λ Λ0 => ?_⟩
  obtain ⟨G, h, _, _, _, φ, deg, val⟩ := exists_hom (hom Λ).some W
  let Y : Fan E := ⟨G, W.r, f Λ ∘ W.x, h, ‹_›, ‹_›, ‹_›⟩
  have same D : (φ.deg (l D)).1 = D.1 := funext fun v => by rw [deg, el, AddMonoidHom.comp_assoc, left]; rfl
  have far j : φ.deg ⟨_, big j⟩ = Λ • φ.deg (l ⟨_, m j⟩) :=
    Subtype.ext (((funext (deg _)).trans ((congrArg seg (right Λ (τ j))).trans (seg_nsmul ..))).trans (congrArg (Λ • ·) (same ⟨_, m j⟩).symm))
  have e : h.1 = Δ + X.h.1 + Λ • fun v : Val E => ∑ j, max (v (τ j)) 0 := (congrArg Subtype.val φ.deg_h).symm.trans <| funext fun v => by
    simp [deg, w, AddMonoidHom.comp_assoc, left, seg, right, mul_sum, mul_max_of_nonneg]
  have ample : IsPolytope (h.1 - Δ) := by have := X.polytope; rw [e, add_assoc, add_sub_cancel_left]; fun_prop
  have := fineAxes 𝒜 Y ex (Y.mem_of_sub h.2 ex.polytope ample)
  generalize hp : (∏ j ∈ {i}ᶜ, .X ⟨_, m j⟩) * (q * .X D) = p at null ⊢
  have act (P : PolyFun G) : rename φ.deg ((∏ j ∈ {i}ᶜ, .X ⟨_, big j⟩) * rename l q * .X (l D)) • P = (Λ : ℝ) ^ #{i}ᶜ • rename (φ.deg ∘ l) p • P := by
    simp only [← hp, map_mul, map_prod, MvPolynomial.rename_X, MvPolynomial.rename_rename, far, mul_smul, prod_X_nsmul, Function.comp_apply]
  let L := unitLine 𝒜 Y (τ i) ((congrArg (· ∈ G) (same ⟨_, m i⟩)).mp (Subtype.prop _))
  obtain ⟨M, d, k⟩ := exists_axesMap (X := X) (Y := Y) (ℬ := 𝒜) (f := .id E) ⟨.id _, fun _ => rfl, fun _ => id⟩ ((congrArg (· ∈ G) (same X.h)).mp (Subtype.prop _))
  have one {x} {g : G} (h : x ∈ graded 𝒜 G g) (e : g = L.deg) (v : Rees.val _ x = 1) : x = L.x := Rees.ext (e ▸ h) L.x_mem (v.trans (Rees.val_of ..).symm)
  replace null := M.rename_mem_nullOn (Z := {.of L.x L.x_mem}) null <| by
    rintro _ rfl
    have e : M.deg ⟨_, m i⟩ = L.deg := Subtype.ext (funext (d _))
    exact ⟨_, rfl, e.symm, (one (M.mem _ _ (oneForm 𝒜 ⟨_, m i⟩ (seg_nonneg _)).mem) e ((k _).trans (Rees.val_of ..))).symm⟩
  rw [show ⇑M.deg = φ.deg ∘ l from funext fun D => Subtype.ext ((funext (d D)).trans (same D).symm)] at null
  have line : φ.deg (l ⟨_, m i⟩) = L.deg := Subtype.ext (same _)
  convert realised Y b (p := (Λ : ℝ) ^ Fintype.card ι • rename (φ.deg ∘ l) p) c0.le fun R _ _ _ => (est (𝔸 := axes 𝒜 Y) φ L Λ Λ0 (fun | n + 1, _ => ?_) line
    (one (φ.mem _ _ (Rees.of_mem ..)) line (by simp [val])) (line ▸ far i) (fun P h => (act P).trans (by rw [null P h, smul_zero])) R).imp
    fun σ => .imp_right fun h F => le_of_eq_of_le ?_ (h F) using 0
  · rw [map_smul Y.cls, show Y.cls (rename (φ.deg ∘ l) p) = X.cls p from (MvPolynomial.aeval_rename ..).trans (by simp [Function.comp_def, same, Fan.cls]), ← e]
  · exact good_self 𝒜 Y ex _ (by rw [succ_nsmul, AddSubgroup.coe_add, add_sub_assoc]; exact (Y.polytope.nsmul n).add ample)
  · rw [act, ← card_compl_add_card {i}]; simp [pow_succ', mul_assoc]

end GradedComplexes

theorem Lift.liftable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → E) (i : ι) {D D' q} (d : IsEffective D) (d' : IsEffective D') (e : D + D' = Sign.poles (τ i))
    (h : (∏ j ∈ {i}ᶜ, Sign.fibre (τ j)) * q ∈ 𝒜.nullOn (D ⊓ D')) : Liftable 𝒜 τ ((∏ j ∈ {i}ᶜ, Sign.fibre (τ j)) * (Chow.of D * q)) := by
  have le : D ≤ seg (τ i) := (le_add_of_nonneg_right d'.nonneg).trans e.le
  have f : Chow.of (seg (-τ i)) * 1 ∈ 𝒜.nullOn D := 𝒜.mul_mem_nullOn ⟨by simp, seg_nonneg _⟩ d <|
    𝒜.one_mem_nullOn ⟨.inf (by simp) d.toric, le_inf (seg_nonneg _) d.nonneg⟩ .zero fun _ l => 𝒜.unit_mem_full <| l.trans <| sub_nonneg.2 <|
      (inf_le_inf_left _ le).trans fun v => by simpa [seg] using le_total ..
  rw [seg_neg, Chow.of_sub (by simp) (by simp), show Chow.of (lin (τ i)) = 0 from Chow.of_unit _, show seg (τ i) = _ from e.symm, Chow.of_add d.toric d'.toric] at f
  obtain ⟨q, rfl⟩ := Chow.mk_surjective q
  have null : Chow.mk ((∏ j ∈ {i}ᶜ, .X (seg (τ j))) * (q * .X D)) ∈ 𝒜.nullOn (D + D') := by
    simp only [map_mul, map_prod, Chow.mk_X]
    rw [← mul_assoc, mul_comm]
    refine 𝒜.mem_nullOn_add d d' ((Ideal.add_mem_iff_left _ (𝒜.mul_mem_nullOn d' d (inf_comm D D' ▸ h))).1 ?_) (𝒜.mul_mem_nullOn d d' h)
    exact (congrArg (· ∈ 𝒜.nullOn D) (add_mul ..)).mp (Ideal.mul_mem_right _ _ (by simpa using f))
  rw [e] at null
  obtain ⟨X, m, k, w, z⟩ := ((Filter.eventually_all.2 fun j => eventually_mem (isToric_seg (τ j))).and ((eventually_mem d.toric).and
    ((eventually_cls_res q).and (mk_mem_nullAt.1 null)))).exists
  simp only [map_mul, map_prod, X.res_X (m _), X.res_X k, eqns_single 𝒜 X (D := Sign.poles (τ i)) (m i) (seg_nonneg _)] at z
  have := liftable_of_fan τ i X m (D := ⟨D, k⟩) d.nonneg le (X.res q) z
  simp only [map_mul, map_prod, Fan.cls_X, w, mul_comm (Chow.mk q)] at this
  exact this

end Grand
