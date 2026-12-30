import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Duality.FiniteQuotientLimit
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Smoothness.ContinuousSections
noncomputable section
open scoped Classical
namespace ArtinAllFields.GaloisLifts.LiftingRing.WildLocalCohomology
open ArtinSoluble ArtinSoluble.CA Gal DiscreteCohomology Dual AppS IsLocalRing Function
open DegreeTwoDuality (JacobsonPowQuotient red red_surj)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {A R N : Type} [CommRing A] [AddCommGroup N] [Module A N]

theorem exists_retract {D G : Type} [Group D] [Group G] [Finite G] [Finite N] (i : D →* G) (σ : Representation A D N) (h : ∀ d, i d = 1 → σ d = 1) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module A W) (_ : Finite W) (ρ : Representation A G W) (j : N →ₗ[A] W) (r : W →ₗ[A] N),
      (∀ k : ℕ, (∀ x : N, k • x = 0) → ∀ x : W, k • x = 0) ∧ (∀ x, r (j x) = x) ∧ (∀ d x, ρ (i d) (j x) = j (σ d x)) ∧ ∀ d x, r (ρ (i d) x) = σ d (r x) := by
  obtain ⟨e, a, z⟩ : ∃ e : G → Module.End A N, (∀ d, e (i d) = σ d) ∧ ∀ g ∉ i.range, e g = 0 := ⟨extend i σ 0,
    FactorsThrough.extend_apply (fun a b e => σ.eq_iff.2 (h _ (i.eq_iff.1 e))) _, extend_apply' _ _⟩
  have k d g : e (i d * g) = σ d * e g ∧ e (g * i d) = e g * σ d := by
    obtain ⟨g, rfl⟩ | n := em (g ∈ i.range)
    · simp only [← map_mul, a, and_self]
    · simp [z g n, z _ (mt (i.range.mul_mem_cancel_left ⟨d, rfl⟩).1 n), z _ (mt (i.range.mul_mem_cancel_right ⟨d, rfl⟩).1 n)]
  let W : Submodule A (G → N) := ⟨⟨⟨{f | ∀ d g, f (i d * g) = σ d (f g)}, fun a b d g => by simp [a d g, b d g]⟩, fun _ _ => by simp⟩, fun c f a d g => by simp [a d g]⟩
  exact ⟨W, inferInstance, inferInstance, inferInstance,
    ⟨⟨fun g => ⟨⟨fun f => ⟨fun x => f.1 (x * g), fun d x => (congrArg f.1 (mul_assoc ..)).trans (f.2 d _)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, by ext; simp⟩,
      fun _ _ => by ext; simp [mul_assoc]⟩, (LinearMap.pi e).codRestrict W fun x d g => LinearMap.congr_fun (k d g).1 x, LinearMap.proj 1 ∘ₗ W.subtype,
    fun k h x => Subtype.ext (funext fun _ => h _), LinearMap.congr_fun (show e 1 = 1 by simpa using a 1),
    fun d x => Subtype.ext (funext fun g => LinearMap.congr_fun (k d g).2 x), fun d f => by simpa using f.2 d 1⟩

variable [IsCNL A] [ResFin p A]

theorem finite_local [Module.Finite A N] (σ : Representation A (Dec v) N) (co : ∀ x, IsCont A (σ · x)) (ch : ∀ x : N, p • x = 0) {s : A} {g}
    (hs : ∀ x, s • x = σ g x - x) {c : Dec v → Dec v → N} (cc : IsCont A (uncurry c)) (hc : ∀ g h l, c (g * h) l + c g h = σ g (c h l) + c g (h * l)) :
    ∃ u : Dec v → N, IsCont A u ∧ ∀ g h, s • c g h = σ g (u h) - u (g * h) + u g := by
  obtain ⟨τ, act⟩ : ∃ τ : ∀ n, Representation A (Dec v) (JacobsonPowQuotient A N n), ∀ n g x, τ n g (red A n x) = red A n (σ g x) :=
    ⟨fun _ => σ.quotient _ fun _ => Submodule.smul_top_le_comap_smul_top _ _, fun _ _ _ => rfl⟩
  let P n (u : Dec v → JacobsonPowQuotient A N n) := IsLocallyConstant u ∧ ∀ g h, s • red A n (c g h) = τ n g (u h) - u (g * h) + u g
  suffices key : ∀ n, (∃ x, P n x) ∧ ∃ Z : Set (Dec v → JacobsonPowQuotient A N n), Finite Z ∧ ∀ x y, P n x → P n y → x - y ∈ Z by
    refine (DegreeTwoDuality.exists_lim (P := P) (key · |>.1) (key · |>.2) fun m n φ e x k => ⟨k.1.comp φ, fun g h => ?_⟩).imp fun u k =>
      ⟨DegreeTwoDuality.cont_iff.2 (k · |>.1), fun g h => DegreeTwoDuality.red_ext A fun n => by simpa [act] using (k n).2 g h⟩
    obtain ⟨y, hy⟩ := red_surj (x h)
    simpa [← hy, act, e] using congrArg φ (k.2 g h)
  intro n
  have cl := v.place.isClosed_D
  have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1 (cl.preimage continuous_subtype_val).isCompact
  have := ResFin.finite p A
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (Ring.jacobson A)) n
  have : Finite (JacobsonPowQuotient A N n) := Submodule.finite_quotient_smul _ Module.Finite.fg_top
  obtain ⟨q, hq : ∀ d : Dec v, q d = d⟩ := (Dec v).subtype_injective.hasLeftInverse
  have qm {a b : F.G} (x : ↑a ∈ v.place.D) (y : ↑b ∈ v.place.D) : q (a * b) = q a * q b := by rw [hq ⟨a, x⟩, hq ⟨b, y⟩]; exact hq ⟨_, _⟩
  have sm {u : Dec v → JacobsonPowQuotient A N n} (h : IsLocallyConstant u) : SmoothOn v.place.D fun g => u (q g) := by
    simpa only [surjInv_eq] using DegreeTwoDuality.smooth₁ (A := A) (n := n) (u := fun g => surjInv red_surj (u (q g))) cl
      ((IsCont.of_isLocallyConstant (h.comp (surjInv red_surj))).congr fun d => by rw [hq d]; rfl)
  choose V hV using fun x : JacobsonPowQuotient A N n => sm (u := (τ n · x)) (by obtain ⟨x, rfl⟩ := red_surj x; simpa only [act] using DegreeTwoDuality.cont_iff.1 (co x) n)
  obtain ⟨U, le⟩ := (Set.finite_range V).bddBelow
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let mk := QuotientGroup.mk' (U.toSubgroup.subgroupOf F.G)
  have ker g : mk g = 1 ↔ ↑g ∈ U := QuotientGroup.eq_one_iff g
  obtain ⟨W, _, _, _, ρ₀, j, r, t, rj, ej, er⟩ := exists_retract (mk.comp (Dec v).subtype) (τ n) fun d e => LinearMap.ext fun x => by
    simpa [hq, show q 1 = 1 from hq 1] using hV x 1 d (one_mem _) d.2 (le ⟨x, rfl⟩ ((ker d).1 e))
  obtain ⟨ρ, so, ej, er⟩ : ∃ ρ : Representation A F.G W, DiscreteCohomology.Smooth ρ ∧ (∀ g : F.G, ↑g ∈ v.place.D → ∀ x, ρ g (j x) = j (τ n (q g) x)) ∧
      ∀ g : F.G, ↑g ∈ v.place.D → ∀ x, r (ρ g x) = τ n (q g) (r x) :=
    ⟨ρ₀.comp mk, fun x => ⟨U, fun g m => by simp [(ker g).2 m]⟩, fun g m => by rw [hq ⟨g, m⟩]; exact ej ⟨g, m⟩, fun g m => by rw [hq ⟨g, m⟩]; exact er ⟨g, m⟩⟩
  replace t := t (p ^ 1) (red_surj.forall.2 fun x => by rw [pow_one, ← map_nsmul, ch, map_zero])
  constructor
  · have z : (fun a b => j (red A n (c (q a) (q b)))) ∈ Z2 ρ v.place.D :=
      ⟨(DegreeTwoDuality.smooth₂ (A := A) (n := n) (c := fun a b => c (q a) (q b)) cl (cc.congr fun d => by rw [hq d.1, hq d.2]; rfl)).imp
        fun U h a b u v ha hb hu hv x y => congrArg j (h a b u v ha hb hu hv x y), fun a b l x y z => by simp only [qm x y, qm y z, ej a x, act, ← map_add, hc]⟩
    let φ := j ∘ₗ (s • r)
    have eq (a : F.G) (h : ↑a ∈ v.place.D) m : φ (ρ a m) = ρ a (φ m) := by simp [φ, ej a h, er a h]
    have mp {c} (z : c ∈ Z2 ρ v.place.D) : (fun a b => φ (c a b)) ∈ Z2 ρ v.place.D :=
      ⟨z.1.imp fun U h a b u v ha hb hu hv x y => congrArg φ (h a b u v ha hb hu hv x y), fun a b l x y w => by simp only [← eq a x, ← map_add, z.2 a b l x y w]⟩
    obtain ⟨m, e⟩ := Submodule.mkQ_surjective _ (trace ρ v.place fun a b => j (red A n (c (q a) (q b))))
    obtain ⟨u, su, hu⟩ := (trace_eq_zero_iff so ⟨1, t⟩ (mp z)).1 ((trace_map (ρ' := ρ) ⟨1, t⟩ ⟨1, t⟩ φ.toAddMonoidHom eq z e.symm).trans
      ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨g, j (r m), g.2, by
        obtain ⟨x, e⟩ := red_surj (r m)
        rw [DegreeTwoDuality.pmul_eps t, ej g g.2, hq, ← e, act, ← map_sub, ← map_sub, ← hs, map_smul, e]; rfl⟩)))
    exact ⟨fun g => r (u g), (Pres.lc_of_smoothOn (T := Dec v) su _ continuous_subtype_val fun g => g.2).comp r, fun a b => by
      simpa [φ, rj, er a a.2, hq] using congrArg r (hu a b a.2 b.2)⟩
  obtain ⟨π', d⟩ := exists_dual (ρ := ρ) ⟨‹_›, so, 1, t⟩ t
  have := d.right.finite
  have fin : {h | h ∈ Z1 ρ v.place.D ∧ ∀ g ∉ Dec v, h g = 0}.Finite :=
    Nat.finite_of_card_ne_zero ((card_Z1_local_euler_characteristic d v.place).trans_ne (mul_pos (pow_pos Nat.card_pos _) Nat.card_pos).ne')
  refine ⟨_, fin.image fun h (g : Dec v) => r (h g), fun x y hx hy => ⟨fun g => if ↑g ∈ v.place.D then j (x (q g) - y (q g)) else 0,
    ⟨⟨(sm (hx.1.sub hy.1)).imp fun U h a b ha hb m => (if_pos (mul_mem ha hb)).trans ((congrArg j (h a b ha hb m)).trans (if_pos ha).symm), fun a b ha hb => ?_⟩,
      fun g h => if_neg h⟩, funext fun g => by simp [show g.1.1 ∈ v.place.D from g.2, rj, hq]⟩⟩
  simp only [Subgroup.coe_mul, mul_mem ha hb, ha, hb, if_true, ej a ha, qm ha hb, ← map_add]
  congr 1; rw [map_sub]
  linear_combination (norm := abel) hx.2 (q a) (q b) - hy.2 (q a) (q b)

variable [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra A R] {χ : Dec v →* R}
  (hp : (p : R) ∈ maximalIdeal R) (co : IsCont A χ) (int : ∀ g, ∃ a, χ g - algebraMap A R a ∈ maximalIdeal R) {g₀ : Dec v} (ne : IsUnit (χ g₀ - 1))

variable (A χ N) in
def Van [Module R N] : Prop := ∀ c : Dec v → Dec v → N, IsCont A (uncurry c) → (∀ g h l, c (g * h) l + c g h = χ g • c h l + c g (h * l)) →
  ∃ u : Dec v → N, IsCont A u ∧ ∀ g h, c g h = χ g • u h - u (g * h) + u g

include hp co int ne

theorem van_field [Module R N] [IsScalarTower A R N] (z : ∀ r ∈ maximalIdeal R, ∀ x : N, r • x = 0) : Van A N χ := by
  intro c cc hc
  choose a ha using int
  have e g (x : N) : χ g • x = a g • x := by simpa [sub_smul, sub_eq_zero] using z _ (ha g) x
  have ⟨M, fg, m, _⟩ := cc
  have := Module.Finite.iff_fg.2 fg
  obtain ⟨σ, hσ⟩ : ∃ σ : Representation A (Dec v) M, ∀ g x, (σ g x).1 = χ g • x.1 :=
    ⟨⟨⟨fun g => a g • 1, LinearMap.ext fun x => Subtype.ext ((e 1 x).symm.trans (by simp))⟩, fun g h => LinearMap.ext fun x =>
      Subtype.ext (show a _ • x.1 = a g • a h • x.1 by simp [← e, mul_smul])⟩, fun g x => (e g x).symm⟩
  obtain ⟨u, cu, hu⟩ := finite_local σ (fun x => .of_injective M.subtype Subtype.val_injective ((co.smul (.const x.1)).congr fun g => (hσ g x).symm))
    (fun x => Subtype.ext ((Nat.cast_smul_eq_nsmul R p x.1).symm.trans (z _ hp _))) (s := a g₀ - 1) (g := g₀) (fun x => by ext; simp [hσ, e, sub_smul])
    (c := fun g h => ⟨c g h, m (g, h)⟩) (.of_injective M.subtype Subtype.val_injective cc) fun g h l => by ext; simp [hσ, hc]
  obtain ⟨w, hw⟩ := ne.exists_left_inv
  refine ⟨fun g => w • (u g).1, (IsCont.const w).smul (cu.map M.subtype), fun g h => ?_⟩
  have := congrArg Subtype.val (hu g h)
  simp only [sub_smul, one_smul, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, hσ, ← e] at this
  linear_combination (norm := module) w • this - hw • c g h

theorem van [Module R N] [IsScalarTower A R N] : Van A N χ := by
  obtain ⟨n, z⟩ : ∃ n : ℕ, ∀ r ∈ maximalIdeal R ^ n, ∀ x : N, r • x = 0 := ((isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›).imp fun n e => by simp [e]
  induction n generalizing N with
  | zero => exact van_field hp co int ne fun r _ => z r (by simp)
  | succ n ih =>
    intro c cc hc
    let M : Submodule R N := maximalIdeal R • ⊤
    obtain ⟨u, cu, hu⟩ := van_field (N := N ⧸ M) hp co int ne
      (fun r m => M.mkQ_surjective.forall.2 fun x => (Submodule.Quotient.mk_eq_zero M).2 (Submodule.smul_mem_smul m trivial))
      (fun g h => M.mkQ (c g h)) (cc.map (M.mkQ.restrictScalars A)) fun g h l => congrArg M.mkQ (hc g h l)
    obtain ⟨x, hx, cx⟩ : ∃ x : Dec v → N, (∀ g, M.mkQ (x g) = u g) ∧ IsCont A x :=
      (LiftSmoothness.exists_section (M.mkQ.restrictScalars A) M.mkQ_surjective cu).elim fun s h => ⟨_, h⟩
    simp only [← hx] at hu
    obtain ⟨y, cy, hy⟩ := ih (N := M) (fun r m x => Subtype.ext (Submodule.smul_induction_on (p := fun x : N => r • x = 0) x.2
        (fun a k x _ => by rw [smul_smul, z _ (pow_succ (maximalIdeal R) n ▸ Ideal.mul_mem_mul m k)]) fun _ _ a b => by rw [smul_add, a, b, add_zero]))
      (fun g h => ⟨c g h - (χ g • x h - x (g * h) + x g), (Submodule.Quotient.eq M).1 (hu g h)⟩)
      (.of_injective (M.subtype.restrictScalars A) Subtype.val_injective
        (cc.sub ((((co.comp continuous_fst).smul (cx.comp continuous_snd)).sub (cx.comp continuous_mul)).add (cx.comp continuous_fst))))
      fun g h l => by ext; simp only [Submodule.coe_add, Submodule.coe_smul, map_mul, mul_assoc]; linear_combination (norm := module) hc g h l
    refine ⟨fun g => x g + y g, cx.add (cy.map (M.subtype.restrictScalars A)), fun g h => ?_⟩
    have := congrArg Subtype.val (hy g h)
    push_cast at this
    linear_combination (norm := module) this

end ArtinAllFields.GaloisLifts.LiftingRing.WildLocalCohomology
