import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.HardLefschetzRationalMap
import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.LiftingCriterion

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Variety Covering Function
open Test (twist)
variable {k σ Γ H : Type} [Field k] {X Y : Variety k} [Group Γ] [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ Γ H} {C : X.Covering Γ}

theorem twist_eq [X.Projective] {g g'} (h : ∀ x ∈ C.Z, ∃ s ∈ X.deg g, ∃ t ∈ X.deg g', s ∉ x.ideal ∧ t ∉ x.ideal ∧
    ∀ y ∈ C.Z, ∃ b ∉ y.ideal, ∃ c ∉ y.ideal, b * s = c * t) : (twist (-g) : Module.End ℂ (C.Test ρ)) = twist (-g') := Test.gen_ext fun x z m => by
  obtain ⟨s, hs, t, ht, ns, nt, h⟩ := h x z
  let K := Ideal.span {s} ⊔ .span {t}
  have : X.Homog K := by rw [show K = .span {s, t} from (Ideal.span_insert ..).symm]; exact X.homog_span (by simpa using ⟨⟨_, hs⟩, _, ht⟩)
  let U := x.sheaf.sub (Submodule.map (X.O.toQuot x.ideal).hom K)
  have key {g s} (hs : s ∈ X.deg g) (n : s ∉ x.ideal) (t) (e : K = .span {s} ⊔ .span {t}) (h : ∀ y ∈ C.Z, ∃ b ∉ y.ideal, s ∣ b * t) :
      twist (-g) (C.gen ρ x m) = C.of ρ (C.spread ρ x m) U := by
    have o := x.over.on_dom (mem_dom_spread (ρ := ρ) z m)
    rw [gen_eq_of z, Test.twist_of o]
    refine (isAdditive_of ..).of_isoOn (o.twist _) ⟨(LinearMap.lsmul X.A x.sheaf s).codRestrict _ (by
      rintro ⟨a⟩; exact ⟨s * a, e.ge (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 (dvd_mul_right ..))), rfl⟩),
      fun m => x.sheaf.smul_mem' hs m⟩ (.mk (injOn_iff.2 fun y _ => ?_) (surjOn_iff.2 fun y _ => ?_))
    · rintro ⟨a⟩ e
      exact ⟨1, y.ideal.one_notMem, (one_smul ..).trans <| (Submodule.Quotient.mk_eq_zero _).2 <|
        (x.isPrime.mem_or_mem ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val e))).resolve_left n⟩
    rintro ⟨_, a, m, rfl⟩
    by_cases l : x ≤ y
    · obtain ⟨b, n, c, q⟩ := h y (mem_Z_of_le z l)
      obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.1 ((Ideal.span_insert ..).ge (e.le m))
      exact ⟨b, n, Submodule.Quotient.mk (b * u + c * v), Subtype.ext (congrArg Submodule.Quotient.mk
        (show s * _ = b * _ by linear_combination -v * q))⟩
    obtain ⟨b, m, n⟩ := SetLike.not_le_iff_exists.1 (Point.le_def.not.1 l)
    exact ⟨b, n, 0, (map_zero _).trans (Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (x.ideal.mul_mem_right a m)).symm)⟩
  rw [key hs ns t rfl, key ht nt s (sup_comm ..)] <;> intro y z <;> obtain ⟨b, hb, c, hc, e⟩ := h y z
  exacts [⟨b, hb, Dvd.intro_left _ e.symm⟩, ⟨c, hc, Dvd.intro_left _ e⟩]

structure Blow (ω : Y.G) (v : σ → Y.A) extends Model Y where
  S : V.System σ
  mem (i) : v i ∈ Y.deg ω
  ev_val (i) : ev.ring (S.val i) = v i
  mem_irr (i) {b} : b ∈ Y.irr → S.val i * π.ring b ∈ V.irr
  wt : V.G →+ ℤ
  deg_eq (g) : π.deg (ev.deg g) = g + wt g • π.deg ω - wt g • S.deg

attribute [simp] Blow.ev_val
variable {ω : Y.G} {v : σ → Y.A}

theorem nonempty_blow [Y.Projective] [Y.Integral] [Fintype σ] (mem : ∀ i, v i ∈ Y.deg ω) {i} (n : v i ∉ Y.generic.ideal) : Nonempty (Blow ω v) := by
  let R : Pre (space k σ) Y := ⟨MvPolynomial.aeval v, zmultiplesHom _ ω, aeval_mem (zmultiplesHom _ ω) (by simpa)⟩
  have irr (i : σ) : (System.coordinates k σ).val i ∈ (space k σ).irr := 
    (Fintype.prod_unique fun _ : Unit => Ideal.span (MvPolynomial.X (R := k) '' (.univ : Set σ))).ge (Ideal.subset_span ⟨i, trivial, rfl⟩)
  have ev (i) : R.ring ((System.coordinates k σ).val i) = v i := MvPolynomial.aeval_X ..
  obtain ⟨G⟩ := R.graph ⟨_, irr i, ev i ▸ n⟩
  refine ⟨G.toModel, (System.coordinates k σ).pullback G.f, mem, fun i => (G.ev_f _).trans (ev i), fun i => G.mem_irr (irr i), G.wt, fun g => ?_⟩
  exact (G.deg_eq g).trans congr(g + $(map_zsmul G.π.deg (G.wt g) ω) - $(AddMonoidHom.apply_int _ G.f.deg (G.wt g)))

namespace Blow
variable (B : Blow ω v) {y : B.V.Point} {i : σ}

theorem swap (i j) : B.S.val j * B.π.ring (v i) = B.π.ring (v j) * B.S.val i :=
  B.ext (B.V.mul_mem (B.S.mem j) (B.π.map_mem (B.mem i)) rfl) (B.V.mul_mem (B.π.map_mem (B.mem j)) (B.S.mem i)) (by simp)

theorem notMem (n : B.π.ring (v i) ∉ y.ideal) : B.S.val i ∉ y.ideal := fun m =>
  (B.S.exists_val_notMem y).elim fun j h => y.isPrime.mul_notMem h n (B.swap i j ▸ Ideal.mul_mem_left _ _ m)

theorem exists_unit {R : Type} [CommRing R] (f : B.V.A →+* R) (h : ∀ a ∉ y.ideal, IsUnit (f a)) (n : B.π.ring (v i) ∉ y.ideal) :
    ∃ u : Rˣ, ∀ {g a}, a ∈ B.V.deg g → f a = (u ^ B.wt g : Rˣ) * f (B.π.ring (B.ev.ring a)) := by
  obtain ⟨⟨s, hs⟩, x, hx⟩ := And.intro (h _ n) (h _ (B.notMem n))
  refine ⟨x / s, fun {g a} ha => ?_⟩
  obtain ⟨m, n, e⟩ : ∃ m n : ℕ, B.wt g = m - n := ⟨_, _, (Int.toNat_sub_toNat_neg _).symm⟩
  have mem (m n : ℕ) := B.V.mul_mem (B.V.pow_mem (B.S.mem i) m) (B.V.pow_mem (B.π.map_mem (B.mem i)) n) rfl
  have := congrArg f <| B.ext (B.V.mul_mem ha (mem n m) rfl)
    (B.V.mul_mem (B.π.map_mem (B.ev.map_mem ha)) (mem m n) (by rw [B.deg_eq, e]; module)) (by simp; ring)
  simp only [map_mul, map_pow, ← hs, ← hx, ← Units.val_pow_eq_pow_val, ← Units.val_mul] at this
  rw [← Units.mul_left_inj (x ^ n * s ^ m), this, mul_comm _ (f _), mul_assoc, ← Units.val_mul, e]
  congr 2; apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow, ofMul_zpow, ofMul_div]; module

theorem mem_iff (n : B.π.ring (v i) ∉ y.ideal) {g a} (h : a ∈ B.V.deg g) : a ∈ y.ideal ↔ B.ev.ring a ∈ (B.π.pt y).ideal := by
  obtain ⟨u, e⟩ := B.exists_unit (algebraMap _ y.ideal.ResidueField) (by simp) n
  rw [B.π.mem_pt (B.ev.map_mem h), ← Ideal.algebraMap_residueField_eq_zero, e h, Units.mul_right_eq_zero, Ideal.algebraMap_residueField_eq_zero]

theorem le_comap (n : B.π.ring (v i) ∉ y.ideal) : y.ideal ≤ (B.π.pt y).ideal.comap B.ev.ring := le_of_forms fun s => (B.mem_iff n s.mem).1

theorem sm (n : B.π.ring (v i) ∉ y.ideal) {J : Ideal Y.A} {K : Ideal B.V.A} [B.V.Homog K] (le : J ≤ K.comap B.π.ring) (ge : K ≤ J.comap B.ev.ring)
    (h : IsQuotientSmoothAt k (B.π.pt y).ideal J) : IsQuotientSmoothAt k y.ideal K := fun R _ _ I z f unit l => by
  obtain ⟨g, l, e⟩ := h R I z (f.comp B.π.alg) (fun a h => unit _ fun m => h (by simpa using B.le_comap n m)) fun _ m => l (le m)
  obtain ⟨u, H⟩ := B.exists_unit f.toRingHom unit n
  obtain ⟨u, rfl⟩ : ∃ w : Rˣ, Units.map (Ideal.Quotient.mk I).toMonoidHom w = u :=
    (Ideal.Quotient.mk_surjective u.1).elim fun _ e => ⟨(Smoothness.isUnit_of_mk z (e ▸ u.isUnit)).unit, Units.ext e⟩
  refine ⟨scale (g.comp B.ev.ring) ⟨fun d => (u ^ B.wt d : Rˣ), by simp, by simp [zpow_add]⟩, le_of_forms fun s m =>
    (scale_apply _ _ s.mem).trans (mul_eq_zero_of_right _ (l (ge m))), fun a => ?_⟩
  induction a using B.V.O.induction with
  | mem d a m => rw [scale_apply _ _ m, map_mul, show f a = _ from H m, ← map_zpow]; exact congrArg _ (e _)
  | add _ _ a b => simp only [map_add, a, b]

end Blow

theorem HardFree.along [PerfectField k] (hard : HardFree C ρ) [Y.Projective] [Y.Integral] [IsDomain Y.A] {D : Y.Covering Γ} [D.Smooth] [D.Small]
    {r : Pre X Y} (c : r.Covers C D) (gen : ∀ y ∈ D.Z, ω ∈ y.cone) {a : Fin 2 → Y.A} (ha : ∀ i, a i ∈ Y.deg ω)
    (free : ∀ G : MvPolynomial (Fin 2) X.A, G.eval₂ r.ring a = 0 → G = 0) {z} (hz : z ∈ D.Z) (sm : ∀ y, z ≤ y → IsQuotientSmoothAt k y.ideal z.ideal) {w} (hw : w ∈ Y.deg ω)
    (m : w ∈ z.ideal) (special : ∀ y, z ≤ y → ∀ b ∉ y.ideal, b * w ∉ y.ideal ^ 2) {φ : D.Test ρ} (h : twist ω φ = φ) : D.against ρ z φ = 0 := by
  obtain ⟨n, s, deg, cover⟩ := exists_forms_of_closed (isClosed_zeros D.I) (P := (·.deg = ω)) fun y m =>
    (gen y m).elim fun s h => ⟨⟨_, s, h.1⟩, h.2, rfl⟩
  let v : Option (Fin n ⊕ Fin 2) → Y.A := (·.elim w (Sum.elim (s · |>.val) ![a 1, -a 0]))
  have := r.ring.toRingHom.domain_nontrivial
  have ne : v (some (.inr 0)) ≠ 0 := fun e => MvPolynomial.X_ne_zero 1 (free _ (by simpa [v] using e))
  obtain ⟨B⟩ := nonempty_blow (ω := ω) (v := v) (Option.rec hw (Sum.rec (fun i => deg i ▸ (s i).mem) (Fin.forall_fin_two.2 ⟨ha 1, neg_mem (ha 0)⟩)))
    (i := some (.inr 0)) (Y.generic_eq_bot ▸ ne)
  let E := D.comap B.π
  let π : E.Hom D := D.hom _
  have off {y} (m : y ∈ E.Z) : ∃ i, B.π.ring (v i) ∉ y.ideal := (cover _ (π.mem_Z.1 m)).elim fun i n => ⟨some (.inl i), (B.π.mem_pt (s i).mem).not.1 n⟩
  have smooth : E.Smooth := ⟨fun y m => (off m).elim fun _ n => isQuotientSmoothAt_bot.1 (B.sm n bot_le bot_le (isQuotientSmoothAt_bot.2 (Smooth.out _ (π.mem_Z.1 m))))⟩
  let q := Y.cutMap z.ideal
  let e := B.ev.comp q
  let i : Map (Y.cut z.ideal) B.V := ⟨e.ring.toRingHom, e.deg, e.map_mem, by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨l, p⟩ => by_contra fun n => ?_
    obtain ⟨⟨i, hi⟩, b, m, hb⟩ := And.intro (cover _ (mem_Z_of_le hz ((Y.range_pt_cut z.ideal).le ⟨.of P n, rfl⟩))) (q.pt (.of P n)).exists_form
    refine (q.pt (.of P n)).isPrime.mul_notMem hi hb ((q.mem_pt (s i * b).mem).2 ((mem_core (q.map_mem (s i * b).mem)).2 ?_))
    rw [show (s i * b).val = B.ev.ring (B.S.val (some (.inl i)) * B.π.ring b.val) by simp [v]]
    exact l (Ideal.mem_map_of_mem _ (B.mem_irr _ m))⟩
  have : i.Linear := ⟨e.ring.commutes⟩
  have comp : B.π.comp i = q := Map.ext (RingHom.ext fun a => congrArg q.ring (B.ev_π a)) (AddMonoidHom.ext B.deg_π)
  have pt y : π.pt (i.pt y) = q.pt y := by rw [← comp, Map.pt_comp]
  let j : (D.comap q).Hom E := ⟨i, fun {y} => by rw [π.mem_Z, pt]; exact (D.hom _).mem_Z, fun _ _ => (congrArg₂ D.move (pt _) (pt _)).symm⟩
  have gen : generic _ ∈ (D.comap q).Z := (D.hom _).mem_Z.2 (by simpa [q] using hz)
  have : IsDomain (Y.cut z.ideal).A := Ideal.Quotient.isDomain _
  rw [against, LinearMap.comp_apply, ← show π.comp j = D.hom (Y.cutMap _) from Hom.ext congr(($comp).ring) congr(($comp).deg), Hom.pull_comp,
    j.degreeOn_pull (.of_comp (f := B.π) (g := i) ((congrArg Map.Embeds comp).mpr (Map.embeds_cut _))) gen]
  obtain ⟨x, e, hx, down⟩ : ∃ x, j.pt (generic _) = x ∧ x ∈ E.Z ∧ B.π.pt x = z := ⟨_, rfl, j.mem_Z.1 gen, (pt _).trans (pt_generic_cut z)⟩
  have le : x.ideal ≤ z.ideal.comap B.ev.ring := (off hx).elim fun _ n => down ▸ B.le_comap n
  rw [e]
  refine hard (c.comp B.π) B.S (B.π.ring ∘ a) (fun G e => free G ?_) ?_ 0 (fun e => ne (by rw [← B.ev_val, e, map_zero])) x hx
    ((smooth.out.regular.mono (zeros_anti hx)).isLocalCompleteIntersection_of_regularAlong (smoothAlong_cut.2 fun y l => ?_).regular)
    ((off hx).elim fun _ n => (B.mem_iff n (B.S.mem _)).2 (by rwa [down, B.ev_val])) (fun y l b n m => ?_) _ ?_
  · simpa using congrArg B.ev.ring ((MvPolynomial.eval₂_comp_left B.π.ring (r.ring : X.A →+* Y.A) a G).trans e)
  · have := B.swap (some (.inr 1)) (some (.inr 0))
    simp [v] at this ⊢; linear_combination -this
  · exact (off (mem_Z_of_le hx l)).elim fun _ n => B.sm n (down ▸ core_le) le (sm _ (down ▸ B.π.pt_mono l))
  · obtain ⟨_, off⟩ := off (mem_Z_of_le hx l)
    refine n (B.V.O.mem_of_proj_mem fun g => (B.mem_iff off (B.V.O.proj_mem g b)).2 (by_contra fun n => special _ (down ▸ B.π.pt_mono l) _ n ?_))
    replace m := B.V.O.proj_mem_of_mem (S := y.ideal * x.ideal) m (g + B.S.deg)
    rw [← smul_eq_mul b, B.V.O.proj_smul_right (B.S.mem _), add_sub_cancel_right] at m
    simpa [sq, v] using Ideal.le_comap_mul _ (Ideal.mul_mono (B.le_comap off) (le_trans l (B.le_comap off)) m)
  have e := twist_eq (C := E) (ρ := ρ) (g := B.π.deg ω) (g' := B.S.deg) fun x m => (off m).elim fun i n =>
    ⟨_, B.π.map_mem (B.mem i), _, B.S.mem i, n, B.notMem n, fun y m => (off m).elim fun j n => ⟨_, B.notMem n, _, n, B.swap i j⟩⟩
  conv_lhs => rw [← show twist (-ω) φ = φ by simpa [Test.twist_twist] using congrArg (twist (-ω)) h.symm, π.pull_twist, map_neg, e]
  simp [Test.twist_twist]

end ArthurParameters.Cut.Orbifold₂
