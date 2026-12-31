import Gln.GaussianModel.ArthurParameters.ShtukaModuli.UniversalGerm
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.MonomialIdeals

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety Monomials

def Shtuka.Inner (x : Shtuka R 𝔖) : Prop := ∃ γ ∈ G.points 𝔊.F.K, (𝔊.disc R).Within (3 * (G.stride * 𝔖.radius)) ((𝔊.const R γ)⁻¹ * x.frame)

theorem Shtuka.Inner.map {x : Shtuka R 𝔖} (h : x.Inner) (a : R →ₐ[𝔊.k] S) : (x.map a).Inner := h.imp fun _ p => ⟨p.1, by simpa using within_map a p.2⟩

theorem Shtuka.Inner.deform {x : Path R 𝔖} (h : x.Inner) : x.deform.Inner := h.map (IsScalarTower.toAlgHom ..)

theorem Path.inner (z : Path 𝔊.k 𝔖) : z.Inner := by
  obtain ⟨γ, m, u, μ, l, i⟩ := 𝔖.joined _ z.scheme (by simpa [eq_inv_mul_of_mul_eq z.frob] using (z.within_rel w.length).inv)
  refine ⟨γ, m, ?_⟩
  convert ((G.within_chain _ u μ u.length).mul (within_of_mem i)).mono (c' := 3 * (G.stride * 𝔖.radius)) (by have := 𝔖.roomy; nlinarith) using 1
  simp [mul_assoc]

theorem Path.deform_origin (x : Path R 𝔖) : x.deform.map origin = x.toShtuka := by
  have : origin.comp (IsScalarTower.toAlgHom 𝔊.k R (MvPowerSeries (Fin w.length) R)) = .id _ _ := by ext; simp [MvPowerSeries.algebraMap_apply]
  refine Shtuka.ext ?_ (funext fun j => ?_) ?_ <;> simp [Path.deform, Shtuka.map, Gal.map, this]
  ext; simp [this]

theorem Path.deform_chamber (x : Path R 𝔖) (a : R →ₐ[𝔊.k] S) (j) : 𝔊.map (a.comp origin) (x.deform.ch j) = (x.map a).ch j := by
  rw [map_toShtuka, ← x.deform_origin]; simp

@[simp] theorem Path.map_id (x : Path R 𝔖) : x.map (.id ..) = x := Path.ext (by ext; simp) (by simp)

namespace Embedding
variable (E : Embedding 𝔖) {g : E.P.G} {f : Path 𝔊.k 𝔖 → MvPowerSeries (Fin w.length) 𝔊.k}

variable (f) in
def Takes (x : Path R 𝔖) (v : MvPowerSeries (Fin w.length) R) : Prop := ∀ (N : ℕ) (s t : E.P.A),
  (∀ y : Path 𝔊.k 𝔖, N ≤ (E.eval y.deform s * f y - E.eval y.deform t).order) → N ≤ (E.eval x.deform s * v - E.eval x.deform t).order

theorem eval_deform (x : Path R 𝔖) (a : R →ₐ[𝔊.k] S) (s) : E.eval (x.map a).deform s = (E.eval x.deform s).map (a : R →+* S) :=
  E.eval_map (MvPowerSeries.mapAlgHom a) (fun _ _ p => p.deform_map x a) s

variable {E}

theorem takes_self (z) : E.Takes f z (f z) := fun _ _ _ h => h z

theorem Takes.map {x : Path R 𝔖} {v} (h : E.Takes f x v) (a : R →ₐ[𝔊.k] S) : E.Takes f (x.map a) (v.map (a : R →+* S)) := fun N s t p => by
  simpa [eval_deform] using (h N s t p).trans (MvPowerSeries.le_order_map (a : R →+* S))

variable (formal : Germs.IsFormal E.germ g f)
include formal

theorem exists_takes [Algebra.FiniteType 𝔊.k R] (x : Path R 𝔖) : ∃ v, E.Takes f x v ∧ ∀ a : R →ₐ[𝔊.k] 𝔊.k, v.map (a : R →+* 𝔊.k) = f (x.map a) := by
  suffices ∀ α, ∃ c : R, ∀ a : R →ₐ[𝔊.k] 𝔊.k, a c = (f (x.map a)).coeff α by
    choose v e using this
    obtain ⟨v, e⟩ : ∃ v : MvPowerSeries _ R, ∀ a : R →ₐ[𝔊.k] 𝔊.k, v.map (a : R →+* 𝔊.k) = f (x.map a) := ⟨v, fun a => MvPowerSeries.ext fun α => e α a⟩
    refine ⟨v, fun N s t h => MvPowerSeries.nat_le_order fun α l => eq_zero_of_points (k := 𝔊.k) fun a => ?_, e⟩
    have := MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.2 l).trans_le (h (x.map a)))
    rwa [eval_deform, eval_deform, ← e, ← map_mul, ← map_sub] at this
  intro α
  let I : Ideal R := ⟨⟨⟨{b | ∃ c : R, ∀ a : R →ₐ[𝔊.k] 𝔊.k, a c = a b * (f (x.map a)).coeff α}, fun ⟨c, p⟩ ⟨d, q⟩ => ⟨c + d, by simp [p, q, add_mul]⟩⟩, 0, by simp⟩,
    fun r _ ⟨c, p⟩ => ⟨r * c, by simp [p, mul_assoc]⟩⟩
  suffices 1 ∈ I from this.imp (by simp)
  by_contra no
  obtain ⟨M, _, le⟩ := I.exists_le_maximal (I.ne_top_iff_one.2 no)
  obtain ⟨a, rfl⟩ := exists_point 𝔊.k M
  obtain ⟨s, ne, t, -, h⟩ := formal (x.map a) (α.degree + 1)
  obtain ⟨u, e⟩ := sub_dvd_pow_sub_pow (.C (E.eval x.family s.val)) (.C (E.eval x.family s.val) - E.eval x.deform s.val) (α.degree + 1)
  refine ne ((Coords.mem_pt _ s.mem).2 (eq_zero_of_pow_eq_zero (n := α.degree + 1) (.trans ?_
    (@le (E.eval x.family s.val ^ (α.degree + 1)) ⟨(u * E.eval x.deform t).coeff α, fun b => ?_⟩))))
  · simp [Germ.coords, eval_deform]
  replace e := congr(($e).map (b : R →+* 𝔊.k))
  have : (u * E.eval x.deform t).map (b : R →+* 𝔊.k) - .C (b (E.eval x.family s.val ^ (α.degree + 1))) * f (x.map b) ∈
      RingHom.ker MvPowerSeries.constantCoeff ^ (α.degree + 1) := by
    convert sub_mem (Ideal.mul_mem_left _ (-u.map (b : R →+* 𝔊.k)) (mem_pow_iff.2 (h (x.map b)))) (Ideal.mul_mem_left _ (f (x.map b))
      (Ideal.pow_mem_pow (x := (.C (E.eval x.family s.val) - E.eval x.deform s.val).map (b : R →+* 𝔊.k)) (by simp) _)) using 1
    simp [eval_deform] at e ⊢
    linear_combination -f (x.map b) * e
  simpa only [map_sub, sub_eq_zero, MvPowerSeries.coeff_C_mul] using!
    MvPowerSeries.coeff_of_lt_order (d := α) ((Nat.cast_lt.2 (lt_add_one _)).trans_le (mem_pow_iff.1 this))

theorem Takes.classify {x : Path R 𝔖} {v} (takes : E.Takes f x v) {z : Path 𝔊.k 𝔖} {a : R →ₐ[𝔊.k] 𝔊.k} {N : ℕ}
    {y : Fin w.length → MvPowerSeries (Fin w.length) R} {u : Fin w.length → (MvPowerSeries (Fin w.length) R)ˣ}
    {φ : MvPowerSeries (Fin w.length) 𝔊.k →ₐ[𝔊.k] MvPowerSeries (Fin w.length) R ⧸ RingHom.ker (a.comp origin) ^ N}
    (zero : ∀ j, a.comp origin (y j) = 0) (eφ : ∀ j, φ (.X j) = Ideal.Quotient.mk _ (y j))
    (h : ∀ e f, IsSection e f → φ (f z.deform) ^ 𝔊.q = Ideal.Quotient.mk _ ((∏ j, u j ^ e j).1 * f x.deform ^ 𝔊.q)) :
    φ (f z) ^ 𝔊.q = Ideal.Quotient.mk _ ((∏ j, u j ^ E.weight g j).1 * v ^ 𝔊.q) := by
  obtain ⟨s, ne, t, m, near⟩ := formal z N
  have le : RingHom.ker MvPowerSeries.constantCoeff ≤ ((RingHom.ker (a.comp origin)).map (Ideal.Quotient.mk _)).comap φ :=
    ker_constantCoeff.le.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.mem_comap.2 (eφ j ▸ Ideal.mem_map_of_mem _ (zero j))))
  have p := Ideal.le_comap_pow φ N (Ideal.pow_right_mono le N (mem_pow_iff.2 (near z)))
  rw [← Ideal.map_pow, Ideal.map_quotient_self, Ideal.mem_comap, Ideal.mem_bot, map_sub, sub_eq_zero, map_mul, germ_eval] at p
  have q := Ideal.Quotient.eq.2 (Ideal.pow_right_mono (J := RingHom.ker (a.comp origin)) (fun _ h => by simp_all) N (mem_pow_iff.2 (takes N _ _ near)))
  have es := h _ _ (E.isSection s); have et := h _ _ (E.isSection ⟨_, t, m⟩)
  refine (((MvPowerSeries.isUnit_iff_constantCoeff (φ := E.eval z.deform s.val)).2 (Ne.isUnit (mt ((E.germ z).coords.mem_pt s.mem).2 ne))).map φ).pow 𝔊.q |>.mul_left_cancel ?_
  simp only [← p, map_add, Pi.add_apply, _root_.zpow_add, Finset.prod_mul_distrib, Units.val_mul, map_mul, map_pow, ← q, mul_pow] at et es ⊢
  rw [et, es]; ring

theorem Takes.eq_zero [IsLocalRing R] [IsNoetherianRing R] {x : Path R 𝔖} {v} (takes : E.Takes f x v) (inner : x.Inner) {z δ} (a : R →ₐ[𝔊.k] 𝔊.k)
    (mem : δ ∈ 𝔖.Γ) (moves : (x.map a).Moves δ z) (e : f z = 0) : v = 0 := by
  refine IsNilpotent.eq_zero ⟨𝔊.q, MvPowerSeries.ext fun α => (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (RingHom.ker_ne_top a)).le (Ideal.mem_iInf.2 fun N => ?_)⟩
  obtain ⟨y, u, φ, p, h⟩ := x.deform.exists_classify (a.comp origin) z mem inner.deform (by simpa only [Path.deform_chamber]) (N + α.degree)
  have := takes.classify formal (fun j => (p j).1) (fun j => (p j).2.1) h
  rw [e, map_zero, zero_pow q_pos.ne', eq_comm, Ideal.Quotient.eq_zero_iff_mem, Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _)] at this
  simpa using coeff_mem_pow (I := RingHom.ker a) this α

theorem order_le {y z : Path 𝔊.k 𝔖} {δ} (mem : δ ∈ 𝔖.Γ) (moves : y.Moves δ z) : (f z).order ≤ (f y).order := ENat.forall_natCast_le_iff_le.1 fun N l => by
  obtain ⟨c, u, φ, p, h⟩ := y.deform.exists_classify ((AlgHom.id ..).comp origin) z mem y.inner.deform (by simpa only [Path.deform_chamber, Path.map_id]) (N * 𝔊.q)
  have le : RingHom.ker MvPowerSeries.constantCoeff ≤ ((RingHom.ker ((AlgHom.id 𝔊.k 𝔊.k).comp origin)).map (Ideal.Quotient.mk _)).comap φ :=
    ker_constantCoeff.le.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.mem_comap.2 ((p j).2.1 ▸ Ideal.mem_map_of_mem _ (p j).1)))
  have := Ideal.le_comap_pow φ _ (Ideal.pow_right_mono le _ ((pow_mul (M := Ideal _) _ N 𝔊.q).ge (Ideal.pow_mem_pow (mem_pow_iff.2 l) 𝔊.q)))
  rw [← Ideal.map_pow, Ideal.map_quotient_self, Ideal.mem_comap, Ideal.mem_bot, map_pow, (takes_self y).classify formal (fun j => (p j).1) (fun j => (p j).2.1) h,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _)] at this
  have e := MvPowerSeries.order_prod (fun _ : Fin 𝔊.q => f y) .univ
  simp only [Fin.prod_const, Fin.sum_const, nsmul_eq_mul'] at e
  exact (ENat.mul_le_mul_right_iff (Nat.cast_ne_zero.2 q_pos.ne') (by simp)).1 ((Nat.cast_mul ..).ge.trans ((mem_pow_iff.1 this).trans e.le))

theorem order_eq {y z : Path 𝔊.k 𝔖} {δ} (mem : δ ∈ 𝔖.Γ) (moves : y.Moves δ z) : (f y).order = (f z).order :=
  (order_le formal (inv_mem mem) fun j l => by simpa [mul_assoc] using inv_mem (moves j l)).antisymm (order_le formal mem moves)

theorem eq_zero_along [IsDomain R] [Algebra.FiniteType 𝔊.k R] {x : Path R 𝔖} (inner : x.Inner) (a b : R →ₐ[𝔊.k] 𝔊.k) (e : f (x.map a) = 0) :
    f (x.map b) = 0 := by
  obtain ⟨v, takes, h⟩ := exists_takes formal x
  have := RingHom.ker_isPrime a
  have := Algebra.FiniteType.isNoetherianRing 𝔊.k R
  let l := IsScalarTower.toAlgHom 𝔊.k R (Localization.AtPrime (RingHom.ker a))
  obtain ⟨a', eq⟩ : ∃ a' : _ →ₐ[𝔊.k] 𝔊.k, a'.comp l = a :=
    ⟨IsLocalization.liftAlgHom (M := (RingHom.ker a).primeCompl) (f := a) fun c => Ne.isUnit c.2, by ext; simp [l]⟩
  have := (takes.map l).eq_zero formal (inner.map l) a' (one_mem _) (fun j _ => by simp [eq]) e
  rw [← h, show v = 0 from MvPowerSeries.ext fun α => (FaithfulSMul.algebraMap_eq_zero_iff ..).1 congr(($this).coeff α), map_zero]

omit formal in
theorem isFormal_form (s : E.P.Form) : Germs.IsFormal E.germ s.deg fun z => E.eval z.deform s.val := fun z _ =>
  ⟨1, Ideal.one_notMem _, s.val, by simpa using s.mem, by simp⟩

omit formal in
theorem exists_moves {y z : Path 𝔊.k 𝔖} (e : (E.germ y).pt = (E.germ z).pt) : ∃ δ ∈ 𝔖.Γ, y.Moves δ z :=
  have ⟨χ, h⟩ := Coords.pt_eq_iff.1 e.symm
  E.embeds.separates y z fun s => ⟨χ (Pi.single s 1 : E.τ → ℤ), fun i => by
    simpa [Germ.coords, ((E.sys s).isSection i).constantCoeff] using! h _ _ (E.form s i).mem⟩

end Embedding
end ArthurParameters.Carrier
