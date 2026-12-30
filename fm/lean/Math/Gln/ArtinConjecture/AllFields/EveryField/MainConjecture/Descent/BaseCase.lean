import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Congruence
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Tower02
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Newton
noncomputable section
namespace ArtinAllFields.EF.MC.FlagPathCongruence
open ArtinSoluble Gal Gal.Framed Filter IsLocalRing ArtinSoluble.CA
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K F : Fld E} {n a : ℕ} {R B : Type} [CommRing R] [IsCNL R] [CommRing B]
  {P : Rep p n R} {𝔞 : Ideal R} {A : Set (Place p)} (c : Clean P 𝔞 A K) (f : R →+* B)

def hom : K.G →* Ot P.t :=
  ⟨⟨fun g => Ot.of _ (P.x g), MatCongruent.eq_one (x := P.x 1) (t := P.t) (cg_iff.2 (c.isRep.x_mem 1 (one_mem _))) (by rw [← c.isRep.mul 1 (one_mem _) 1 (one_mem _), mul_one])⟩,
    fun g h => c.isRep.mul g g.2 h h.2⟩

variable (P 𝔞 A K) in
structure IsStart (I 𝔟 : Ideal B) (k : Place p → Mat n B) (y : F.G → Mat n B) : Prop where
  clean : Clean P 𝔞 A F
  q : F.q = K.q
  sm : IsLocallyConstantOfLevel (pPlaces p) fun g => y g - (P.x g).map f
  mul : ∀ g h, MatCongruent I (triangularAlgebraMul (f ∘ P.t) (y g) (y h)) (y (g * h))
  near : ∀ g, MatCongruent 𝔟 (y g) ((P.x g).map f)
  frame : ∀ w ∈ pPlaces p, ∃ j, MatCongruent ((maximalIdeal R).map f) j (k w) ∧ IsUnit (omap _ (Ideal.Quotient.mk I) (Ot.of (f ∘ P.t) j)) ∧
    ∀ g : F.G, ↑g ∈ w.D → MatCongruent I (triangularAlgebraMul (f ∘ P.t) (y g) j) (triangularAlgebraMul (f ∘ P.t) j ((P.x g).map f))
  im : ∀ g, K.ε g = 1 → ∃ h, F.ε h = 1 ∧ MatCongruent I (y h) ((P.x g).map f)

variable [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
theorem smooth_approximateSolution (tors : (p : B) ^ a = 0) : IsLocallyConstantOfLevel (pPlaces p) ((omap _ f).comp (hom c)) := by
  obtain ⟨k, h⟩ := nil_max f tors
  rw [← Ideal.map_pow] at h
  refine smooth_of_trivial_on_inertiaOff _ ?_ fun g ⟨w, a, b⟩ => (congrArg (omap P.t f) (c.isRep.unr w a g ⟨b, g.2⟩)).trans (map_one _)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun l => isCont_self_iff.1 (c.isRep.cont i l) k 1] with g m
  refine .trans (Matrix.ext fun i l => ?_) ((omap _ f).comp (hom c)).map_one
  exact sub_eq_zero.1 ((map_sub f _ _).symm.trans (h.le (Ideal.mem_map_of_mem f (m i l))))

theorem exists_group (tors : (p : B) ^ a = 0) (t : Fin n → R) {D : Set (Ot (f ∘ t))} (fin : D.Finite) (h : ∀ y ∈ D, omap _ (Ideal.Quotient.mk ((maximalIdeal R).map f)) y = 1) :
    ∃ N : Submonoid (Ot (f ∘ t)), Finite N ∧ IsPGroup p Nˣ ∧ D ⊆ N ∧ ∀ y ∈ N, omap _ (Ideal.Quotient.mk ((maximalIdeal R).map f)) y = 1 := by
  let _ := f.toAlgebra
  have m {y : Mat n B} (h : omap _ (Ideal.Quotient.mk ((maximalIdeal R).map f)) (Ot.of (f ∘ t) y) = 1) := (cg_iff (x := y) (y := 1)).1 (h.trans (omap (f ∘ t) _).map_one.symm)
  obtain ⟨C, fC, mC⟩ := exists_finite_mat (R := R) (n := n) tors fin fun y d i k => by
    have := integral_of_nil (R := R) ((nil_max f tors).imp fun _ e => e.le (Ideal.pow_mem_pow (m (h y d) i k) _))
    rw [Matrix.one_apply] at this
    split_ifs at this
    exacts [by simpa using this.add isIntegral_one, by simpa using this]
  let N : Submonoid (Ot (f ∘ t)) := ⟨⟨{y | ∀ i k, (Ot.of _).symm y i k ∈ C}, fun {x y} a b i k => by
    rw [Ot.symm_mul, orderMul_apply]; exact sum_mem fun l _ => mul_mem (mul_mem (map_cst t f .. ▸ C.algebraMap_mem _) (a _ _)) (b _ _)⟩,
    fun i k => by rw [Ot.symm_one, Matrix.one_apply]; split_ifs <;> simp⟩
  refine ⟨N ⊓ MonoidHom.mker (omap _ (Ideal.Quotient.mk ((maximalIdeal R).map f))), .of_injective (fun y i k => (⟨_, y.2.1 i k⟩ : C))
    fun x y e => Subtype.ext (Matrix.ext fun i k => congrArg Subtype.val (congrFun₂ e i k)), fun y => ?_, fun y d => ⟨mC y d, h y d⟩, fun _ h => h.2⟩
  obtain ⟨b, e⟩ := Pres.Nil.exists_pow_eq_one_of_residually_trivial (p := p) ⟨nil_max f tors, map_natCast f p ▸ Ideal.mem_map_of_mem f p_mem⟩ (f ∘ t)
  let π : TriangularMonoid (f ∘ t) →* Ot (f ∘ t) := ⟨⟨El.y, rfl⟩, fun _ _ => rfl⟩
  exact ⟨b, Units.ext (Subtype.ext ((map_pow π _ _).symm.trans (congrArg π (e ⟨y.1.1, 0⟩ ⟨m y.1.2.2, fun _ => sub_mem (zero_mem _) (zero_mem _)⟩))))⟩

include c in
theorem start {S : K.Lev} (hS : ∀ w ∈ S, w.IsFixed) (keep) {I 𝔟 : Ideal B} (tors : (p : B ⧸ I) ^ a = 0) (k : Place p → Mat n B) (fin : (Set.range k).Finite)
    (unit : ∀ w, IsUnit (Ot.of (f ∘ P.t) (k w))) (st : ∀ g ∈ K.G, ∀ w, k (g • w) = k w)
    (comm : ∀ w ∈ pPlaces p, ∀ g : K.G, ↑g ∈ w.D → MatCongruent 𝔟 (triangularAlgebraMul (f ∘ P.t) ((P.x g).map f) (k w)) (triangularAlgebraMul (f ∘ P.t) (k w) ((P.x g).map f))) :
    Purges keep S.setᶜ (fun F => ∃ y : F.G → _, IsStart K P 𝔞 A f I 𝔟 k y) K := by
  let f' := (Ideal.Quotient.mk I).comp f
  let ρ (y : Mat n B) : Ot (f' ∘ P.t) := omap _ (Ideal.Quotient.mk I) (Ot.of (f ∘ P.t) y)
  have ρm (x y) : ρ (triangularAlgebraMul (f ∘ P.t) x y) = ρ x * ρ y := map_orderMul (f ∘ P.t) (Ideal.Quotient.mk I) x y
  have cg {x y} (h : ρ x = ρ y) : MatCongruent I x y := h
  let π (J : Ideal (B ⧸ I)) := omap (f' ∘ P.t) (Ideal.Quotient.mk J)
  have lift {J : Ideal B} {x y} (h : π (J.map (Ideal.Quotient.mk I)) x = π _ y) : ∃ d : Mat n B, ∀ z, ρ z = y → ρ (z + d) = x ∧ MatCongruent J (z + d) z := by
    choose d m e using fun i l => (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (cg_iff.1 h i l)
    refine ⟨.of d, ?_⟩
    rintro z rfl
    exact ⟨Matrix.ext fun i l => (map_add (Ideal.Quotient.mk I) _ _).trans (add_eq_of_eq_sub' (e i l)), cg_iff.2 (by simpa)⟩
  let r := (omap _ f').comp (hom c)
  have sr : IsLocallyConstantOfLevel (pPlaces p) r := smooth_approximateSolution c f' tors
  have (y : Mat n B) (h : IsUnit (Ot.of (f ∘ P.t) y)) : IsUnit (ρ y) := h.map (omap _ (Ideal.Quotient.mk I))
  choose! u hu using this
  replace hu := fun w => hu _ (unit w)
  obtain ⟨N, fN, pg, mN, res⟩ := exists_group f' tors P.t (((fin.image u).insert 1).image2 (fun u y => u.1 * y * u⁻¹.1) sr.isLocallyConstant.range_finite) (by
    rintro _ ⟨u, -, _, ⟨g, rfl⟩, rfl⟩
    have : π ((maximalIdeal R).map f') (r g) = π _ (omap P.t f' 1) := ((cg_iff (y := 1)).2 (c.isRep.x_mem g g.2)).map f' Ideal.le_comap_map
    change π _ (_ * _ * _) = 1
    rw [map_mul, map_mul, this, map_one, map_one, mul_one, ← map_mul, Units.mul_inv, map_one])
  have (v : _) (m : v ∈ insert 1 (u '' .range k)) : ∃ l : K.G →* Nˣ, IsLocallyConstant l ∧ ∀ g, (l g).1.1 = v.1 * r g * v⁻¹.1 :=
    ⟨(MonoidHom.codRestrict ⟨⟨fun g => v.1 * r g * v⁻¹.1, by simp⟩, by simp [mul_assoc]⟩ N fun g => mN ⟨v, m, _, ⟨g, rfl⟩, rfl⟩).toHomUnits,
      .desc _ (fun x : Nˣ => x.1.1) (sr.isLocallyConstant.comp (v.1 * · * v⁻¹.1)) (Subtype.val_injective.comp Units.val_injective), fun _ => rfl⟩
  choose! l ll el using this
  have mk (w) : u (k w) ∈ insert 1 (u '' .range k) := .inr ⟨_, ⟨w, rfl⟩, rfl⟩
  have e1 (g) : (l 1 g).1.1 = r g := by simpa using el 1 (.inl rfl) g
  refine (tower (r := l 1) (l := fun w => l (u (k w))) hS keep pg (fun w => ll _ (mk w)) (fun g m w => by rw [st g m]) c (ll 1 (.inl rfl))
    (fun g m => Units.ext (Subtype.ext ((e1 g).trans (sr.eq_one m)))) ((π (𝔟.map (Ideal.Quotient.mk I))).comp (N.subtype.comp (Units.coeHom N)))
    fun w m g d => ?_).bind c.fixed le_rfl fun F _ ⟨le, x, h⟩ => .done ?_
  · have key {x y} (h : MatCongruent 𝔟 x y) : π (𝔟.map (Ideal.Quotient.mk I)) (ρ x) = π _ (ρ y) := h.map (Ideal.Quotient.mk I) Ideal.le_comap_map
    have := key (comm w m g d)
    rw [ρm, ρm, ← hu, show ρ ((P.x g).map f) = r g from rfl] at this
    change π _ (l 1 g).1.1 = π _ (l _ g).1.1
    rw [e1, el _ (mk w), map_mul, ← this, ← map_mul, Units.mul_inv_cancel_right]
  choose! d hd using @lift 𝔟
  have e (g : F.G) := hd ((h.red g).trans (congrArg (π _) (e1 _)) : π _ (x g).1.1 = _) ((P.x g).map f) rfl
  obtain ⟨y, sm, e⟩ : ∃ y : F.G → Mat n B, IsLocallyConstantOfLevel (pPlaces p) (fun g => y g - (P.x g).map f) ∧ ∀ g, ρ (y g) = (x g).1.1 ∧ MatCongruent 𝔟 (y g) ((P.x g).map f) :=
    ⟨_, ((smooth_of_trivial_on_inertiaOff x (by simpa using h.lc.eventually_eq 1) h.unr).comp₂ (smooth_approximateSolution h.clean f' tors) fun a b => @d a.1.1 b).congr fun g => add_sub_cancel_left _ _, e⟩
  refine ⟨y, h.clean, h.q, sm, fun g g' => cg <| by rw [ρm, (e _).1, (e _).1, (e _).1, map_mul]; rfl, fun g => (e g).2, fun w m => ?_,
    fun g m => (h.im g m).imp fun g' k => ⟨k.1, show ρ _ = r g by rw [(e _).1, k.2, e1]⟩⟩
  obtain ⟨v, hv⟩ := h.conj w m
  obtain ⟨j, hj⟩ := lift (J := (maximalIdeal R).map f) (x := v.1.1 * ρ (k w)) (y := ρ (k w)) (by rw [Ideal.map_map, map_mul, show π _ v.1.1 = 1 from res _ v.1.2, one_mul])
  obtain ⟨ej, cj⟩ := hj _ rfl
  rw [← hu] at ej
  refine ⟨_, cj, show IsUnit (ρ _) from ej ▸ (v.isUnit.map N.subtype).mul (u _).isUnit, fun g m => cg ?_⟩
  rw [ρm, ρm, ej, (e g).1, ← mul_assoc, show (x g).1.1 * v.1.1 = v.1.1 * (l _ _).1.1 from congrArg (·.1.1) (eq_mul_inv_iff_mul_eq.1 (hv g m)), el _ (mk w)]
  simp only [mul_assoc, Units.inv_mul, mul_one]; rfl

end ArtinAllFields.EF.MC.FlagPathCongruence
