import Gln.GaussianModel.ArthurParameters.Trace.Limit.CocharacterFlow
import Gln.GaussianModel.ArthurParameters.Trace.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open Cartan Chevalley Word Function RamanujanBound Variety
open scoped MatrixGroups LaurentSeries
variable {ι n k K L R : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Field L]
  [Algebra k L] [CommRing R] [Algebra k R] {C : Cartan ι} {G : Chevalley C n} {Y : Variety k} [Y.Projective] {u w : List C.Node}

@[simps] def enlarge (v : Y.Coords K) (j : K →ₐ[k] L) : Y.Coords L := ⟨j.comp v.eval, fun h => v.relevant fun _ m => (map_eq_zero j).1 (h m)⟩

@[simp] theorem pt_enlarge (v : Y.Coords K) (j : K →ₐ[k] L) : (enlarge v j).pt = v.pt := Point.ext_forms fun s => by simp [Coords.mem_pt _ s.mem]

theorem exists_spread (v : Y.Coords K) (z : Y.Coords k) (le : v.pt ≤ z.pt) :
    ∃ (R L : Type) (_ : CommRing R) (_ : Algebra k R) (_ : Field L) (_ : Algebra k L) (l : Y.A →ₐ[k] R) (i : R →ₐ[k] L) (j : K →ₐ[k] L) (χ : AddChar Y.G L),
      Y.irr.map l = ⊤ ∧ Injective i ∧ (∀ g, ∀ f ∈ Y.deg g, i (l f) = χ g * j (v.eval f)) ∧ (∀ c, (∀ φ : R →ₐ[k] k, φ c = 0) → c = 0) ∧
        ∃ φ : R →ₐ[k] k, φ.comp l = z.eval := by
  have : TwoUniqueSums Y.G := .of_injective_addHom (Module.Free.chooseBasis ℤ Y.G).equivFun.toAddHom (LinearEquiv.injective _) inferInstance
  let A := AddMonoidAlgebra K Y.G
  let e := Variety.scale ((IsScalarTower.toAlgHom k K A).comp v.eval) (genericChar K Y.G)
  have he {g f} (m : f ∈ Y.deg g) : e f = .single g (v.eval f) := by simp [e, A, Variety.scale_apply _ _ m, genericChar, AddMonoidAlgebra.single_mul_single]
  have coef (f : Y.A) (g) : (e f).coeff g = v.eval (Y.O.proj g f) := by
    conv_lhs => rw [← Y.O.sum_proj f, map_sum]
    simp +contextual [he (Y.O.proj_mem _ f), A, Finsupp.single_apply, Y.O.mem_degrees]
  let e' := (IsScalarTower.toAlgHom k A (FractionRing A)).comp e
  have ker (f) : e' f = 0 ↔ f ∈ v.pt.ideal := IsFractionRing.to_map_eq_zero_iff.trans <| show e f = 0 ↔ _ from
    ⟨fun z => Y.O.sum_proj f ▸ sum_mem fun g _ => (v.mem_pt (Y.O.proj_mem g f)).2 (by simp [← coef, z, A]),
      fun m => AddMonoidAlgebra.ext (Finsupp.ext fun g => (coef f g).trans ((v.mem_pt (Y.O.proj_mem g f)).1 (Y.O.proj_mem_of_mem (S := v.pt.ideal) m g)))⟩
  obtain ⟨s, irr, no⟩ := z.pt.exists_form
  let R := Localization.Away (Ideal.Quotient.mk v.pt.ideal s.val)
  let l := IsScalarTower.toAlgHom k Y.A R
  have lift {L : Type} [Field L] [Algebra k L] (e : Y.A →ₐ[k] L) (z : ∀ f ∈ v.pt.ideal, e f = 0) (ne : e s.val ≠ 0) : ∃ i : R →ₐ[k] L, ∀ f, i (l f) = e f :=
    ⟨IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk v.pt.ideal s.val) (f := Ideal.Quotient.liftₐ _ e z) (Ne.isUnit ne),
      fun f => IsLocalization.Away.lift_eq (S := R) (g := (Ideal.Quotient.liftₐ _ e z).toRingHom) (Ideal.Quotient.mk v.pt.ideal s.val) (Ne.isUnit ne) (Ideal.Quotient.mk _ f)⟩
  obtain ⟨i, hi⟩ := lift e' (fun f => (ker f).2) fun z => no (le ((ker _).1 z))
  obtain ⟨φ, hφ⟩ := lift z.eval (z.mem_zeros.1 le) (mt (z.mem_pt s.mem).2 no)
  have inj : Injective i := IsLocalization.injective_of_map_algebraMap_zero (M := .powers (Ideal.Quotient.mk v.pt.ideal s.val)) R i.toRingHom <|
    Ideal.Quotient.mk_surjective.forall.2 fun f z => by rw [Ideal.Quotient.eq_zero_iff_mem.2 ((ker f).1 ((hi f).symm.trans z)), map_zero]
  have := inj.isDomain
  refine ⟨R, _, _, _, _, _, l, i, IsScalarTower.toAlgHom .., (algebraMap A _).toMonoidHom.compAddChar (genericChar K Y.G),
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem l irr) (IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk v.pt.ideal s.val)), inj,
    fun g f m => (hi f).trans ((congrArg (algebraMap A _) (Variety.scale_apply _ _ m)).trans (map_mul ..)), fun c z => by_contra fun ne => ?_, φ, AlgHom.ext hφ⟩
  obtain ⟨m, -, _, no⟩ := Dim.exists_maximal (k := k) (P := ⊥) ne
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  exact no (Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero (IsAlgClosed.lift : R ⧸ m →ₐ[k] k)).1 (z (IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k m)))))

theorem same_of_scale {m m' : Gal R} (χ : AddChar (Fin w.length → ℤ) R)
    (h : ∀ g, ∀ f : (G.model w k).A, f ∈ (G.B w k).deg g → value m' f.1 = χ g * value m f.1) : G.SameChambers w m m' w.length := by
  refine (G.sameChambers_iff (k := k) le_rfl).2 ⟨χ, (G.model w k).same ((G.B w k).O.induction (fun g f p => ?_) fun (a b : (G.model w k).A) p q => ?_)⟩
  · exact (p R χ m).trans (h g f p).symm
  · exact (map_add _ a.1 b.1).trans ((congrArg₂ (· + ·) p q).trans (map_add _ a.1 b.1).symm)

theorem relevant_map {X : Variety k} (f : Variety.Map Y X) [f.Linear] {l : Y.A →ₐ[k] R} (top : Y.irr.map l = ⊤) : X.irr.map (l.comp f.alg) = ⊤ :=
  Ideal.radical_eq_top.1 <| top_unique <| top.ge.trans <|
    (Ideal.map_mono f.irr_le).trans ((Ideal.map_radical_le _).trans (Ideal.radical_mono (Ideal.map_map f.ring l.toRingHom).le))

@[simps] def fibre {l : Y.A →ₐ[k] R} (top : Y.irr.map l = ⊤) (φ : R →ₐ[k] K) : Y.Coords K :=
  ⟨φ.comp l, fun h => RingHom.ker_ne_top φ (top_unique (top.ge.trans (Ideal.map_le_iff_le_comap.2 h)))⟩

set_option maxHeartbeats 800000 in
theorem spread_gallery (f : Variety.Map Y (G.B u k)) [f.Linear] {v : Y.Coords K} {a} (ha : (G.model u k).coords a = v.map f) {l : Y.A →ₐ[k] R}
    (top : Y.irr.map l = ⊤) {i : R →ₐ[k] L} {j : K →ₐ[k] L} {χ : AddChar Y.G L} (eq : ∀ g, ∀ f ∈ Y.deg g, i (l f) = χ g * j (v.eval f)) :
    ∃ m : Gal R, G.SameChambers u (a.map (j : K →+* L)) (m.map i) u.length ∧ ∀ φ : R →ₐ[k] k, Trace.pt G u (m.map φ) = f.pt (fibre top φ).pt := by
  obtain ⟨m, h⟩ := (G.model u k).lift (l.comp f.alg) (relevant_map f top)
  refine ⟨m, same_of_scale (k := k) (χ.compAddMonoidHom f.deg) fun g s mem => ?_, fun φ => ?_⟩
  · rw [← map_value, ← map_value, h]; exact (eq _ _ (f.map_mem mem)).trans congr(_ * j (($ha).eval s)).symm
  rw [← Coords.pt_map]; exact congrArg Coords.pt (Coords.ext (AlgHom.ext fun s => (map_value φ m _).symm.trans (congrArg φ (h s))))

theorem spread_pair (f : Variety.Map Y (G.B u k)) (f' : Variety.Map Y (G.B w k)) [f.Linear] [f'.Linear] {v : Y.Coords K} {a b : Gal K}
    (ha : (G.model u k).coords a = v.map f) (hb : (G.model w k).coords b = v.map f') {c d} (hc : c ≤ u.length) (hd : d ≤ w.length)
    (e : ∀ {R : Type} [CommRing R] [Algebra k R], GL n R⸨X⸩ → GL n R⸨X⸩)
    (nat : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (g), along (φ : R →+* S) (e g) = e (along (φ : R →+* S) g))
    (inv : ∀ {R : Type} [CommRing R] [Algebra k R] {g h : GL n R⸨X⸩}, Same G g h → Same G (e g) (e h)) :
    Same G (e (G.chamber u a c)) (G.chamber w b d) ↔
      ∀ z ≥ v.pt, IsMax z → ∀ m m', Trace.pt G u m = f.pt z → Trace.pt G w m' = f'.pt z → Same G (e (G.chamber u m c)) (G.chamber w m' d) := by
  have key {z} (le : v.pt ≤ z) (max : IsMax z) : ∃ (J : Type) (y : J → Y.Point) (m m' : J → Gal k), z ∈ Set.range y ∧
      (∀ j, v.pt ≤ y j ∧ IsMax (y j) ∧ Trace.pt G u (m j) = f.pt (y j) ∧ Trace.pt G w (m' j) = f'.pt (y j)) ∧
      (Same G (e (G.chamber u a c)) (G.chamber w b d) ↔ ∀ j, Same G (e (G.chamber u (m j) c)) (G.chamber w (m' j) d)) := by
    obtain ⟨z, rfl⟩ := Point.exists_coords max
    obtain ⟨R, L, _, _, _, _, l, i, j, χ, top, inj, eq, dense, φ, hφ⟩ := exists_spread v z le
    obtain ⟨⟨m, p, q⟩, m', p', q'⟩ := And.intro (spread_gallery f ha top eq) (spread_gallery f' hb top eq)
    refine ⟨_, fun φ : R →ₐ[k] k => (fibre top φ).pt, _, _, ⟨φ, congrArg _ (Coords.ext hφ)⟩, fun φ => ⟨Y.le_of_forms fun s m => ?_, Coords.isMax_pt _, q φ, q' φ⟩, ?_⟩
    · simp [Coords.mem_pt _ s.mem, show l s.val = 0 from inj (by simp [eq _ _ s.mem, (v.mem_pt s.mem).1 m])]
    have p := inv (p c hc); have p' : Same G _ _ := p' d hd
    simp only [← along_chamber, ← nat] at p p' ⊢
    exact ⟨fun h φ => (Same.of_map inj (p.symm.trans ((h.map _).trans p'))).map _,
      fun h => .of_map (j : K →+* L).injective (p.trans (((Same.of_maps _ dense h).map _).trans p'.symm))⟩
  refine ⟨fun h z le max m m' p p' => ?_, fun h => ?_⟩
  · obtain ⟨J, y, l, l', ⟨j, rfl⟩, q, iff⟩ := key le max
    exact (inv (Trace.pt_eq_iff.1 ((q j).2.2.1.trans p.symm) c hc)).trans ((iff.1 h j).trans (Trace.pt_eq_iff.1 (p'.trans (q j).2.2.2.symm) d hd))
  obtain ⟨z, le, max⟩ := v.pt.exists_isMax
  obtain ⟨J, y, l, l', -, q, iff⟩ := key le max
  exact iff.2 fun j => h _ (q j).1 (q j).2.1 _ _ (q j).2.2.1 (q j).2.2.2

theorem spread (a : Gal K) {c d} (hc : c ≤ w.length) (hd : d ≤ w.length) (e : ∀ {R : Type} [CommRing R] [Algebra k R], GL n R⸨X⸩ → GL n R⸨X⸩)
    (nat : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (g), along (φ : R →+* S) (e g) = e (along (φ : R →+* S) g))
    (inv : ∀ {R : Type} [CommRing R] [Algebra k R] {g h : GL n R⸨X⸩}, Same G g h → Same G (e g) (e h)) : Same G (e (G.chamber w a c)) (G.chamber w a d) ↔
      ∀ m, ((G.model w k).coords a).pt ≤ Trace.pt G w m → Same G (e (G.chamber w m c)) (G.chamber w m d) := by
  rw [spread_pair (.id _) (.id _) (v := (G.model w k).coords a) (a := a) (b := a) rfl rfl hc hd e nat inv]
  simp only [Map.pt_id]
  exact ⟨fun h m l => h _ l (Trace.isMax_pt m) m m rfl rfl, fun h z l _ m m' p q => (h m (p ▸ l)).trans (Trace.pt_eq_iff.1 (q.trans p.symm) d hd)⟩

end ArthurParameters.Limit
