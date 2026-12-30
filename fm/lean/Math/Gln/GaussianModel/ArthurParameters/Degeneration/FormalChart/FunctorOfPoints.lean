import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.Defs
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.JetRing
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Filter Jet
open scoped DualNumber
variable {k : Type} [Field k] (X : Variety k) (T : Cone k)

structure Cone.Near (R : Type) [CommRing R] [Algebra k R] where
  eval : T.B.A →ₐ[k] R
  relevant : T.B.irr.map eval = ⊤
  nilpotent : IsNilpotent (T.core.map eval)
  finiteType : Algebra.FiniteType k R

structure Natural where
  deg : X.G →+ T.B.G
  val {R : Type} [CommRing R] [Algebra k R] : T.Near R → X.A →ₐ[k] R
  map {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (u : T.Near R) (v : T.Near S) :
    v.eval = f.comp u.eval → val v = f.comp (val u)
  scale {R : Type} [CommRing R] [Algebra k R] (u v : T.Near R) (χ) : v.eval = Variety.scale u.eval χ → val v = Variety.scale (val u) (χ.compAddMonoidHom deg)
  relevant (v : T.Near k) : ¬X.irr ≤ RingHom.ker (val v)
  injective (u v : T.Near k) (χ) : val v = Variety.scale (val u) χ → ∃ χ, v.eval = Variety.scale u.eval χ
  immersion (v : T.Near k[ε]) : (∀ a : X.Form, (val v a.val).fst = 0 → val v a.val = 0) → ∀ a : T.B.Form, (v.eval a.val).fst = 0 → v.eval a.val = 0
  dim_eq : X.dim = T.B.dim

variable {X T} {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {n : ℕ} {s m : T.B.A}

namespace Cone.Near
variable (v : T.Near R)

def Kills (n : ℕ) : Prop := ∀ a ∈ T.core ^ n, v.eval a = 0

theorem kills_iff {φ : T.B.A →ₐ[k] R} : T.core.map φ ^ n = 0 ↔ ∀ a ∈ T.core ^ n, φ a = 0 := by rw [← Ideal.map_pow]; exact Ideal.map_eq_bot_iff_le_ker φ

def ofUnit [Algebra.FiniteType k R] (φ : T.B.A →ₐ[k] R) (h : s ∈ T.B.irr) (u : IsUnit (φ s)) (z : ∀ a ∈ T.core ^ n, φ a = 0) : T.Near R :=
  ⟨φ, Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem φ h) u, ⟨n, kills_iff.2 z⟩, ‹_›⟩

def andThen [Algebra.FiniteType k S] (f : R →ₐ[k] S) : T.Near S :=
  ⟨f.comp v.eval, by rw [← Ideal.map_mapₐ, v.relevant, Ideal.map_top], v.nilpotent.imp fun _ h => kills_iff.2 fun a m => by simp [kills_iff.1 h a m], ‹_›⟩

theorem eq_of_forms {r r' : R} (h : ∀ x : T.B.Point, ∃ s : T.B.Form, s.val ∉ x.ideal ∧ v.eval s.val * r = v.eval s.val * r') : r = r' := by
  let J := (LinearMap.toSpanSingleton R R (r - r')).ker
  have : J = ⊤ := Ideal.radical_eq_top.1 <| top_unique <| v.relevant.ge.trans <| Ideal.map_le_iff_le_comap.2 fun a m => by
    simpa [← Ideal.comap_radical] using mem_radical_of_forms (J := Ideal.comap v.eval J) (t := 1) (fun x _ => by simpa [J, mul_sub, sub_eq_zero] using h x) m
  simpa [J, sub_eq_zero] using this.ge (x := 1) trivial

theorem exists_scaled (χ : AddChar T.B.G R) : ∃ w : T.Near R, w.eval = Variety.scale v.eval χ ∧ ∀ n, v.Kills n → w.Kills n := by
  have kills (n) (h : v.Kills n) : T.core ^ n ≤ RingHom.ker (Variety.scale v.eval χ) := le_of_forms fun s m => by simp [scale_apply _ _ s.mem, h _ m]
  refine ⟨⟨_, top_unique (v.relevant.ge.trans (Ideal.map_le_iff_le_comap.2 (le_of_forms fun s m => ?_))),
    v.nilpotent.imp fun n h => kills_iff.2 (kills n (kills_iff.1 h)), v.finiteType⟩, rfl, kills⟩
  exact (Ideal.unit_mul_mem_iff_mem (T.B.irr.map _) (χ.val_isUnit s.deg)).1 (scale_apply v.eval χ s.mem ▸ Ideal.mem_map_of_mem _ m)

end Cone.Near

namespace Natural

structure Piece (s : T.B.A) (n : ℕ) where
  R : Type
  [ring : CommRing R]
  [algebra : Algebra k R]
  pt : T.Near R
  kills : pt.Kills n
  surj (r : R) : ∃ (j : ℕ) (m : T.B.A), pt.eval (s ^ j) * r = pt.eval m
  inj {m : T.B.A} : pt.eval m = 0 → ∃ j : ℕ, s ^ j * m ∈ T.core ^ n

attribute [instance] Piece.ring Piece.algebra

def piece (h : s ∈ T.B.irr) (n : ℕ) : Piece s n := Classical.choice <| by
  let R := Localization.Away (Ideal.Quotient.mk (T.core ^ n) s)
  have : Algebra.FiniteType k R := .trans (S := T.B.A ⧸ T.core ^ n) inferInstance inferInstance
  let φ := (IsScalarTower.toAlgHom k _ R).comp (Ideal.Quotient.mkₐ k (T.core ^ n))
  have z (a) (m : a ∈ T.core ^ n) : φ a = 0 := (congrArg (algebraMap _ R) (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans (map_zero _)
  refine ⟨R, .ofUnit φ h (IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk (T.core ^ n) s)) z, z, fun r => ?_, fun {m} e => ?_⟩
  · obtain ⟨j, ⟨m⟩, e⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk (T.core ^ n) s) r
    exact ⟨j, m, by rw [map_pow, mul_comm]; exact e⟩
  · obtain ⟨⟨_, j, rfl⟩, e⟩ := (IsLocalization.map_eq_zero_iff (.powers (Ideal.Quotient.mk (T.core ^ n) s)) R (Ideal.Quotient.mk _ m)).1 e
    exact ⟨j, Ideal.Quotient.eq_zero_iff_mem.1 e⟩

theorem Piece.exists_lift (P : Piece s n) {Λ : Type} [CommRing Λ] (φ : T.B.A →+* Λ) (u : IsUnit (φ s)) (z : ∀ a ∈ T.core ^ n, φ a = 0) :
    ∃ f : P.R →+* Λ, ∀ a, f (P.pt.eval a) = φ a :=
  exists_extension P.pt.eval.toRingHom φ (fun _ e => let ⟨j, m⟩ := P.inj e; (u.pow j).mul_right_eq_zero.1 (by simpa using z _ m))
    fun r => let ⟨j, m, e⟩ := P.surj r; ⟨_, m, map_pow φ s j ▸ u.pow j, e⟩

variable (ψ : Natural X T) {a b : X.A} {g : X.G} {t m' : T.B.A}

def Rel (a : X.A) (n : ℕ) (s m : T.B.A) : Prop := ∀ (R : Type) [CommRing R] [Algebra k R] (v : T.Near R), v.Kills n → v.eval s * ψ.val v a = v.eval m

theorem spread (P : Piece t n) (e : P.pt.eval s * ψ.val P.pt a = P.pt.eval m) (v : T.Near R) (z : v.Kills n) :
    ∀ᶠ j : ℕ in atTop, v.eval (t ^ j) * (v.eval s * ψ.val v a) = v.eval (t ^ j) * v.eval m := by
  have : Algebra.FiniteType k (Localization.Away (v.eval t)) := .trans (S := R) v.finiteType inferInstance
  let i := IsScalarTower.toAlgHom k R (Localization.Away (v.eval t))
  obtain ⟨f, hf⟩ := P.exists_lift (i.comp v.eval).toRingHom (IsLocalization.Away.algebraMap_isUnit (v.eval t)) fun a h => by simp [z a h]
  have : i (ψ.val v a) = f (ψ.val P.pt a) := DFunLike.congr_fun ((ψ.map i v (v.andThen i) rfl).symm.trans
    (ψ.map ⟨f, fun c => by simpa using hf (algebraMap k _ c)⟩ P.pt (v.andThen i) (AlgHom.ext fun a => (hf a).symm))) a
  obtain ⟨j, q⟩ := IsLocalization.Away.exists_of_eq (v.eval t) (show i (v.eval s * ψ.val v a) = i (v.eval m) by simpa [hf, this] using congrArg f e)
  filter_upwards [eventually_ge_atTop j] with l le
  rw [map_pow, ← pow_sub_mul_pow _ le, mul_assoc, q, mul_assoc]

theorem exists_rel (a : X.A) (n : ℕ) (x : T.B.Point) : ∃ s : T.B.Form, s.val ∉ x.ideal ∧ ∃ m, ψ.Rel a n s.val m := by
  obtain ⟨r, t, irr, cover⟩ := exists_forms_of_closed (X := T.B) isClosed_univ fun x _ => x.exists_form.imp fun _ => And.symm
  obtain ⟨s, h, hs⟩ := x.exists_form
  obtain ⟨j, m, e⟩ := (piece h n).surj (ψ.val (piece h n).pt a)
  obtain ⟨l, H⟩ := (eventually_all.2 fun i => ψ.spread _ e _ (piece (irr i) n).kills).exists
  refine ⟨s ^ (l + j), mt (x.isPrime.mem_of_pow_mem _) hs, s.val ^ l * m, fun R _ _ v z => v.eq_of_forms fun y => ?_⟩
  obtain ⟨i, hi⟩ := cover y trivial
  obtain ⟨p, q⟩ := (ψ.spread (s := s.val ^ (l + j)) (m := s.val ^ l * m) (piece (irr i) n) (by simpa only [pow_add, map_mul, mul_assoc] using H i) v z).exists
  exact ⟨t i ^ p, mt (y.isPrime.mem_of_pow_mem _) hi, q⟩

open AddMonoidAlgebra in
theorem rel_proj {s : T.B.Form} (ha : a ∈ X.deg g) (h : ψ.Rel a n s.val m) : ψ.Rel a n s.val (T.B.O.proj (s.deg + ψ.deg g) m) := fun R _ _ v z => by
  have := AddGroup.fg_iff_addMonoid_fg.1 (inferInstance : AddGroup.FG T.B.G)
  have : Algebra.FiniteType k (AddMonoidAlgebra R T.B.G) := .trans (S := R) v.finiteType inferInstance
  let i := IsScalarTower.toAlgHom k R (AddMonoidAlgebra R T.B.G)
  let χ : AddChar T.B.G (AddMonoidAlgebra R T.B.G) := ⟨(single · 1), rfl, by simp⟩
  have mul (γ r) : χ γ * i r = single γ r := (single_mul_single γ 0 1 r).trans (by simp)
  obtain ⟨w, e, kills⟩ := (v.andThen i).exists_scaled χ
  have p {γ b} (h : b ∈ T.B.deg γ) : w.eval b = single γ (v.eval b) := by rw [e, scale_apply _ _ h]; exact mul ..
  have q : ψ.val w a = single (ψ.deg g) (ψ.val v a) := by rw [ψ.scale _ w χ e, scale_apply _ _ ha, ψ.map i v (v.andThen i) rfl]; exact mul ..
  have r (γ) : (w.eval m).coeff γ = v.eval (T.B.O.proj γ m) :=
    T.B.O.induction (fun δ b h => by rw [p h, T.B.O.proj_eq_ite h]; split_ifs <;> simp [*]) (fun _ _ a b => by simp [a, b]) m
  rw [← r, ← h _ w (kills n fun a m => (congrArg i (z a m)).trans (map_zero i)), p s.mem, q]; simp

theorem exists_hom : ∃ φ : X.A →ₐ[k] Germs T.core, ∀ {a n s m}, ψ.Rel a n s m → Frac (φ a) n s m := by
  have (a : X.A) : ∃ F : Germs T.core, ∀ {n s m}, ψ.Rel a n s m → of T.core n s * tr _ n F = of _ n m := by
    obtain ⟨F, h⟩ := exists_formal (I := T.core) (ψ.Rel a) (fun n x _ => ψ.exists_rel a n x) fun n n' s s' m m' l p q x _ => by
      obtain ⟨t, irr, ht⟩ := x.exists_form
      have P := piece irr n
      obtain ⟨j, h⟩ := P.inj (m := s' * m - s * m')
        (by simp only [map_sub, map_mul, ← p _ _ P.kills, ← q _ P.pt fun _ h => P.kills _ (Ideal.pow_le_pow_right l h)]; ring)
      exact ⟨t ^ j, mt (x.isPrime.mem_of_pow_mem _) ht, by simpa⟩
    exact ⟨_, fun r => approx_mk.1 (h _ _ _ r)⟩
  choose φ e using this
  have const (c : k) : φ (algebraMap k _ c) = algebraMap k _ c := Jet.ext fun n => by
    simpa [IsScalarTower.algebraMap_apply k T.B.A (Germs T.core)] using @e (algebraMap k _ c) n 1 (algebraMap k _ c) fun _ _ _ _ _ => by simp
  refine ⟨⟨.mk' ⟨⟨φ, by simpa using const 1⟩, fun a b => ?_⟩ fun a b => ?_, const⟩, e _⟩ <;> refine Jet.ext fun n => eq_of_local fun x _ => ?_ <;>
    obtain ⟨⟨s, hs, m, p⟩, t, ht, m', q⟩ := And.intro (ψ.exists_rel a n x) (ψ.exists_rel b n x) <;> refine ⟨s * t, x.isPrime.mul_notMem hs ht, ?_⟩
  · exact (@e (a * b) n _ (m * m') fun R _ _ v z => by simp [← p R v z, ← q R v z]; ring).trans (by simp [← e a p, ← e b q]; ring)
  · exact (@e (a + b) n _ (m * t.val + s.val * m') fun R _ _ v z => by simp [← p R v z, ← q R v z]; ring).trans (by simp [← e a p, ← e b q]; ring)

@[irreducible] def hom : X.A →ₐ[k] Germs T.core := ψ.exists_hom.choose

variable {ψ} in
theorem Rel.frac (h : ψ.Rel a n s m) : Frac (ψ.hom a) n s m := by rw [hom]; exact ψ.exists_hom.choose_spec h

theorem frac_iff : Frac (ψ.hom a) n s m ↔ ψ.Rel a n s m := by
  refine ⟨fun h R _ _ v z => v.eq_of_forms fun x => ?_, Rel.frac⟩
  obtain ⟨t, ht, m', p⟩ := ψ.exists_rel a n x
  obtain ⟨r, hr, q⟩ := (of_eq_zero (I := T.core) (n := n) (a := s * m' - t.val * m)).1 (by simp [← approx_iff.1 h, ← approx_iff.1 p.frac]; ring) x
  have := z _ q
  refine ⟨r * t, x.isPrime.mul_notMem hr ht, ?_⟩
  simp only [smul_eq_mul, Form.val_mul, map_mul, map_sub, ← p R v z] at this ⊢
  linear_combination this

def ring : X.A →ₐ[k] T.B.formal T.B.A T.core := (Germs.mk T.core).symm.toAlgHom.comp ψ.hom

theorem mk_ring (a : X.A) : Germs.mk T.core (ψ.ring a) = ψ.hom a := (Germs.mk T.core).apply_symm_apply _

theorem approx_ring : T.B.Approx (ψ.ring a) n s m ↔ ψ.Rel a n s m := by rw [approx_mk, mk_ring, frac_iff]

theorem ring_mem (h : a ∈ X.deg g) : ψ.ring a ∈ T.B.O.formalDeg T.core (ψ.deg g) := Mod.mem_formalDeg fun n x _ =>
  let ⟨s, hs, _, r⟩ := ψ.exists_rel a n x; ⟨s, hs, _, T.B.O.proj_mem .., ψ.approx_ring.2 (ψ.rel_proj h r)⟩

theorem hom_mem (h : a ∈ X.deg g) : ψ.hom a ∈ Germs.deg T.core (ψ.deg g) := by rw [← mk_ring, Germs.mk_mem]; exact ψ.ring_mem h

end Natural
end ArthurParameters.Cut
