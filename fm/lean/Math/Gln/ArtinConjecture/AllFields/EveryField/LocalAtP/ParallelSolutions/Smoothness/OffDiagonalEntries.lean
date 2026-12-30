import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.SmallExtensionLifting
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Smo
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Function IsLocalRing
open scoped Classical Matrix
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {H : Subgroup (𝔾 p)} {k : LimitField p} {O J : Type} [Fintype J] {d : Exp J n} [CommRing O]
  {I : Set (Fin (n + 1))}

section
variable {R R' : Type} [CommRing R] [CommRing R'] {t : Fin n → R} {l : J → R} {x y : Mat n R} {a b : R}

variable (I) in
def prt (a : R) (y : Mat n R) : Mat n R := .of fun i k => if i ∈ I ↔ k ∈ I then (if i ∈ I then a else 1) * y i k else 0

theorem map_partMatrix (f : R →+* R') : (prt I 1 y).map f = prt I 1 (y.map f) := by ext; simp [prt, apply_ite f]
theorem partMatrix_partMatrix : prt I a (prt I b y) = prt I (a * b) y := by ext; simp only [prt, Matrix.of_apply]; split_ifs <;> ring

variable (I) in
@[reducible] def offBlockShape : Shape n where
  ι := {q : Fin (n + 1) × Fin (n + 1) // ¬ (q.1 ∈ I ↔ q.2 ∈ I)} ⊕ PLift I.Nonempty
  slot i k := if h : i ∈ I ↔ k ∈ I then if h : i = k ∧ i ∈ I then some (.inr ⟨i, h.2⟩) else none else some (.inl ⟨(i, k), h⟩)
  row := Sum.elim (·.1.1) (·.1.some)
  col := Sum.elim (·.1.2) (·.1.some)
  eq := by rintro (q | q); exacts [dif_neg q.2, (dif_pos Iff.rfl).trans (dif_pos ⟨rfl, q.1.some_mem⟩)]

theorem acr_set_eq_across : (offBlockShape I).set R = across I := by
  have e (a : (offBlockShape I).ι → R) (i k) : (offBlockShape I).emb a i k = ((offBlockShape I).slot i k).elim 0 a := rfl
  ext m; constructor
  · rintro ⟨a, rfl⟩
    refine ⟨if h : I.Nonempty then a (.inr ⟨h⟩) else 0, fun i k h => ?_⟩
    rw [e]; dsimp only; rw [dif_pos h]
    by_cases c : i = k ∧ i ∈ I
    · rw [dif_pos c, if_pos c, dif_pos ⟨i, c.2⟩]; rfl
    · rw [dif_neg c, if_neg c]; rfl
  · rintro ⟨a, h⟩
    refine ⟨Sum.elim (fun q => m q.1.1 q.1.2) fun _ => a, Matrix.ext fun i k => ?_⟩
    rw [e]; dsimp only; split_ifs with x y
    exacts [((h i k x).trans (if_pos y)).symm, ((h i k x).trans (if_neg y)).symm, rfl]

theorem sub_one_mem_acr_iff : x - 1 ∈ (offBlockShape I).set R ↔ ∃ a, prt I 1 x = prt I a 1 := by
  rw [acr_set_eq_across, (add_right_surjective (1 : R)).exists]
  refine exists_congr fun a => .trans (forall₂_congr fun i k => ?_) Matrix.ext_iff
  simp only [prt, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply]; grind

variable (d I t l) in
def Split : Prop := ∀ i m k, (i ∈ I ↔ k ∈ I) → ¬ (i ∈ I ↔ m ∈ I) → scaledStructureConst d t l i m k = 0

theorem map_scaledStructureConst₂ (f : R →+* R') (i m k) : scaledStructureConst d (f ∘ t) (f ∘ l) i m k = f (scaledStructureConst d t l i m k) := by simp [scaledStructureConst, map_cst]

theorem split {P : Pl D J n R} (s : P.Splits d I) : Split d I P.t P.l := fun i m k a b => by
  simpa [Pl.mul, dmul_apply_eq_sum, Matrix.single_apply] using congrFun₂ (s i m k a b) i k

namespace Split
variable (s : Split d I t l)
include s

theorem map (f : R →+* R') : Split d I (f ∘ t) (f ∘ l) := fun i m k a b => by rw [map_scaledStructureConst₂, s i m k a b, map_zero]

theorem mul : scaledMul d t l (prt I a x) (prt I b y) = prt I (a * b) (scaledMul d t l x y) := by
  ext i k
  simp only [prt, dmul_apply_eq_sum, Matrix.of_apply, Finset.mul_sum, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  have := s i m k
  by_cases a : i ∈ I <;> by_cases b : m ∈ I <;> by_cases c : k ∈ I <;> simp [a, b, c] at this ⊢ <;> grind

theorem mul₁ : prt I 1 (scaledMul d t l x y) = scaledMul d t l (prt I 1 x) (prt I 1 y) := by rw [s.mul, mul_one]

theorem sq (e : prt I 1 x = prt I 1 y) : scaledMul d t l (x - y) (x - y) = 0 := by
  have z (i k) (h : i ∈ I ↔ k ∈ I) : (x - y) i k = 0 := sub_eq_zero.2 (by simpa [prt, h] using congrFun₂ e i k)
  ext i k
  rw [dmul_apply_eq_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases a : i ∈ I ↔ m ∈ I; · rw [z i m a, mul_zero, zero_mul]
  by_cases b : m ∈ I ↔ k ∈ I; · rw [z m k b, mul_zero]
  rw [s i m k (by tauto) a, zero_mul, zero_mul]

variable (ok : d.Ok)
include ok

theorem unit (e : prt I 1 x = prt I 1 y) : IsScaledMulUnit d t l y → IsScaledMulUnit d t l x := by
  rintro ⟨z, h⟩
  have key (x z : ScaledMatrixAlgebra ok t l) (h : (x * z - 1) * (x * z - 1) = 0) : ∃ w, x * w = 1 := ⟨z * (1 + 1 - x * z), by linear_combination (norm := noncomm_ring) -h⟩
  exact key (ScaledMatrixAlgebra.of ok t l x) (ScaledMatrixAlgebra.of ok t l z) (s.sq (x := scaledMul d t l x z) (y := 1) (by rw [s.mul₁, e, ← s.mul₁, h]))

theorem near (e : prt I 1 x = prt I 1 y) : IsScaledMulUnit d t l y → Near d (offBlockShape I) t l x y :=
  fun ⟨z, h⟩ => ⟨scaledMul d t l x z, sub_one_mem_acr_iff.2 ⟨1, by rw [s.mul₁, e, ← s.mul₁, h]⟩, by rw [ok.assoc, ok.comm h, ok.mul_one]⟩

theorem of_near : Near d (offBlockShape I) t l x y → ∃ a, prt I 1 x = prt I a y :=
  fun ⟨z, m, e⟩ => (sub_one_mem_acr_iff.1 m).imp fun a h => by rw [e, s.mul₁, h, s.mul, mul_one, ok.one_mul]

theorem normal : (offBlockShape I).Normal d t l := by
  refine ⟨fun x y e m h => ?_, fun x y => ?_, fun x y e => ?_, fun x => ?_⟩
  · obtain ⟨a, h⟩ := (sub_one_mem_acr_iff (I := I) (x := m + 1)).1 (by rwa [add_sub_cancel_right])
    have := (sub_one_mem_acr_iff (I := I) (x := scaledMul d t l x (scaledMul d t l (m + 1) y))).2 ⟨1 * (a * 1), by rw [s.mul₁, s.mul₁, h, s.mul, s.mul, ok.one_mul, e]⟩
    rwa [dmul_add_left, dmul_add_right, ok.one_mul, e, add_sub_cancel_right] at this
  · simp only [sub_one_mem_acr_iff]
    exact fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a * b, by rw [s.mul₁, h, k, s.mul, ok.one_mul]⟩
  · intro m
    obtain ⟨a, h⟩ := s.of_near ok ⟨x, m, e.symm⟩
    rw [sub_one_mem_acr_iff]
    obtain rfl | ⟨i, hi⟩ := I.eq_empty_or_nonempty
    · exact ⟨1, by simpa [prt] using h.symm⟩
    exact ⟨y i i * 1, by rw [← partMatrix_partMatrix, h, partMatrix_partMatrix, mul_comm, show a * y i i = 1 by simpa [prt, hi] using congrFun₂ h.symm i i]⟩
  · rw [acr_set_eq_across]
    exact fun ⟨a, h⟩ => ⟨a, fun i k e => (h k i e.symm).trans (by grind)⟩
end Split
end

variable {E : Scal O} {R R' : ArtinLocalAlgebra E.κ}

theorem exists_small (f : R →ₐ[E.κ] R') (h : ¬ Injective f) : ∃ (R₁ : ArtinLocalAlgebra E.κ) (a : R →ₐ[E.κ] R₁) (b : R₁ →ₐ[E.κ] R') (ε : E.κ →+ R),
    f = b.comp a ∧ Module.finrank E.κ R₁ < Module.finrank E.κ R ∧ EF.Smo.Small E.Λ E.Λ a.toRingHom R₁.r.toRingHom ε := by
  have : IsArtinianRing R := .of_finite E.κ R
  obtain ⟨K, at_, le⟩ := (eq_bot_or_exists_atom_le (RingHom.ker f)).resolve_left (mt (RingHom.injective_iff_ker_eq_bot f).2 h)
  obtain ⟨e, m, e0⟩ := K.ne_bot_iff.1 at_.1
  have gen {x} (m : x ∈ K) (n : x ≠ 0) {y} (k : y ∈ K) : ∃ c, c * x = y :=
    Ideal.mem_span_singleton'.1 (((at_.le_iff.1 (K.span_singleton_le_iff_mem.2 m)).resolve_left (by simpa using n)).ge k)
  have mul (r : R) : r * e = R.r r • e := by
    rw [Algebra.smul_def, ← sub_eq_zero, ← sub_mul]
    by_contra n
    obtain ⟨c, h⟩ := gen (K.mul_mem_left _ m) n m
    exact e0 (((Lat.unit_iff_r (a := 1 - c * (r - algebraMap E.κ R (R.r r)))).2 (by simp)).mul_right_eq_zero.1 (by linear_combination -h))
  obtain ⟨R₁, a, o, ker⟩ := Form.exists_quot R K (ne_top_of_le_ne_top (RingHom.ker_ne_top f) le)
  let ε := (LinearMap.toSpanSingleton E.κ R e).restrictScalars E.Λ
  have inj : Injective ε := smul_left_injective E.κ e0
  refine ⟨R₁, a, _, ε.toAddMonoidHom, (AlgHom.liftOfSurjective_comp a o f fun x h => le ((ker x).1 h)).symm, ?_,
    fun c => a.commutes _, o, inj, fun r => (ker r).trans ⟨fun h => ?_, ?_⟩, fun r c => ?_, fun h => ⟨(·.map ε), .of_injective ε inj⟩⟩
  · exact (a.toLinearMap.finrank_le_finrank_of_surjective o).lt_of_ne fun h =>
      e0 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.symm (f := a.toLinearMap)).2 o (((ker e).2 m).trans (map_zero a).symm))
  · obtain ⟨c, rfl⟩ := gen m e0 h
    exact ⟨_, (mul c).symm⟩
  · rintro ⟨c, rfl⟩; exact K.smul_of_tower_mem c m
  · show r * c • e = (R₁.r (a r) * c) • e
    rw [mul_smul_comm, mul, Lat.r_map, smul_smul, mul_comm]

variable (ok : d.Ok) (cx : IsHomomorphismSubgroupPair D H k)
include ok

theorem Fine.map {Λ R R' : Type} [CommRing Λ] [CommRing R] [CommRing R'] [Algebra Λ R] [Algebra Λ R'] {P : Pl D J n R} (h : Fine S H k Λ d P) (f : R →ₐ[Λ] R') :
    Fine S H k Λ d (P.map f) := ⟨h.pl.map ok f.toRingHom (·.map f.toLinearMap) h.unit, fun v => (h.unit v).map f.toRingHom, h.unr.map f.toRingHom⟩

include cx

theorem Fine.of_parts {P : Pl D J n E.κ} (h : Fine S H k E.Λ d P) {Q : Pl D J n R} (q : IsPlainSolution d H E.Λ S Q) (s : Split d I Q.t Q.l)
    (t : R.r ∘ Q.t = P.t) (l : R.r ∘ Q.l = P.l) (r : ∀ g, prt I 1 ((Q.r g).map R.r) = prt I 1 (P.r g))
    (j : ∀ v, prt I 1 ((Q.j v).y.map R.r) = prt I 1 (P.j v).y) : Fine S H k E.Λ d Q :=
  have : IsLocalHom R.r.toRingHom := ⟨fun _ u => Lat.unit_iff_r.2 u.ne_zero⟩
  have s := s.map R.r.toRingHom
  ⟨q, fun v => ok.unit_of_map R.r.toRingHom (s.unit ok (j v) (by have := h.unit v; rwa [← t, ← l] at this)),
    cx.unr q ok R.r.toRingHom (by simp) fun g m => s.sq ((r g).trans (by rw [h.unr g m]))⟩

theorem Fine.of_res {Q : Pl D J n R} (h : Fine S H k E.Λ d (Q.map R.r)) (q : IsPlainSolution d H E.Λ S Q) : Fine S H k E.Λ d Q :=
  h.of_parts (I := ∅) ok cx q (by simp [Split]) rfl rfl (fun _ => rfl) fun _ => rfl

omit ok cx in
theorem map_res (f : R →ₐ[E.κ] R') (Y : Pl D J n R) : (Y.map f.toRingHom).map R'.r = Y.map R.r := congrArg Y.map (funext (Lat.r_map f))

theorem Task.solve (two : IsUnit (2 : E.Λ)) (lev : D.IsLevel A.set S) {X : Pl D J n R'} (un : IsUnobstructedInSubalgebra S k E.Λ d (offBlockShape I) (X.map R'.r))
    (sep : ∀ v ∈ S.primes, ¬ Wild v → ((X.map R'.r).charpoly d (frob v)).Separable) {f : R →ₐ[E.κ] R'} (o : Surjective f) {Q L}
    (T : Task S H k E.Λ d (offBlockShape I) f.toRingHom X Q L) (s : Split d I L.t Q.l) : ∃ Y, Done S H E.Λ d (offBlockShape I) f.toRingHom X Q L Y := by
  induction hm : Module.finrank E.κ R using Nat.strong_induction_on generalizing R with | _ m ih
  by_cases i : Injective f
  · obtain ⟨g, gf, fg⟩ : ∃ g : R' →ₐ[E.κ] R, g.toRingHom ∘ f.toRingHom = id ∧ f.toRingHom ∘ g.toRingHom = id :=
      let e := AlgEquiv.ofBijective f ⟨i, o⟩; ⟨e.symm, funext e.symm_apply_apply, funext e.apply_symm_apply⟩
    refine ⟨X.map g.toRingHom, (T.x.map ok (g.restrictScalars E.Λ)).pl, congrArg X.map fg, (congrArg (Loc.map g) T.eL.symm).trans (congrArg L.map gf),
      (congrArg (g ∘ ·) T.el.symm).trans (congrArg (· ∘ Q.l) gf), fun a => ?_, fun v => ?_⟩
    · have := (T.r a).map g.toRingHom; rwa [Matrix.map_map, gf] at this
    · have := (T.j v).map g.toRingHom; rwa [Matrix.map_map, gf] at this
  obtain ⟨R₁, a, b, ε, rfl, lt, sm⟩ := exists_small f i
  obtain ⟨Y, y⟩ := ih _ (hm ▸ lt) (f := b) (.of_comp (g := a) o) (Q := Q.map a.toRingHom) (L := L.map a.toRingHom)
    ⟨T.x, T.q.map ok (a.restrictScalars E.Λ), T.loc.map ok a.toRingHom (·.map (a.restrictScalars E.Λ).toLinearMap), congrArg (a ∘ ·) T.t, T.eL, T.el,
      fun v g => (T.c v g).map a.toRingHom, T.r, T.j⟩ (s.map a.toRingHom) rfl
  have fx : Fine S H k E.Λ d (X.map R'.r) := T.x.map ok (R'.r.restrictScalars E.Λ)
  rw [← y.map, map_res] at un sep fx
  obtain ⟨Z, z⟩ := Task.step ok (X := Y) ⟨fx.of_res ok cx y.pl, T.q, T.loc, T.t, y.eL.symm, y.el.symm, T.c, y.r, y.j⟩ cx lev two two sm (s.normal ok) un sep
  exact ⟨Z, z.pl, (congrArg (Pl.map b) z.map).trans y.map, z.eL, z.el, z.r, z.j⟩

end ArtinAllFields.EF.LocalAtP.Smo
