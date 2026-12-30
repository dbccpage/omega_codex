import Gln.ArtinConjecture.AllFields.PatchedComplexes.LevelRaising.KoszulTotalModule
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.LevelRaising
open CategoryTheory OperatorCalculus.RankOneValues Filter
variable {A R ι : Type} [CommRing A] [CommRing R]

section
variable {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {z f : Module.End R M} {y : M} {r : R}

structure Line (z : Module.End R M) (y : M) : Prop where
  eig : ∃ c : R, IsUnit c ∧ z y = c • y
  free : ∀ r : R, r • y = 0 → r = 0
  gen : ∃ n : ℕ, ∀ v, ∃ r : R, (z ^ n) v = r • y

theorem Line.pow (h : Line z y) (n : ℕ) : ∃ c : R, IsUnit c ∧ (z ^ n) y = c • y := by
  obtain ⟨c, u, e⟩ := h.eig
  exact ⟨_, u.pow n, by simpa using Module.End.aeval_apply_of_mem_apply_eq_smul (p := .X ^ n) e⟩

theorem Line.ev (h : Line z y) : ∀ᶠ n : ℕ in atTop, ∀ v, ∃ r : R, (z ^ n) v = r • y :=
  eventually_atTop.2 (h.gen.imp fun n k m le v => by rw [← pow_mul_pow_sub z le]; exact k _)

theorem Line.val (h : Line z y) : V z f r ↔ ∃ n : ℕ, (z ^ n) (f y - r • y) = 0 := by
  constructor <;> rintro ⟨n, k⟩
  · obtain ⟨c, u, e⟩ := h.pow n
    refine ⟨n, u.smul_eq_zero.1 ?_⟩
    have := congr($k y)
    simp only [Module.End.mul_apply, LinearMap.smul_apply, map_sub, map_smul, e] at this ⊢
    linear_combination (norm := module) this
  · refine (h.ev.and (eventually_ge_atTop n)).exists.imp fun m ⟨g, le⟩ => LinearMap.ext fun v => ?_
    obtain ⟨s, e⟩ := g v
    have := Module.End.pow_map_zero_of_le le k
    simp only [Module.End.mul_apply, LinearMap.smul_apply, map_sub, map_smul, e] at this ⊢
    linear_combination (norm := module) s • this

theorem Line.eq_zero (h : Line z y) {n : ℕ} (k : (z ^ n) (r • y) = 0) : r = 0 := by
  obtain ⟨c, u, e⟩ := h.pow n
  rw [map_smul, e, smul_comm, u.smul_eq_zero] at k
  exact h.free r k

theorem Line.val_zero (h : Line z y) (k : V z 0 r) : r = 0 :=
  let ⟨n, k⟩ := h.val.1 k; h.eq_zero (n := n) (by simpa using k)

theorem Line.sandwich [IsLocalRing R] [IsArtinianRing R] (h : Line z y) (w : Module.End R M) :
    ∃ n : ℕ, ¬ V (z ^ n * w * z ^ n) 0 (1 : R) → ∀ f (r : R), V (z ^ n * w * z ^ n) f r ↔ V z f r := by
  refine (h.ev.and (eventually_ne_atTop 0)).exists.imp fun n ⟨g, ne⟩ => ?_
  obtain ⟨c, e⟩ := g (w y)
  have : z ^ n * w * z ^ n = c • z ^ n := LinearMap.ext fun v => by
    obtain ⟨s, k⟩ := g v
    simp [k, e, smul_comm s]
  rw [this]
  intro k f r
  rw [V.smul_iff, V.pow_iff ne]
  by_contra u
  obtain ⟨m, e⟩ := (Ring.KrullDimLE.isNilpotent_iff_mem_nonunits (x := c)).2 u
  exact k ⟨m, by simp [_root_.smul_pow, e]⟩

theorem semiconj_pow {f : M →ₗ[R] M'} {z' : Module.End R M'} (h : ∀ v, f (z v) = z' (f v)) (n : ℕ) (v) : f ((z ^ n) v) = (z' ^ n) (f v) := by
  simpa only [Module.End.pow_apply] using Function.Semiconj.iterate_right h n v

end

variable {x : A →+* R} (C : OperatorCalculus.Coeff x) {Y Y' : Cx A} {j q : ℤ}

variable (j) in
structure Good (z : End Y) : Prop where
  above : ∀ i > j, IsNilpotent (rho C i z)
  line : ∃ y, Line (rho C j z) y

variable {C}

theorem Good.transfer {z : End Y} {z' : End Y'} (h : Good C j z) (f : H C j Y →ₗ[R] H C j Y') (c : ∀ v, f (rho C j z v) = rho C j z' (f v))
    (ab : ∀ i > j, IsNilpotent (rho C i z')) {n : ℕ} (sur : ∀ v, ∃ u, f u = (rho C j z' ^ n) v)
    (inj : ∀ v, f v = 0 → ∃ n : ℕ, (rho C j z ^ n) v = 0) :
    Good C j z' ∧ ∀ g g' (r : R), V (rho C j z) g r → (∀ v, f (g v) = (g' : Module.End R _) (f v)) → V (rho C j z') g' r := by
  obtain ⟨y, l⟩ := h.line
  have l' : Line (rho C j z') (f y) := by
    obtain ⟨m, g⟩ := l.gen
    refine ⟨l.eig.imp fun _ k => ⟨k.1, by rw [← c, k.2, map_smul]⟩, fun r k => l.eq_zero (inj (r • y) (by rwa [map_smul])).choose_spec,
      m + n, fun v => ?_⟩
    obtain ⟨u, e⟩ := sur v
    exact (g u).imp fun r k => by rw [pow_add, Module.End.mul_apply, ← e, ← semiconj_pow c, k, map_smul]
  exact ⟨⟨ab, _, l'⟩, fun g g' r k e => l'.val.2 ((l.val.1 k).imp fun m k => by simpa [semiconj_pow c, e] using congr(f $k))⟩

theorem Good.equiv {z : End Y} {z' : End Y'} (h : Good C j z) (f : ∀ i, H C i Y →ₗ[R] H C i Y') (b : ∀ i, Function.Bijective (f i))
    (c : ∀ i v, f i (rho C i z v) = rho C i z' (f i v)) :
    Good C j z' ∧ ∀ g g' (r : R), V (rho C j z) g r → (∀ v, f j (g v) = (g' : Module.End R _) (f j v)) → V (rho C j z') g' r :=
  h.transfer (f j) (c j) (fun i hi => (h.above i hi).imp fun n k => LinearMap.ext ((b i).2.forall.2 fun v => by
    simp [← semiconj_pow (c i), k])) (n := 0) (b j).2 fun v k => ⟨0, (map_eq_zero_iff _ (b j).1).1 k⟩

theorem inter_prod {κ : Type} (f : H C j Y →ₗ[R] H C j Y') (a : κ → End Y) (b : κ → End Y')
    (h : ∀ k v, f (rho C j (a k) v) = rho C j (b k) (f v)) (L : List κ) (v) :
    f (rho C j (L.map a).prod v) = rho C j (L.map b).prod (f v) := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, map_one]; rfl
  | cons k L ih => simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, h, ih]

section
variable (C) {κ : Type} (t : κ → End Y) (l : List κ) (i : ℤ)

def cen : Subring (End Y) := (Subring.centralizer ((fun a => rho C i (t a)) '' {a | a ∈ l})).comap (rho C i)

def tid : AddSubmonoid (Module.End R (H C i Y)) := .closure {f | ∃ a ∈ l, ∃ g ∈ cen C t l i, rho C i (t a) * rho C i g = f}

def Cong (f g : End Y) : Prop := f ∈ cen C t l i ∧ g ∈ cen C t l i ∧ rho C i f - rho C i g ∈ tid C t l i

variable {C t l i} {f g f' g' : End Y}

theorem mem_cen : g ∈ cen C t l i ↔ ∀ a ∈ l, Commute (rho C i (t a)) (rho C i g) := Set.forall_mem_image

theorem Cong.one : Cong C t l i 1 1 := ⟨one_mem _, one_mem _, by rw [sub_self]; exact zero_mem _⟩

theorem Cong.mul (h : Cong C t l i f g) (h' : Cong C t l i f' g') : Cong C t l i (f * f') (g * g') := by
  have k {f g m} (hf : f ∈ cen C t l i) (hg : g ∈ cen C t l i) (hm : m ∈ tid C t l i) : rho C i f * m * rho C i g ∈ tid C t l i := by
    induction hm using AddSubmonoid.closure_induction with
    | mem _ k =>
      obtain ⟨a, ha, u, hu, rfl⟩ := k
      exact AddSubmonoid.subset_closure ⟨a, ha, _, mul_mem (mul_mem hf hu) hg, by simp only [map_mul, ← mul_assoc, (mem_cen.1 hf a ha).eq]⟩
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
  refine ⟨mul_mem h.1 h'.1, mul_mem h.2.1 h'.2.1, ?_⟩
  convert add_mem (k h.1 (one_mem _) h'.2.2) (k (one_mem _) h'.2.1 h.2.2) using 1
  simp only [map_mul, map_one, mul_one, one_mul, mul_sub, sub_mul]; abel

theorem Cong.prod {σ : Type} {f g : σ → End Y} (h : ∀ k, Cong C t l i (f k) (g k)) (L : List σ) : Cong C t l i (L.map f).prod (L.map g).prod :=
  L.rec .one fun k _ => (h k).mul

theorem Cong.pow (h : Cong C t l i f g) (n : ℕ) : Cong C t l i (f ^ n) (g ^ n) := n.rec .one fun _ k => k.mul h

def Rep (v : Tot C Y) (h : H C q Y) : Prop := ∃ c : OperatorCalculus.RankOneValues.cyc C q Y, v q = c ∧ cls C q c = h ∧ ∀ i > q, v i = 0

variable {u v : Tot C Y} {h k : H C q Y}

theorem Rep.add : Rep u h → Rep v k → Rep (u + v) (h + k) := fun ⟨a, a1, a2, a3⟩ ⟨b, b1, b2, b3⟩ =>
  ⟨a + b, by simp [a1, b1], by simp [a2, b2], fun i hi => by simp [a3 i hi, b3 i hi]⟩

theorem Rep.smul (r : R) : Rep u h → Rep (r • u) (r • h) := fun ⟨a, a1, a2, a3⟩ =>
  ⟨r • a, by simp [a1], by simp [a2], fun i hi => by simp [a3 i hi]⟩

theorem Rep.map (f : End Y) : Rep u h → Rep (totalEndHom C f u) (rho C q f h) := fun ⟨a, a1, a2, a3⟩ =>
  ⟨cocycleMap₅ C q f a, congrArg (ff C f q) a1, congrArg (rho C q f) a2, fun i hi => (congrArg (ff C f i) (a3 i hi)).trans (map_zero _)⟩

theorem Rep.d : Rep u h → Rep (D C Y u) (0 : H C q Y) := fun ⟨a, a1, _, a3⟩ => by
  refine ⟨⟨_, coeffDifferential_comp_self C (q - 1) _ _ (u _)⟩, rfl, (cls_zero C q).2 ⟨_, rfl⟩, fun i hi => ?_⟩
  by_cases e : i = q + 1
  · subst e; rw [D_succ, a1]; exact a.2
  · rw [D_apply C u _ i rfl, a3 _ (by omega), map_zero]

theorem Rep.zero_iff (r : Rep u h) : h = 0 ↔ ∃ w, u q = D C Y w q := by
  obtain ⟨c, e, rfl, -⟩ := r
  rw [cls_zero, e]
  exact ⟨fun ⟨w, k⟩ => ⟨Pi.single _ w, by rw [D_apply C _ _ q rfl, Pi.single_eq_same, k]⟩, fun ⟨w, k⟩ => ⟨_, k.symm⟩⟩

theorem Rep.sub (a : Rep u h) (b : Rep v k) : Rep (u - v) (h - k) := by simpa [sub_eq_add_neg] using a.add (b.smul (-1))

theorem Rep.hom (f : Y ⟶ Y') : Rep u h → Rep (tot C f u) (hmap C q f h) := fun ⟨a, a1, a2, a3⟩ =>
  ⟨cocycleMap₅ C q f a, congrArg (ff C f q) a1, congrArg (hmap C q f) a2, fun i hi => (congrArg (ff C f i) (a3 i hi)).trans (map_zero _)⟩

theorem Rep.pow (r : Rep u h) (f : End Y) (n : ℕ) : Rep ((totalEndHom C f ^ n) u) ((rho C q f ^ n) h) := by
  rw [← map_pow, ← map_pow]; exact r.map _

theorem D_single {p : ℤ} (e : p = q - 1) (w) : D C Y (Pi.single p w) = Pi.single q (dd C Y p q w) := by
  ext i
  by_cases k : i = q
  · subst k; simp [D_apply C _ p i e]
  · rw [D_apply C _ _ i rfl, Pi.single_eq_of_ne k, Pi.single_eq_of_ne (by omega), map_zero]

theorem exists_rep (h : H C q Y) : ∃ u, Rep u h ∧ D C Y u = 0 ∧ ∀ i ≠ q, u i = 0 := by
  obtain ⟨c, rfl⟩ := cls_surj C q h
  exact ⟨Pi.single q c.1, ⟨c, by simp, rfl, fun i hi => by simp [hi.ne']⟩, by simp [D_single (p := q) (q := q + 1) (by simp)],
    fun i hi => by simp [hi]⟩

def tr (N : Submodule R (H C q Y)) : Submodule R (Tot C Y) where
  carrier := {v | ∃ h, Rep v h ∧ h ∈ N}
  zero_mem' := ⟨0, ⟨0, rfl, rfl, fun _ _ => rfl⟩, zero_mem _⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, add_mem b d⟩
  smul_mem' := fun r _ ⟨_, a, b⟩ => ⟨_, a.smul r, N.smul_mem r b⟩

variable (C Y q) in
abbrev trZ := tr (⊤ : Submodule R (H C q Y))
variable (C Y q) in
abbrev trB := tr (⊥ : Submodule R (H C q Y))

theorem mem_truncatedCycles_iff : v ∈ trZ C Y q ↔ dd C Y q (q + 1) (v q) = 0 ∧ ∀ i > q, v i = 0 :=
  ⟨fun ⟨_, ⟨c, a, _, b⟩, _⟩ => ⟨by rw [a]; exact c.2, b⟩, fun h => ⟨_, ⟨⟨_, h.1⟩, rfl, rfl, h.2⟩, trivial⟩⟩

theorem mem_truncatedBoundaries_iff (p : ℤ) (e : p = q - 1) : v ∈ trB C Y q ↔ (∃ w, dd C Y p q w = v q) ∧ ∀ i > q, v i = 0 := by
  subst e
  exact ⟨fun ⟨_, ⟨c, a, e, b⟩, k⟩ => ⟨by rw [a]; exact (cls_zero C q).1 (e.trans k), b⟩,
    fun ⟨⟨w, e⟩, h⟩ => ⟨_, ⟨⟨_, coeffDifferential_comp_self C _ _ _ w⟩, e.symm, rfl, h⟩, (cls_zero C q).2 ⟨w, rfl⟩⟩⟩

theorem chain {z : End Y} (bd : ∀ i > 0, Subsingleton (Y.X i)) (h : ∀ i > j, ∃ n : ℕ, rho C i (z ^ n) ∈ tid C t l i) :
    Relation.ReflTransGen (Step l (fun a => totalEndHom C (t a)) (D C Y) (totalEndHom C z)) (trZ C Y j) ⊤ := by
  have sZ {q} (f : End Y) : ∀ v ∈ trZ C Y q, totalEndHom C f v ∈ trZ C Y q := fun v ⟨_, r, _⟩ => ⟨_, r.map f, trivial⟩
  have sB {q} (f : End Y) : ∀ v ∈ trB C Y q, totalEndHom C f v ∈ trB C Y q := fun v ⟨_, r, e⟩ => ⟨_, r.map f, by simp [(Submodule.mem_bot R).1 e]⟩
  have b (i) (hi : i > 0) (v : C.F.obj (Y.X i)) : v = 0 := by
    have := bd i hi
    exact (ModuleCat.subsingleton_of_isZero (C.F.map_isZero (ModuleCat.isZero_of_subsingleton (Y.X i)))).elim _ _
  rw [← show trZ C Y (max j 0) = ⊤ from top_unique fun v _ => mem_truncatedCycles_iff.2 ⟨b _ (by omega) _, fun i hi => b i (by omega) _⟩]
  have le := le_max_left j 0
  generalize max j 0 = q at le
  induction q, le using Int.le_induction with
  | base => rfl
  | succ q le ih =>
    refine (ih.tail (c := trB C Y (q + 1)) ⟨fun v hv => ?_, sZ z, .inl ⟨fun _ => sZ _, fun _ => sB _, fun v hv dv => ?_⟩⟩).tail
      ⟨fun v ⟨_, r, _⟩ => ⟨_, r, trivial⟩, sB z, .inr ((h (q + 1) (by omega)).imp fun n k => ?_)⟩
    · have := (mem_truncatedCycles_iff.1 hv).2
      exact (mem_truncatedBoundaries_iff q (by simp)).2 ⟨⟨0, by rw [this _ (by omega), map_zero]⟩, fun i hi => this i (by omega)⟩
    · obtain ⟨⟨w, e⟩, k⟩ := (mem_truncatedBoundaries_iff q (by simp)).1 hv
      refine ⟨Pi.single q w, (mem_truncatedBoundaries_iff q (by simp)).2 ⟨⟨0, by simp⟩, fun i hi => Pi.single_eq_of_ne (by omega) _⟩, ?_⟩
      rw [D_single (q := q + 1) (by simp), e]
      refine mem_truncatedCycles_iff.2 ⟨by simpa [D_succ] using (mem_truncatedCycles_iff.1 dv).2 (q + 1) (by omega), fun i hi => ?_⟩
      by_cases e : i = q + 1
      · subst e; simp
      · simp [e, k i (by omega)]
    generalize q + 1 = q at k
    suffices ∀ m ∈ tid C t l q, ∃ f, rho C q f = m ∧ Small l (fun a => totalEndHom C (t a)) (D C Y) (trB C Y q) (trZ C Y q) (totalEndHom C f) by
      obtain ⟨f, e, s⟩ := this _ k
      rw [← map_pow, ← add_sub_cancel f (z ^ n), map_add]
      refine s.add (.htp 0 (by constructor <;> simp) fun v ⟨_, r, _⟩ => ?_)
      simp only [LinearMap.zero_apply, map_zero, sub_zero]
      exact ⟨_, r.map _, by rw [map_sub, e, sub_self]; exact zero_mem _⟩
    intro m hm
    induction hm using AddSubmonoid.closure_induction with
    | mem _ k =>
      obtain ⟨a, ha, g, hg, rfl⟩ := k
      refine ⟨_, map_mul _ _ _, .gen a (totalEndHom C g) ha ⟨sZ g, sB g, fun b hb v ⟨h, r, _⟩ => ⟨_, ((r.map _).map g).sub ((r.map g).map _), ?_⟩⟩
        (fun v _ => ?_) fun v _ => by rw [map_mul]; simp⟩
      · exact sub_eq_zero.2 (LinearMap.congr_fun (mem_cen.1 hg b hb).symm.eq h)
      · rw [show D C Y (totalEndHom C g v) = totalEndHom C g (D C Y v) from D_tot C g v]; simp
    | zero => exact ⟨0, map_zero _, .htp 0 (by constructor <;> simp) (by simp)⟩
    | add _ _ _ _ a b =>
      obtain ⟨f, rfl, a⟩ := a
      obtain ⟨g, rfl, b⟩ := b
      exact ⟨_, map_add _ f g, by rw [map_add]; exact a.add b⟩

end

theorem Good.koszul {K K' : OperatorComplex A ι} {l : List (ι × A)} {z : End K.X} (g : Good C j z) (h : OperatorComplex.IsKoszul l K K')
    (bd : ∀ i > 0, Subsingleton (K.X.X i)) (L : List ι) (c : ∀ i, Cong C (tt K) l i (wd K L) z)
    (t0 : ∀ a ∈ l, V (rho C j z) (rho C j (tt K a)) (0 : R)) :
    Good C j (wd K' L) ∧ ∀ b (r : R), V (rho C j z) (hmap C j (K.op b)) r → V (rho C j (wd K' L)) (hmap C j (K'.op b)) r := by
  let N := Submodule.span R {v | ∃ a ∈ l, ∃ u, rho C j (tt K a) u = v}
  have tN {m} (hm : m ∈ tid C (tt K) l j) (v) : m v ∈ N := by
    induction hm using AddSubmonoid.closure_induction with
    | mem _ k => obtain ⟨a, ha, g, -, rfl⟩ := k; exact Submodule.subset_span ⟨a, ha, _, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
  obtain ⟨f, n, hf, k1, k2, k3⟩ := koszul_tot C h L j (trZ C K.X j) (tr N)
    (chain bd fun i hi => (g.above i hi).imp fun n e => by simpa only [map_pow, e, sub_zero] using ((c i).pow n).2.2)
    (fun u hu => (mem_truncatedCycles_iff.1 hu).2) (fun u ⟨_, r, _⟩ => ⟨_, r.d, zero_mem _⟩)
    fun a ha u ⟨_, r, _⟩ => ⟨_, r.map _, Submodule.subset_span ⟨a, ha, _, rfl⟩⟩
  have fN : N ≤ LinearMap.ker (hmap C j f) := Submodule.span_le.2 (by
    rintro _ ⟨a, ha, v, rfl⟩
    obtain ⟨u, r, d, -⟩ := exists_rep v
    exact ((r.map _).hom f).zero_iff.2 ((k3 a ha u d).imp fun _ e => by rw [e]))
  have zN : N ≤ (rho C j z).maxGenEigenspace 0 := Submodule.span_le.2 (by
    rintro _ ⟨a, ha, v, rfl⟩
    obtain ⟨m, e⟩ := t0 a ha
    rw [((mem_cen.1 (c j).2.1 a ha).pow_right m).right_comm, ← pow_add] at e
    exact (Module.End.mem_maxGenEigenspace ..).2 ⟨m + m, by simpa using congr($e v)⟩)
  have sq (b v) : hmap C j f (hmap C j (K.op b) v) = hmap C j (K'.op b) (hmap C j f v) := by
    simpa [cohomologyMap_comp₆] using congr(hmap C j $(hf b) v).symm
  refine (g.transfer (hmap C j f) (fun v => ?_) (fun i hi => ⟨n, LinearMap.ext fun v => ?_⟩) (n := n) (fun v => ?_) fun v hv => ?_).imp_right
    fun k b r e => k _ _ r e (sq b)
  · exact (LinearMap.sub_mem_ker_iff.1 (fN (tN (c j).2.2 v))).symm.trans (inter_prod _ _ _ sq L v)
  · obtain ⟨u, r, d, -⟩ := exists_rep v
    obtain ⟨a, ha, w, e⟩ := k1 u d
    exact (r.pow _ n).zero_iff.2 ⟨w, by rw [← e i hi.le, tot_apply, (mem_truncatedCycles_iff.1 ha).2 i hi, map_zero, sub_zero]⟩
  · obtain ⟨u, r, d, -⟩ := exists_rep v
    obtain ⟨a, ⟨b, s, -⟩, w, e⟩ := k1 u d
    exact ⟨b, (sub_eq_zero.1 (((r.pow _ n).sub (s.hom f)).zero_iff.2 ⟨w, e j le_rfl⟩)).symm⟩
  · obtain ⟨u, r, -, s⟩ := exists_rep v
    obtain ⟨w, e⟩ := (r.hom f).zero_iff.1 hv
    obtain ⟨b, rb, hb⟩ := k2 u ⟨_, r, trivial⟩ (Pi.single (j - 1) (w _)) (by
      rw [D_single rfl]; ext i
      by_cases k : i = j
      · subst k; rw [e, Pi.single_eq_same]; rfl
      · simp [k, tot_apply, s i k])
    obtain rfl := sub_eq_zero.1 ((rb.sub (r.pow (wd K L) n)).zero_iff.2 ⟨0, by simp⟩)
    obtain ⟨m, k⟩ := (Module.End.mem_maxGenEigenspace ..).1 (zN (sub_mem hb (tN ((c j).pow n).2.2 v)))
    exact ⟨m + n, by simpa [pow_add] using k⟩

end ArtinAllFields.CyclicPatchedModules.LevelRaising
