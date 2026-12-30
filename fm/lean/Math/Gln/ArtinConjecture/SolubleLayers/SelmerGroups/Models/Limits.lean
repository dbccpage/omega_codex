import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.OperatorNets
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity

open Filter Topology IsLocalRing

namespace ArtinSoluble

variable {A B R α X Y Z : Type} [CommRing A] [CommRing B] [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
  [AddCommGroup Z] [Module A Z]

namespace Tends

variable {l : Filter α} {f g : α → X} {x y : X}

theorem const (x : X) : Tends A l (fun _ => x) x := ⟨⊥, Submodule.fg_bot, by simp⟩

theorem add (a : Tends A l f x) (b : Tends A l g y) : Tends A l (fun t => f t + g t) (x + y) := by
  obtain ⟨N, f, c⟩ := a
  obtain ⟨N', f', c'⟩ := b
  refine ⟨N ⊔ N', f.sup f', fun n => ?_⟩
  filter_upwards [c n, c' n] with s a b
  rw [add_sub_add_comm, Submodule.smul_sup]
  exact Submodule.add_mem_sup a b

theorem map (a : Tends A l f x) (φ : X →ₗ[A] Y) : Tends A l (fun t => φ (f t)) (φ x) := by
  obtain ⟨N, g, c⟩ := a
  refine ⟨N.map φ, g.map φ, fun n => (c n).mono fun s a => ?_⟩
  rw [← map_sub, ← Submodule.map_smul'']
  exact Submodule.mem_map_of_mem a

theorem sub (a : Tends A l f x) (b : Tends A l g y) : Tends A l (fun t => f t - g t) (x - y) := by
  simpa [sub_eq_add_neg] using a.add (b.map (-LinearMap.id : X →ₗ[A] X))

theorem unique [IsNoetherianRing A] [l.NeBot] (a : Tends A l f x) (b : Tends A l f y) : x = y := by
  obtain ⟨N, g, c⟩ := b.sub a
  exact sub_eq_zero.1 (IsCont.krull g fun n => by simpa using c n)

theorem mem [IsNoetherianRing A] [l.NeBot] (a : Tends A l f x) {P : Submodule A X} (h : ∀ᶠ t in l, f t ∈ P) : x ∈ P := by
  simpa using (a.map P.mkQ).unique (y := 0) ⟨⊥, Submodule.fg_bot, fun n => by simpa using h⟩

theorem exists_mem (a : Tends A l f x) :
    ∃ N : Submodule A X, N.FG ∧ x ∈ N ∧ ∀ n : ℕ, ∀ᶠ t in l, f t - x ∈ Ring.jacobson A ^ n • N := by
  obtain ⟨N, g, c⟩ := a
  exact ⟨N ⊔ A ∙ x, g.sup (Submodule.fg_span_singleton x), Submodule.mem_sup_right (Submodule.mem_span_singleton_self x),
    fun n => (c n).mono fun _ h => Submodule.smul_mono le_rfl le_sup_left h⟩

theorem map₂ {g : α → Y} {y : Y} (a : Tends A l f x) (b : Tends A l g y) (φ : X →ₗ[A] Y →ₗ[A] Z) :
    Tends A l (fun t => φ (f t) (g t)) (φ x y) := by
  obtain ⟨N, g, m, c⟩ := a.exists_mem
  obtain ⟨N', g', m', c'⟩ := b.exists_mem
  refine ⟨Submodule.map₂ φ N N', g.map₂ φ g', fun n => ?_⟩
  filter_upwards [c n, c' n] with s a b
  exact IsCont.map₂_sub_mem φ m ((N'.sub_mem_iff_left m').1 (Submodule.smul_le_right b)) a b

theorem mul [Ring R] [Algebra A R] {f g : α → R} {x y : R} (a : Tends A l f x) (b : Tends A l g y) :
    Tends A l (fun t => f t * g t) (x * y) := a.map₂ b (LinearMap.mul A R)

theorem sum {κ : Type} (s : Finset κ) {f : κ → α → X} {x : κ → X} (a : ∀ k, Tends A l (f k) (x k)) :
    Tends A l (fun t => ∑ k ∈ s, f k t) (∑ k ∈ s, x k) := by
  induction s using Finset.cons_induction with
  | empty => exact const _
  | cons k s _ ih => simpa only [Finset.sum_cons] using (a k).add ih

theorem prod [CommRing R] [Algebra A R] {κ : Type} (s : Finset κ) {f : κ → α → R} {x : κ → R}
    (a : ∀ k, Tends A l (f k) (x k)) : Tends A l (fun t => ∏ k ∈ s, f k t) (∏ k ∈ s, x k) := by
  induction s using Finset.cons_induction with
  | empty => exact const _
  | cons k s _ ih => simpa only [Finset.prod_cons] using (a k).mul ih

theorem det [CommRing R] [Algebra A R] {ι : Type} [Fintype ι] [DecidableEq ι] {f : α → Matrix ι ι R} {x : Matrix ι ι R}
    (a : ∀ i j, Tends A l (fun t => f t i j) (x i j)) : Tends A l (fun t => (f t).det) x.det := by
  simp only [Matrix.det_apply']
  exact sum _ fun _ => (const _).mul (prod _ fun _ => a _ _)

theorem extend [Algebra A B] [Module B X] [IsScalarTower A B X] (a : Tends A l f x)
    (hAB : Ring.jacobson A ≤ (Ring.jacobson B).comap (algebraMap A B)) : Tends B l f x := by
  obtain ⟨N, g, c⟩ := a
  exact ⟨Submodule.span B N, g.span, fun n => (c n).mono fun _ => IsCont.mem_smul_span hAB⟩

theorem top (a : Tends A l f x) (n : ℕ) : ∀ᶠ t in l, f t - x ∈ Ring.jacobson A ^ n • (⊤ : Submodule A X) := by
  obtain ⟨N, -, c⟩ := a
  exact (c n).mono fun _ h => Submodule.smul_mono le_rfl le_top h

theorem self_iff [IsLocalRing A] {f : α → A} {x : A} : Tends A l f x ↔ ∀ n : ℕ, ∀ᶠ t in l, f t - x ∈ maximalIdeal A ^ n :=
  ⟨fun a => by simpa [ringJacobson_eq_maximalIdeal] using a.top,
    fun a => ⟨⊤, Module.Finite.fg_top, by simpa [ringJacobson_eq_maximalIdeal] using a⟩⟩

end Tends

namespace Model

open Net

variable (A X) in
abbrev fil (n : ℕ) : Submodule A X := Ring.jacobson A ^ n • ⊤

theorem fil_anti {m n : ℕ} (h : m ≤ n) : fil A X n ≤ fil A X m := Submodule.smul_mono_left (Ideal.pow_le_pow_right h)

theorem fil_sep [IsNoetherianRing A] [Module.Finite A X] {x : X} (h : ∀ n, x ∈ fil A X n) : x = 0 :=
  IsCont.krull Module.Finite.fg_top h

theorem pow_smul_mem_fil [IsLocalRing A] {p : ℕ} (hp : (p : A) ∈ maximalIdeal A) (n : ℕ) (x : X) : p ^ n • x ∈ fil A X n := by
  rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, fil, ringJacobson_eq_maximalIdeal]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp n) trivial

theorem fil_complete [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [Module.Finite A X] (x : ℕ → X)
    (h : ∀ m n, m ≤ n → x m - x n ∈ fil A X m) : ∃ y, ∀ n, x n - y ∈ fil A X n := by
  have : IsPrecomplete (maximalIdeal A) X := AdicCompletion.of_surjective_iff.1 fun y => by
    obtain ⟨y, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite (maximalIdeal A) X y
    change _ ∈ LinearMap.range (AdicCompletion.of (maximalIdeal A) X)
    induction y with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul a b =>
      obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal A) A a
      exact ⟨a • b, rfl⟩
  simp only [fil, ringJacobson_eq_maximalIdeal, ← SModEq.sub_mem] at h ⊢
  exact this.prec (h _ _)

variable {G E : Type} [Group G] [Ring E] [Algebra A E] {p : ℕ}

theorem smul_mem_fil [Module E X] [IsScalarTower A E X] {m n : ℕ} {e : E} {x : X} (he : e ∈ fil A E m)
    (hx : x ∈ fil A X n) : e • x ∈ fil A X (m + n) := by
  rw [fil, pow_add, mul_smul]
  exact IsCont.map_mem_smul ((LinearMap.toSpanSingleton E X x).restrictScalars A)
    (fun e _ => IsCont.map_mem_smul (Algebra.lsmul A A X e) (fun _ _ => Submodule.mem_top) hx) he

theorem mem_fil_zero (x : X) : x ∈ fil A X 0 := by simp [fil]

theorem smul_mem_fil_left [Module E X] [IsScalarTower A E X] {n : ℕ} {e : E} (he : e ∈ fil A E n) (x : X) :
    e • x ∈ fil A X n := smul_mem_fil (m := n) (n := 0) he (mem_fil_zero x)

theorem smul_mem_fil_right [Module E X] [IsScalarTower A E X] {n : ℕ} (e : E) {x : X} (hx : x ∈ fil A X n) :
    e • x ∈ fil A X n := zero_add n ▸ smul_mem_fil (mem_fil_zero e) hx

variable [TopologicalSpace G]

theorem exists_finite_alg [IsNoetherianRing A] {r : G →* E} (hr : IsCont A r) :
    ∃ (F : Type) (_ : Ring F) (_ : Algebra A F) (_ : Module.Finite A F) (s : G →* F) (f : F →ₐ[A] E),
      IsCont A s ∧ s.ker = r.ker ∧ (∀ g, f (s g) = r g) ∧
      ∀ x, f (MonoidAlgebra.lift ℤ F G s x) = MonoidAlgebra.lift ℤ E G r x := by
  obtain ⟨F, hF, m⟩ : ∃ F : Subalgebra A E, (Subalgebra.toSubmodule F).FG ∧ ∀ g, r g ∈ F :=
    ⟨Algebra.adjoin A (MonoidHom.mrange r : Set E), by rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]; exact hr.fg_span,
      fun g => Algebra.subset_adjoin ⟨g, rfl⟩⟩
  have := Module.Finite.iff_fg.2 hF
  refine ⟨F, inferInstance, inferInstance, this, r.codRestrict F m, F.val,
    .of_injective F.val.toLinearMap Subtype.val_injective hr, Subgroup.ext fun _ => Subtype.ext_iff, fun _ => rfl, fun x => ?_⟩
  induction x using MonoidAlgebra.induction_linear <;> simp_all

theorem finite_range [CompactSpace G] {q : ℕ} (hq : q ≠ 0) (hX : ∀ x : X, q • x = 0) (f : MonoidAlgebra ℤ G →+ X)
    (hf : IsLocallyConstant fun g => f (.of ℤ G g)) : (Set.range f).Finite := by
  let N := Submodule.span ℤ (Set.range fun g => f (.of ℤ G g))
  have := Module.Finite.span_of_finite ℤ hf.range_finite
  have : Finite N := Module.finite_of_fg_torsion N fun x => ⟨⟨q, by simpa⟩, by ext; simpa using hX x⟩
  refine (Set.toFinite (N : Set X)).subset (Set.range_subset_iff.2 fun x => ?_)
  refine MonoidAlgebra.induction_on (motive := fun x => f x ∈ N) x (fun g => ?_) (fun a b ha hb => ?_) fun c a ha => ?_
  · exact Submodule.subset_span ⟨g, rfl⟩
  · rw [map_add]; exact add_mem ha hb
  · rw [map_zsmul]; exact N.smul_mem c ha

theorem exists_limHom [CompactSpace G] [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    [Module.Finite A E] [Fact p.Prime] (hp : (p : A) ∈ maximalIdeal A) {r : G →* E} (hr : IsCont A r) (l : Ultrafilter α) :
    ∃ φ : (α → MonoidAlgebra ℤ G) →+* E, ∀ x, Tends A l (fun a => MonoidAlgebra.lift ℤ E G r (x a)) (φ x) := by
  set f := MonoidAlgebra.lift ℤ E G r
  have : ∀ x : α → MonoidAlgebra ℤ G, ∃ e, Tends A l (fun a => f (x a)) e := fun x => by
    have : ∀ n, ∃ y, ∀ᶠ a in l, f (x a) - y ∈ fil A E n := fun n => by
      have := finite_range (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
        ((fil A E n).mkQ_surjective.forall.2 fun y => (Submodule.Quotient.mk_eq_zero _).2 (pow_smul_mem_fil hp n y))
        ((fil A E n).mkQ.toAddMonoidHom.comp f.toAddMonoidHom) ((IsLocallyConstant.iff_eventually_eq _).2 fun t => by
          simpa [f, Submodule.Quotient.eq] using hr.eventually_mem_top n t)
      obtain ⟨_, ⟨y, rfl⟩, h⟩ := (l.eventually_exists_mem_iff (P := fun y a => (fil A E n).mkQ (f (x a)) = y) this).1
        (.of_forall fun a => ⟨_, ⟨x a, rfl⟩, rfl⟩)
      exact ⟨f y, h.mono fun _ => (Submodule.Quotient.eq _).1⟩
    choose y hy using this
    obtain ⟨e, he⟩ := fil_complete (A := A) y fun m n h => by
      obtain ⟨a, h1, h2⟩ := ((hy m).and (hy n)).exists
      simpa using sub_mem (fil_anti h h2) h1
    exact ⟨e, ⊤, Module.Finite.fg_top, fun n => (hy n).mono fun a h => by simpa using add_mem h (he n)⟩
  choose φ h using this
  exact ⟨RingHom.mk' ⟨⟨φ, (h 1).unique (by simpa using .const _)⟩,
    fun x y => (h _).unique (by simpa using (h x).mul (h y))⟩ fun x y => (h _).unique (by simpa using (h x).add (h y)), h⟩

variable [IsTopologicalGroup G] {r : G →* E}

theorem exists_kerMod (hr : IsCont A r) (n : ℕ) : ∃ U : OpenNormalSubgroup G, ∀ g, g ∈ U ↔ r g - 1 ∈ fil A E n := by
  let U : Subgroup G :=
    { carrier := {g | r g - 1 ∈ fil A E n}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by simpa [mul_sub] using add_mem (smul_mem_fil_right (r a) hb) ha
      inv_mem' := fun {a} ha => by simpa [mul_sub, ← map_mul] using neg_mem (smul_mem_fil_right (r a⁻¹) ha) }
  refine ⟨⟨⟨U, U.isOpen_of_mem_nhds (g := 1) ((hr.eventually_mem_top n 1).mono fun g h => ?_)⟩, ⟨fun a ha g => ?_⟩⟩,
    fun _ => .rfl⟩
  · rwa [map_one] at h
  · change r _ - 1 ∈ fil A E n
    simpa [mul_sub, sub_mul, ← map_mul] using smul_mem_fil_left (smul_mem_fil_right (r g) ha) (r g⁻¹)

theorem virtProP_of [CompactSpace G] {H : Subgroup G} (N : OpenNormalSubgroup G) (hN : H ≤ N.toSubgroup)
    (h : ∀ g ∈ N, ∀ x, (∀ U : OpenNormalSubgroup G, (∃ k : ℕ, g ^ p ^ k ∈ U) → x ∈ U) → x ∈ H) : QuotientIsVirtuallyProP p H := by
  refine ⟨N, hN, fun U hU g hg => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, Tendsto (fun k : ℕ => g ^ p ^ k) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 x) :=
    ⟨_, Ultrafilter.le_nhds_lim ((Ultrafilter.of (atTop : Filter ℕ)).map fun k => g ^ p ^ k)⟩
  refine (hx.eventually (U.isOpen.mem_nhds (hU (h g hg x fun V ⟨k, hk⟩ => V.isClosed.mem_of_tendsto hx ?_)))).exists
  filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop k)] with j hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, pow_mul]
  exact pow_mem hk _

theorem virtProP_ker [CompactSpace G] [IsNoetherianRing A] [IsLocalRing A] [Module.Finite A E]
    (hp : (p : A) ∈ maximalIdeal A) (hr : IsCont A r) : QuotientIsVirtuallyProP p r.ker := by
  choose U hU using exists_kerMod hr
  refine virtProP_of (U 1) (fun g (h : r g = 1) => (hU 1 g).2 (by simp [h])) fun g hg x hx =>
    sub_eq_zero.1 (fil_sep (A := A) fun n => (hU n x).1 (hx _ ⟨n, (hU _ _).2 ?_⟩))
  induction n with
  | zero => exact mem_fil_zero _
  | succ n ih =>
    rw [pow_succ, pow_mul, map_pow, ← geom_sum_mul, add_comm]
    refine smul_mem_fil (E := E) (X := E) (m := 1) (n := n) ?_ ih
    simpa using add_mem (Submodule.sum_mem (t := Finset.range p) _ fun i _ => (hU 1 _).1 (pow_mem (pow_mem hg (p ^ n)) i))
      (pow_smul_mem_fil hp 1 (1 : E))

end Model

end ArtinSoluble
