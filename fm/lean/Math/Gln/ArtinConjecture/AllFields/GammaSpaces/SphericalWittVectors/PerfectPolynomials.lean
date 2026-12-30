import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.GeometricMeans
noncomputable section
open CategoryTheory Pointwise
namespace ArtinAllFields.GammaSpaceModel.Witt

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A]

structure IsPerfPoly (x : ℕ → A) : Prop where
  lift : ∀ (R : Type) [CommRing R] [CharP R p] [PerfectRing R p] (v : ℕ → R), ∃ f : A →+* R, ∀ i, f (x i) = v i
  gen : ∀ a : A, ∃ k, a ^ p ^ k ∈ Subring.closure (Set.range x)

theorem exists_isPerfPoly : ∃ (A : Type) (_ : CommRing A) (_ : CharP A p) (_ : PerfectRing A p) (x : ℕ → A), IsPerfPoly p x := by
  refine ⟨PerfectClosure (MvPolynomial ℕ (ZMod p)) p, inferInstance, inferInstance, inferInstance,
    fun i => PerfectClosure.of _ p (.X i), fun R _ _ _ v => ?_, fun a => ?_⟩
  · exact ⟨PerfectClosure.lift _ p R (MvPolynomial.eval₂Hom (ZMod.castHom dvd_rfl R) v), fun i => MvPolynomial.eval₂Hom_X' _ v i⟩
  · obtain ⟨⟨k, f⟩, rfl⟩ := PerfectClosure.mk_surjective _ p a
    refine ⟨k, ?_⟩
    rw [← iterate_frobenius, PerfectClosure.iterate_frobenius_mk]
    induction f using MvPolynomial.induction_on with
    | C c => obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c; simp
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | mul_X f i hf => rw [map_mul]; exact mul_mem hf (Subring.subset_closure ⟨i, rfl⟩)

inductive WtOne (x : ℕ → A) : A → Prop
  | var (i) : WtOne x (x i)
  | zero : WtOne x 0
  | add {a b} : WtOne x a → WtOne x b → WtOne x (a + b)
  | neg {a} : WtOne x a → WtOne x (-a)
  | mean (v : Fin p → A) {a} : (∀ k, WtOne x (v k)) → a ^ p = ∏ k, v k → WtOne x a

variable [CharP A p] [PerfectRing A p] (x : ℕ → A)

theorem wtOne_of_pow (k : ℕ) (a : A) (h : a ^ p ^ k ∈ Set.range x ^ p ^ k) : WtOne p x a := by
  induction k generalizing a with
  | zero => simp only [pow_zero, pow_one] at h; obtain ⟨i, rfl⟩ := h; exact .var i
  | succ k ih =>
    rw [pow_succ, pow_mul (Set.range x), Set.mem_pow_iff_prod] at h
    obtain ⟨f, hf, e⟩ := h
    choose v hv using fun i => (bijective_iterateFrobenius A p k).2 (f i)
    refine .mean v (fun i => ih _ (by rw [← iterateFrobenius_def, hv]; exact hf i)) ((bijective_iterateFrobenius A p k).1 ?_)
    simp only [map_prod, hv, e]
    rw [iterateFrobenius_def]; ring

variable {p x}

omit [CharP A p] [PerfectRing A p] in
theorem IsPerfPoly.ext (h : IsPerfPoly p x) {R : Type} [CommRing R] [CharP R p] [PerfectRing R p] (f g : A →+* R)
    (e : ∀ i, f (x i) = g (x i)) (a) : f a = g a := by
  obtain ⟨k, hk⟩ := h.gen a
  refine (bijective_iterateFrobenius R p k).1 ?_
  simpa [iterateFrobenius_def] using RingHom.eqOn_set_closure (f := f) (g := g) (Set.forall_mem_range.2 e) hk

theorem IsPerfPoly.exists_proj (h : IsPerfPoly p x) : ∃ π : A →+ A, (∀ a, WtOne p x (π a)) ∧ (∀ a, WtOne p x a → π a = a) ∧
    ∀ s : A →+* A, (∀ i, WtOne p x (s (x i))) → ∀ a, π (s a) = s (π a) := by
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have : CharP (AddMonoidAlgebra A ℚ) p := charP_of_injective_ringHom (f := AddMonoidAlgebra.singleZeroRingHom)
    (fun a b e => by simpa using e) p
  have : PerfectRing (AddMonoidAlgebra A ℚ) p := by
    let e := (AddMonoidAlgebra.mapAddEquiv ℚ (frobeniusEquiv A p).toAddEquiv).trans (AddMonoidAlgebra.mapDomainAddEquiv A (Equiv.mulLeft₀ _ p0))
    have h (x) : x ^ p = e x := by
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp [hp.out.ne_zero]
      | add x y hx hy => rw [add_pow_char, hx, hy, map_add]
      | single m c => simp [e, frobenius_def]
    exact ⟨(funext h) ▸ e.bijective⟩
  obtain ⟨w, hw⟩ := h.lift (AddMonoidAlgebra A ℚ) fun i => .single 1 (x i)
  have one {a} (ha : WtOne p x a) : w a = .single 1 a := by
    induction ha with
    | var i => exact hw i
    | zero => simp
    | add _ _ a b => simp [a, b]
    | neg _ a => simp [a]
    | mean v _ e ih =>
      refine pow_inj p ?_
      rw [← map_pow, AddMonoidAlgebra.single_pow, e]
      simp [ih, AddMonoidAlgebra.prod_single]
  let π : A →+ A := .mk' (fun a => (w a).coeff 1) (by simp)
  refine ⟨π, fun a => ?_, fun a ha => by simp [π, one ha], fun s hs a => ?_⟩
  · obtain ⟨k, hk⟩ := h.gen a
    suffices ∀ b ∈ AddSubgroup.closure (Submonoid.closure (Set.range x) : Set A), WtOne p x (π ((iterateFrobeniusEquiv A p k).symm b)) by
      simpa only [RingEquiv.symm_apply_apply] using this (iterateFrobeniusEquiv A p k a) (Subring.mem_closure_iff.1 hk)
    intro b hb
    induction hb using AddSubgroup.closure_induction with
    | zero => simpa using .zero
    | add _ _ _ _ a b => simpa using a.add b
    | neg _ _ a => simpa using a.neg
    | mem b hb =>
      obtain ⟨n, hn, e⟩ : ∃ n : ℕ, b ∈ Set.range x ^ n ∧ w b = .single (n : ℚ) b := by
        induction hb using Submonoid.closure_induction with
        | mem b hb => obtain ⟨i, rfl⟩ := hb; exact ⟨1, by simp, by simp [hw]⟩
        | one => exact ⟨0, by simp, by simp [AddMonoidAlgebra.one_def]⟩
        | mul _ _ _ _ a b =>
          obtain ⟨m, a, a'⟩ := a
          obtain ⟨n, b, b'⟩ := b
          exact ⟨m + n, pow_add (Set.range x) m n ▸ Set.mul_mem_mul a b, by simp [a', b']⟩
      obtain ⟨c, rfl⟩ := (iterateFrobeniusEquiv A p k).surjective b
      rw [RingEquiv.symm_apply_apply]
      rw [iterateFrobeniusEquiv_def] at hn e
      have : w c = .single (n / p ^ k : ℚ) c := (bijective_iterateFrobenius _ p k).1 <| by
        rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, e, AddMonoidAlgebra.single_pow]
        congr 1; rw [nsmul_eq_mul]; push_cast; field_simp
      by_cases q : (n / p ^ k : ℚ) = 1
      · have fix : π c = c := by simp [π, this, q]
        obtain rfl : n = p ^ k := by exact_mod_cast eq_of_div_eq_one q
        rw [fix]; exact wtOne_of_pow p x k c hn
      · simpa [π, this, q] using WtOne.zero
  · have := h.ext (w.comp s) ((AddMonoidAlgebra.mapRingHom ℚ s).comp w) (fun i => by simp [hw, one (hs i)]) a
    simpa [π] using congrArg (·.coeff 1) this

variable [Algebra (ZMod p) A] (p x)

def wtOne : Submodule (ZMod p) A :=
  AddSubgroup.toZModSubmodule p { carrier := {a | WtOne p x a}, add_mem' := .add, zero_mem' := .zero, neg_mem' := .neg }

abbrev freeMeanSpace : MeanSpace p where
  V := wtOne p x
  mean v := ⟨(frobeniusEquiv A p).symm (∏ k, (v k).1), WtOne.mean _ (fun k => (v k).2) (frobeniusEquiv_symm_pow_p ..)⟩
  emb := ⟨A, _, ‹_›, ‹_›, (wtOne p x).subtype.toAddMonoidHom, Subtype.val_injective, fun _ => frobeniusEquiv_symm_pow_p ..⟩

def freeVar (i : ℕ) : freeMeanSpace p x := ⟨x i, WtOne.var i⟩

variable {p x}

theorem IsPerfPoly.univ (h : IsPerfPoly p x) (X : MeanSpace p) : Function.Bijective fun (f : freeMeanSpace p x ⟶ X) i => f.f (freeVar p x i) := by
  refine ⟨fun f g e => MeanSpace.hom_ext ?_, fun v => ?_⟩
  · rintro ⟨a, ha : WtOne p x a⟩
    induction ha with
    | var i => exact congrFun e i
    | zero => exact (map_zero f.f).trans (map_zero g.f).symm
    | add a b ha hb => exact (map_add f.f ⟨_, a⟩ ⟨_, b⟩).trans ((congrArg₂ _ ha hb).trans (map_add g.f ⟨_, a⟩ ⟨_, b⟩).symm)
    | neg a ha => exact (map_neg f.f ⟨_, a⟩).trans ((congrArg _ ha).trans (map_neg g.f ⟨_, a⟩).symm)
    | @mean v a hv e ih =>
      obtain rfl : a = (frobeniusEquiv A p).symm (∏ k, v k) := by rw [← e, frobeniusEquiv_symm_pow]
      exact (f.comm fun k => ⟨_, hv k⟩).trans ((congrArg _ (funext ih)).trans (g.comm fun k => ⟨_, hv k⟩).symm)
  · obtain ⟨R, _, _, _, ι, inj, e⟩ := X.emb
    obtain ⟨f, hf⟩ := h.lift R fun i => ι (v i)
    have ran {a} (ha : WtOne p x a) : f a ∈ ι.range := by
      induction ha with
      | var i => exact ⟨_, (hf i).symm⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ a b => rw [map_add]; exact add_mem a b
      | neg _ a => rw [map_neg]; exact neg_mem a
      | mean v _ e' ih =>
        choose u hu using ih
        exact ⟨X.mean u, pow_inj p (by rw [e, ← map_pow, e']; simp [hu])⟩
    choose g hg using fun a : freeMeanSpace p x => ran a.2
    refine ⟨⟨(AddMonoidHom.mk' g fun a b => inj (by simp [hg])).toZModLinearMap p, fun u => inj (pow_inj p ?_)⟩,
      funext fun i => inj ((hg _).trans (hf i))⟩
    show ι (g _) ^ p = ι (X.mean fun k => g (u k)) ^ p
    rw [e, hg, ← map_pow, frobeniusEquiv_symm_pow_p]; simp [hg]

variable (p A) in
structure FreeData (P : MeanSpace p) where
  y : ℕ → P
  univ : ∀ X, Function.Bijective fun (f : P ⟶ X) i => f.f (y i)
  ι : P ⟶ .ofRing p A
  sub : (ℕ → A) → A →ₐ[ZMod p] A
  sub_y : ∀ v i, sub v (ι.f (y i)) = v i
  sub_sub : ∀ (v w : ℕ → A) a, sub (fun i => sub w (v i)) a = sub w (sub v a)
  π : A →ₗ[ZMod p] P
  π_ι : ∀ a, π (ι.f a) = a
  π_sub : ∀ (g : P ⟶ P) a, π (sub (fun i => ι.f (g.f (y i))) a) = g.f (π a)

theorem IsPerfPoly.freeData (h : IsPerfPoly p x) : Nonempty (FreeData p A (freeMeanSpace p x)) := by
  obtain ⟨π, mem, fix, nat⟩ := h.exists_proj
  have ex (v : ℕ → A) : ∃ s : A →ₐ[ZMod p] A, ∀ i, s (x i) = v i := by
    obtain ⟨f, hf⟩ := h.lift A v
    exact ⟨⟨f, RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod p) A)) _)⟩, hf⟩
  choose s hs using ex
  let ι : freeMeanSpace p x ⟶ .ofRing p A := ⟨(wtOne p x).subtype, fun _ => rfl⟩
  refine ⟨freeVar p x, h.univ, ι, s, hs, fun v w => h.ext (s _).toRingHom ((s w).comp (s v)).toRingHom (by simp [hs]),
    (π.toZModLinearMap p).codRestrict (wtOne p x) mem, fun a => Subtype.ext (fix _ a.2), fun g a => Subtype.ext ?_⟩
  have e : ι ≫ MeanSpace.ofAlgHom (s fun i => ι.f (g.f (freeVar p x i))) = g ≫ ι := (h.univ _).1 (funext (hs _))
  refine (nat (s _).toRingHom (fun i => ?_) a).trans (congrArg (fun f : freeMeanSpace p x ⟶ .ofRing p A => f.f ⟨π a, mem a⟩) e)
  show WtOne p x (s _ (x i))
  rw [hs]; exact (g.f _).2

end ArtinAllFields.GammaSpaceModel.Witt
