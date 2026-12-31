import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.AdeleComponents

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)


variable {k K R R' : Type} [Field k] [Field K] [Algebra k K] [CommRing R] [CommRing R'] [TopologicalSpace R']
structure IsCyclicCompletion (σ : Gal(K/k)) (b : k →+* R) (a : K →+* R') (l : R →+* R') (s : R' →+* R') : Prop where
  cs : Continuous s
  sa : ∀ y, s (a y) = a (σ y)
  sl : ∀ c, s (l c) = l c
  lb : ∀ x, l (b x) = a (algebraMap k K x)
  inj : Function.Injective l
  cl : IsClosed (Set.range l)
  den : ∀ P : AddSubgroup R', IsClosed (P : Set R') → (∀ c y, l c * a y ∈ P) → ∀ x, x ∈ P
def Tr (s : R' →+* R') (r : ℕ) : R' →+ R' := ∑ i ∈ Finset.range r, (s ^ i : R' →+* R').toAddMonoidHom
omit [TopologicalSpace R'] in
theorem Tr_apply (s : R' →+* R') (r : ℕ) (x) : Tr s r x = ∑ i ∈ Finset.range r, (s ^ i) x := by
  simp [Tr]
theorem ringHom_pow_succ_apply {A : Type} [CommRing A] (s : A →+* A) (i : ℕ) (x) : (s ^ (i + 1)) x = s ((s ^ i) x) := by rw [pow_succ']; rfl
theorem semiconj_ringHom_pow_apply {A B : Type} [CommRing A] [CommRing B] {s : A →+* A} {t : B →+* B} (p : A → B) (h : ∀ x, p (s x) = t (p x)) (i : ℕ) (x) :
    p ((s ^ i) x) = (t ^ i) (p x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [ringHom_pow_succ_apply, ringHom_pow_succ_apply, h, ih]
theorem gal_pow (σ : Gal(K/k)) (i : ℕ) (y : K) : ((σ : K →+* K) ^ i) y = (σ ^ i) y := by
  induction i with
  | zero => rfl
  | succ i ih => rw [ringHom_pow_succ_apply, ih, pow_succ']; rfl

variable [FiniteDimensional k K] [IsGalois k K] {σ : Gal(K/k)} (g : ∀ ρ, ρ ∈ Subgroup.zpowers σ)
include g
theorem ord_eq : orderOf σ = finrank k K := by rw [orderOf_eq_card_of_forall_mem_zpowers g, IsGalois.card_aut_eq_finrank]
theorem tr_sum (y : K) : ∑ i ∈ Finset.range (finrank k K), (σ ^ i) y = algebraMap k K (Algebra.trace k K y) := by
  rw [trace_eq_sum_automorphisms, ← IsCyclic.image_range_orderOf g, Finset.sum_image, ord_eq g]
  simpa using pow_injOn_Iio_orderOf
theorem gen_ne {θ : K} (h : Algebra.adjoin k {θ} = ⊤) (j : ℕ) (h0 : 0 < j) (h1 : j < finrank k K) : θ - (σ ^ j) θ ≠ 0 := fun e => by
  refine pow_ne_one_of_lt_orderOf h0.ne' (ord_eq g ▸ h1) (AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top h ?_))
  rintro _ rfl
  exact (sub_eq_zero.1 e).symm

variable [IsTopologicalRing R'] [T2Space R'] {b : k →+* R} {a : K →+* R'} {l : R →+* R'} {s : R' →+* R'} (S : IsCyclicCompletion σ b a l s)
include S
omit g
theorem IsCyclicCompletion.pa (i : ℕ) (y) : (s ^ i) (a y) = a ((σ ^ i) y) := by
  rw [← gal_pow, semiconj_ringHom_pow_apply a (fun x => (S.sa x).symm)]
theorem IsCyclicCompletion.pl (i : ℕ) (c) : (s ^ i) (l c) = l c := by
  induction i with
  | zero => rfl
  | succ i ih => rw [ringHom_pow_succ_apply, ih, S.sl]
theorem IsCyclicCompletion.pc (i : ℕ) : Continuous (s ^ i : R' →+* R') := by rw [RingHom.coe_pow]; exact S.cs.iterate i
theorem IsCyclicCompletion.tc (r : ℕ) : Continuous (Tr s r) := by
  rw [funext (Tr_apply s r)]; exact continuous_finsetSum _ fun i _ => S.pc i
theorem IsCyclicCompletion.ext (f f' : R' →+ R') (h : Continuous f) (h' : Continuous f') (e : ∀ c y, f (l c * a y) = f' (l c * a y)) (x) : f x = f' x :=
  S.den (f.eqLocus f') (isClosed_eq h h') e x
theorem IsCyclicCompletion.tl (r : ℕ) (c x) : Tr s r (l c * x) = l c * Tr s r x := by
  simp only [Tr_apply, map_mul, S.pl, Finset.mul_sum]
theorem IsCyclicCompletion.move {Q Q' : Type} [CommRing Q] [CommRing Q'] [TopologicalSpace Q'] (p : R →+* Q) (p' : R' →+* Q') (l' : Q →+* Q') (s' : Q' →+* Q')
    (c : Continuous p') (o : Function.Surjective p) (o' : Function.Surjective p') (hl : ∀ x, p' (l x) = l' (p x)) (hs : ∀ x, p' (s x) = s' (p' x))
    (cs : Continuous s') (inj : Function.Injective l') (cl : IsClosed (Set.range l')) : IsCyclicCompletion σ (p.comp b) (p'.comp a) l' s' where
  cs := cs
  sa y := by simp only [RingHom.comp_apply, ← hs, S.sa]
  sl x := by obtain ⟨x, rfl⟩ := o x; rw [← hl, ← hs, S.sl]
  lb x := by simp only [RingHom.comp_apply, ← hl, S.lb]
  inj := inj
  cl := cl
  den P hP h x := by
    obtain ⟨x, rfl⟩ := o' x
    exact S.den (P.comap p'.toAddMonoidHom) (hP.preimage c) (fun t y => by simpa [hl] using h (p t) y) x
include g
theorem IsCyclicCompletion.pow : s ^ finrank k K = 1 := RingHom.ext <| S.ext (s ^ finrank k K : R' →+* R').toAddMonoidHom (.id _) (S.pc _) continuous_id fun c y => by
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul, S.pl, S.pa, ← ord_eq g, pow_orderOf_eq_one]; rfl
theorem IsCyclicCompletion.ta (y) : Tr s (finrank k K) (a y) = l (b (Algebra.trace k K y)) := by
  simp only [Tr_apply, S.pa, ← map_sum, tr_sum g, S.lb]
theorem IsCyclicCompletion.tr (x) : ∃ c, l c = Tr s (finrank k K) x :=
  S.den (l.toAddMonoidHom.range.comap (Tr s (finrank k K))) (S.cl.preimage (S.tc _)) (fun c y => ⟨c * b (Algebra.trace k K y), by
    rw [S.tl, S.ta g, ← map_mul]; rfl⟩) x
theorem IsCyclicCompletion.fix [CharZero k] (x) : s x = x ↔ x ∈ l.range := by
  refine ⟨fun h => ?_, by rintro ⟨c, rfl⟩; exact S.sl c⟩
  obtain ⟨c, hc⟩ := S.tr g x
  have : ∀ i : ℕ, (s ^ i) x = x := fun i => by rw [RingHom.coe_pow]; exact Function.iterate_fixed h i
  simp only [Tr_apply, this, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hc
  have n : (finrank k K : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  refine ⟨b (finrank k K : k)⁻¹ * c, ?_⟩
  rw [map_mul, hc, ← mul_assoc, ← map_natCast (l.comp b), RingHom.comp_apply, ← map_mul, ← map_mul, inv_mul_cancel₀ n, map_one, map_one, one_mul]
theorem IsCyclicCompletion.sum {ι : Type} [Fintype ι] (e : Module.Basis ι k K) (x) : x = ∑ i, Tr s (finrank k K) (x * a (e.traceDual i)) * a (e i) := by
  have := S.ext (.id _) (∑ i, (AddMonoidHom.mulRight (a (e i))).comp ((Tr s (finrank k K)).comp (AddMonoidHom.mulRight (a (e.traceDual i)))))
    continuous_id ?_ (fun c y => ?_) x
  · simpa [AddMonoidHom.finsetSum_apply] using this
  · rw [funext (AddMonoidHom.finsetSum_apply _ _)]
    exact continuous_finsetSum _ fun i _ => ((S.tc _).comp (continuous_mul_const _)).mul continuous_const
  · simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply, AddMonoidHom.id_apply, mul_assoc, S.tl, ← map_mul,
      S.ta g, S.lb, ← Finset.mul_sum, ← map_sum, ← Algebra.smul_def]
    congr 2
    conv_lhs => rw [← e.traceDual.traceDual.sum_repr y]
    simp only [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply]
    simp only [Module.Basis.traceDual_traceDual]
theorem IsCyclicCompletion.bas {ι : Type} [Fintype ι] (e : Module.Basis ι k K) (x) : ∃! c : ι → R, x = ∑ i, l (c i) * a (e i) := by
  choose c hc using fun i => S.tr g (x * a (e.traceDual i))
  refine ⟨c, by simpa only [hc] using S.sum g e x, fun c' h => funext fun i => S.inj ?_⟩
  rw [hc, h, Finset.sum_mul, map_sum]
  simp only [mul_assoc, S.tl, ← map_mul a, S.ta g, Module.Basis.trace_mul_traceDual]
  rw [Finset.sum_eq_single i (fun j _ n => by simp [n]) (by simp)]; simp
theorem IsCyclicCompletion.cyc [CharZero k] [IsArtinianRing R'] {θ : K} (h : Algebra.adjoin k {θ} = ⊤) (m : ℕ) : Cyc s m (finrank k K) := by
  have f := IsArtinianRing.setOfPred_isMaximal_finite R'
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine ⟨Module.finrank_pos, S.pow g, Set.ncard {I : Ideal R' | I.IsMaximal}, a θ, (f.cast_ncard_eq).ge, ?_, fun j h0 h1 => ?_⟩
  · rw [← map_natCast a]; exact (Ne.isUnit (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))).map a
  · rw [S.pa, ← map_sub]; exact (gen_ne g h j h0 h1).isUnit.map a

end GeneralLinearForms.TwistedTrace
