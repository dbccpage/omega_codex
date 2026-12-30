import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonStep.Division
set_option maxSynthPendingDepth 3
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.NewtonStepAlgebra
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing Filter Topology
open ArtinAllFieldsProofs.NewtonLifting (MIn MatrixCongruent)
open ArtinAllFields.Gal.Framed (IsLocallyConstantOfLevel Sm₂)
variable {n : ℕ} {R : Type} [CommRing R] {I J : Ideal R} {a b : Mat n R}

abbrev rd (I : Ideal R) : Mat n R →+* Mat n (R ⧸ I) := (Ideal.Quotient.mk I).mapMatrix

theorem reduce_eq_iff_matrixCongruent : rd I a = rd I b ↔ MatrixCongruent I a b := Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => Ideal.Quotient.eq)
theorem reduce_eq_zero_iff_entries_mem : rd I a = 0 ↔ MIn I a := Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => Ideal.Quotient.eq_zero_iff_mem)
theorem mcong_iff : MatrixCongruent I a b ↔ MIn I (a - b) := Iff.rfl
theorem MIn.mono (h : MIn I a) (le : I ≤ J) : MIn J a := fun i k => le (h i k)
theorem MIn.add (h : MIn I a) (h' : MIn I b) : MIn I (a + b) := fun i k => I.add_mem (h i k) (h' i k)
theorem MIn.sub (h : MIn I a) (h' : MIn I b) : MIn I (a - b) := fun i k => I.sub_mem (h i k) (h' i k)
theorem MIn.neg (h : MIn I a) : MIn I (-a) := fun i k => I.neg_mem (h i k)
theorem MIn.smul (h : MIn I a) (c : R) : MIn I (c • a) := fun i k => I.mul_mem_left c (h i k)
theorem MIn.mul_left (h : MIn I a) (c : Mat n R) : MIn I (c * a) := reduce_eq_zero_iff_entries_mem.1 (by rw [map_mul, reduce_eq_zero_iff_entries_mem.2 h, mul_zero])
theorem MIn.mul_right (h : MIn I a) (c : Mat n R) : MIn I (a * c) := reduce_eq_zero_iff_entries_mem.1 (by rw [map_mul, reduce_eq_zero_iff_entries_mem.2 h, zero_mul])
theorem MIn.sum {ι : Type} {s : Finset ι} {f : ι → Mat n R} (h : ∀ x ∈ s, MIn I (f x)) : MIn I (∑ x ∈ s, f x) :=
  reduce_eq_zero_iff_entries_mem.1 (by rw [map_sum]; exact Finset.sum_eq_zero fun x hx => reduce_eq_zero_iff_entries_mem.2 (h x hx))
theorem MIn.smul_mem {c : R} (hc : c ∈ I) (a : Mat n R) : MIn I (c • a) := fun i k => I.mul_mem_right (a i k) hc
theorem MIn.smul_span {c : R} (h : MIn J a) : MIn (Ideal.span {c} * J) (c • a) :=
  fun i k => Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c) (h i k)

theorem MCong.det (h : MatrixCongruent I a b) : a.det - b.det ∈ I := Ideal.Quotient.eq.1 <| by
  rw [RingHom.map_det, RingHom.map_det]; exact congrArg Matrix.det (reduce_eq_iff_matrixCongruent.2 h)

theorem MCong.trace (h : MatrixCongruent I a b) : a.trace - b.trace ∈ I := by
  rw [← Matrix.trace_sub]; exact Ideal.sum_mem _ fun i _ => h i i

theorem det_one_add_sq {S : Type} [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι] {W : Ideal S} (sq : ∀ x ∈ W, ∀ y ∈ W, x * y = 0)
    {N : Matrix ι ι S} (hN : ∀ i k, N i k ∈ W) : (1 + N).det = 1 + N.trace := by
  rw [Matrix.det_apply, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.trace, Matrix.diag]
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, add_mul, one_mul, mul_add, mul_one,
        sq _ (hN i i) _ (W.sum_mem fun k _ => hN k k)]
      abel
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra h
      exact hσ (Equiv.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    have off : ∀ x, σ x ≠ x → (1 + N) (σ x) x ∈ W := fun x hx => by simpa [Matrix.one_apply_ne hx] using hN (σ x) x
    rw [← Finset.mul_prod_erase Finset.univ (fun x => (1 + N) (σ x) x) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun x => (1 + N) (σ x) x) (Finset.mem_erase.2 ⟨hi, Finset.mem_univ (σ i)⟩),
      ← mul_assoc, sq _ (off i hi) _ (off (σ i) fun h => hi (σ.injective h)), zero_mul, smul_zero]

theorem det_one_add_mem {c : R} {b𝔟 : Ideal R} {M : Mat n R} (hM : MIn b𝔟 M) :
    (1 + c • M).det - (1 + c * M.trace) ∈ Ideal.span {c ^ 2} * b𝔟 := by
  let Q := Ideal.span {c ^ 2} * b𝔟
  let q := Ideal.Quotient.mk Q
  have h := det_one_add_sq (W := (Ideal.span {c} * b𝔟).map q) (N := rd Q (c • M)) ?_
    fun i k => Ideal.mem_map_of_mem q (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c) (hM i k))
  · refine Ideal.Quotient.eq.1 ?_
    rw [RingHom.map_det, map_add (Ideal.Quotient.mk Q).mapMatrix, map_one (Ideal.Quotient.mk Q).mapMatrix, h]
    simp [Matrix.trace, map_sum, Finset.mul_sum]
    rfl
  · intro x hx y hy
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).1 hx
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).1 hy
    obtain ⟨x', hx', rfl⟩ := Ideal.mem_span_singleton_mul.1 ‹x ∈ Ideal.span {c} * b𝔟›
    obtain ⟨y', hy', rfl⟩ := Ideal.mem_span_singleton_mul.1 ‹y ∈ Ideal.span {c} * b𝔟›
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, show c * x' * (c * y') = c ^ 2 * (x' * y') by ring]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (b𝔟.mul_mem_left x' hy')

def IsEntrywiseAdicContinuous [IsLocalRing R] {T : Type} [TopologicalSpace T] (x : T → Mat n R) : Prop :=
  ∀ (k : ℕ) (t : T), ∀ᶠ t' in 𝓝 t, MIn (maximalIdeal R ^ k) (x t' - x t)

theorem smul_top_iff : MIn I a ↔ a ∈ I • (⊤ : Submodule R (Mat n R)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Matrix.matrix_eq_sum_single a]
    refine sum_mem fun i _ => sum_mem fun k _ => ?_
    rw [← mul_one (a i k), ← smul_eq_mul, ← Matrix.smul_single]
    exact Submodule.smul_mem_smul (h i k) trivial
  · exact Submodule.smul_induction_on h (fun r hr x _ => MIn.smul_mem hr x) fun x y hx hy => MIn.add hx hy

variable [CA.IsCNL R]

theorem isCont_iff_isEntrywiseAdicContinuous {T : Type} [TopologicalSpace T] {x : T → Mat n R} : IsCont R x ↔ IsEntrywiseAdicContinuous x := by
  constructor
  · rintro ⟨N, -, -, h⟩ k t
    refine (h k t).mono fun t' ht => smul_top_iff.2 ?_
    rw [jac] at ht
    exact Submodule.smul_mono le_rfl le_top ht
  · exact fun h => ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun k t => (h k t).mono fun t' ht => by
      rw [jac]; exact smul_top_iff.1 ht⟩

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem exists_uniform {α : Type} {f : F.G → α} (h : ∀ t, ∀ᶠ t' in 𝓝 t, f t' = f t) :
    ∃ U : OpenNormalSubgroup (𝔾 p), ∀ a u : F.G, (u : 𝔾 p) ∈ U → f (a * u) = f a := by
  have ex : ∀ t : F.G, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ u : F.G, (u : 𝔾 p) ∈ U → f (t * u) = f t := by
    intro t
    have h1 : ∀ᶠ u in 𝓝 (1 : F.G), f (t * u) = f t := ((continuous_const_mul t).tendsto' 1 t (mul_one t)).eventually (h t)
    obtain ⟨V, hV, s⟩ := (mem_nhds_subtype _ _ _).1 h1
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
    exact ⟨U, fun u hu => s (interior_subset (s := V) (hU hu))⟩
  choose U hU using ex
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover (fun t : F.G => {g | ((t⁻¹ * g : F.G) : 𝔾 p) ∈ U t})
    fun t _ => ((U t).isOpen.preimage (by fun_prop)).mem_nhds (by simp [one_mem])
  obtain ⟨V, hV⟩ : ∃ V : OpenNormalSubgroup (𝔾 p), ∀ t ∈ s, ∀ g ∈ V, g ∈ U t := by
    clear hs
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨default, by simp⟩
    | insert i r _ ih =>
      obtain ⟨V, hV⟩ := ih
      exact ⟨V ⊓ U i, fun t ht g hg => by rcases Finset.mem_insert.1 ht with rfl | ht; exacts [hg.2, hV t ht g hg.1]⟩
  refine ⟨V, fun a u hu => ?_⟩
  obtain ⟨t, ht, ha⟩ := Set.mem_iUnion₂.1 (hs.2 (Set.mem_univ a))
  have hu' : (u : 𝔾 p) ∈ U t := hV t ht _ hu
  have e := hU t (t⁻¹ * a * u) (by simpa using mul_mem ha hu')
  have e' := hU t (t⁻¹ * a) ha
  rw [mul_assoc, mul_inv_cancel_left] at e
  rw [mul_inv_cancel_left] at e'
  exact e.trans e'.symm

theorem sm_reduction_of_continuous {x : F.G → Mat n R} (hx : IsEntrywiseAdicContinuous x) {T : Set (Place p)} (hi : ∀ a, ∀ u ∈ inertiaOff F.G T, MatrixCongruent I (x (a * u)) (x a))
    (k : ℕ) : IsLocallyConstantOfLevel T fun g => rd (I ⊔ maximalIdeal R ^ k) (x g) := by
  obtain ⟨U, hU⟩ := exists_uniform (f := fun g => rd (I ⊔ maximalIdeal R ^ k) (x g))
    fun t => (hx k t).mono fun t' ht => reduce_eq_iff_matrixCongruent.2 (MIn.mono ht le_sup_right)
  exact ⟨U, fun u hu a => hu.elim (hU a u) fun hu => reduce_eq_iff_matrixCongruent.2 (MIn.mono (hi a u hu) le_sup_left)⟩

theorem sm₂_of {α β : Type} {T : Set (Place p)} {h' : F.G → F.G → α} {f : F.G → F.G → β} (h : Sm₂ T h')
    (d : ∀ a b a' b', h' a b = h' a' b' → f a b = f a' b') : Sm₂ T f :=
  ⟨h.1.imp fun _ h u hu a => funext fun b => d _ _ _ _ (congrFun (h u hu a) b),
    h.2.imp fun _ h u hu b => funext fun a => d _ _ _ _ (congrFun (h u hu b) a)⟩

end ArtinAllFieldsProofs.NewtonStepAlgebra
