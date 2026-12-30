import Gln.GaussianModel.FiniteCovers.Companions.RealTraces
import Gln.GaussianModel.FiniteCovers.Converse.Systems.Exponents

noncomputable section
namespace FiniteCoverTheory.Converse.Sides
open GaussianFoundations GaussianFoundations.SlidingFunctions Systems Packets Filter Join FrobeniusIntegralMatrices.Reps
open scoped ComplexConjugate

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Stage L Z} {ι : QuaternionForms.WeilReal →ₜ* Z} {w : ℕ} {φ : Z → ℂ} {p : ℂ × ℂ} {R : Rep Z}

theorem monomial_mem {i : ℕ} (le : i ≤ w) : (fun u : ℂˣ => u.1 ^ i * conj u.1 ^ (w - i)) ∈ monomials w := ⟨1, fun _ => i, by simpa⟩

theorem monomials_left {f g : ℂˣ → ℂ} (c : IsChar ⊤ f) (k : IsChar ⊤ g) (h : f + g ∈ monomials w) : f ∈ monomials w := by
  obtain ⟨d, n, le, e⟩ := h
  rw [← c.sum_pieces]
  refine multiset_sum_mem _ fun v m => (mem_of_mem_span (s := {v | IsIrr ⊤ v ∧ v ∈ monomials w}) (fun _ => And.left) (c.add k) ?_
    (by simp [c.pieces_add k, m])).2
  rw [funext e, ← Finset.sum_fn]
  refine sum_mem fun i _ => Submodule.subset_span ⟨?_, monomial_mem (le i)⟩
  simpa using! isIrr_hom (H := ⊤) (Units.coeHom ℂ ^ n i * (starRingEnd ℂ).toMonoidHom.comp (Units.coeHom ℂ) ^ (w - n i))

theorem isChar_comp {H : Subgroup Z} (o : IsOpen (H : Set Z)) (h : IsChar H φ) (j : ℂˣ →ₜ* Z) : IsChar ⊤ (φ ∘ j) := by
  obtain ⟨d, ρ, rfl⟩ := h
  have mem : ∀ u, j u ∈ H := expUnit_surjective.forall.2 <| Set.eq_univ_iff_forall.1 <|
    ((OpenSubgroup.isClopen ⟨H, o⟩).preimage (f := fun s => j (expUnit s)) (by fun_prop)).eq_univ ⟨0, by simp⟩
  exact ⟨d, ρ.comp ((j.1.codRestrict H mem).comp (Subgroup.subtype _)), char_eq (by simp) fun u => (char_of_mem ρ (mem u)).symm⟩

theorem monomials_of_doubled {j : ℂˣ →ₜ* Z} (c : IsChar ⊤ φ) (h : (⇑(scale R.a) * (doubled R + φ)) ∘ j ∈ monomials R.a) :
    (fun u => R.tr (j u)) ∈ monomials R.a := by
  have left {f g : Z → ℂ} (c : IsChar ⊤ (f ∘ j)) (k : IsChar ⊤ (g ∘ j)) (h : (⇑(scale R.a) * (f + g)) ∘ j ∈ monomials R.a) :
      (⇑(scale R.a) * f) ∘ j ∈ monomials R.a :=
    monomials_left (c.twist ((scale R.a).comp j.1)) (k.twist ((scale R.a).comp j.1)) (by rwa [mul_add] at h)
  have top {f} (c : IsChar ⊤ f) := isChar_comp isOpen_univ c j
  have each (g) : IsChar ⊤ (conjugate g (character R) ∘ j) :=
    isChar_comp R.H.isOpen (isChar_character R) ⟨.mk' (fun u => g⁻¹ * j u * g) (by simp [mul_assoc]), by change Continuous fun u => g⁻¹ * j u * g; fun_prop⟩
  have whole := (isChar_character R).induce le_top
  replace h := left (top whole) (top (whole.map conj)) (left (top (isChar_doubled R)) (top c) h)
  obtain ⟨g, ⟨m, n⟩, -⟩ := existsUnique_reps (relIndex_ne_zero R.H.1 ⊤) (one_mem _)
  classical
  rw [induce, ← Finset.add_sum_erase _ _ m] at h
  replace h := left (each g) (by convert IsChar.sum (s := (reps R.H.1 ⊤).erase g) fun g _ => each g; ext; simp only [Function.comp, Finset.sum_apply]) h
  rw [conjugate_of_mem (isChar_character R).mem_classes (by simpa using n)] at h
  simpa only [tr_eq] using! h

theorem _root_.FiniteCoverTheory.Join.WeilOn.exists_weilFunction (h : WeilOn S.E.toCover R) : ∃ F r, FrobeniusIntegralMatrices.IsWeilFunction S.T F r R.a (realTrace R) := by
  obtain ⟨Z', _, q, R, rfl, -⟩ := exists_quotient (d := 0) R 1
  obtain ⟨E, _, h⟩ := h
  obtain ⟨V, m, lie⟩ := Linear.lie Z'
  refine FrobeniusIntegralMatrices.Reps.exists_weilFunction (E := E) (eventually_frobs.2 ?_)
  filter_upwards [h, S.eventually_inClass, inertia_small S.T (q.1.continuous.tendsto' 1 1 (map_one q) m)] with p h ⟨θ, c, frob⟩ small z c' n pos
  obtain ⟨g, i⟩ := exists_conj c c'
  have e : q (_ * z) = 1 := (lie ((S.T.inertia p).map q.1.1) (Set.image_subset_iff.2 small)).le ⟨_, i, rfl⟩
  rw [map_mul, map_inv, inv_mul_eq_one] at e
  have := S.ground.large
  simpa only [weilAt_comap, map_pow, e] using h _ (frob.conj g) n pos

variable (inf : IsInfinite S.E.toCover ι) (few : ∀ K : Coords S.T.galois S.T.InClass, K.FewCharacters (ι.comp toWeil))
include inf few

theorem Occurs.radial (h : Occurs S ι w p) (e : p.1 = p.2) : ∃ n : ℕ, p.1 = n := by
  obtain ⟨u, φ, X, pair, has, m⟩ := h
  let Y (i : Option (Fin (w + 1))) : Multiset (ℂ × ℂ) := i.elim X fun n => {((n.1 : ℂ), (n.1 : ℂ))}
  have mem {p} (i) (m : p ∈ Y i) : p ∈ ∑ i, Y i := Multiset.mem_sum.2 ⟨i, by simp, m⟩
  obtain ⟨K, bound, k⟩ : ∃ K : Coords S.T.galois S.T.InClass, K.m = w ∧ K.HasCharacters (ι.comp toWeil) (∑ i, Y i) := by
    refine exists_coords (w := fun i => i.elim w fun n => 2 * n.1) (u := fun i => i.elim u fun n => cycloPow emb n.1)
      (φ := fun i => i.elim φ fun _ => 1) ?_ ?_ (fun z => Multiset.notMem_zero _ (z ▸ mem none m)) ?_ <;> rintro (_ | n)
    exacts [pair, .tate S n.1, pair.isBound le_rfl, isBound_tate n.is_le, has.eq, (hasExponents_tate inf n.1).eq]
  have le := (few K _ k).1 (mem (some 0) (by simp [Y]; rfl))
  obtain ⟨n, -, rfl⟩ := Finset.surjOn_of_injOn_of_card_le (s := .univ) (fun n : Fin (w + 1) => ((n : ℂ), (n : ℂ)))
    (fun n _ => by exact Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 (mem (some n) (by simp [Y])), rfl⟩) (by simp [Set.InjOn, Fin.ext_iff])
    (le.trans (by simp [bound])) (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 (mem none m), e⟩)
  exact ⟨n, rfl⟩

theorem Occurs.sum_eq (h : Occurs S ι w p) : p.1 + p.2 = w := by
  have ⟨_, _, _, _, has, m⟩ := h
  obtain ⟨re, n, e⟩ := has.shape p m
  obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, n = j - i := ⟨(-n).toNat, n.toNat, by simp⟩
  obtain ⟨k, real⟩ := (h.add (occurs_nat inf i j)).radial inf few (by simp [e, add_assoc])
  exact Complex.ext re (by simpa [e] using congrArg Complex.im real)

theorem Occurs.exists_nat (h : Occurs S ι w p) : ∃ i ≤ w, p = ((i : ℂ), ((w - i : ℕ) : ℂ)) := by
  classical
  let f (i : ℕ) := ((i : ℂ), ((w - i : ℕ) : ℂ))
  obtain ⟨u, φ, X, pair, has, all⟩ := exists_all (S := S) (ι := ι) (w := w) (insert p ((Finset.Iic w).image f)) <|
    (Finset.forall_mem_insert ..).2 ⟨h, Finset.forall_mem_image.2 fun i le => by
      simpa only [Nat.add_sub_cancel' (Finset.mem_Iic.1 le)] using occurs_nat inf i (w - i)⟩
  rw [Finset.forall_mem_insert, Finset.forall_mem_image] at all
  obtain ⟨K, bound, k⟩ := exists_coords (I := Unit) (X := fun _ => X) (ι := ι.comp toWeil) (fun _ => pair) (fun _ => pair.isBound le_rfl)
    (by rw [Fintype.sum_unique]; grind) fun _ => has.eq
  rw [Fintype.sum_unique] at k
  have le := (few K _ k).2 w fun q m => Occurs.sum_eq inf few ⟨_, _, _, pair, has, m⟩
  obtain ⟨i, m, rfl⟩ := Finset.surjOn_of_injOn_of_card_le (s := .Iic w) f (fun i m => by exact Multiset.mem_toFinset.2 (all.2 m))
    (by simp +contextual [Set.InjOn, f]) (le.trans (by simp [bound])) (Multiset.mem_toFinset.2 all.1)
  exact ⟨i, by simpa using m, rfl⟩

theorem IsPair.mem_monomials {u} (h : IsPair S w u φ) : (⇑(scale w) * φ) ∘ ι.comp toWeil ∈ monomials w := by
  obtain ⟨X, has⟩ := exists_exponents inf h.colour w
  choose! i le e using fun p m => Occurs.exists_nat (p := p) inf few ⟨_, _, _, h, has, m⟩
  convert multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun p m => monomial_mem (le p m))
  refine funext (expUnit_surjective.forall.2 fun s => (has.eq s).trans ?_)
  rw [Pi.multiset_sum_apply, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun p m => (congrArg (exponentialCharacter₃ · s) (e p m)).trans ?_)
  simp only [exponentialCharacter₃, Complex.exp_add, Complex.exp_nat_mul]; simp

theorem isAlgebraic (ex : S.Existence) (h : WeilOn S.E.toCover R) : R.IsAlgebraic (ι.comp toWeil) := by
  obtain ⟨F, r, f⟩ := h.exists_weilFunction
  obtain ⟨χ, mot, agree⟩ := f.exists_motives ex emb
  obtain ⟨u, ψ, rest, pair⟩ := exists_pair S (w := R.a) (isChar_doubled R) (doubled_periodic R) mot <|
    eventually_frobs.2 <| agree.mono fun p h z c => (coe_realTrace R z).symm.trans (by simpa using h z c 1 one_pos)
  refine (isAlgebraic_iff R).2 fun g => ?_
  let j : ℂˣ →ₜ* Z := ⟨.mk' (fun u => g * ι (toWeil u) * g⁻¹) (by simp), (IsTopologicalGroup.continuous_conj g).comp (ι.comp toWeil).continuous⟩
  refine monomials_of_doubled (j := j) (isChar_of_mem rest) ?_
  have cls := ((isChar_of_mem pair.colour).twist (scale R.a)).mem_classes.2 g⁻¹ trivial
  have mem := pair.mem_monomials inf few
  generalize ⇑(scale R.a) * (doubled R + ψ) = f at cls mem
  rwa [show f ∘ j = f ∘ ι.comp toWeil from funext fun u => (cls _).symm.trans (congrArg f (inv_mul_cancel_left ..))]

end FiniteCoverTheory.Converse.Sides
