import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.MarriageTheorem
import Gln.GaussianModel.Cohomology.Field.Saturated
import Gln.GaussianModel.Cohomology.Rank.Defs

noncomputable section
namespace GaussianCohomology.Family.Smooth
open Filter GaussianFoundations GaussianFoundations.Laurent Finset
open RamanujanBound (IsHard)
variable {R U V W N N' I J ι κ μ : Type} [OpField R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] {S : Set Site}

variable (R S) in
abbrev Far : Type := lying R Sᶜ

theorem eventually_commute (x : R) : ∀ᶠ S in Site.large, ∀ a : Far R S, Commute x a :=
  let ⟨_, c, l⟩ := exists_lies x; (Site.eventually_subset c).mono fun S h a => Apart.commute ⟨S, l.mono h, a.2⟩

variable (R V) in
def HasCountableDualBasis : Prop := ∃ (b : ℕ → V) (φ : V →ₗ[R] ℕ →₀ R), ∀ v, Finsupp.linearCombination R b (φ v) = v

theorem countableDualBasis_iff : HasCountableDualBasis R V ↔ Module.Projective R V ∧ ∃ s : Set V, s.Countable ∧ Submodule.span R s = ⊤ := by
  refine ⟨fun ⟨b, φ, h⟩ => ⟨.of_split φ (Finsupp.linearCombination R b) (LinearMap.ext h), _, Set.countable_range b, ?_⟩, fun ⟨_, s, c, h⟩ => ?_⟩
  · rw [← Finsupp.range_linearCombination]; exact eq_top_iff.2 fun v _ => ⟨_, h v⟩
  obtain ⟨b, l⟩ := Set.countable_iff_exists_subset_range.1 c
  obtain ⟨φ, e⟩ := (Finsupp.linearCombination R b).exists_rightInverse_of_surjective (by
    rw [Finsupp.range_linearCombination]; exact top_unique (h ▸ Submodule.span_mono l))
  exact ⟨b, φ, fun v => congr($e v)⟩

variable (R V) in
theorem countableDualBasis [f : Module.Finite R V] [Module.Projective R V] : HasCountableDualBasis R V := let ⟨s, h⟩ := f.1; countableDualBasis_iff.2 ⟨‹_›, _, s.countable_toSet, h⟩

open Classical in
variable (V) in
def spect : R →+ V →ₗ[R] V :=
  if h : HasCountableDualBasis R V then .mk' (fun a => Finsupp.linearCombination R (a • h.choose) ∘ₗ h.choose_spec.choose) fun _ _ => by
    ext; simp [Finsupp.linearCombination_apply, add_smul]
  else 0

theorem HasCountableDualBasis.exists (h : HasCountableDualBasis R V) : ∃ (b : ℕ → V) (φ : V →ₗ[R] ℕ →₀ R), (∀ v, ∑ i ∈ (φ v).support, φ v i • b i = v) ∧
    ∀ (a : R) v, spect V a v = ∑ i ∈ (φ v).support, φ v i • a • b i := ⟨_, _, h.choose_spec.choose_spec, fun _ _ => by simp only [spect, h, dite_true]; rfl⟩

theorem HasCountableDualBasis.one (h : HasCountableDualBasis R V) (v : V) : spect V (1 : R) v = v := by obtain ⟨b, φ, h, e⟩ := h.exists; simp [e, h]

theorem HasCountableDualBasis.functional (h : HasCountableDualBasis R V) (ψ : V →ₗ[R] R) : ∀ᶠ S in Site.large, ∀ (a : Far R S) v, ψ (spect V a.1 v) = ψ v * a := by
  obtain ⟨b, φ, h, e⟩ := h.exists
  filter_upwards [eventually_countable_forall.2 fun i => eventually_commute (ψ (b i))] with S c a v
  conv_rhs => rw [← h v]
  simp [e, sum_mul, mul_assoc, (c _ a).eq]

theorem HasCountableDualBasis.vector (h : HasCountableDualBasis R V) (v : V) : ∀ᶠ S in Site.large, ∀ a : Far R S, spect V a.1 v = a.1 • v := by
  obtain ⟨b, φ, h, e⟩ := h.exists
  filter_upwards [eventually_countable_forall.2 fun i => eventually_commute (φ v i)] with S c a
  conv_rhs => rw [← h v]
  simp [e, smul_sum, smul_smul, (c _ a).eq]

variable (S) in
def Fixed (f : V →ₗ[R] W) : Prop := ∀ (a : Far R S) v, f (spect V a.1 v) = spect W a.1 (f v)

theorem eventually_fixed (f : V →ₗ[R] W) (h : HasCountableDualBasis R V) (k : HasCountableDualBasis R W) : ∀ᶠ S in Site.large, Fixed S f := by
  obtain ⟨b, φ, h, e⟩ := h.exists
  filter_upwards [eventually_countable_forall.2 fun i => k.vector (f (b i))] with S c a v
  conv_rhs => rw [← h v]
  simp [e, c]

variable (R V S) in
def Acts : Prop := ∀ (a b : Far R S) v, spect V b.1 (spect V a.1 v) = spect V (a.1 * b.1) v

theorem HasCountableDualBasis.acts (h : HasCountableDualBasis R V) : ∀ᶠ S in Site.large, Acts R V S := by
  obtain ⟨b, φ, -, e⟩ := h.exists
  filter_upwards [eventually_countable_forall.2 fun i => h.vector (b i)] with S c a a' v
  simp [e _ v, c, mul_smul]

def comb [Fintype ι] : Matrix ι κ (Far R S) →+ (ι → V) →+ κ → V :=
  .mk' (fun A => .mk' (fun v t => ∑ s, spect V (A s t).1 (v s)) fun _ _ => by ext; simp [sum_add_distrib]) fun _ _ => by ext; simp [sum_add_distrib]

theorem comb_apply [Fintype ι] (A : Matrix ι κ (Far R S)) (v : ι → V) (t) : comb A v t = ∑ s, spect V (A s t).1 (v s) := rfl

theorem Fixed.comb [Fintype ι] {f : V →ₗ[R] W} (h : Fixed S f) (A : Matrix ι κ (Far R S)) (v t) : f (comb A v t) = comb A (f ∘ v) t := by
  simp [comb_apply, h _ _]

theorem Acts.comb [Fintype ι] [Fintype κ] (h : Acts R V S) (A : Matrix ι κ (Far R S)) (B : Matrix κ μ (Far R S)) (v : ι → V) :
    comb B (comb A v) = comb (A * B) v := by
  ext; simpa [comb_apply, h _ _ _, Matrix.mul_apply] using sum_comm

theorem HasCountableDualBasis.comb_one [Fintype ι] [DecidableEq ι] (h : HasCountableDualBasis R V) (v : ι → V) : comb (1 : Matrix ι ι (Far R S)) v = v := by
  ext t; rw [comb_apply, sum_eq_single t] <;> simp +contextual [h.one]

theorem regular_far (c : S.Countable) : RegularRing (Far R S) := ⟨fun x => by
  obtain ⟨y, e⟩ := OpField.regular x.1
  obtain ⟨g, f, l⟩ := Lies.exists_copy x.2 c (Nominal.lies y)
  exact ⟨⟨_, l⟩, Subtype.ext (by simpa [f] using congr(g • $e))⟩⟩

theorem eventually_countable : ∀ᶠ S in Site.large, S.Countable := ⟨∅, Set.countable_empty, fun _ _ => id⟩

theorem exists_projector [Fintype ι] [Fintype κ] (c : S.Countable) (h : HasCountableDualBasis R V) (a : Acts R V S) {A : Matrix ι κ (Far R S)} {v : ι → V} (z : comb A v = 0) :
    ∃ P : Matrix ι ι (Far R S), comb P v = v ∧ P * A = 0 := by
  classical
  have := regular_far (R := R) c
  obtain ⟨B, e⟩ := exists_quasi_matrix A
  exact ⟨1 - A * B, by simp [← a.comb, z, h.comb_one], by simp [Matrix.sub_mul, e]⟩

theorem place [Finite J] [Module.Finite R W] [Module.Projective R W] (f : J → Module.End R W) : ∃ (n : ℕ) (u : Fin (n + 1) → W) (d : Fin (n + 1) → W →ₗ[R] R),
    (∀ w, ∑ l, d l w • u l = w) ∧ ∀ j l, f j (u l) = d 0 (f j (u 0)) • u l ∧ ∀ w, d l (f j w) = d l w * d 0 (f j (u 0)) := by
  obtain ⟨n, b, φ, h⟩ : ∃ (n : ℕ) (b : Fin (n + 1) → W) (φ : Fin (n + 1) → W →ₗ[R] R), ∀ v, ∑ i, φ i v • b i = v := by
    obtain ⟨n, f, g, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R W
    refine ⟨n, Fin.cons 0 fun i => f (Pi.single i 1), Fin.cons 0 fun i => .proj i ∘ₗ g, fun v => .trans ?_ congr($h v)⟩
    simp [Fin.sum_univ_succ, ← map_smul, ← map_sum, ← Pi.single_smul, univ_sum_single]
  obtain ⟨e, -, mul, one, c⟩ := FormsAsCovers.Hall.Glue.exists_fresh_units Set.countable_empty (Fin (n + 1)) fun x : J × _ × _ => φ x.2.1 (f x.1 (b x.2.2))
  replace c k l j i m : e k l * φ i (f j (b m)) = φ i (f j (b m)) * e k l := (c k l (j, i, m)).symm
  obtain ⟨d, hd⟩ : ∃ d : Fin (n + 1) → W →ₗ[R] R, ∀ l w, d l w = ∑ i, φ i w * e l i := ⟨fun l => ∑ i, (φ i).smulRight (e l i), by simp⟩
  refine ⟨n, fun l => ∑ i, e i l • b i, d, fun w => ?_, fun j l => ?_⟩
  · simp only [hd, smul_sum, smul_smul, sum_mul, mul_assoc, mul]
    rw [sum_comm]; simp [← sum_smul, ← mul_sum, one, h]
  have op : d 0 (f j (∑ i, e i 0 • b i)) = ∑ i, ∑ m, φ m (f j (b i)) * e i m := by
    simp only [map_sum, map_smul]; simp only [hd, smul_eq_mul, mul_sum, ← mul_assoc, c]; simp [mul_assoc, mul]
  rw [op]; refine ⟨?_, fun w => ?_⟩
  · simp only [smul_sum, smul_smul, sum_mul, mul_assoc, mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, sum_smul, map_sum, map_smul]
    rw [sum_comm]; simp only [← c, mul_smul, ← smul_sum, h]
  · conv_lhs => rw [← h w]
    simp only [map_sum, map_smul]; simp only [hd, sum_mul, mul_assoc, smul_eq_mul]
    refine sum_congr rfl fun i _ => congrArg _ ?_
    simp only [mul_sum, ← mul_assoc, c]; simp [mul_assoc, mul]

variable [IsHard (lin R)] [Saturated R]

theorem exists_section_op [Finite J] (c : S.Countable) {α β : J → R} {p q : R} (idem : q * q = q) (pq : p * q = p) (qβ : ∀ j, Commute q (β j))
    (hom : ∀ j, α j * p = p * β j) (l : Filter I) [l.NeBot] (s : I → R → R) (add : ∀ x y, ∀ᶠ i in l, s i (x + y) = s i x + s i y)
    (far : ∀ (a : Far R S) x, ∀ᶠ i in l, s i (x * a) = s i x * a) (arrow : ∀ j x, ∀ᶠ i in l, s i (x * β j) = s i x * α j)
    (sec : ∀ x, ∀ᶠ i in l, s i x * p = x * q) : ∃ ψ, (∀ j, β j * ψ = ψ * α j) ∧ ψ * p = q := by
  let σ : R →+ Germ l R := .mk' (fun x => (↑(s · x) : Germ l R)) fun x y => Germ.coe_eq.2 (add x y)
  let C : R →+* Germ l R := (Germ.coeRingHom l).comp (Pi.constRingHom I R)
  let B : Subring (R × R) := {
    carrier := {b | ∀ x, σ (x * b.2) = σ x * C b.1}
    zero_mem' := by simp
    one_mem' := by simp
    neg_mem' := by simp
    add_mem' h k x := by simp [mul_add, h x, k x]
    mul_mem' h k x := by simp [← mul_assoc, h x, k _] }
  have near {ε} (pos : 0 < ε) := FormsAsCovers.Hall.marriage (α := (RingHom.fst R R).comp B.subtype) (β := (RingHom.snd R R).comp B.subtype) c
    (fun a h => ⟨⟨(a, a), fun x => Germ.coe_eq.2 (far ⟨a, h⟩ x)⟩, rfl, rfl⟩) (fun j => ⟨(α j, β j), fun x => Germ.coe_eq.2 (arrow j x)⟩)
    (fun _ : Unit => p) (fun _ => q) (fun _ => ‖q‖) (by
      rintro - p' q' ⟨ι, κ, _, _, a, b, k, v, h₁, h₂, h₃⟩
      have z : σ q' * C p' = 0 := by
        have e i : σ q' * C (a i).1.1 = ∑ j, σ (v j) * C (b j i).1.1 :=
          ((a i).2 q').symm.trans ((congrArg σ (h₃ i)).trans ((map_sum ..).trans (sum_congr rfl fun j _ => (b j i).2 _)))
        simp only [RingHom.comp_apply, Subring.subtype_apply, RingHom.coe_fst] at h₁ h₂
        simp only [h₁, map_sum, map_mul, mul_sum, ← mul_assoc, e, sum_mul]
        rw [sum_comm]; simp only [mul_assoc, ← mul_sum, ← map_mul, ← map_sum, h₂]; simp
      obtain ⟨i, z, e⟩ := ((Germ.coe_eq.1 z).and (sec q')).exists
      replace z : s i q' * p' = 0 := z
      refine (congrArg norm (show q = s i q' * (p - p') + (q - q') * q by simp [mul_sub, sub_mul, z, e, idem])).trans_le ?_
      exact norm_add_le_of_le (rank_mul_le_right ..) (rank_mul_le_left ..)) pos
  obtain ⟨x, -, h⟩ := Saturated.exists_solution (V := Unit) (S := fun _ => .univ)
    (t := fun (j : Option J) x => j.elim (q * x () * p) fun j => x () * α j - β j * x ()) (by rintro (_ | j) <;> dsimp <;> is_term)
    (a := (·.elim ‖q‖ 0)) (b := (·.elim 1 0)) fun _ ε pos => by
      obtain ⟨ψ, h, k⟩ := near pos
      refine ⟨fun _ => ψ, fun _ => Nominal.lies _, ?_⟩
      rintro (_ | j) - <;> dsimp
      exacts [⟨by linarith [k ()], by linarith [rank_le_one (q * ψ * p)]⟩, ⟨by linarith [norm_nonneg (ψ * α j - β j * ψ)], by simpa using h j⟩]
  generalize x () = ψ at h
  have comm j : β j * (q * ψ) = q * ψ * α j := by
    rw [← mul_assoc, ← (qβ j).eq, mul_assoc, mul_assoc, sub_eq_zero.1 (norm_le_zero_iff.1 (h (some j)).2)]
  have le : ‖q‖ ≤ ‖q * ψ * p‖ := (h none).1
  have gβ j : Commute (β j) (q * ψ * p) := by rw [Commute, SemiconjBy, ← mul_assoc, comm, mul_assoc _ (α j), hom, ← mul_assoc]
  have qg : q * (q * ψ * p) = q * ψ * p := by simp [← mul_assoc, idem]
  have gq : q * ψ * p * q = q * ψ * p := by rw [mul_assoc, pq]
  generalize e : q * ψ * p = g at le gβ qg gq
  obtain ⟨y, r⟩ := OpField.regular g
  have inv : g * y * q = q := by
    have a : g * y * q * g = g := by rw [mul_assoc, qg, r]
    have b : g * y * q * q = g * y * q := by rw [mul_assoc, idem]
    have := rank_add (e := g * y * q) (f := q - g * y * q)
    simp only [mul_sub, sub_mul, ← mul_assoc, a, b, qg, idem, sub_self, sub_zero, add_sub_cancel, zero_mul, forall_const] at this
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [a ▸ rank_mul_le_left (g * y * q) g]))).symm
  obtain ⟨u, hu⟩ : IsUnit (g + (1 - q)) := isUnit_iff_rank.2 <| (Laurent.rank_le_one _).antisymm <| by
    simpa [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, idem, gq, inv] using rank_mul_le_left (g + (1 - q)) (q * y * q + (1 - q))
  refine ⟨(u⁻¹).1 * (q * ψ), fun j => ?_, ?_⟩
  · have : Commute (β j) u := hu ▸ (gβ j).add_right ((Commute.one_right _).sub_right (qβ j).symm)
    rw [← mul_assoc, this.units_inv_right.eq, mul_assoc, comm, ← mul_assoc _ (q * ψ)]
  · rw [mul_assoc, e, Units.inv_mul_eq_iff_eq_mul]; simp [hu, add_mul, sub_mul, gq, idem]

variable (R S) in
def IsLocal (l : Filter I) (s : I → V → W) : Prop := ∀ (a : Far R S) v w, ∀ᶠ i in l, s i (spect V a.1 v + w) = spect W a.1 (s i v) + s i w

omit [IsHard (lin R)] [Saturated R] in
theorem IsLocal.parts {l : Filter I} {s : I → V → W} (h : IsLocal R S l s) (a : HasCountableDualBasis R V) (b : HasCountableDualBasis R W) :
    (∀ᶠ i in l, s i 0 = 0) ∧ (∀ v w, ∀ᶠ i in l, s i (v + w) = s i v + s i w) ∧ ∀ (a : Far R S) v, ∀ᶠ i in l, s i (spect V a.1 v) = spect W a.1 (s i v) := by
  have z : ∀ᶠ i in l, s i 0 = 0 := by simpa [b.one] using h 1 0 0
  exact ⟨z, by simpa [a.one, b.one] using h 1, fun a v => by filter_upwards [h a v 0, z] with i h z; simpa [z] using h⟩

theorem exists_section [Finite J] [Module.Finite R W] [Module.Projective R W] (α β : J → Module.End R W) (q : Module.End R W) (idem : ∀ w, q (q w) = q w)
    (qβ : ∀ j w, q (β j w) = β j (q w)) (hom : ∀ j w, q (α j w) = β j (q w))
    (pure : ∀ᶠ S in Site.large, ∃ (I : Type) (l : Filter I) (s : I → W → W), l.NeBot ∧ IsLocal R S l s ∧ (∀ j w, ∀ᶠ i in l, s i (β j w) = α j (s i w)) ∧
      ∀ i w, q (s i w) = q w) : ∃ ψ : Module.End R W, (∀ j w, ψ (β j w) = α j (ψ w)) ∧ ∀ w, q (ψ w) = q w := by
  have h := countableDualBasis R W
  obtain ⟨n, u, d, one, e⟩ := place fun j : Option (J ⊕ J) => j.elim q (Sum.elim α β)
  simp only [Option.forall, Sum.forall, Option.elim, Sum.elim_inl, Sum.elim_inr, forall_and] at e
  obtain ⟨⟨qu, αu, βu⟩, qd, αd, βd⟩ := e
  obtain ⟨S, c, ⟨I, l, s, _, loc, arrow, sec⟩, du, dv⟩ := Site.exists_large (pure.and ((h.functional (d 0)).and (h.vector (u 0))))
  obtain ⟨-, add, far⟩ := loc.parts h h
  obtain ⟨ψ, a, b⟩ := exists_section_op c (α := fun j => d 0 (α j (u 0))) (β := fun j => d 0 (β j (u 0))) (p := d 0 (q (u 0))) (q := d 0 (q (u 0)))
    (by rw [← qd, idem]) (by rw [← qd, idem]) (fun j => by rw [Commute, SemiconjBy, ← qd, ← βd, qβ]) (fun j => by rw [← qd, ← βd, hom]) l
    (fun i x => d 0 (s i (x • u 0))) (fun x y => (add (x • u 0) (y • u 0)).mono fun i e => by rw [add_smul, e, map_add])
    (fun a x => (far a (x • u 0)).mono fun i e => by rw [← du, ← e, map_smul, dv, mul_smul])
    (fun j x => (arrow j (x • u 0)).mono fun i e => by rw [← αd, ← e, mul_smul, ← βu, map_smul]) fun x => .of_forall fun i => by rw [← qd, sec]; simp
  refine ⟨∑ l, (d l).smulRight (ψ • u l), fun j w => ?_, fun w => ?_⟩ <;> simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul]
  · exact sum_congr rfl fun l _ => by rw [βd, αu j l, smul_smul, mul_assoc, a, mul_smul, mul_smul]
  · conv_rhs => rw [← one (q w)]
    exact sum_congr rfl fun l _ => by rw [qu l, smul_smul ψ, b, smul_smul, ← qd]

variable [Module.Finite R U] [Module.Projective R U] [Module.Finite R V] [Module.Projective R V] [Module.Finite R N] [Module.Projective R N]
  [Module.Finite R N'] [Module.Projective R N'] [Fintype J] (a : J → U →ₗ[R] V) (b : J → N →ₗ[R] N') (c : U →ₗ[R] N')

theorem exists_solution_of_local (h : ∀ᶠ S in Site.large, ∃ (I : Type) (l : Filter I) (s : I → V → N), l.NeBot ∧ IsLocal R S l s ∧
    ∀ u, ∀ᶠ i in l, ∑ j, b j (s i (a j u)) = c u) : ∃ η : V →ₗ[R] N, ∀ u, ∑ j, b j (η (a j u)) = c u := by
  classical
  let W := U × V × (J → N) × N × N'
  have : Module.Projective R (J → N) := .of_equiv DFinsupp.linearEquivFunOnFintype
  have w := countableDualBasis R W
  let p₁ : W →ₗ[R] U := .fst ..
  let p₂ : W →ₗ[R] V := ⟨⟨(·.2.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let p₃ j : W →ₗ[R] N := ⟨⟨(·.2.2.1 j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let p₄ : W →ₗ[R] N := ⟨⟨(·.2.2.2.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let p₅ : W →ₗ[R] N' := ⟨⟨(·.2.2.2.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨ψ, arrow, sec⟩ := exists_section (R := R) (W := W)
    (fun j : Option J => j.elim (.prod 0 (.prod 0 (.prod 0 (.prod 0 (∑ j, b j ∘ₗ p₃ j - c ∘ₗ p₁))))) fun j => .prod 0 (.prod (a j ∘ₗ p₁) (.prod 0 (.prod (p₃ j) 0))))
    (·.elim 0 fun j => .prod 0 (.prod (a j ∘ₗ p₁) 0)) (.prod p₁ (.prod p₂ 0)) (fun _ => rfl) (by rintro (_ | j) _ <;> rfl) (by rintro (_ | j) _ <;> rfl) <| by
      filter_upwards [h, eventually_fixed p₁ w (countableDualBasis ..), eventually_fixed p₂ w (countableDualBasis ..), eventually_all.2 fun j => eventually_fixed (p₃ j) w (countableDualBasis ..),
        eventually_fixed p₄ w (countableDualBasis ..), eventually_fixed p₅ w (countableDualBasis ..), eventually_all.2 fun j => eventually_fixed (a j) (countableDualBasis ..) (countableDualBasis ..)]
        with S ⟨I, l, s, ne, loc, eq⟩ f₁ f₂ f₃ f₄ f₅ f
      refine ⟨I, l, fun i x => (p₁ x, p₂ x, fun j => s i (a j (p₁ x)), s i (p₂ x), 0), ne, fun r x y => ?_, ?_, fun _ _ => rfl⟩
      · filter_upwards [loc r (p₂ x) (p₂ y), eventually_all.2 fun j => loc r (a j (p₁ x)) (a j (p₁ y))] with i e e'
        have ext {x y : W} (a : p₁ x = p₁ y) (b : p₂ x = p₂ y) (c : ∀ j, p₃ j x = p₃ j y) (d : p₄ x = p₄ y) (e : p₅ x = p₅ y) : x = y :=
          Prod.ext a (Prod.ext b (Prod.ext (funext c) (Prod.ext d e)))
        refine ext ?_ ?_ (fun j => ?_) ?_ ?_ <;> simp only [map_add, f₁ _ _, f₂ _ _, f₃ _ _ _, f₄ _ _, f₅ _ _, f _ _ _, e, e']
        exacts [rfl, rfl, rfl, rfl, by simp [p₅]]
      · have z := (loc.parts (countableDualBasis ..) (countableDualBasis ..)).1
        rintro (_ | j) x <;> filter_upwards [z, eq (p₁ x)] with i z e
        · simpa [z, p₁, p₃, W, eq_comm (a := (0 : N')), sub_eq_zero, funext_iff] using e
        · simp [z, p₁, p₂, p₃, W, funext_iff]
  refine ⟨p₄ ∘ₗ ψ ∘ₗ .prod 0 (.prod .id 0), fun u => ?_⟩
  have e j : p₄ (ψ (0, a j u, 0)) = p₃ j (ψ (u, 0)) := congr(p₄ $(arrow (some j) (u, 0)))
  have f : p₁ (ψ (u, 0)) = u := congr(p₁ $(sec (u, 0)))
  have z : p₅ (ψ 0) = (∑ j, b j ∘ₗ p₃ j - c ∘ₗ p₁) (ψ (u, 0)) := congr(p₅ $(arrow none (u, 0)))
  change ∑ j, b j (p₄ (ψ (0, a j u, 0))) = _
  simpa [e, f, sub_eq_zero] using z.symm

theorem exists_solution (h : ∀ᶠ S in Site.large, ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (A : J → Matrix ι κ (Far R S)) (v : ι → V) (u : κ → U),
    (∀ j t, a j (u t) = comb (A j) v t) → ∃ y : ι → N, ∀ t, ∑ j, b j (comb (A j) y t) = c (u t)) : ∃ η : V →ₗ[R] N, ∀ u, ∑ j, b j (η (a j u)) = c u := by
  classical
  refine exists_solution_of_local a b c ?_
  filter_upwards [h, (countableDualBasis R V).acts, (countableDualBasis R N).acts, eventually_countable] with S h aV aN small
  suffices ∀ T : Finset V × Finset U × Finset (Far R S), ∃ s : V → N,
      (∀ r ∈ T.2.2, ∀ v ∈ T.1, ∀ w ∈ T.1, spect V r.1 v + w ∈ T.1 → s (spect V r.1 v + w) = spect N r.1 (s v) + s w) ∧
      ∀ u ∈ T.2.1, (∀ j, a j u ∈ T.1) → ∑ j, b j (s (a j u)) = c u by
    choose s lin eq using this
    have m {T : Type} (x : T) : ∀ᶠ t : Finset T in atTop, x ∈ t := (eventually_ge_atTop {x}).mono (by simp)
    have v x := (m (x : V)).prod_inl (atTop ×ˢ atTop : Filter (Finset U × Finset (Far R S)))
    refine ⟨_, atTop ×ˢ atTop ×ˢ atTop, s, inferInstance, fun r x y => ?_, fun u => ?_⟩
    · filter_upwards [((m r).prod_inr _).prod_inr _, v x, v y, v (spect V r.1 x + y)] with T p q u using lin T r p x q y u
    · filter_upwards [((m u).prod_inl _).prod_inr _, eventually_all.2 fun j => v (a j u)] with T using eq T u
  rintro ⟨T, T', L⟩
  let A : Matrix T {x : L × T × T × T // spect V x.1.1.1 x.2.1 + x.2.2.1 = x.2.2.2} (Far R S) := .of fun t x =>
    (if t = x.1.2.1 then x.1.1.1 else 0) + (if t = x.1.2.2.1 then 1 else 0) - if t = x.1.2.2.2 then 1 else 0
  have val {W : Type} [AddCommGroup W] [Module R W] (h : HasCountableDualBasis R W) (w : T → W) x : comb A w x = spect W x.1.1.1.1 (w x.1.2.1) + w x.1.2.2.1 - w x.1.2.2.2 := by
    simp [comb_apply, A, sum_add_distrib, apply_ite Subtype.val, apply_ite (spect W), DFunLike.ite_apply, h.one, -univ_eq_attach]
  obtain ⟨P, fix, z⟩ := exists_projector small (countableDualBasis R V) aV (A := A) (v := Subtype.val) (funext fun x => (val (countableDualBasis ..) ..).trans (sub_eq_zero.2 x.2))
  obtain ⟨y, e⟩ := h T {u : T' // ∀ j, a j u ∈ T} (fun j => .of fun s u => P s ⟨_, u.2 j⟩) Subtype.val (·.1.1) fun j u => congr($fix ⟨_, u.2 j⟩).symm
  refine ⟨fun v => if m : v ∈ T then comb P y ⟨v, m⟩ else 0, fun r l v p w q m => ?_, fun u m p => ?_⟩
  · have := val (countableDualBasis ..) (comb P y) ⟨(⟨r, l⟩, ⟨v, p⟩, ⟨w, q⟩, ⟨_, m⟩), rfl⟩
    rw [aN.comb, z, map_zero] at this
    simpa [p, q, m] using (sub_eq_zero.1 this.symm).symm
  · simp only [p, dite_true]; exact e ⟨⟨u, m⟩, p⟩

end GaussianCohomology.Family.Smooth
