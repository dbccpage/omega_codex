import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GenericTwist.Twists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.Defect
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Basic
namespace ArtinSoluble.L.Purity₂.Sys
variable {p : ℕ} [Fact p.Prime] {C ι : Type} [NontriviallyNormedField C] (Z : Sys p C) {N L : Subgroup (𝔾 p)} {S : Set (Place p)}
  {χ ν : 𝔾 p → Cˣ}

structure IsOpenProp (L : Subgroup (𝔾 p)) (U : Set (Place p) → (𝔾 p → Cˣ) → Prop) : Prop where
  zariskiOpenCondition : ∀ S χ, Z.Twist L S χ → U S χ → ∀ (ι : Type) [Fintype ι] (y : 𝔾 p → ι → ℤ_[p]), IsHom L S y → ∀ r < (1 : ℝ),
    ∃ h : Disc p C ι → C, Chars.Approx (Chars.ball C .univ r) h ∧ h 1 ≠ 0 ∧ ∀ θ ∈ Chars.ball C .univ r, h θ ≠ 0 → U S (χ * tw y θ)
  level : ∀ w φ, w.IsFrob L φ → ∃ bad : Finset Cˣ, ∀ S χ, Z.Twist L S χ → w ∉ S → χ φ ∉ bad → U S χ → U (S ∪ w.prime L) χ

def Regular (N L : Subgroup (𝔾 p)) (S : Set (Place p)) (χ : 𝔾 p → Cˣ) : Prop :=
  Z.Wide N S ∧ UnramOutside L N S ∧ ∀ M η, N ≤ M → Reach L M → CharOf N M η → ∃ x, Inv L x ∧ Z.z M S (χ * η) x ≠ 0

variable {Z} [CompleteSpace C] [IsUltrametricDist C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]

open Gen
section
variable {U U' : Set (Place p) → (𝔾 p → Cˣ) → Prop} {T : Set (Place p)}

theorem IsOpenProp.const {P : Set (Place p) → Prop} (h : Monotone P) : Z.IsOpenProp L fun S _ => P S :=
  ⟨fun _ _ _ u _ _ _ _ _ _ => ⟨_, .const 1, one_ne_zero, fun _ _ _ => u⟩, fun _ _ _ => ⟨∅, fun _ _ _ _ _ => h Set.subset_union_left⟩⟩

theorem IsOpenProp.congr (o : Z.IsOpenProp L U) (e : ∀ S χ, Z.Twist L S χ → (U S χ ↔ U' S χ)) : Z.IsOpenProp L U' :=
  ⟨fun S χ t u ι _ y hy r hr => (o.zariskiOpenCondition S χ t ((e _ _ t).2 u) ι y hy r hr).imp fun _ h =>
    ⟨h.1, h.2.1, fun θ m n => (e _ _ (twist_mul_of_toral t (toral_twist hy θ))).1 (h.2.2 θ m n)⟩, fun w φ f => (o.level w φ f).imp fun _ h S χ t a b u =>
      (e _ _ (twist_mono_level t (t.level.union (w.isPrimeSet_prime L)) Set.subset_union_left)).1 (h S χ t a b ((e _ _ t).2 u))⟩

theorem IsOpenProp.and (o : Z.IsOpenProp L U) (o' : Z.IsOpenProp L U') : Z.IsOpenProp L fun S χ => U S χ ∧ U' S χ := by
  classical
  refine ⟨fun S χ t u ι _ y hy r hr => ?_, fun w φ f => ?_⟩
  · obtain ⟨f, a, b, c⟩ := o.zariskiOpenCondition S χ t u.1 ι y hy r hr
    obtain ⟨g, a', b', c'⟩ := o'.zariskiOpenCondition S χ t u.2 ι y hy r hr
    exact ⟨_, a.mul (Chars.affinoid_ball hr) a', mul_ne_zero b b', fun θ m n => (mul_ne_zero_iff.1 n).imp (c θ m) (c' θ m)⟩
  · obtain ⟨a, h⟩ := o.level w φ f
    obtain ⟨b, k⟩ := o'.level w φ f
    exact ⟨a ∪ b, fun S χ t n m => And.imp (h S χ t n (Finset.notMem_union.1 m).1) (k S χ t n (Finset.notMem_union.1 m).2)⟩

theorem IsOpenProp.all [Finite ι] {U : ι → _} (o : ∀ i, Z.IsOpenProp L (U i)) : Z.IsOpenProp L fun S χ => ∀ i, U i S χ := by
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Z.IsOpenProp L fun S χ => ∀ i ∈ s, U i S χ by simpa using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => exact (IsOpenProp.const (monotone_const (c := True))).congr (by simp)
  | cons i s _ h => simpa using (o i).and h

variable (L χ U S) in
def Has : Prop := ∃ ψ, Toral L S ∅ ψ ∧ U S (χ * ψ)

theorem IsOpenProp.step (o : Z.IsOpenProp L U) (t : Z.Twist L S χ) (h : Has L S χ U) {w} (n : w ∉ S) (m : Moves L T w) (sub : T ⊆ S) :
    Has L (S ∪ w.prime L) χ U := by
  obtain ⟨ψ, tor, u⟩ := h
  obtain ⟨φ, y, fr, hy, y0⟩ := m
  obtain ⟨θ, ne : tw y θ φ ≠ 1⟩ := exists_char C y0
  obtain ⟨ι, _, y, θ, hy, -, e⟩ := toral_tw_of_isHom (hmono hy le_rfl sub) θ
  obtain ⟨r, r0, r1, mθ⟩ := Chars.exists_ball (p := p) θ
  obtain ⟨f, a, b, c⟩ := o.zariskiOpenCondition S _ (twist_mul_of_toral t tor) u ι y hy r r1
  obtain ⟨bad, lv⟩ := o.level w φ fr
  have m1 : (1 : Disc p C ι) ∈ Chars.ball C .univ r := Chars.one_mem_ball r0.le
  by_contra no
  have z : ∀ θ ∈ Chars.ball C .univ r, (χ * ψ * tw y θ) φ ∉ bad → f θ = 0 := fun θ m k => by_contra fun z =>
    no ⟨_, tmono (tmul tor (toral_twist hy θ)) le_rfl Set.subset_union_left, mul_assoc χ _ _ ▸ lv S _ (twist_mul_of_toral (twist_mul_of_toral t tor) (toral_twist hy θ)) n k (c θ m z)⟩
  refine b (?_ : f 1 = 0)
  suffices ∀ θ ∈ Chars.ball C .univ r, f θ = 0 from this 1 m1
  clear lv b c
  induction bad using Finset.cons_induction generalizing f with
  | empty => simpa using z
  | cons x s _ ih =>
    obtain ⟨η, m, k⟩ : ∃ η ∈ Chars.ball C .univ r, (χ * ψ) φ * tw y η φ ≠ x := by
      by_contra! k; rw [e] at ne; exact ne (mul_left_cancel ((k θ mθ).trans (k 1 m1).symm))
    have g : Chars.Approx (Chars.ball C .univ r) fun η => ((χ * ψ) φ * tw y η φ - x : C) := 
      ((Chars.Approx.const ((χ * ψ) φ : C)).mul (Chars.affinoid_ball r1) (Chars.Approx.apply (C := C) (Multiplicative.ofAdd (y φ)))).sub (.const (x : C))
    refine a.eq_zero_of_mul (p := p) g r0 m (sub_ne_zero.2 (by exact_mod_cast k)) fun θ m n =>
      (mul_eq_zero.1 (ih _ (a.mul (Chars.affinoid_ball r1) g) (fun θ m n => ?_) θ m)).resolve_right n
    exact mul_eq_zero.2 (or_iff_not_imp_right.2 fun k => z θ m fun i => (Finset.mem_cons.1 i).elim (fun e => k (sub_eq_zero.2 (congrArg Units.val e))) n)

theorem IsOpenProp.raise (o : Z.IsOpenProp L U) (t : Z.Twist L S χ) (h : Has L S χ U) {Q} (hQ : IsPrimeSet L Q) (m : ∀ w ∈ Q, Moves L T w)
    (sub : T ⊆ S) : Z.Twist L (S ∪ Q) χ ∧ Has L (S ∪ Q) χ U := by
  obtain ⟨n, v, hv⟩ := hQ.exists_reps (K := ⟨L, Z.isOpen t.ok⟩)
  rw [show Q = ⋃ i ∈ Finset.univ, (v i).prime L from Set.Subset.antisymm (fun w m => by simpa [Place.prime] using hv.surj w m)
    (Set.iUnion₂_subset fun i _ _ ⟨g, m, e⟩ => e ▸ hQ.stable g m _ (hv.mem i))]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simp [t, h]
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert, Set.union_left_comm, Set.union_comm]
    by_cases k : v i ∈ S ∪ ⋃ i ∈ s, (v i).prime L
    · rwa [(Set.union_eq_left (t := (v i).prime L)).2 fun _ ⟨g, m, e⟩ => e ▸ ih.1.level.stable g m _ k]
    exact ⟨twist_mono_level ih.1 (ih.1.level.union ((v i).isPrimeSet_prime L)) Set.subset_union_left,
      o.step ih.1 ih.2 k (m _ (hv.mem i)) (sub.trans Set.subset_union_left)⟩

theorem IsOpenProp.both (o : Z.IsOpenProp L U) (o' : Z.IsOpenProp L U') (h : ∃ S, Z.Twist L S χ ∧ Has L S χ U)
    (h' : ∃ S, Z.Twist L S χ ∧ Has L S χ U') : ∃ S, IsLevel Z.K S ∧ Z.Twist L S χ ∧ Has L S χ fun S χ => U S χ ∧ U' S χ := by
  obtain ⟨S, t, h⟩ := h
  obtain ⟨S', t', h'⟩ := h'
  have le := rle (Z.reach t.ok)
  obtain ⟨T, l, sub⟩ : ∃ T, IsPrimeSet Z.K T ∧ S ∪ S' ⊆ T :=
    ⟨primesOf Z.K (S ∪ S'), isPrimeSet_primesOf _ (t.level.union t'.level.1).finite, fun w m => ⟨w, m, 1, one_mem _, one_smul ..⟩⟩
  rw [Set.union_subset_iff] at sub
  replace l : IsLevel Z.K T := ⟨l, t.level.2.trans sub.1⟩
  obtain ⟨Q, hQ, a, b⟩ := exists_moves t.ok l (t.sub.trans sub.1)
  have up : ∀ {S U}, Z.IsOpenProp L U → Z.Twist L S χ → Has L S χ U → S ⊆ T → Z.Twist L (T ∪ Q) χ ∧ Has L (T ∪ Q) χ U := fun o t h s => by
    have := o.raise t h (hQ.mono le) a t.sub
    have := o.raise this.1 this.2 (l.1.mono le) b Set.subset_union_right
    rwa [Set.union_right_comm, Set.union_eq_right.2 s] at this
  obtain ⟨t, ψ, tor, u⟩ := up o t h sub.1
  obtain ⟨-, ψ', tor', u'⟩ := up o' t' h' sub.2
  obtain ⟨ι, _, y, θ, hy, -, e⟩ := tmul (toral_inv₂ tor) tor'
  obtain ⟨r, r0, r1, m⟩ := Chars.exists_ball (p := p) θ
  obtain ⟨f, a, b, c⟩ := o.zariskiOpenCondition _ _ (twist_mul_of_toral t tor) u ι y hy r r1
  obtain ⟨g, a', b', c'⟩ := o'.zariskiOpenCondition _ _ (twist_mul_of_toral t tor') u' ι y hy r r1
  refine ⟨_, l.union hQ, t, by_contra fun no => b' (a'.eq_zero_of_mul (p := p) (a.translate_ball r1 m) r0 (Chars.inv_mem_ball r1 m) (by simpa)
    (fun η k n => by_contra fun n' => no ⟨_, tmul tor' (toral_twist hy η), ?_, mul_assoc χ _ _ ▸ c' η k n'⟩) 1 (Chars.one_mem_ball r0.le))⟩
  simpa [show tw y (θ * η) = tw y θ * tw y η from rfl, ← e, mul_assoc] using c _ (Chars.mul_mem_ball r1 m k) n

def gen (t : Z.Twist L S χ) : Filter (Set (Place p) × (𝔾 p → Cˣ)) where
  sets := {s | ∃ U, Z.IsOpenProp L U ∧ (∃ S, Z.Twist L S χ ∧ Has L S χ U) ∧
    ∀ S ψ, IsLevel Z.K S → Z.Twist L S χ → Toral L S ∅ ψ → U S (χ * ψ) → (S, χ * ψ) ∈ s}
  univ_sets := ⟨_, .const (monotone_const (c := True)), ⟨S, t, 1, t1, trivial⟩, by simp⟩
  sets_of_superset := fun ⟨U, o, h, k⟩ s => ⟨U, o, h, fun S ψ a b c d => s (k S ψ a b c d)⟩
  inter_sets := fun ⟨_, o, h, k⟩ ⟨_, o', h', k'⟩ =>
    ⟨_, o.and o', (o.both o' h h').imp fun _ => And.right, fun S ψ a b c => And.imp (k S ψ a b c) (k' S ψ a b c)⟩

variable (t : Z.Twist L S χ)

instance : (gen t).NeBot := Filter.forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, o, h, k⟩ =>
  let ⟨S, a, b, ψ, c, d⟩ := o.both o h h; ⟨_, k S ψ a b c d.1⟩

theorem IsOpenProp.ev (o : Z.IsOpenProp L U) (l : IsLevel L T) (s : S ⊆ T) (tor : Toral L T ∅ ν) (u : U T (χ * ν)) : ∀ᶠ a in gen t, U a.1 a.2 :=
  ⟨U, o, ⟨T, twist_mono_level t l s, ν, tor, u⟩, fun _ _ _ _ _ => id⟩

theorem ev_sub (l : IsLevel L T) : ∀ᶠ a in gen t, T ⊆ a.1 :=
  (IsOpenProp.const (P := (T ⊆ ·)) fun _ _ a b => b.trans a).ev t (t.level.union l.1) Set.subset_union_left t1 Set.subset_union_right

theorem exists_of_ev {P : _ → Prop} (h : ∀ᶠ a in gen t, P a) : ∃ T ψ, IsLevel Z.K T ∧ S ⊆ T ∧ Toral L T ∅ ψ ∧ Z.Twist L T (χ * ψ) ∧ P (T, χ * ψ) := by
  obtain ⟨_, o, h, k⟩ := h.and (ev_sub t t.level)
  obtain ⟨S, a, b, ψ, c, d, -⟩ := o.both o h h
  exact ⟨S, ψ, a, (k S ψ a b c d).2, c, twist_mul_of_toral b c, (k S ψ a b c d).1⟩
end

theorem meet [Finite ι] {U : ι → Set (Place p) → (𝔾 p → Cˣ) → Prop} (hχ : Z.Twist L S χ) (o : ∀ i, Z.IsOpenProp L (U i))
    (ne : ∀ i, ∃ S' ψ, IsLevel L S' ∧ S ⊆ S' ∧ Toral L S' ∅ ψ ∧ U i S' (χ * ψ)) {S₁} (h₁ : IsLevel L S₁) :
    ∃ S' ψ, IsLevel Z.K S' ∧ S ∪ S₁ ⊆ S' ∧ Toral L S' ∅ ψ ∧ Z.Twist L S' (χ * ψ) ∧ ∀ i, U i S' (χ * ψ) := by
  obtain ⟨T, ψ, a, b, c, d, e, f⟩ := exists_of_ev hχ ((ev_sub hχ h₁).and (q := fun a => ∀ i, U i a.1 a.2)
    (Filter.eventually_all.2 fun i => let ⟨_, _, a, b, c, d⟩ := ne i; (o i).ev hχ a b c d))
  exact ⟨T, ψ, a, Set.union_subset b e, c, d, f⟩

theorem IsOpenProp.mul {U S₁} (o : Z.IsOpenProp L U) (hν : Z.Twist L S₁ ν) : Z.IsOpenProp L fun S χ => S₁ ⊆ S ∧ U S (χ * ν) := by
  refine ⟨fun S χ t u => ?_, fun w φ f => ?_⟩
  · simpa only [u.1, true_and, mul_right_comm χ ν] using o.zariskiOpenCondition S _ (twist_mul₂ t (twist_mono_level hν t.level u.1)) u.2
  obtain ⟨b, h⟩ := o.level w φ f
  exact ⟨b.preimage (· * ν φ) (mul_left_injective _).injOn, fun S χ t n m u =>
    ⟨u.1.trans Set.subset_union_left, h S _ (twist_mul₂ t (twist_mono_level hν t.level u.1)) n (by simpa using m) u.2⟩⟩

variable (Z L N ν) in
theorem isOpenProp' (le : N ≤ L) (A : (𝔾 p → Cˣ) → (Z.B.Pt → C) → Prop)
    (smul : ∀ χ f g (c : C), c ≠ 0 → (∀ x, Inv N x → g x = c * f x) → A χ f → A χ g)
    (wit : ∀ χ f, IsChar L χ → Z.B.IsForm N (χ * ν) f → A χ f → ∃ P : MvPolynomial (pts Z.B N) C, P.eval (f ·.1) ≠ 0 ∧
      ∀ ψ (Φ : Z.B.Deform L ψ) g, P.eval (fun x => g (Φ.pt x)) ≠ 0 → A (χ * ψ) g) :
    Z.IsOpenProp L fun S χ => Z.Twist N S ν ∧ A χ (Z.z N S (χ * ν)) := by
  have wN : ∀ {S χ}, Z.Twist L S χ → Z.Twist N S ν → Z.Twist N S (χ * ν) := fun t k => twist_mul₂ (twist_restrict_of_wide t k.ok k.wide le) k
  refine ⟨fun S χ t ⟨k, a⟩ ι _ y hy r hr => ?_, fun w φ fr => ?_⟩
  · obtain ⟨P, ne, hP⟩ := wit χ _ t.isChar (Z.isForm (wN t k)) a
    obtain ⟨Φ, -, one, hol⟩ := Z.hol (wN t k) t.ok le ι y hy r hr
    refine ⟨fun θ => P.eval fun x => Z.z N S (χ * ν * tw y θ) ((Φ θ).pt x.1), ?_, ?_, fun θ _ n => ⟨k, hP _ (Φ θ) _ (by rwa [mul_right_comm])⟩⟩
    · clear ne hP
      induction P using MvPolynomial.induction_on with
      | C c => simpa using .const c
      | add _ _ a b => simpa using a.add b
      | mul_X _ x a => simpa using a.mul (Chars.affinoid_ball hr) (hol x x.2)
    · simp only [show tw y (1 : Disc p C ι) = 1 from rfl, fun x : pts Z.B N => one 1 t1 x x.2]; rwa [mul_one]
  by_cases o : Z.Ok N
  swap; · exact ⟨∅, fun _ _ _ _ _ k => (o k.1.ok).elim⟩
  obtain ⟨n, v, hv⟩ := ((w.isPrimeSet_prime L).mono le).exists_reps (K := ⟨N, Z.isOpen o⟩)
  choose f hf using fun i => Place.exists_isFrob ⟨N, Z.isOpen o⟩ (v i)
  have : ∀ i, ∀ᶠ c in .cofinite, ∀ S χ, Z.Twist L S χ → w ∉ S → χ φ = c → (Z.H N (v i)).eval ((χ * ν) (f i) : C) ≠ 0 := fun i => by
    obtain ⟨g, hg, e⟩ := hv.mem i
    have fr' : (v i).IsFrob L (g * φ * g⁻¹) := e ▸ fr.smul hg
    have pos := Place.resDeg_pos ⟨N, Z.isOpen o⟩ (v i)
    obtain ⟨m, m0, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ ((g * φ * g⁻¹) ^ m)⁻¹ * f i ∈ (v i).I ⊓ L :=
      ⟨_, fun z => pos.ne' (Nat.eq_zero_of_dvd_of_div_eq_zero ((v i).resDeg_dvd le) z), fr'.of_le (hf i) le⟩
    have ne : (Z.H N (v i)).comp (.X ^ m * .C (ν (f i) : C)) ≠ 0 := by simp [Polynomial.comp_eq_zero_iff, Z.H_ne, m0.symm]
    filter_upwards [Units.val_injective.tendsto_cofinite.eventually (Polynomial.finite_setOf_isRoot ne).eventually_cofinite_notMem]
    rintro _ k S χ t n rfl
    have : hom t.isChar ((⟨_, fr'.mem⟩ ^ m)⁻¹ * ⟨_, le (hf i).mem⟩) = 1 :=
      t.unr (v i) (fun m => n (by simpa [← e] using t.level.stable _ (inv_mem hg) _ m)) _ hm.1 hm.2
    rw [map_mul, map_inv, map_pow, inv_mul_eq_one] at this
    change χ (g * φ * g⁻¹) ^ m = χ (f i) at this
    rw [t.isChar.conj hg fr.mem] at this
    rw [Polynomial.IsRoot, Polynomial.eval_comp, Polynomial.eval_mul] at k
    simpa [← this] using k
  refine ⟨(Filter.eventually_cofinite.1 (Filter.eventually_all.2 this)).toFinset, fun S χ t out good h => ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at good
  replace good := fun i => good i S χ t out rfl
  rw [show w.prime L = ⋃ i ∈ Finset.univ, (v i).prime N from Set.Subset.antisymm (fun w m => by simpa [Place.prime] using hv.surj w m)
    (Set.iUnion₂_subset fun i _ _ ⟨g, m, e⟩ => e ▸ (w.isPrimeSet_prime L).stable g (le m) _ (hv.mem i))]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simpa using h
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert, Set.union_left_comm, Set.union_comm]
    by_cases k : v i ∈ S ∪ ⋃ i ∈ s, (v i).prime N
    · rwa [(Set.union_eq_left (t := (v i).prime N)).2 fun _ ⟨g, m, e⟩ => e ▸ ih.1.level.stable g m _ k]
    exact ⟨twist_mono_level ih.1 (ih.1.level.union ((v i).isPrimeSet_prime N)) Set.subset_union_left,
      smul _ _ _ _ (good i) (Z.norm (twist_mono_level (wN t h.1) ih.1.level Set.subset_union_left) k (hf i)) ih.2⟩

variable (Z ν) in
theorem isOpenProp_ne {M} (a : N ≤ M) (le : M ≤ L) : Z.IsOpenProp L fun S χ => Z.Twist N S ν ∧ ∃ x, Inv M x ∧ Z.z N S (χ * ν) x ≠ 0 :=
  isOpenProp' Z N L ν (a.trans le) (fun _ f => ∃ x, Inv M x ∧ f x ≠ 0) (fun _ _ _ _ c e ⟨x, h, n⟩ => ⟨x, h, e x (h.mono a) ▸ mul_ne_zero c n⟩)
    fun _ _ _ _ ⟨x, h, n⟩ => ⟨.X ⟨x, h.mono a⟩, by simpa, fun _ Φ _ n =>
      ⟨Φ.pt x, fun l m r => by simp only [PreBlocks.Deform.pt, h l m r, Φ.inv l (le m) r], by simpa using n⟩⟩

theorem isOpenProp {S₁} (hν : Z.Twist N S₁ ν) (hL : Z.Ok L) (le : N ≤ L) (A : (𝔾 p → Cˣ) → (Z.B.Pt → C) → Prop)
    (smul : ∀ χ f g (c : C), c ≠ 0 → (∀ x, Inv N x → g x = c * f x) → A χ f → A χ g)
    (wit : ∀ χ f, IsChar L χ → Z.B.IsForm N (χ * ν) f → A χ f → ∃ (a : ℕ) (x : Fin a → Z.B.Pt) (P : MvPolynomial (Fin a) C),
      (∀ i, Inv N (x i)) ∧ P.eval (fun i => f (x i)) ≠ 0 ∧
      ∀ ψ (Φ : Z.B.Deform L ψ) g, P.eval (fun i => g (Φ.pt (x i))) ≠ 0 → A (χ * ψ) g) :
    Z.IsOpenProp L fun S χ => S₁ ⊆ S ∧ A χ (Z.z N S (χ * ν)) := by
  refine (isOpenProp' Z N L ν le A smul fun χ f a b c => ?_).and (.const (P := (S₁ ⊆ ·)) fun _ _ a b => b.trans a) |>.congr
    fun S χ t => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨twist_mono_level hν (t.level.mono le) h.1, h.2⟩, h.1⟩⟩
  obtain ⟨_, x, P, i, h⟩ := wit χ f a b c
  exact ⟨P.rename fun a => ⟨x a, i a⟩, by simp only [MvPolynomial.eval_rename]; exact h⟩

theorem isOpenProp_regular (hN : Z.Ok N) (hL : Z.Ok L) (gal : Galois N L) : Z.IsOpenProp L (Z.Regular N L) := by
  have := fin hN
  obtain ⟨I, _, M, η, h, sur⟩ := factors C N L
  refine ((IsOpenProp.const (P := Z.Wide N) fun _ _ a b => Z.wide_mono b hN hN le_rfl a).and
    ((IsOpenProp.const (P := UnramOutside L N) fun _ _ a b w n => b w (mt (@a w) n)).and
      (.all fun i => isOpenProp_ne Z (η i) (h i).2.1.le le_rfl))).congr fun S χ t => and_congr_right fun w => and_congr_right fun u =>
    ⟨fun k M' ψ a b c => ?_, fun k i => let ⟨a, b, c⟩ := h i; ⟨twist_of_charOf t hN gal w u a b c, k _ _ a b c⟩⟩
  obtain ⟨i, rfl, e⟩ := sur _ _ a b c
  rw [← Z.congr (χ := χ * η i) (by simpa using e)]; exact (k i).2

theorem exists_regular (hχ : Z.Twist L S χ) (hN : Z.Ok N) (gal : Galois N L) (u : UnramOutside L N S) :
    ∃ S' ψ, IsLevel L S' ∧ S ⊆ S' ∧ Toral L S' ∅ ψ ∧ Z.Regular N L S' (χ * ψ) := by
  wlog w : Z.Wide N S generalizing S
  · obtain ⟨T, -, -, l, s, w, -⟩ := Z.ne_zero hχ hN gal.1
    obtain ⟨T, ψ, a, b, c⟩ := this (twist_mono_level hχ (l.mono (Z.reach hχ.ok).le) s) (fun w n => u w (mt (@s w) n)) w
    exact ⟨T, ψ, a, s.trans b, c⟩
  have := fin hN
  have le := (Z.reach hχ.ok).le
  have rN := Gen.reach (Z.reach hN) gal.1 le
  obtain ⟨I, _, M, η, h, sur⟩ := factors C N L
  have ev : ∀ {N M ν}, N ≤ M → M ≤ L → Z.Twist N S ν → Z.Twist M S (χ * ν) → ∀ᶠ a in gen hχ, ∃ x, Inv M x ∧ Z.z N a.1 (a.2 * ν) x ≠ 0 := by
    intro N M ν a b t k
    obtain ⟨T, ψ, x, l, s, -, tor, n⟩ := Z.ne_zero k t.ok a
    exact ((isOpenProp_ne Z ν a b).ev hχ (l.mono le) s (toral_restrict tor le)
      ⟨twist_mono_level t (l.mono (Z.reach t.ok).le) s, x, by rwa [mul_right_comm]⟩).mono fun _ => And.right
  choose a b c using h
  obtain ⟨T, ψ, -, s, tor, t, ⟨x, hx, n⟩, k⟩ := exists_of_ev hχ
    ((ev gal.1 le_rfl (twist_of_charOf hχ hN gal w u le_rfl rN c1) (by rwa [mul_one])).and (Filter.eventually_all.2 fun i =>
      ev le_rfl (b i).le (twist_of_charOf hχ hN gal w u (a i) (b i) (c i)) (twist_mul_charOf hχ hN gal w u (a i) (b i) (c i))))
  replace w := Z.wide_mono w hN hN le_rfl s
  replace u : UnramOutside L N T := fun w n => u w (mt (@s w) n)
  refine ⟨T, ψ, t.level, s, tor, w, u, fun A ν lA r ch => ⟨x, hx, ?_⟩⟩
  induction Gen.reach rN lA r.le using Relation.ReflTransGen.head_induction_on with
  | refl => rwa [Z.congr (χ' := χ * ψ * 1) (by simpa using ch.2)]
  | head st r' ih =>
    have := Subgroup.finiteIndex_of_le (rle r')
    have := charZero p C
    obtain ⟨J, _, θ, l, -⟩ := WreathDefect.exists_lists st.1 st.2 ν
    obtain ⟨j, hj⟩ := surj l c1
    obtain ⟨_, _, -, e⟩ := Gen.artin t hN gal w u (fun _ _ a b c => by
      obtain ⟨i, rfl, e⟩ := sur _ _ a b c
      rw [← Z.congr (χ := χ * ψ * η i) (by simpa using e)]; exact k i) (rle r') r ch l
    refine mt (fun z => ?_) (ih (rle r') (r.tail st) (charOf_mono ch le_rfl st.1))
    rw [← mul_one (χ * ψ * ν), e 1 t1 x (hx.mono r.le), Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rwa [Z.congr (χ' := χ * ψ * ν) (by simpa using hj)]

theorem Regular.artin (h : Z.Regular N L S χ) (hχ : Z.Twist L S χ) (hN : Z.Ok N) (gal : Galois N L) {M M' η} (le : N ≤ M')
    (r : Reach L M) (hη : CharOf N M η) [Fintype ι] {θ : ι → 𝔾 p → Cˣ} (l : Lists M' M θ) : ∃ c : Cˣ, ∃ g ∈ M,
    ∀ ψ : 𝔾 p → Cˣ, Toral M S (pPlaces p) ψ → ∀ x, Inv M x →
      Z.z M' S (χ * η * ψ) x = (c : C) * ψ g * ∏ i, Z.z M S (χ * (η * θ i) * ψ) x := by
  have := fin hN
  have := Subgroup.finiteIndex_of_le le
  obtain ⟨c, g, hg, e⟩ := Gen.artin hχ hN gal h.1 h.2.1 (fun M η a b c => (h.2.2 M η a b c).imp fun _ => And.imp_left (·.mono b.le)) le r hη l
  obtain ⟨x, hx, n⟩ := h.2.2 M' η le (r.tail ⟨l.le, abel l⟩) (charOf_mono hη le_rfl l.le)
  exact ⟨.mk0 c fun z => n (by simpa [z] using e 1 t1 x (hx.mono r.le)), g, hg, e⟩

theorem Regular.tower (h : Z.Regular N L S χ) (hχ : Z.Twist L S χ) (hN : Z.Ok N) (gal : Galois N L) :
    Z.B.Tower N L χ fun M η => Z.z M S (χ * η) := by
  have le := (Z.reach hχ.ok).le
  refine ⟨gal, Gen.reach (Z.reach hN) gal.1 le, fun M η a b c => Z.isForm (twist_mul_charOf hχ hN gal h.1 h.2.1 a b c),
    fun M M' η a b c ι _ θ l => ?_, fun M η a b c g hg k => ?_, h.2.2⟩
  · obtain ⟨c, g, -, e⟩ := h.artin hχ hN gal a b c l
    exact ⟨c, by simpa using e 1 t1⟩
  obtain ⟨x, hx, n⟩ := h.2.2 M η a b c
  obtain ⟨c, l, -, e⟩ := Z.conj (twist_mul_charOf hχ hN gal h.1 h.2.1 a b c) g (le hg) (hχ.level.stable g hg) fun m i => by
    simp [k m i, hχ.isChar.conj hg (b.le i)]
  obtain rfl : c = 1 := by simpa [hx.tr_eq hg, n, ← Pi.one_def] using e 1 t1 x (hx.mono b.le)
  simpa [← Pi.one_def] using e 1 t1

end ArtinSoluble.L.Purity₂.Sys
