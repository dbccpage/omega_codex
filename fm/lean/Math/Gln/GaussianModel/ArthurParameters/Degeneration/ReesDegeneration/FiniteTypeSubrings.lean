import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.SeshadriJets
import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.Defs

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Function Jet Filter
variable {k : Type} [Field k] {X : Variety k} [X.Projective]

variable (X) in
theorem exists_generators : ∃ t : Finset X.Form, ∀ S : X.G → Submodule k X.A, SetLike.GradedMonoid S → (∀ a ∈ t, a.val ∈ S a.deg) → ∀ g, X.deg g ≤ S g := by
  classical
  obtain ⟨t, e⟩ := Algebra.FiniteType.out (R := k) (A := X.A)
  refine ⟨t.biUnion fun a => (X.O.degrees a).image fun g => ⟨g, _, X.O.proj_mem g a⟩, fun S _ h g a ha => X.O.proj_of_mem ha ▸ ?_⟩
  refine Algebra.adjoin_induction (p := fun a _ => ∀ g, X.O.proj g a ∈ S g) (fun a m g => ?_) (fun c g => ?_) (fun _ _ _ _ p q g => ?_) (fun a b _ _ p q g => ?_)
    (e.ge (x := a) trivial) g
  · by_cases z : X.O.proj g a = 0; · simp [z]
    exact h _ (Finset.mem_biUnion.2 ⟨a, m, Finset.mem_image_of_mem _ ((X.O.mem_degrees).2 z)⟩)
  · rw [X.O.proj_eq_ite (SetLike.algebraMap_mem_graded X.deg c)]
    split_ifs with e
    exacts [e ▸ SetLike.algebraMap_mem_graded S c, zero_mem _]
  · rw [map_add]; exact add_mem (p g) (q g)
  · rw [← X.O.sum_proj a, Finset.sum_mul, map_sum]
    exact sum_mem fun l _ => Set.mem_of_eq_of_mem (X.O.proj_smul (X.O.proj_mem l a) g b) (mul_mem_deg_of_add_eq (deg := S) (p l) (q _) (add_sub_cancel ..))

variable [IsDomain X.A] [X.Integral]

omit [X.Projective] in
theorem exists_toSec {g : X.G} (G : X.O.Good g) {f : Sec X} (h : f ∈ sec X g) : ∃ a ∈ X.deg g, toSec X a = f := by
  choose s hs v e using fun x : X.Point => Sat.exists_den f x.ideal.one_notMem
  obtain ⟨a, ha, p⟩ := G.glueForms s v (fun x => ⟨x, hs x⟩) (fun x => Sat.num_mem (s x).mem h (e x)) fun x y => by
    rw [show (s x).val • v y = (s y).val • v x from Sat.of_injective 1 (by simp only [smul_eq_mul, map_mul, ← e]; ring), sub_self, map_zero]
  refine ⟨a, ha, mul_left_cancel₀ (Sat.of_ne (ne_zero_of_notMem (hs X.generic))) ?_⟩
  rw [e, ← map_mul]
  exact congrArg _ (sub_eq_zero.1 (Power.torsion_eq.le (toH_eq_zero.1 (p X.generic))))

theorem fg_sec (g : X.G) : (sec X g).FG := by
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
  obtain ⟨n, G, a, ha, ne⟩ := ((hh.eventually_good X.O g).and (hh.ample X.generic 0)).exists
  exact Submodule.fg_of_fg_map_injective (.mulLeft k (toSec X a)) (mul_right_injective₀ (Sat.of_ne (ne_zero_of_notMem ne)))
    (((X.fg_deg _).map (toSec X).toLinearMap).of_le (Submodule.map_le_iff_le_comap.2 fun f hf => exists_toSec G (mul_mem_deg_of_add_eq (Sat.of_mem ha) hf)))

namespace Carrier
variable [IsAlgClosed k] [Fact (ringChar k).Prime] {Γ : Type} [Group Γ] {C : X.Covering Γ} [C.Smooth] {T : Bool → Cone k} (𝒦 : Carrier C T)

def low : X.G →+ 𝒦.Sites → ℤ := .pi fun c => (T c.1).low.comp (𝒦.chart c.2).deg

@[simps!] def cone (c : 𝒦.Sites) : 𝒦.Deg →+ (T c.1).B.G × ℤ := .mk' (fun d => ((𝒦.chart c.2).deg d.1, d.2 c)) (by simp)

def part (d : 𝒦.Deg) : Submodule k (Sec X) := sec X d.1 ⊓ ⨅ c : 𝒦.Sites, (𝒦.chart c.2).fil (d.2 c)

structure Bump (c : 𝒦.Sites) where
  b : ℕ
  pos : 0 < b
  val : Sec X
  mem : val ∈ sec X (b • 𝒦.L c.1)
  fil : val ∈ (𝒦.chart c.2).fil 0
  coeff : (𝒦.chart c.2).coeff 0 val = 1
  other (d : 𝒦.Site c.1) : d ≠ c.2 → val ∈ (𝒦.chart d).fil 1
  van : ∀ x ∈ X.zeros (𝒦.base c.1).J, x ∉ (𝒦.chart c.2).core → val ∈ van x

theorem nonempty_bump (c : 𝒦.Sites) : Nonempty (𝒦.Bump c) := by
  classical
  obtain ⟨D, H⟩ := (𝒦.base c.1).jets 0
  obtain ⟨f, h, e, z⟩ := H 1 _ 0 le_rfl (fun d => if d = c.2 then 1 else 0) fun d => by split_ifs <;> simp [𝒦.near, SetLike.one_mem_graded (T c.1).formalDegree]
  rw [zero_add, zero_smul, add_zero] at h
  replace e (d) := tr_mono (j := 1) (e d) (Nat.mul_pos (𝒦.base c.1).n_pos one_pos)
  have one := Chart.lead_of_jet (ψ := 𝒦.chart c.2) (u := 1) (n := 0) (j := 1) h (mem_deg_of_eq (SetLike.one_mem_graded _) (by simp [𝒦.near]; rfl))
    (by simpa using e c.2) (by simpa [𝒦.near] using (T c.1).unit_pos)
  refine ⟨_, Nat.mul_pos (by omega) (𝒦.base c.1).pos, f, h, one.1, one.2, fun d n => Chart.fil_mono (Chart.fil_of_jet (j := 1) h (by simpa [n] using e d))
    (by simpa [𝒦.near] using Nat.succ_le_of_lt (T c.1).unit_pos), fun x hx n => ?_⟩
  by_cases! m : ∀ d : 𝒦.Site c.1, x ∉ (𝒦.chart d).core; · exact z x (by rwa [pow_one]) m
  obtain ⟨d, y, hy, rfl⟩ := m
  rw [Chart.mem_van _ hy h, Cone.value_congr hy (e d), ite_eq_right_iff.2 fun e => (n ⟨y, hy, by rw [e]⟩).elim, map_zero]

@[irreducible] def bump (c : 𝒦.Sites) : 𝒦.Bump c := (𝒦.nonempty_bump c).some

@[simps!] def least : X.G →+ 𝒦.Deg := (AddMonoidHom.id _).prod 𝒦.low

structure Model extends 𝒦.Graded where
  val : toGraded.M.A →ₐ[k] Sec X
  val_mem' {d : 𝒦.Deg} {a} : a ∈ toGraded.M.deg d → val a ∈ 𝒦.part d
  val_inj' {d : 𝒦.Deg} {a} : a ∈ toGraded.M.deg d → val a = 0 → a = 0
  base {g : X.G} {a} : a ∈ X.deg g → ∃ b ∈ toGraded.M.deg (𝒦.least g), val b = toSec X a
  t : 𝒦.Sites → toGraded.M.A
  t_mem' (c) : t c ∈ toGraded.M.deg (0, -Pi.single c 1)
  val_t (c) : val (t c) = 1
  σ : 𝒦.Sites → toGraded.M.A
  σ_mem' (c) : σ c ∈ toGraded.M.deg (𝒦.least ((𝒦.bump c).b • 𝒦.L c.1))
  val_σ (c) : val (σ c) = (𝒦.bump c).val
  relevant' (P : Ideal toGraded.M.A) [P.IsPrime] :
    ¬ toGraded.M.irr ≤ P ↔ (∃ d : 𝒦.Deg, X.Ample d.1 ∧ ∃ a ∈ toGraded.M.deg d, a ∉ P) ∧ ∀ c, t c ∈ P → σ c ∉ P ∧ ∀ e, t e ∈ P → e = c

attribute [simp] Model.val_t Model.val_σ
set_option linter.unusedSectionVars false
variable {𝒦} {d e : 𝒦.Deg} {f f' : Sec X} {g : X.G} {c : 𝒦.Sites}

theorem low_apply : 𝒦.low g c = (T c.1).low ((𝒦.chart c.2).deg g) := rfl
@[simp] theorem low_L_self_eq_zero (c : 𝒦.Sites) : 𝒦.low (𝒦.L c.1) c = 0 := by simp [low_apply, 𝒦.near]

theorem mem_part : f ∈ 𝒦.part d ↔ f ∈ sec X d.1 ∧ ∀ c : 𝒦.Sites, f ∈ (𝒦.chart c.2).fil (d.2 c) := and_congr .rfl (Submodule.mem_iInf _)

theorem mem_least (h : f ∈ sec X g) : f ∈ 𝒦.part (𝒦.least g) := mem_part.2 ⟨h, fun _ => Chart.fil_low _ h⟩

theorem mem_update {n : ℤ} (h : f ∈ sec X g) (p : f ∈ (𝒦.chart c.2).fil n) : f ∈ 𝒦.part (g, update (𝒦.low g) c n) := mem_part.2 ⟨h, fun e => by
  obtain rfl | ne := eq_or_ne e c
  exacts [by simpa, by simpa [ne, low_apply] using Chart.fil_low _ h]⟩

instance : SetLike.GradedMonoid 𝒦.part where
  one_mem := map_zero 𝒦.least ▸ mem_least (SetLike.one_mem_graded _)
  mul_mem _ _ _ _ a b := mem_part.2 ⟨mul_mem_deg_of_add_eq (mem_part.1 a).1 (mem_part.1 b).1, fun c => Chart.fil_mul ((mem_part.1 a).2 c) ((mem_part.1 b).2 c)⟩

namespace Model
variable (R : 𝒦.Model) {a b : R.M.A}

def part : 𝒦.Deg → Submodule k R.M.A := R.M.deg

instance : GradedAlgebra R.part := R.graded

def has (d : 𝒦.Deg) : Submodule k (Sec X) := (R.part d).map R.val.toLinearMap

instance : SetLike.GradedMonoid R.has where
  one_mem := ⟨1, SetLike.one_mem_graded R.part, map_one R.val⟩
  mul_mem _ _ _ _ := fun ⟨a, p, e⟩ ⟨b, q, f⟩ => ⟨a * b, mul_mem_deg_of_add_eq (deg := R.part) p q, e ▸ f ▸ map_mul R.val a b⟩

theorem mem_has : f ∈ R.has d ↔ ∃ a ∈ R.part d, R.val a = f := .rfl
theorem t_mem (c : 𝒦.Sites) : R.t c ∈ R.part (0, -Pi.single c 1) := R.t_mem' c
theorem σ_mem (c : 𝒦.Sites) : R.σ c ∈ R.part (𝒦.least ((𝒦.bump c).b • 𝒦.L c.1)) := R.σ_mem' c
theorem t_ne (c : 𝒦.Sites) : R.t c ≠ 0 := fun e => by simpa [e] using R.val_t c

theorem prod_mem (α : 𝒦.Sites → ℕ) : ∏ c, R.t c ^ α c ∈ R.part (0, fun c => -α c) :=
  mem_deg_of_eq (SetLike.prod_pow_mem_graded R.part _ _ _ fun c _ => R.t_mem c) (by ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply])

variable {R}

theorem val_sec (h : a ∈ R.part d) : R.val a ∈ sec X d.1 := (mem_part.1 (R.val_mem' h)).1
theorem val_fil (h : a ∈ R.part d) (c : 𝒦.Sites) : R.val a ∈ (𝒦.chart c.2).fil (d.2 c) := (mem_part.1 (R.val_mem' h)).2 c
theorem val_inj (p : a ∈ R.part d) (q : b ∈ R.part d) (e : R.val a = R.val b) : a = b := sub_eq_zero.1 (R.val_inj' (sub_mem p q) (by simp [e]))

theorem mul_prod_mem (q : b ∈ R.part e) (h : d.1 = e.1) (l : d.2 ≤ e.2) : b * ∏ c, R.t c ^ (e.2 c - d.2 c).toNat ∈ R.part d :=
  mul_mem_deg_of_add_eq q (R.prod_mem _) (by ext c; simp [h]; simp [l c])

theorem has_mono (h : f ∈ R.has e) (p : d.1 = e.1) (l : d.2 ≤ e.2) : f ∈ R.has d := let ⟨_, q, e⟩ := h; ⟨_, mul_prod_mem q p l, by simpa⟩

theorem mem_iff (p : a ∈ R.part d) (q : b ∈ R.part e) (v : R.val a = R.val b) (h : d.1 = e.1) (l : d.2 ≤ e.2) (P : Ideal R.M.A) [i : P.IsPrime] :
    a ∈ P ↔ b ∈ P ∨ ∃ c, R.t c ∈ P ∧ d.2 c < e.2 c := by
  rw [val_inj p (mul_prod_mem q h l) (by simpa), i.mul_mem_iff_mem_or_mem, i.prod_mem_iff]
  refine or_congr .rfl (exists_congr fun c => ?_)
  obtain e | n := (l c).eq_or_lt
  · simp [e, P.one_notMem]
  · simp [n, i.pow_mem_iff_mem]

variable (R)

theorem exists_ring : ∃ φ : X.A →ₐ[k] R.M.A, ∀ {g a}, a ∈ X.deg g → φ a ∈ R.part (𝒦.least g) ∧ R.val (φ a) = toSec X a := by
  choose u m e using fun g (a : X.deg g) => R.mem_has.1 (R.base a.2)
  obtain ⟨φ, h⟩ := exists_algHom X.deg (fun g => ⟨⟨u g, fun a b => val_inj (m ..) (add_mem (m ..) (m ..)) (by simp [e])⟩,
    fun c a => val_inj (m ..) (Submodule.smul_mem _ _ (m ..)) (by simp [e])⟩)
    (val_inj (m 0 _) (map_zero 𝒦.least ▸ SetLike.one_mem_graded _) (by simp [e])) fun g h a b => val_inj (m ..) (mul_mem_deg_of_add_eq (m g a) (m h b) (map_add ..).symm) (by simp [e])
  exact ⟨φ, fun p => h p ▸ ⟨m .., e ..⟩⟩

@[irreducible] def ring : X.A →ₐ[k] R.M.A := R.exists_ring.choose

theorem ring_mem {a : X.A} (h : a ∈ X.deg g) : R.ring a ∈ R.part (𝒦.least g) := by rw [ring]; exact (R.exists_ring.choose_spec h).1

@[simp] theorem val_ring (a : X.A) : R.val (R.ring a) = toSec X a :=
  X.O.induction (fun _ _ h => by rw [ring]; exact (R.exists_ring.choose_spec h).2) (fun _ _ p q => by simp only [map_add, p, q]) a

theorem exists_lead (c : 𝒦.Sites) : ∃ φ : R.M.A →ₐ[k] (T c.1).Sec, ∀ {d a}, a ∈ R.part d → φ a = (𝒦.chart c.2).coeff (d.2 c) (R.val a) :=
  exists_algHom R.part (fun d => (𝒦.chart c.2).coeff (d.2 c) ∘ₗ R.val.toLinearMap ∘ₗ (R.part d).subtype) (by simp)
    fun _ _ a b => by simpa using Chart.coeff_mul (val_fil a.2 c) (val_fil b.2 c)

@[irreducible] def lead (c : 𝒦.Sites) : R.M.A →ₐ[k] (T c.1).Sec := (R.exists_lead c).choose

variable {R}

theorem lead_eq (h : a ∈ R.part d) : R.lead c a = (𝒦.chart c.2).coeff (d.2 c) (R.val a) := by rw [lead]; exact (R.exists_lead c).choose_spec h
theorem lead_mem (h : a ∈ R.part d) (c : 𝒦.Sites) : R.lead c a ∈ (T c.1).sec (𝒦.cone c d) := lead_eq h ▸ Chart.coeff_mem _ (val_sec h) _

@[simp] theorem lead_t (c e : 𝒦.Sites) : R.lead c (R.t e) = if e = c then 0 else 1 := by
  rw [lead_eq (R.t_mem e), val_t]
  split_ifs with h
  exacts [Chart.one_mem_fil _ _ (by simp [h]), by simp [Ne.symm h]]

@[simp] theorem lead_σ (c : 𝒦.Sites) : R.lead c (R.σ c) = 1 := by simpa [lead_eq (R.σ_mem c)] using (𝒦.bump c).coeff

variable (R) in
@[reducible] def rees : 𝒦.Rees where
  toGraded := R.toGraded
  ring := R.ring
  injective _ _ e := Sat.of_injective 1 (by simpa using congrArg R.val e)
  low := 𝒦.low
  map_mem := R.ring_mem
  t := R.t
  t_mem := R.t_mem
  t_ne := R.t_ne
  clear {d f} s (h : f ∈ R.part d) irr := by
    obtain ⟨n, a, e⟩ := Sat.exists_pow (R.val f) irr
    rw [Form.val_one, one_mul] at e
    have ha := Sat.num_mem (X.pow_mem s.mem n) (val_sec h) e
    refine ⟨n, fun c => (d.2 c - 𝒦.low d.1 c).toNat, fun c => (𝒦.low d.1 c - d.2 c).toNat, a, ha, ?_⟩
    rw [← map_pow]
    refine val_inj (mul_mem_deg_of_add_eq (mul_mem_deg_of_add_eq (R.ring_mem (X.pow_mem s.mem n)) (R.prod_mem _) rfl) h ?_) (mul_mem_deg_of_add_eq (R.ring_mem ha) (R.prod_mem _) rfl) (by simpa using e)
    ext c <;> simp; omega

end Model

variable (𝒦) in
def large : Filter 𝒦.Model := .generate (.range fun p : Σ d, 𝒦.part d => {R | p.2.1 ∈ R.has p.1})

theorem eventually_has (h : f ∈ 𝒦.part d) : ∀ᶠ R in 𝒦.large, f ∈ R.has d := mem_generate_of_mem ⟨⟨d, f, h⟩, rfl⟩

theorem exists_graded {ι : Type} [Finite ι] (w : ι → 𝒦.Deg) (v : ι → Sec X) (h : ∀ i, v i ∈ 𝒦.part (w i)) : ∃ (S : 𝒦.Graded) (φ : S.A →ₐ[k] Sec X),
    (∀ d, ∀ a ∈ S.deg d, φ a ∈ 𝒦.part d ∧ (φ a = 0 → a = 0)) ∧ ∀ i, ∃ a ∈ S.deg (w i), φ a = v i := by
  let Y := toric k w (Empty.elim : _ → Set ι)
  let φ : Y.A →ₐ[k] Sec X := MvPolynomial.aeval v
  have := RingHom.ker_isPrime φ
  let Z := Y.cut (Y.core (RingHom.ker φ))
  let ψ : Z.A →ₐ[k] Sec X := Ideal.Quotient.liftₐ _ φ fun _ h => core_le h
  have spec (d : 𝒦.Deg) : ∀ a ∈ Z.deg d, ψ a ∈ 𝒦.part d ∧ (ψ a = 0 → a = 0) := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨?_, fun e => Ideal.Quotient.eq_zero_iff_mem.2 ((mem_core ha).2 e)⟩
    refine MvPolynomial.IsWeightedHomogeneous.induction_on (motive := fun a _ => MvPolynomial.aeval (R := k) v a ∈ 𝒦.part d) (by simp)
      (fun _ _ _ _ p q => by simpa using add_mem p q) (fun n c e => ?_) ha
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, ← e]
    exact Submodule.smul_mem _ c (SetLike.prod_pow_mem_graded 𝒦.part _ _ _ fun i _ => h i)
  refine ⟨@Graded.mk k _ X Γ _ C T 𝒦 Z.A _ _ (Ideal.Quotient.isDomain _) (inferInstanceAs (Algebra.FiniteType k (MvPolynomial ι k ⧸ _))) Z.deg Z.graded ⊤ (fun _ _ _ => trivial) ?_,
    ψ, spec, fun i => ⟨_, ⟨.X i, MvPolynomial.isWeightedHomogeneous_X k w i, rfl⟩, MvPolynomial.aeval_X v i⟩⟩
  exact Submodule.fg_of_fg_map_of_fg_inf_ker ψ.toLinearMap ((fg_sec 0).of_le (Submodule.map_le_iff_le_comap.2 fun a h => (spec 0 a h).1.1))
    (Submodule.fg_bot.of_le fun a h => (spec 0 a h.1).2 h.2)

instance : 𝒦.large.NeBot := generate_neBot_iff.2 fun s l fin => by
  classical
  obtain ⟨s, -, fin', rfl⟩ := fin.exists_subset_finite_image_eq (Set.image_univ ▸ l)
  have := fin'.to_subtype
  obtain ⟨u, gen⟩ := exists_generators X
  let p : (s ⊕ u) ⊕ 𝒦.Sites ⊕ 𝒦.Sites → Σ d, 𝒦.part d := Sum.elim (Sum.elim (·.1) fun a => ⟨_, _, mem_least (Sat.of_mem a.1.mem)⟩) <| Sum.elim
    (fun c => ⟨(0, -Pi.single c 1), 1, mem_part.2 ⟨SetLike.one_mem_graded _, fun e => Chart.fil_mono (Chart.one_mem_fil _) (by simp [Pi.single_apply]; omega)⟩⟩)
    fun c => ⟨_, _, mem_least (𝒦.bump c).mem⟩
  obtain ⟨S, φ, spec, has⟩ := exists_graded _ _ fun i => (p i).2.2
  choose t ht et using fun c => has (.inr (.inl c))
  choose σ hσ eσ using fun c => has (.inr (.inr c))
  let J : Ideal S.A := .span {a | ∃ d : 𝒦.Deg, X.Ample d.1 ∧ a ∈ S.deg d} * ∏ c, ∏ e, .span {t c, if e = c then σ c else t e}
  have prod {f : 𝒦.Sites → Ideal S.A} (h : ∀ c, (f c).IsHomogeneous S.deg) : (∏ c, f c).IsHomogeneous S.deg :=
    Finset.prod_induction _ (Ideal.IsHomogeneous S.deg) (fun _ _ => .mul) (by rw [Ideal.one_eq_top]; exact .top _) fun c _ => h c
  have hJ : J.IsHomogeneous S.deg := .mul (Ideal.homogeneous_span _ _ fun _ ⟨d, _, h⟩ => ⟨d, h⟩) <| prod fun c => prod fun e => Ideal.homogeneous_span _ _ <| by
    rintro _ (rfl | rfl)
    · exact ⟨_, ht c⟩
    · split_ifs; exacts [⟨_, hσ c⟩, ⟨_, ht e⟩]
  refine ⟨⟨{ S with irr := J, irr_homog := hJ }, φ, fun h => (spec _ _ h).1, fun h => (spec _ _ h).2, fun {g} _ h => ?_, t, ht, et, σ, hσ, eσ, ?_⟩,
    Set.forall_mem_image.2 fun i h => has (.inl (.inl ⟨i, h⟩))⟩
  · refine gen (fun g => ((S.deg (𝒦.least g)).map φ.toLinearMap).comap (toSec X).toLinearMap) { one_mem := ?_, mul_mem := ?_ } (fun a h => has (.inl (.inr ⟨a, h⟩))) g h
    · exact ⟨1, mem_deg_of_eq (SetLike.one_mem_graded S.deg) (map_zero _).symm, by simp⟩
    · exact fun _ _ _ _ ⟨a, p, (e : φ a = _)⟩ ⟨b, q, (f : φ b = _)⟩ => ⟨a * b, mul_mem_deg_of_add_eq (deg := S.deg) p q (map_add ..).symm, by simp [e, f]⟩
  · change ∀ (P : Ideal S.A) [P.IsPrime], ¬ J ≤ P ↔ (∃ d : 𝒦.Deg, X.Ample d.1 ∧ ∃ a ∈ S.deg d, a ∉ P) ∧ ∀ c, t c ∈ P → σ c ∉ P ∧ ∀ e, t e ∈ P → e = c
    intro P i
    simp only [J, i.mul_le, i.prod_le, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, not_or, not_exists, Finset.mem_univ, true_and, SetLike.mem_coe]
    refine and_congr (by simp only [Set.not_subset]; exact ⟨fun ⟨a, ⟨d, p, q⟩, n⟩ => ⟨d, p, a, q, n⟩, fun ⟨d, p, a, q, n⟩ => ⟨a, ⟨d, p, q⟩, n⟩⟩) (forall_congr' fun c => ?_)
    exact ⟨fun h m => ⟨by simpa [m] using h c, fun e p => by_contra fun n => h e ⟨m, by simpa [n]⟩⟩,
      fun h e ⟨m, p⟩ => by split_ifs at p with n; exacts [(h m).1 p, n ((h m).2 e p)]⟩

end Carrier
end ArthurParameters.Cut
