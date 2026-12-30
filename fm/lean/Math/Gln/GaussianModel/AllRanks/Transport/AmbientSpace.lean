import Gln.GaussianModel.AllRanks.Transport.CodeMatching
import Gln.GaussianModel.AllRanks.Transport.FiniteSystems
import Gln.GaussianModel.AllRanks.Variety.Statement
import Mathlib.LinearAlgebra.Vandermonde

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Finset Filter
open Variety (Consts excess IsAmbient)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped Pointwise

attribute [local irreducible] spread

variable {K F Γ ι : Type} [OpField K] [OpField F] [Consts K F] [AddCommMonoid Γ] [Finite ι] {L : Lin} [Tensor L] [Complete L] [Products L] {s n z d d' R : ℕ}
  {V W : Set F} {T A : Set Site}

def mono : AddChar (Fin s → ℕ) (MvPolynomial (Fin s) ℚ) := ⟨fun w => ∏ i, .X i ^ w i, by simp, by simp [pow_add, prod_mul_distrib]⟩

theorem mono_apply (w : Fin s → ℕ) : mono w = ∏ i, .X i ^ w i := rfl

def pol (V : Set F) (s d : ℕ) : Set (Term F (Fin s → ℕ)) := {t | t.f ∈ V ∧ ∀ i, t.l i ≤ d}

@[gcongr] theorem pol_mono (h : V ⊆ W) (l : d ≤ d') : pol V s d ⊆ pol W s d' := fun _ m => ⟨h m.1, fun i => (m.2 i).trans l⟩

theorem pol_mul : pol V s d * pol W s d' ⊆ pol (V * W) s (d + d') :=
  Set.mul_subset_iff.2 fun _ a _ b => ⟨Set.mul_mem_mul a.1 b.1, fun i => add_le_add (a.2 i) (b.2 i)⟩

theorem finite_pol (h : V.Finite) : (pol V s d).Finite := ((h.prod (Set.finite_Iic fun _ : Fin s => d)).image fun t => Term.mk t.1 t.2).subset
  fun t m => ⟨(t.f, t.l), m, rfl⟩

def rep {R : Type} [Ring R] (ρ : F →+* R) (τ : AddChar Γ R) (h : ∀ l f, Commute (τ l) (ρ f)) : Term F Γ →* R :=
  ⟨⟨fun t => ρ t.f * τ t.l, by simp⟩, fun a b => by simpa [τ.map_add_eq_mul] using (h a.l b.f).symm.mul_mul_mul_comm _ _⟩

theorem odd_subset : Set.range odd ⊆ (even '' T)ᶜ := (Variety.disjoint_halves.mono_left (Set.image_subset_range ..)).subset_compl_left

variable (K F L s) in
structure Space where
  j : K →ₒ Op L
  ρ : F →+* Op L
  S : Set Site
  ambient : IsAmbient j ρ S
  c : MvPolynomial (Fin s) ℚ →+* Op L
  lies_c : ∀ q, Lies S (c q)
  commute : ∀ q f, Commute (c q) (ρ f)
  p : ℕ → F →+* Op L
  lies_p {T : Set Site} {f : F} (k : ℕ) : Lies T f → Lies (even '' T) (p k f)
  generic (n : ℕ) : Even K fun k : Fin n => p k
  few (n : ℕ) {V : Set F} : V.Finite → rankAt (fun f (k : Fin n) => p k f) V univ ≤ n * excess K n V ∅
  kernel {n : ℕ} {V : Set F} : 0 < n → V.Finite → rk ((graph (fun k : Fin n => (p k).toMonoidHom) ρ.toMonoidHom V ⊤).relImage ⊥) ≤ excess K n V ∅

theorem exists_interpolation {R : Type} [Ring R] (k : ℚ →+* R) (τ : (Fin s → ℕ) → R) (z : ℕ) :
    ∃ ℓ : (Fin s → Fin z) → R, ∀ w : Fin s → ℕ, (∀ i, w i < z) → ∑ t, ℓ t * (∏ i, (t i).1 ^ w i : ℕ) = τ w := by
  obtain ⟨q, h⟩ : ∃ q : Matrix (Fin z) (Fin z) ℚ, ∀ a b, ∑ t, q a t * (t.1 : ℚ) ^ b.1 = if a = b then 1 else 0 :=
    ⟨_, Matrix.ext_iff.2 (Matrix.nonsing_inv_mul (.vandermonde fun t : Fin z => (t.1 : ℚ))
      (Matrix.det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp Fin.val_injective)).isUnit)⟩
  refine ⟨fun t => ∑ a : Fin s → Fin z, τ (a ·) * k (∏ i, q (a i) (t i)), fun w l => ?_⟩
  lift w to Fin s → Fin z using l
  have (a : Fin s → Fin z) : ∑ t : Fin s → Fin z, (∏ i, q (a i) (t i)) * (∏ i, (t i).1 ^ (w i).1 : ℕ) = if a = w then 1 else 0 := by
    simp only [Nat.cast_prod, Nat.cast_pow, ← prod_mul_distrib]
    exact (Fintype.prod_sum fun i t => q (a i) t * (t.1 : ℚ) ^ (w i).1).symm.trans (by simp [h, prod_boole, funext_iff])
  simp only [sum_mul, mul_assoc, ← map_natCast k, ← map_mul]
  rw [sum_comm]; simp only [← mul_sum, ← map_sum, this]; simp

section
variable {M : Type} [Monoid M] {Θ : Fin s → M} {w w' : Fin s → ℕ} {i : Fin s} {x : M}

def power (Θ : Fin s → M) (w : Fin s → ℕ) : M := (List.ofFn fun j => Θ j ^ w j).prod

theorem power_mem (C : Submonoid M) (h : ∀ j, Θ j ∈ C) : power Θ w ∈ C := list_prod_mem (List.forall_mem_ofFn_iff.2 fun j => pow_mem (h j) _)

theorem commute_power (h : ∀ j, Commute x (Θ j)) : Commute x (power Θ w) := .list_prod_right _ _ (List.forall_mem_ofFn_iff.2 fun j => (h j).pow_right _)

theorem prod_ofFn_mul {f g : Fin s → M} (h : ∀ i j, Commute (f i) (g j)) : (List.ofFn fun j => f j * g j).prod = (List.ofFn f).prod * (List.ofFn g).prod := by
  induction s with
  | zero => simp
  | succ s ih =>
    simp only [List.ofFn_succ, List.prod_cons, ih fun i j => h i.succ j.succ]
    exact (Commute.list_prod_right _ _ (List.forall_mem_ofFn_iff.2 fun _ => (h ..).symm)).mul_mul_mul_comm ..

theorem prod_ofFn_single {f : Fin s → M} (i) (h : ∀ j ≠ i, f j = 1) : (List.ofFn f).prod = f i := by
  rw [List.ofFn_eq_map, List.prod_map_eq_pow_single i f fun j n _ => h j n, List.count_finRange, pow_one]

@[simp] theorem power_zero : power Θ 0 = 1 := by simp [power]
@[simp] theorem power_single : power Θ (Pi.single i 1) = Θ i := (prod_ofFn_single i (by simp +contextual)).trans (by simp)

theorem power_add (h : ∀ i j, Commute (Θ i) (Θ j)) : power Θ (w + w') = power Θ w * power Θ w' := by
  simpa only [power, Pi.add_apply, pow_add] using prod_ofFn_mul fun i j => (h i j).pow_pow (w i) (w' j)

theorem power_update (e : Θ i = 1) (h : ∀ j, Commute (Θ j) x) : power (Function.update Θ i x) w = power Θ w * x ^ w i := by
  rw [← show (List.ofFn fun j => if j = i then x ^ w i else 1).prod = x ^ w i from (prod_ofFn_single i (by simp +contextual)).trans (by simp), power, power,
    ← prod_ofFn_mul fun _ _ => by split; exacts [(h _).pow_pow .., .one_right _]]
  congr; ext j; by_cases n : j = i <;> simp [n, e]
end

namespace Space
variable (𝒢 : Space K F L s)

def cell (n z : ℕ) (v : Fin n × (Fin s → Fin z)) : Term F (Fin s → ℕ) →* Op L :=
  rep (𝒢.p v.1) ((Nat.castRingHom _).toMonoidHom.compAddChar ⟨fun w => ∏ i, (v.2 i).1 ^ w i, by simp, by simp [pow_add, prod_mul_distrib]⟩)
    fun _ _ => Nat.cast_commute ..

theorem cell_apply (v t) : 𝒢.cell n z v t = 𝒢.p v.1 t.f * (∏ i, (v.2 i).1 ^ t.l i : ℕ) := rfl

structure Mean (Θ : Fin s → Op L) : Prop where
  isUnit : ∀ j, IsUnit (Θ j)
  lies : ∀ j, Lies (Set.range odd \ 𝒢.S) (Θ j)
  comm : ∀ i j, Commute (Θ i) (Θ j)

def op (Θ : Fin s → Op L) (t : Term F (Fin s → ℕ)) : Op L := 𝒢.ρ t.f * (𝒢.c (mono t.l) * power Θ t.l)

theorem commute_ρ {q : Op L} (h : Lies (Set.range odd \ 𝒢.S) q) (f) : Commute q (𝒢.ρ f) :=
  (h.apart (𝒢.ambient.lies (Nominal.lies f)) (Set.disjoint_left.2 fun _ m n => n.elim m.2 (odd_subset m.1))).commute

theorem commute_of_lies {q r : Op L} (k : Lies A r) (h : Lies (T \ A) q) : Commute r q := (k.apart h Set.disjoint_sdiff_right).commute

namespace Mean
variable {𝒢} {Θ : Fin s → Op L} (h : 𝒢.Mean Θ)

def translate (i : Fin s) (a : ℕ) : Term F (Fin s → ℕ) →* Op L :=
  rep 𝒢.ρ ⟨fun w => 𝒢.c (mono w) * power Θ w * (a ^ w i : ℕ), by simp, fun v w => by
    rw [(Nat.cast_commute ..).mul_mul_mul_comm, (commute_power fun j => commute_of_lies (𝒢.lies_c _) (h.lies j)).symm.mul_mul_mul_comm]
    simp [power_add h.comm, mono.map_add_eq_mul, pow_add]⟩
    fun _ _ => ((𝒢.commute ..).mul_left (commute_power fun j => (𝒢.commute_ρ (h.lies j) _).symm).symm).mul_left (Nat.cast_commute ..)

theorem translate_apply (i a t) : h.translate i a t = 𝒢.op Θ t * (a ^ t.l i : ℕ) := (mul_assoc ..).symm

include h in
theorem lies_odd (w) : Lies (Set.range odd) (𝒢.c (mono w) * power Θ w) :=
  (lying (Op L) _).mul_mem ((𝒢.lies_c _).mono 𝒢.ambient.subset) (power_mem (lying (Op L) _).toSubmonoid fun j => (h.lies j).mono Set.sdiff_subset)

end Mean

theorem lies_cell {t} (h : Lies T t.f) (v) : Lies (even '' T) (𝒢.cell n z v t) := (lying (Op L) _).mul_mem (𝒢.lies_p _ h) (natCast_mem _ _)

theorem lies_off {f} (h : Lies Tᶜ f) : Lies (even '' T)ᶜ (𝒢.ρ f) :=
  (𝒢.ambient.lies h).mono (Set.union_subset (𝒢.ambient.subset.trans odd_subset) (Set.image_compl_subset even.injective))

theorem code_le {G : L.Sub Unit} (o : On (Set.range odd) G) (U) : code (𝒢.cell n z) U G ≤ G.pow _ := spread_le_iff.2 fun t _ x m => mem_pow.2 fun v => by
  obtain ⟨x, m, rfl⟩ := mem_map.1 m
  exact Op.apply_mem (On.indep_compl (Op.lies_iff.1 (𝒢.lies_cell (Nominal.lies _) v)) (On.mono o odd_subset)).symm (by simpa)

theorem kernel_grid (l : d < z) {π : Term F (Fin s → ℕ) →* Op L} {τ : (Fin s → ℕ) → Op L} (o : ∀ w, Lies (Set.range odd) (τ w)) (eq : ∀ t, π t = 𝒢.ρ t.f * τ t.l) (G) :
    (graph (𝒢.cell n z) π (pol V s d) G).relImage ⊥ ≤ (graph (fun k : Fin n => (𝒢.p k).toMonoidHom) 𝒢.ρ.toMonoidHom V ⊤).relImage ⊥ := by
  obtain ⟨ℓ, h⟩ := exists_interpolation ((𝒢.c.comp MvPolynomial.C).codRestrict (lying (Op L) (Set.range odd)) fun _ => (𝒢.lies_c _).mono 𝒢.ambient.subset)
    (fun w => ⟨τ w, o w⟩) z
  let u : L.Map (Fin n × (Fin s → Fin z)) (Fin n) := (Lin.Map.ofMat (.of fun x k => ∑ t, x (k, t))).comp (diag fun v => ℓ v.2)
  have e y : u y = fun k => ∑ t, (ℓ t).1 (y (k, t)) := by simp [u]
  suffices graph (𝒢.cell n z) π (pol V s d) G ≤ (u.prod 1).preimage (graph (fun k : Fin n => (𝒢.p k).toMonoidHom) 𝒢.ρ.toMonoidHom V ⊤) by
    intro x m
    obtain ⟨y, z, r⟩ := mem_relImage.1 m
    exact mem_relImage.2 ⟨u y, by simp [mem_bot.1 z], by simpa [Lin.Sub.Rel] using this r⟩
  refine spread_le_iff.2 fun t m x k => Lin.Map.mem_preimage.2 ?_
  obtain ⟨x, -, rfl⟩ := mem_map.1 k
  have := mem_spread (ρ := fun f v => Sum.elim (fun k : Fin n => (𝒢.p k).toMonoidHom) (fun _ : Unit => 𝒢.ρ.toMonoidHom) v f) m.1
    (Lin.Sub.mem_map (f := .pull fun _ => ()) (X := ⊤).2 ⟨fun _ => τ t.l (x ()), trivial, rfl⟩)
  refine Eq.subst (motive := (· ∈ graph _ _ V ⊤)) (funext (Sum.forall.2 ⟨fun k => ?_, fun _ => by simp [eq]⟩)) this
  have com q y : (ℓ q).1 (𝒢.p k t.f y) = 𝒢.p k t.f ((ℓ q).1 y) :=
    congr($((Lies.mono (ℓ q).2 odd_subset).apart (𝒢.lies_p k (Nominal.lies t.f)) disjoint_compl_left |>.commute.eq) y)
  rw [← show _ = τ t.l from congrArg Subtype.val (h t.l fun i => (m.2 i).trans_lt l)]
  simp [e, cell_apply, com, -Nat.cast_prod, ← nsmul_eq_mul', -nsmul_eq_mul, fun (n : ℕ) (q : Op L) y => show (n • q) y = n • q y from rfl]

theorem spread_units {Φ : Type} {ρ u : Φ → ι → Op L} {v : Φ → Op L} {U} {G : L.Sub ι} (o : On Aᶜ G) (h : ∀ f, IsUnit (v f)) (l : ∀ f, Lies A (v f))
    (e : ∀ f i, u f i = ρ f i * v f) : spread u U G = spread ρ U G := by
  have a f : (diag fun _ => v f).image G = G := eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2
    (Op.apply_mem (On.indep_compl (Op.lies_iff.1 (l f)) o).symm m)) (Lin.Map.rk_image_eq _ _ (Op.isUnit_iff_bijective.1 (h f)).1.comp_left).ge
  refine eq_of_forall_ge_iff fun _ => spread_le_iff.trans (.trans (forall₂_congr fun f _ => ?_) spread_le_iff.symm)
  conv_rhs => rw [← a f]
  simp [e]

theorem spread_translate {Θ : ι → Fin s → Op L} (h : ∀ k, 𝒢.Mean (Θ k)) (i a U) (G : L.Sub ι) :
    spread (fun t k => (h k).translate i (a + 1) t) U G = spread (fun t k => 𝒢.op (Θ k) t) U G :=
  spread_units (A := ∅) (by simp) (fun t => map_natCast (𝒢.c.comp MvPolynomial.C) _ ▸ (Ne.isUnit (by positivity)).map _)
    (fun _ => natCast_mem (lying (Op L) _) _) fun t k => (h k).translate_apply ..

theorem eventually_rk_eq [Countable Γ] {τ : Γ → ι → Op L} {X : L.Sub ι} {U : Set (Term F Γ)} {k : Laurent.Sym} (cT : T.Countable) (sub : ∀ t ∈ U, t.f ∈ V)
    (on : ∀ f ∈ V, Lies T (k • f)) (oX : On (even '' T)ᶜ X) (oτ : ∀ l i, Lies (even '' T)ᶜ (τ l i)) :
    ∀ᶠ g in away V, rk (spread (fun t i => 𝒢.ρ (g • t.f) * τ t.l i) U X) = rk (spread (fun t i => 𝒢.ρ (k • t.f) * τ t.l i) U X) := by
  obtain ⟨A, a, cA, oX⟩ := On.exists_countable oX
  obtain ⟨B, b, cB, oτ⟩ := (lies_pi.2 fun l => lies_pi.2 (oτ l)).exists_countable
  have c := (cA.union cB).preimage even.injective
  refine ⟨_, c, fun g off => ?_⟩
  obtain ⟨q, fix, e⟩ := Site.exists_glue₂ c (cT.mono (Set.inter_subset_left (t := ⇑(g * k⁻¹) ⁻¹' (even ⁻¹' (A ∪ B))ᶜ))) 1 (g * k⁻¹)
    (Set.disjoint_left.2 fun t m n => Set.union_subset a b m ⟨t, n.1, rfl⟩) (Set.disjoint_image_image fun t m u n e => n.2 (Set.mem_of_eq_of_mem e.symm m))
  have out (t) (m : t ∈ A ∪ B ∪ 𝒢.S) : q.viaEmbedding even t = t := by
    by_cases r : t ∈ Set.range even
    · obtain ⟨t, rfl⟩ := r
      rw [q.viaEmbedding_apply, fix t (m.resolve_right fun m => odd_subset (T := {t}) (𝒢.ambient.subset m) ⟨t, rfl, rfl⟩)]; rfl
    · exact q.viaEmbedding_apply_of_notMem _ _ r
  refine Eq.trans ?_ ((perm (q.viaEmbedding even)).rk_eq _)
  rw [perm_spread, On.fixed oX fun t m => out t (.inl (.inl m))]
  refine congrArg rk (spread_congr fun t m i => ?_)
  rw [smul_mul', ((oτ.apply _).apply _).fixed fun t m => out t (.inl (.inr m)), 𝒢.ambient.smul (q.viaEmbedding_apply even) fun t m => out t (.inr m),
    ((on _ (sub t m)).inter (QuaternionForms.lies_smul_iff.1 (by simpa [mul_smul] using off _ (sub t m)))).congr e, mul_smul, inv_smul_smul]

end Space

theorem exists_op {α : Type} [Fintype α] (Q : Partition L α) : ∃ e : (α → ℤ) →+* Op L, (∀ f a x, (fun _ => x) ∈ Q a → e f x = f a • x) ∧
    (∀ f, (∀ a, Q a ≠ ⊥ → f a = 0) → e f = 0) ∧ ∀ f (C : Class L), Q.In C → C (e f).graph := by
  let m (n : ℤ) : L.Map Unit Unit := .ofMat (.of fun x i => n • x i)
  have mem (C : Class L) (n) : C (m n).graph := by simp [m, Lin.Map.graph_ofMat]
  choose e h using fun f : α → ℤ => (Op.exists_graph (Γ := Q.mix fun a => (m (f a)).graph)).2
    ⟨by rw [← Q.mix_map _ fun _ => mem ..]; simp, by rw [← Q.mix_comap]; simp⟩
  have val f a x (k : (fun _ => x) ∈ Q a) : e f x = f a • x := Op.rel_graph (v := fun _ => x) (w := fun _ => f a • x).1 <| h f ▸
    Q.inf_le_mix _ a (mem_inf.2 ⟨Lin.Map.rel_graph.2 (by simp [m]), mem_pow.2 (Sum.forall.2 ⟨fun _ => k, fun _ => zsmul_mem k _⟩)⟩)
  have ext {u v : Op L} (h : ∀ a x, (fun _ => x) ∈ Q a → u x = v x) : u = v := Op.ext fun x => by
    obtain ⟨y, m, e⟩ := Q.exists_sum fun _ : Unit => x
    rw [← show ∑ a, y a () = x by simpa using congrFun e (), map_sum, map_sum]
    exact sum_congr rfl fun a _ => h a _ (mem_pow.1 (m a) ())
  refine ⟨.mk' ⟨⟨e, ext fun a x m => by simp [val _ a x m]⟩, fun f g => ext fun a x m => by simp [val _ a x m, smul_smul, mul_comm]⟩
    fun f g => ext fun a x m => by simp [val _ a x m, add_smul], val, fun f z => ext fun a x m => (val f a x m).trans ?_, fun f C o => (h f).symm ▸ o.mix fun _ => mem ..⟩
  by_cases n : Q a = ⊥
  · rw [n, Lin.Sub.mem_bot] at m; simp [show x = 0 from congrFun m ()]
  · simp [z a n]

variable (L R) in
structure Twist where
  Λ : Bool → Op L
  T : Bool → Finset ℕ
  I : Submonoid (Op L)
  disjoint : Disjoint (T true) (T false)
  subset (b) : T b ⊆ Icc 1 R
  root (b) : (∏ t ∈ T b, (.X - t) : Polynomial ℤ).aeval (Λ b) = 0
  card_I : (I : Set (Op L)).encard ≤ (2 ^ R * 2 ^ R : ℕ)
  mem (b) : Λ b ∈ AddSubgroup.closure I
  comm : ∀ a ∈ I, ∀ b ∈ I, Commute a b
  isUnit (b) : IsUnit (Λ b)

theorem encard_sup_le {M : Type*} [Monoid M] {I J : Submonoid M} {m n : ℕ} (h : ∀ a ∈ I, ∀ b ∈ J, Commute a b) (i : (I : Set M).encard ≤ m)
    (j : (J : Set M).encard ≤ n) : (↑(I ⊔ J) : Set M).encard ≤ (m * n : ℕ) := by
  have : I ⊔ J ≤ MonoidHom.mrange (I.subtype.noncommCoprod J.subtype fun a b => h a a.2 b b.2) :=
    sup_le (fun a m => ⟨(⟨a, m⟩, 1), mul_one a⟩) fun a m => ⟨(1, ⟨a, m⟩), one_mul a⟩
  refine (Set.encard_mono (b := (fun p : M × M => p.1 * p.2) '' ((I : Set M) ×ˢ J)) fun a m =>
    (this m).elim fun p e => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩, e⟩).trans ?_
  grw [Set.encard_image_le, Set.encard_prod, i, j, Nat.cast_mul]

theorem commute_sup {M : Type*} [Monoid M] {I J : Submonoid M} (h : ∀ a ∈ I, ∀ b ∈ J, Commute a b) (i : ∀ a ∈ I, ∀ b ∈ I, Commute a b)
    (j : ∀ a ∈ J, ∀ b ∈ J, Commute a b) : ∀ a ∈ I ⊔ J, ∀ b ∈ I ⊔ J, Commute a b :=
  have k {a} (p : ∀ b ∈ I, Commute a b) (q : ∀ b ∈ J, Commute a b) b (m : b ∈ I ⊔ J) : Commute a b :=
    sup_le (c := Submonoid.centralizer {a}) (fun b m _ e => e ▸ p b m) (fun b m _ e => e ▸ q b m) m a rfl
  fun a m => k (fun b n => (k (i b n) (h b n) a m).symm) fun b n => (k (fun c o => (h c o b n).symm) (j b n) a m).symm

theorem Twist.mem_of_le (w : Twist L R) {C : Subring (Op L)} (h : w.I ≤ C.toSubmonoid) (b) : w.Λ b ∈ C :=
  (AddSubgroup.closure_le C.toAddSubgroup).2 h (w.mem b)

theorem exists_twist (rat : ℚ →+* Op L) (Q : Bool → Partition L (Fin R)) (dis : ∀ a, Q true a = ⊥ ∨ Q false a = ⊥) (ind : (Q false).In (Q true).Off) (on : ∀ b, (Q b).In (On A)) :
    ∃ w : Twist L R, w.I ≤ (lying (Op L) A).toSubmonoid ∧ ∀ b a x (k : ℕ), (fun _ => x) ∈ Q b a → (w.Λ b ^ k) x = (((a.1 + 1 : ℕ) : Op L) ^ k) x := by
  classical
  choose e val zero mem using fun b => exists_op (Q b)
  let B : Submonoid (Fin R → ℤ) := ⟨⟨.range fun (s : Finset (Fin R)) a => if a ∈ s then 1 else 0, by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨t ∩ s, by ext; simp [ite_and]⟩⟩, univ, by ext; simp⟩
  have card b : (B.map (e b) : Set (Op L)).encard ≤ (2 ^ R : ℕ) := (Set.encard_image_le ..).trans <|
    (congrArg Set.encard Set.image_univ).ge.trans ((Set.encard_image_le ..).trans (by simp))
  have com : ∀ a ∈ B.map (e true), ∀ b ∈ B.map (e false), Commute a b := by
    rintro _ ⟨f, -, rfl⟩ _ ⟨g, -, rfl⟩
    exact (Op.apart_iff.2 (.of_apart (mem _ f _ fun a => (Partition.off_iff.1 (mem _ g _ ind) a).symm.apart))).commute
  have self b : ∀ x ∈ B.map (e b), ∀ y ∈ B.map (e b), Commute x y := by rintro _ ⟨f, -, rfl⟩ _ ⟨g, -, rfl⟩; exact (Commute.all f g).map _
  refine ⟨⟨fun b => e b fun a => (a.1 + 1 : ℕ), fun b => ({a | Q b a ≠ ⊥} : Finset _).image (·.1 + 1), B.map (e true) ⊔ B.map (e false), ?_,
    fun b => image_subset_iff.2 fun a _ => mem_Icc.2 ⟨by simp, a.2⟩, fun b => ?_, encard_sup_le com (card _) (card _), fun b => ?_,
    commute_sup com (self _) (self _), fun b => ?_⟩, ?_, fun b a x k m => ?_⟩
  · rw [disjoint_image fun _ _ => by simp [Fin.val_inj], disjoint_filter]; exact fun a _ => by have := dis a; tauto
  · refine (Polynomial.aeval_algHom_apply (e b).toIntAlgHom ..).trans (zero b _ fun a n => ?_)
    rw [map_prod, prod_apply]; exact prod_eq_zero (mem_image_of_mem _ (a := a) (by simpa)) (by simp)
  · rw [pi_eq_sum_univ fun a : Fin R => ((a.1 + 1 : ℕ) : ℤ), map_sum]
    refine sum_mem fun a _ => map_zsmul (e b) .. ▸ zsmul_mem (AddSubgroup.subset_closure ?_) _
    have : (fun j => if a = j then 1 else 0) ∈ B := ⟨{a}, by simp [eq_comm]⟩
    cases b; exacts [Submonoid.mem_sup_right ⟨_, this, rfl⟩, Submonoid.mem_sup_left ⟨_, this, rfl⟩]
  · obtain ⟨g, h⟩ : (fun a : Fin R => ((a.1 + 1 : ℕ) : ℤ)) ∣ R.factorial := pi_dvd_iff.2 fun a => Int.natCast_dvd_natCast.2 (Nat.dvd_factorial a.1.succ_pos a.2)
    refine (((Commute.all _ g).map (e b)).isUnit_mul_iff.1 ?_).1
    rw [← map_mul, ← h, map_natCast, ← map_natCast rat]; exact (Ne.isUnit (by positivity)).map _
  · apply sup_le <;> rintro _ ⟨f, -, rfl⟩ <;> exact Op.lies_iff.2 (mem _ _ _ (on _))
  · dsimp only; rw [← map_pow, val b _ a x m, ← Op.intCast_apply]; simp [-Op.intCast_apply]

end Grand.Transport
