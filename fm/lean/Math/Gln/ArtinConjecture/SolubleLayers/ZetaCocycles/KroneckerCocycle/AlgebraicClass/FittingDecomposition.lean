import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarPartsDefs
noncomputable section
open Set Filter
namespace ArtinSoluble.Z.K.AlgClass
variable {T B : Type} [AddCommGroup T] [AddCommGroup B] [Module ℂ B] {L : Submodule ℤ T} {X X' : Set T} {f g : T → B}

variable (L) in
abbrev GA : Type := AddMonoidAlgebra ℂ L

def tr (a : L) : GA L := AddMonoidAlgebra.of ℂ L (.ofAdd a)

theorem tr_pow (a : L) (m : ℕ) : tr a ^ m = tr (m • a) := (map_pow _ _ _).symm

@[elab_as_elim] theorem GA.ind {p : GA L → Prop} (μ : GA L) (tr : ∀ a, p (tr a)) (add : ∀ a b, p a → p b → p (a + b))
    (smul : ∀ (c : ℂ) a, p a → p (c • a)) : p μ := AddMonoidAlgebra.induction_on μ tr add smul

variable (B) in
def act : GA L →ₐ[ℂ] Module.End ℂ (T → B) := AddMonoidAlgebra.lift ℂ _ _
  { toFun a := LinearMap.funLeft ℂ B (· + (a.toAdd : L).1)
    map_one' := by ext; simp
    map_mul' a b := by ext; simp [add_assoc] }

@[simp] theorem act_tr (a : L) : act B (tr a) f = fun z => f (z + a) := by rw [act, tr, AddMonoidAlgebra.lift_of]; rfl

theorem act_mem {S : Submodule ℂ (T → B)} (h : ∀ a ∈ L, (fun z => f (z + a)) ∈ S) (μ : GA L) : act B μ f ∈ S := by
  induction μ using GA.ind with
  | tr a => simpa using h a a.2
  | add a b x y => simpa using add_mem x y
  | smul c a x => simpa using S.smul_mem c x

variable (L) in
def Stable (X : Set T) : Prop := ∀ z ∈ X, ∀ a ∈ L, z + a ∈ X

theorem act_zero (hX : Stable L X) (h : ∀ z ∈ X, f z = 0) (μ : GA L) : ∀ z ∈ X, act B μ f z = 0 := fun z hz =>
  act_mem (S := LinearMap.ker (LinearMap.proj z)) (fun a ha => h _ (hX z hz a ha)) μ

variable (L) in
open Classical in
def toLatticeGroupAlgebra (ν : T →₀ ℂ) : GA L := ∑ a ∈ ν.support, ν a • if h : a ∈ L then tr (-⟨a, h⟩) else 0

theorem act_toGroupAlgebra_eq_conv {ν : T →₀ ℂ} (h : ∀ a ∈ ν.support, a ∈ L) : act B (toLatticeGroupAlgebra L ν) = conv ν := by
  refine LinearMap.ext fun f => funext fun z => ?_
  rw [conv_apply, toLatticeGroupAlgebra, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a ha => by simp [h a ha, sub_eq_add_neg]

variable (L) in
def ann (X : Set T) (f : T → B) : Ideal (GA L) where
  carrier := {μ | ∀ r : GA L, ∀ z ∈ X, act B (r * μ) f z = 0}
  zero_mem' := by simp
  add_mem' a b r z hz := by rw [mul_add, map_add, LinearMap.add_apply, Pi.add_apply, a r z hz, b r z hz, add_zero]
  smul_mem' c _ a r := by rw [smul_eq_mul, ← mul_assoc]; exact a _

theorem mem_ann (hX : Stable L X) {μ : GA L} : μ ∈ ann L X f ↔ ∀ z ∈ X, act B μ f z = 0 :=
  ⟨fun h => by simpa using h 1, fun h r => by rw [map_mul]; exact act_zero hX h r⟩

theorem mem_ann_act {μ e : GA L} : μ ∈ ann L X (act B e f) ↔ μ * e ∈ ann L X f := by simp [ann]

variable (B) in
def nil (kill : Set (T →₀ ℂ)) (X : Set T) : Submodule ℂ (T → B) where
  carrier := {f | ∀ ν ∈ kill, ∀ᶠ r : ℕ in atTop, ∀ z ∈ X, (conv (A := B) ν ^ r) f z = 0}
  zero_mem' := by simp
  add_mem' a b ν h := by filter_upwards [a ν h, b ν h] with r a b z hz; simp [a z hz, b z hz]
  smul_mem' c _ a ν h := by filter_upwards [a ν h] with r a z hz; simp [a z hz]

variable (L B) in
def fittingComplement (kill : Set (T →₀ ℂ)) (X : Set T) : Submodule ℂ (T → B) where
  carrier := {f | ∃ e ∈ ann L X f, 1 - e ∈ Ideal.span (toLatticeGroupAlgebra L '' kill)}
  zero_mem' := ⟨1, by simp [ann]⟩
  add_mem' := fun ⟨e, a, b⟩ ⟨e', a', b'⟩ => ⟨e * e', fun r z hz => by
    rw [map_add, Pi.add_apply, Ideal.mul_mem_right e' _ a r z hz, Ideal.mul_mem_left _ e a' r z hz, add_zero], by
    rw [show 1 - e * e' = 1 - e + e * (1 - e') by ring]; exact add_mem b (Ideal.mul_mem_left _ _ b')⟩
  smul_mem' := fun c _ ⟨e, a, b⟩ => ⟨e, fun r z hz => by rw [map_smul, Pi.smul_apply, a r z hz, smul_zero], b⟩

variable {kill : Set (T →₀ ℂ)}

theorem nil_anti : Antitone (nil B kill) := fun _ _ h _ a ν m => (a ν m).mono fun _ a z hz => a z (h hz)
theorem fittingComplement_anti : Antitone (fittingComplement B L kill) := fun _ _ h _ ⟨e, a, b⟩ => ⟨e, fun r z hz => a r z (h hz), b⟩

theorem fitting {R : Type} [CommRing R] (K a : Ideal R) [IsArtinianRing (R ⧸ a)] :
    ∃ (e : R) (n : ℕ), 1 - e ∈ K ∧ ∀ k ∈ K, k ^ n * e ∈ a := by
  let K' := K.map (Ideal.Quotient.mk a)
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := R ⧸ a) (M := R ⧸ a)
    ⟨fun n => OrderDual.toDual (K' ^ n), fun _ _ h => Ideal.pow_le_pow_right h⟩
  replace hn : K' ^ n = K' ^ (n + 1) := hn (n + 1) n.le_succ
  obtain ⟨e, h1, h2⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul K' (K' ^ n) (IsNoetherian.noetherian _)
    (by rw [smul_eq_mul, ← pow_succ', hn])
  obtain ⟨u, hu, eq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
  refine ⟨u + 1, n, by simpa, fun k hk => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simpa [eq, mul_comm] using h2 _ (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hk) n)

variable (hk : ∀ ν ∈ kill, ∀ a ∈ ν.support, a ∈ L)
include hk

theorem mem_nil (hX : Stable L X) : f ∈ nil B kill X ↔ Ideal.span (toLatticeGroupAlgebra L '' kill) ≤ (ann L X f).radical := by
  rw [Ideal.span_le, image_subset_iff]
  refine forall₂_congr fun ν h => ?_
  simp only [← act_toGroupAlgebra_eq_conv (hk ν h), ← map_pow, ← mem_ann hX]
  exact ⟨fun h => h.exists, fun ⟨n, hn⟩ => eventually_atTop.2 ⟨n, fun _ => Ideal.pow_mem_of_pow_mem _ hn⟩⟩

theorem nil_of_zero (hX : Stable L X) (h : ∀ z ∈ X, f z = 0) : f ∈ nil B kill X :=
  (mem_nil hk hX).2 fun _ _ => ⟨1, fun _ => act_zero hX h _⟩

theorem nil_fittingComplement (hX : Stable L X) (h : f ∈ nil B kill X) (h' : f ∈ fittingComplement B L kill X) : ∀ z ∈ X, f z = 0 := by
  obtain ⟨e, a, b⟩ := h'
  obtain ⟨n, hn⟩ := add_mem ((mem_nil hk hX).1 h b) (Ideal.le_radical a)
  simpa using hn 1

theorem nil_mul (hX : Stable L X) {f g : T → ℂ} (h : f ∈ nil ℂ kill X) (hg : ∀ z ∈ X, ∀ a ∈ L, g (z + a) = g z) :
    f * g ∈ nil ℂ kill X := by
  have : ∀ (μ : GA L), ∀ z ∈ X, act ℂ μ (f * g) z = act ℂ μ f z * g z := fun μ z hz => by
    induction μ using GA.ind with
    | tr a => simp [hg z hz a a.2]
    | add a b x y => simp [x, y, add_mul]
    | smul c a x => simp [x, mul_assoc]
  rw [mem_nil hk hX] at h ⊢
  exact h.trans (Ideal.radical_mono fun μ m r z hz => by rw [this _ z hz, m r z hz, zero_mul])

theorem exists_proj (hL : L.FG) (hX : Stable L X) (hf : ∀ a : L, ∃ m r : ℕ, m ≠ 0 ∧ (tr (m • a) - 1) ^ r ∈ ann L X f)
    {B' : Type} [AddCommGroup B'] [Module ℂ B'] {α : T → B'} (hα : α ∈ nil B' kill univ) :
    ∃ e : GA L, act B e f ∈ nil B kill X ∧ f - act B e f ∈ fittingComplement B L kill X ∧ act B' e α = α := by
  have : AddGroup.FG L := Module.Finite.iff_addGroup_fg.1 (Module.Finite.iff_fg.2 hL)
  have : Algebra.IsIntegral ℂ (GA L ⧸ ann L X f) := ⟨(Ideal.Quotient.mkₐ_surjective ℂ _).forall.2 fun μ => by
    induction μ using GA.ind with
    | tr a =>
      obtain ⟨m, r, hm, h⟩ := hf a
      refine .of_pow hm.bot_lt ?_
      rw [← map_pow, tr_pow, ← sub_add_cancel (tr _) 1, map_add, map_one]
      refine .add (.of_pow r.succ_pos ?_) isIntegral_one
      rw [pow_succ, ← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 h, zero_mul]; exact isIntegral_zero
    | add a b x y => rw [map_add]; exact x.add y
    | smul c a x => rw [map_smul]; exact x.smul c⟩
  have : Module.Finite ℂ (GA L ⧸ ann L X f) := Algebra.IsIntegral.finite
  have := IsArtinianRing.of_finite ℂ (GA L ⧸ ann L X f)
  obtain ⟨e, n, h1, h2⟩ := fitting (Ideal.span (toLatticeGroupAlgebra L '' kill)) (ann L X f)
  obtain ⟨m, hm⟩ := (mem_nil (X := univ) hk fun _ _ _ _ => trivial).1 hα h1
  obtain ⟨q, hq⟩ : e ∣ 1 - (1 - e) ^ (n + m) := by simpa using one_sub_dvd_one_sub_pow (1 - e) (n + m)
  refine ⟨1 - (1 - e) ^ (n + m), (mem_nil hk hX).2 fun k h => ⟨n, ?_⟩, ⟨e, ?_, h1⟩, ?_⟩
  · rw [mem_ann_act, hq, ← mul_assoc]; exact Ideal.mul_mem_right _ _ (h2 k h)
  · rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, sub_sub_cancel, mem_ann_act, pow_add, ← mul_assoc, mul_comm e]
    exact Ideal.mul_mem_right _ _ (h2 _ h1)
  · rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, sub_eq_self, pow_add]
    exact funext fun z => hm _ z trivial

end ArtinSoluble.Z.K.AlgClass
