import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Finset Function Grand Submodule Robustness.Hodge GenericFibreTheory.Rational
open Transport.Frame (rowModuleFunctor)
open scoped ENNReal

theorem gauge_le_card {R U V ι : Type} [Ring R] (ℓ : QuaternionForms.Gauge R) [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [Fintype ι] {X Y : Submodule R U}
    {X' Y' : Submodule R V} {η} {n : ℕ} (card : Fintype.card ι ≤ n) (f : ι → U →ₗ[R] V) (x : ∀ T, ∀ v ∈ X, f T v ∈ X') (y : ∀ v, (∀ T, f T v ∈ Y') → v ∈ Y)
    (l : ℓ X' Y' ≤ η) : ℓ X Y ≤ n * η := by
  refine (ℓ.anti_right (Y' := ⨅ T, Y'.comap (f T)) fun v m => y v (by simpa using m)).trans ((ℓ.iInf_le_sum ..).trans ?_)
  grw [sum_le_card_nsmul _ _ η fun T _ => (ℓ.mono_left (x T)).trans ((ℓ.comap_le (f T) X' Y').trans l), card_univ, nsmul_eq_mul, card]

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r n : ℕ}

variable (𝒜 n) in
structure Family where
  J : Type
  [fin : Fintype J]
  card : Fintype.card J ≤ n
  g : G
  D : J → J → Subring.center B
  mem (i j : J) : (D i j).1 ∈ 𝒜 g
  sq (i k : J) : ∑ j, D i j * D j k = 0
  first : ∃ o, ∀ j, D o j = 0

attribute [instance] Family.fin

namespace Family
variable (F : Family 𝒜 n) (𝔸 : Axes 𝒜 r) {R : Type} [Ring R] (M : GrMod 𝒜 (ModuleCat.{0} R)) {a a' b b' c : G} {p p' : ℤ}

def op (a b : G) : (F.J → M.obj a) →ₗ[R] F.J → M.obj b := Summit.Model.block M (fun _ => a) (fun _ => b) fun i j => (F.D i j).1

@[simps] def across (T : Type) (a b : G) : (F.J → T → M.obj a) →ₗ[R] F.J → T → M.obj b where
  toFun v S T := F.op M a b (v · T) S
  map_add' v w := funext₂ fun S T => congrFun (map_add (F.op M a b) (v · T) (w · T)) S
  map_smul' c v := funext₂ fun S T => congrFun (map_smul (F.op M a b) c (v · T)) S

def gap [BigLength R] (a : G) : ℝ≥0∞ := ParametrisedFamilies.gauge R (F.op M a (a + F.g)).ker (F.op M (a - F.g) a).range

def mixed [BigLength R] (p : ℤ) (a : G) : ℝ≥0∞ := ParametrisedFamilies.gauge R ((pi .univ fun _ => bounds 𝔸 M p (a + F.g)).comap (F.across M (Idx r p) a _))
  ((pi .univ fun _ => bounds 𝔸 M p a) ⊔ (F.across M (Idx r p) (a - F.g) a).range)

variable {F 𝔸 M}

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem op_apply (v i) : F.op M a b v i = ∑ j, M.act a b (F.D i j).1 (v j) := Summit.Model.block_apply ..

theorem op_op (e : a + F.g = b) (v) : F.op M b c (F.op M a b v) = 0 := funext fun i => by
  simp only [op_apply, map_sum, act_act (F.mem _ _) e]
  refine sum_comm.trans (sum_eq_zero fun k _ => ?_)
  simpa using congr(M.act a c $(F.sq i k).1 (v k))

theorem delta_across (e : a + F.g = b) (f : a + 𝔸.h = a') (v) :
    (delta 𝔸 M p p' b b').compLeft _ (F.across M _ a b v) = F.across M _ a' b' ((delta 𝔸 M p p' a a').compLeft _ v) := by
  ext S T
  simp only [LinearMap.compLeft_apply, comp_apply, across_apply, op_apply, delta_apply, map_sum, act_act (F.mem _ _) e, act_act (coef_mem _ _) f]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [Subring.mem_center_iff.1 (Subtype.prop _)])

variable [BigLength R]

theorem mixed_le (e : b + 𝔸.h = a + F.g) : F.mixed 𝔸 M (p + 1) a ≤ n * homol 𝔸 M p (b + F.g) + F.mixed 𝔸 M p b + 2 ^ (r + 1) * F.gap M a := by
  have f : b - F.g + 𝔸.h = a := by grind
  rw [mixed, bounds_eq rfl e, bounds_eq rfl f, ← LinearMap.range_compLeft, ← LinearMap.range_compLeft]
  refine (zigzag _ (F.across M _ _ (b + F.g + 𝔸.h)) (F.across M _ (b - F.g) b) (F.across M _ b (b + F.g)) ((delta 𝔸 M p ..).compLeft _)
    (pi .univ fun _ => bounds 𝔸 M p _) (pi .univ fun _ => bounds 𝔸 M p _) (fun v => funext₂ fun S T => congrFun (op_op rfl (v · T)) S)
    (delta_across (sub_add_cancel ..) f) (delta_across rfl e) fun v m => funext fun S => ?_).trans (add_le_add_three ?_ le_rfl ?_)
  · obtain ⟨w, k⟩ := m S trivial
    exact (congrArg _ k.symm).trans (delta_delta (sub_add_cancel ..) rfl (sub_add_cancel ..) e w)
  · exact gauge_le_card _ (X' := cycles 𝔸 M p _) F.card .proj (fun T _ z => congrFun z T) (fun _ m T _ => m T) le_rfl
  refine gauge_le_idx _ (X' := (F.op M a (a + F.g)).ker) (Y' := (F.op M (a - F.g) a).range) (fun T : Idx r (p + 1) => (LinearMap.proj T).compLeft _)
    (fun T _ z => funext fun S => congrFun₂ z S T) (fun _ m => ?_) fun _ => le_rfl
  choose w k using m
  exact ⟨fun S T => w T S, funext₂ fun S T => congrFun (k T) S⟩

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem socle_le : ParametrisedFamilies.gauge R (⨅ i : F.J × F.J, (bounds 𝔸 M p (a + F.g)).comap (times r M p a _ (F.D i.1 i.2))) (bounds 𝔸 M p a) ≤ F.mixed 𝔸 M p a := by
  refine le_trans ((ParametrisedFamilies.gauge R).mono ?_ fun v m => ?_) ((ParametrisedFamilies.gauge R).comap_le (.pi fun _ => .id) ..)
  · intro v m i _
    exact Set.mem_of_eq_of_mem (funext fun T => by simp [op_apply]) (Submodule.sum_mem _ fun j (_ : j ∈ univ) => mem_comap.1 ((mem_iInf _).1 m (i, j)))
  obtain ⟨⟨o, z⟩, y, m, _, ⟨w, rfl⟩, e⟩ := And.intro F.first (Submodule.mem_sup.1 m)
  exact Set.mem_of_eq_of_mem (funext fun T => by simpa [op_apply, z] using (congrFun₂ e o T).symm) (m o trivial)

end Family

variable {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {M : GrMod 𝒜 (ModuleCat.{0} R)} {a b c g : G} {p : ℤ} {s : B} {η : ℝ≥0∞} {l : List (Family 𝒜 n)}

theorem comap_bounds_le (x : kernelCokernelLength₂ M a (a + g) s ≤ η) (y : 1 ≤ p → kernelCokernelLength₂ M (a - 𝔸.h) (a - 𝔸.h + g) s ≤ η) :
    ParametrisedFamilies.gauge R ((bounds 𝔸 M p (a + g)).comap (times r M p a _ s)) (bounds 𝔸 M p a) ≤ 2 ^ (r + 1) * η + 2 ^ (r + 1) * η := by
  refine ((ParametrisedFamilies.gauge R).triangle _ (bounds 𝔸 M p a ⊔ (times r M p a (a + g) s).ker) _).trans (add_le_add ?_ ?_); swap
  · rw [QuaternionForms.Gauge.self_sup]
    exact gauge_le_idx _ (X' := (M.act a (a + g) s).hom.ker) (Y' := ⊥) .proj (fun T _ z => congrFun z T) (fun v m => (funext m : v = 0) ▸ zero_mem _) fun _ => le_self_add.trans x
  have e : a - 𝔸.h + g + 𝔸.h = a + g := by abel
  rw [← comap_map_eq, bounds_eq (sub_add_cancel p 1) e]
  refine ((ParametrisedFamilies.gauge R).comap_le ..).trans (le_trans ((ParametrisedFamilies.gauge R).mono (LinearMap.range_eq_map _).le ?_) (((ParametrisedFamilies.gauge R).map_le _ ⊤ (times r M _ (a - 𝔸.h) _ s).range).trans
    (gauge_le_idx _ (X' := ⊤) .proj (by simp) (fun _ m => by rw [LinearMap.range_compLeft]; exact fun T _ => m T) fun _ => le_add_self.trans (y (by omega)))))
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  exact ⟨_, ⟨w, rfl⟩, times_delta (sub_add_cancel ..) e w⟩

variable (l) in
def After (P : G → Prop) : ℕ → G → Prop
  | 0, a => P a
  | k + 1, a => P a ∧ ∀ F ∈ l, After P k (a + F.g)

section
omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜]
variable {P Q : G → Prop} {j k : ℕ}

theorem After.here (h : After l P k a) : P a := by cases k; exacts [h, h.1]

theorem After.imp (h : After l P k a) (c : G) (i : ∀ a, After l P j a → Q (a + c)) {m : ℕ} (le : m + j ≤ k) : After l Q m (a + c) := by
  have anti {j k a} (h : After l P k a) (le : j ≤ k) : After l P j a := by
    induction j generalizing k a with
    | zero => exact h.here
    | succ j ih => obtain _ | k := k; exacts [by omega, ⟨h.1, fun F m => ih (h.2 F m) (by omega)⟩]
  induction m generalizing k a with
  | zero => exact i a (anti h (by omega))
  | succ m ih => obtain _ | k := k; exacts [by omega, ⟨i a (anti h (by omega)), fun F m => add_right_comm a F.g c ▸ ih (h.2 F m) (by omega)⟩]

theorem After.of {Δ : ℕ → G → Prop} (step : ∀ j a, Δ j a → ∀ F ∈ l, Δ (j + 1) (a + F.g)) {m} (i : ∀ j ≤ m, ∀ a, Δ j a → P a) (h : Δ j a) (le : j + k ≤ m) : After l P k a := by
  induction k generalizing j a with
  | zero => exact i j le a h
  | succ k ih => exact ⟨i j (by omega) a h, fun F m => ih (step j a h F m) (by omega)⟩

end

theorem torsion_le (l' : List (Family 𝒜 n)) (sub : l' ⊆ l) (e : a + (l'.map Family.g).sum + g = b)
    (h : After l (fun a => ParametrisedFamilies.gauge R ((bounds 𝔸 M p (a + g)).comap (times r M p a _ s)) (bounds 𝔸 M p a) ≤ η ∧ ∀ F ∈ l, F.mixed 𝔸 M p a ≤ η) l'.length a) :
    ParametrisedFamilies.gauge R (⨅ w ∈ 𝒜 (l'.map Family.g).sum, (bounds 𝔸 M p b).comap (times r M p a b (s * w))) (bounds 𝔸 M p a) ≤ (n * n + 1) ^ l'.length * η := by
  induction l' generalizing a with
  | nil =>
    obtain rfl : a + g = b := by simpa using e
    rw [List.length_nil, pow_zero, one_mul]
    refine le_trans ((ParametrisedFamilies.gauge R).mono_left ((iInf₂_le 1 (SetLike.one_mem_graded 𝒜)).trans ?_)) h.1
    rw [mul_one]
  | cons F l' ih =>
    have m := sub List.mem_cons_self
    specialize ih (a := a + F.g) (List.cons_subset.1 sub).2 (by simpa [add_assoc] using e) (h.2 F m)
    refine ((ParametrisedFamilies.gauge R).triangle ..).trans ((add_le_add (gauge_le_card _ (n := n * n) (by simpa using Nat.mul_le_mul F.card F.card)
      (fun i : F.J × F.J => times r M p a (a + F.g) (F.D i.1 i.2)) (fun i v k => ?_) (fun v k => (mem_iInf _).2 k) ih) (F.socle_le.trans (h.1.2 F m))).trans ?_)
    · simp only [mem_iInf, mem_comap] at k ⊢
      intro w o
      convert k (w * F.D i.1 i.2) (by simpa [add_comm] using SetLike.mul_mem_graded o (F.mem i.1 i.2)) using 1
      ext; simp [act_act (F.mem _ _) rfl, mul_assoc]
    exact (add_le_add_right (le_mul_of_one_le_left' (one_le_pow₀ (n := l'.length) (a := (n * n + 1 : ℝ≥0∞)) le_add_self)) _).trans_eq (by simp; ring)

def price (r n m : ℕ) : ℕ → ℕ
  | 0 => 2 ^ (r + 1) + 2 ^ (r + 1)
  | p + 1 => n * ((n * n + 1) ^ m * price r n m p) + price r n m p + 2 ^ (r + 1)

theorem price_monotone_family_const (r n m) : Monotone (price r n m) := monotone_nat_of_le_succ fun _ => le_add_right le_add_self

variable (𝔸 M g s η l) in
def Suits (c : G) : Prop := ∀ p ≤ r + 1, letI a := c + p • 𝔸.h; (∀ F ∈ l, F.gap M a ≤ η) ∧ kernelCokernelLength₂ M a (a + g) s ≤ η

variable (mem : ∀ w ∈ 𝒜 (l.map Family.g).sum, s * w ∈ Ideal.span (.range 𝔸.x))
include mem

theorem homol_le {p : ℕ} (le : p ≤ r + 1) (h : After l (Suits 𝔸 M g s η l) (l.length + p * (l.length + 2)) c) :
    homol 𝔸 M p (c + p • 𝔸.h) ≤ (n * n + 1) ^ l.length * (price r n l.length p * η) := by
  have anti {j k a} (h : After l (Suits 𝔸 M g s η l) k a) (le : j ≤ k) : After l (Suits 𝔸 M g s η l) j a := by
    simpa using h.imp (j := 0) (Q := Suits 𝔸 M g s η l) 0 (by simp [After]) le
  have step (p) (le : p ≤ r + 1) (k : ∀ c, After l (Suits 𝔸 M g s η l) (p * (l.length + 2)) c → ∀ F ∈ l, F.mixed 𝔸 M p (c + p • 𝔸.h) ≤ price r n l.length p * η) (c)
      (h : After l (Suits 𝔸 M g s η l) (l.length + p * (l.length + 2)) c) : homol 𝔸 M p (c + p • 𝔸.h) ≤ (n * n + 1) ^ l.length * (price r n l.length p * η) := by
    refine ((ParametrisedFamilies.gauge R).mono_left (le_iInf₂ fun w m v z => times_mem_of_span z (mem w m))).trans
      (torsion_le (g := g) l (List.Subset.refl l) rfl (h.imp _ (fun a h => ⟨?_, k a h⟩) le_rfl))
    refine (comap_bounds_le (h.here p le).2 fun _ => ?_).trans (by grw [← price_monotone_family_const r n _ (Nat.zero_le p)]; simp [price, add_mul])
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < p by omega)
    exact (show a + p • 𝔸.h = a + (p + 1) • 𝔸.h - 𝔸.h by module) ▸ (h.here p (by omega)).2
  refine step p le ?_ c h
  clear h
  intro c h F m
  induction p generalizing c F with
  | zero =>
    have : IsEmpty (Idx r (-1)) := ⟨fun ⟨_, _⟩ => by omega⟩
    have x := F.mixed_le (𝔸 := 𝔸) (M := M) (p := -1) (a := c + 0 • 𝔸.h) (sub_add_cancel ..)
    have y a : homol 𝔸 M (-1) a = 0 := QuaternionForms.Gauge.eq_zero _ (Subsingleton.elim ..).le
    have z a : F.mixed 𝔸 M (-1) a = 0 := QuaternionForms.Gauge.eq_zero _ (Subsingleton.elim ..).le
    rw [y, z, neg_add_cancel] at x
    grw [Nat.cast_zero, x, (h.here 0 le).1 F m, price]
    simp [add_mul]
  | succ p ih =>
    specialize ih (by omega)
    have k := (anti (j := l.length + p * (l.length + 2) + 1 + 1) h (by rw [add_one_mul]; omega)).2 F m
    refine (F.mixed_le (p := p) (b := c + F.g + p • 𝔸.h) (by module)).trans ((add_le_add_three (mul_le_mul_right
      (le_of_eq_of_le (congrArg _ (by module)) (step p (by omega) ih _ (k.2 F m))) _) (ih _ (anti k (by omega)) F m) (mul_le_mul_right ((h.here _ le).1 F m) _)).trans_eq ?_)
    rw [price]; push_cast; ring

omit mem in
irreducible_def exactFamilyCostConstant (r n m : ℕ) : ℕ := (r + 2) * ((n * n + 1) ^ m * price r n m (r + 1))

theorem flaw_le_exactFamilyConstant_mul {M : GrMod 𝒜 (Spaces R)} {η : ℝ} (pos : 0 ≤ η)
    (h : ∀ k ≤ (r + 2) * (l.length + 2), After l (Suits 𝔸 ((rowModuleFunctor R 𝒜).obj M) g s (.ofReal η) l) k c) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 M c ≤ exactFamilyCostConstant r n l.length * η := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), koszulHomologyLength_eq_sum_homology, ENNReal.ofReal_mul' pos, ENNReal.ofReal_natCast, exactFamilyCostConstant_def]
  refine (sum_le_card_nsmul _ _ ((n * n + 1) ^ l.length * (price r n l.length (r + 1) * ENNReal.ofReal η) : ℝ≥0∞) fun p m => ?_).trans_eq (by simp [mul_assoc])
  have le := mem_range_succ_iff.1 m
  grw [← price_monotone_family_const r n _ le]
  exact homol_le mem le (h _ (by nlinarith))

end FormsAsCovers.Summit.Far.Line
