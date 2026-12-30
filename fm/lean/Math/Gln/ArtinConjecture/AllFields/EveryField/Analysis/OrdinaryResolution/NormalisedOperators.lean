import Gln.ArtinConjecture.AllFields.EveryField.Analysis.OrdinaryResolution.PositiveDoubleCosets
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.OrdinaryResolution.Koszul
noncomputable section
open scoped Pointwise Classical
namespace ArtinAllFields.EF.An.OrdinaryResolution
open Function Filter Topology
variable {G ι R W W' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']

structure Act (Γ : Geo G ι) (M : Submodule R (G → W)) where
  A : (ι → ℕ) → G → Module.End R W
  one : ∀ᶠ g in 𝓝 1, A 0 g = 1
  mul : ∀ {n m x y}, x ∈ Γ.D n → y ∈ Γ.D m → ∀ r, A (n + m) (x * y) r = A m y (A n x r)
  mem : ∀ {f}, f ∈ M ↔ (∀ j ∈ Γ.J, ∀ g, f (g * j) = A 0 j (f g)) ∧ ∃ C : Set G, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ c ∈ C, ∃ j ∈ Γ.J, c * j = g
  lam : W →ₗ[R] R
  χ : Γ.B →* R
  hw : ∀ n (b : Γ.B), (Γ.t n)⁻¹ * b ∈ Γ.J → ∀ r, lam (A n b r) = χ b * lam r

namespace Act
variable {Γ : Geo G ι} {M : Submodule R (G → W)} (α : Act Γ M) {n m : ι → ℕ} {x y j a : G} {f : M} {F F' : G → W →ₗ[R] W'}
include α

theorem eqv (f : M) (h : j ∈ Γ.J) (g) : f.1 (g * j) = α.A 0 j (f.1 g) := (α.mem.1 f.2).1 j h g

def lt (x : G) (f : M) : M := ⟨fun g => f.1 (x * g), α.mem.2 ⟨fun j h g => by simp only [← mul_assoc, α.eqv f h], by
  obtain ⟨C, c, k⟩ := (α.mem.1 f.2).2
  exact ⟨_, c.image (continuous_const_mul x⁻¹), fun g n => let ⟨c, a, j, b, e⟩ := k _ n; ⟨_, ⟨c, a, rfl⟩, j, b, by simp [mul_assoc, e]⟩⟩⟩⟩

theorem fin (f : M) : (support fun c : G ⧸ Γ.J => f.1 c.out).Finite := by
  obtain ⟨C, c, k⟩ := (α.mem.1 f.2).2
  have := QuotientGroup.discreteTopology Γ.isOpen
  exact (c.image (QuotientGroup.continuous_mk (N := Γ.J))).finite_of_discrete.subset fun q n =>
    let ⟨c, a, j, b, e⟩ := k _ n; ⟨c, a, by rw [← QuotientGroup.mk_mul_of_mem c b, e, QuotientGroup.out_eq']⟩

def cut (S : Set (G ⧸ Γ.J)) : Module.End R M where
  toFun f := ⟨fun g => if (g : G ⧸ Γ.J) ∈ S then f.1 g else 0, α.mem.2 ⟨fun j h g => by simp [h, α.eqv f h, apply_ite (α.A 0 j)],
    (α.mem.1 f.2).2.imp fun _ h => ⟨h.1, fun g n => h.2 g (ite_ne_right_iff.1 n).2⟩⟩⟩
  map_add' _ _ := by ext; simp [ite_add_ite]
  map_smul' _ _ := by ext; simp

theorem sum_cut (f : M) : ∑ c ∈ (α.fin f).toFinset, α.cut {c} f = f := by
  ext g
  suffices f.1 (g : G ⧸ Γ.J).out = 0 → 0 = f.1 g by simpa [cut, Finset.sum_apply]
  intro z
  simpa [z] using (α.eqv f (QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ Γ.J))) (g : G ⧸ Γ.J).out).symm

variable (F) in
def cv : M →ₗ[R] G → W' :=
  have k (f : M) (a) : (support fun c : G ⧸ Γ.J => F (c.out⁻¹ * a) (f.1 c.out)).Finite := (α.fin f).subset fun c n (z : f.1 c.out = 0) => n (by simp [z])
  { toFun f a := ∑ᶠ c : G ⧸ Γ.J, F (c.out⁻¹ * a) (f.1 c.out)
    map_add' f g := funext fun a => by simpa using finsum_add_distrib (k f a) (k g a)
    map_smul' r f := funext fun a => by simpa using (smul_finsum' r (k f a)).symm }

theorem convolution_mul_eq_map (L : Module.End R W') (h : ∀ g r, F (g * x) r = L (F g r)) : α.cv F f (a * x) = L (α.cv F f a) :=
  .trans (finsum_congr fun c => by rw [← mul_assoc, h]; rfl)
    (L.toAddMonoidHom.map_finsum (f := fun c : G ⧸ Γ.J => F (c.out⁻¹ * a) (f.1 c.out)) ((α.fin f).subset fun c n (z : f.1 c.out = 0) => n (by simp [z]))).symm

theorem exists_mul_eq_of_convolution_ne_zero {S : Set G} (z : ∀ g ∉ S, F g = 0) (h : α.cv F f a ≠ 0) : ∃ x, f.1 x ≠ 0 ∧ ∃ y ∈ S, x * y = a := by
  obtain ⟨c, n⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  exact ⟨c.out, fun z => n (by simp [z]), c.out⁻¹ * a, by_contra fun k => n (by simp [z _ k]), by simp⟩

variable (F) in
structure Ker : Prop where
  off : ∀ g ∉ Γ.SubgroupProductSet, F g = 0
  eqv : ∀ j ∈ Γ.J, ∀ x ∈ Γ.SubgroupProductSet, ∀ r, F (j * x) r = F x (α.A 0 j r)

namespace Ker
variable {α} (h : α.Ker F)
include h

theorem term (g : G) : F ((g : G ⧸ Γ.J).out⁻¹ * a) (f.1 (g : G ⧸ Γ.J).out) = F (g⁻¹ * a) (f.1 g) := by
  obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul Γ.J g
  rw [e, α.eqv f j.2]
  by_cases m : (g * j)⁻¹ * a ∈ Γ.SubgroupProductSet
  · rw [← h.eqv j j.2 _ m]; simp [mul_assoc]
  · rw [h.off _ m, h.off (g⁻¹ * a) fun k => m (by simpa [mul_assoc] using Γ.mul_mem_subgroupProductSet (Γ.zero.2 j⁻¹.2) k)]; rfl

theorem lt : α.cv F (α.lt x f) a = α.cv F f (x * a) := finsum_eq_of_bijective _ (MulAction.bijective x) <| QuotientGroup.forall_mk.2 fun g =>
  (h.term g).trans (.trans (by simp [mul_assoc, Act.lt]) (h.term (x * g)).symm)

theorem key (s : ∀ g, f.1 g ≠ 0 → g ∈ Γ.X n) (hx : x ∈ Γ.X n) (hy : y ∈ Γ.SubgroupProductSet) : α.cv F f (x * y) = F y (f.1 x) := by
  refine (finsum_eq_single _ (x : G ⧸ Γ.J) fun c => not_imp_comm.1 fun n => ?_).trans ((h.term x).trans (by simp))
  exact c.out_eq'.symm.trans (QuotientGroup.eq.2 (Γ.sep (g := x * y) (s _ fun z => n (by rw [z, map_zero])) hx (by_contra fun k => n (by rw [h.off _ k]; rfl)) (by simpa)))
end Ker

def E (n : ι → ℕ) (x : G) : Module.End R W := if x ∈ Γ.D n then α.A n x else 0

theorem E_mul (hx : x ∈ Γ.D n) (hy : y ∈ Γ.SubgroupProductSet) (r) : α.E (n + m) (x * y) r = α.E m y (α.A n x r) := by
  by_cases k : y ∈ Γ.D m
  · rw [E, E, if_pos k, if_pos (Γ.mul le_rfl hx k), α.mul hx k]
  · rw [E, E, if_neg k, if_neg (mt (Γ.cancel hx hy) k)]; rfl

theorem kerE (n) : α.Ker (α.E n) := ⟨fun _ h => if_neg (mt Γ.mem_subgroupProductSet_of_mem_D h), fun j a x b r => by rw [← α.E_mul (Γ.zero.2 a) b, zero_add]⟩

theorem U_ne : α.cv (α.E n) f a ≠ 0 → ∃ x, f.1 x ≠ 0 ∧ ∃ y ∈ Γ.D n, x * y = a := α.exists_mul_eq_of_convolution_ne_zero fun _ h => if_neg h

def U (n : ι → ℕ) : Module.End R M := (α.cv (α.E n)).codRestrict _ fun f => by
  obtain ⟨⟨C, c, k⟩, C', c', k'⟩ := And.intro (α.mem.1 f.2).2 Γ.cpt
  refine α.mem.2 ⟨fun j h g => α.convolution_mul_eq_map _ fun x r => ?_, _, (c.mul c').image (continuous_mul_const (Γ.t n)), fun g ne => ?_⟩
  · simp only [E, Γ.right h]; split_ifs with m
    exacts [α.mul m (Γ.zero.2 h) r, (map_zero _).symm]
  · obtain ⟨x, nx, y, m, rfl⟩ := α.U_ne ne
    obtain ⟨c, a, j, b, rfl⟩ := k x nx
    obtain ⟨d, a', i, b', e⟩ := k' n _ (Γ.D_X (Γ.left b m))
    exact ⟨_, ⟨_, Set.mul_mem_mul a a', rfl⟩, i, b', by simp only [mul_assoc, ← e]⟩

theorem U_supp {H} (le : Γ.J ≤ H) (s : ∀ g, f.1 g ≠ 0 → g ∈ Γ.cell H n) (m g) (h : (α.U m f).1 g ≠ 0) : g ∈ Γ.cell H (n + m) :=
  let ⟨x, a, _, b, e⟩ := α.U_ne h; e ▸ Γ.mul le (s x a) b

theorem U_key (s : ∀ g, f.1 g ≠ 0 → g ∈ Γ.X n) (hx : x ∈ Γ.X n) (hy : y ∈ Γ.D m) : (α.U m f).1 (x * y) = α.A m y (f.1 x) :=
  ((α.kerE m).key s hx (Γ.mem_subgroupProductSet_of_mem_D hy)).trans (by rw [E, if_pos hy])

theorem U_eq {κ : Type} [Fintype κ] (x : κ → G) (m : ∀ i, x i ∈ Γ.D n) (h : ∀ y ∈ Γ.D n, ∃! i, y * (x i)⁻¹ ∈ Γ.J) :
    (α.U n f).1 a = ∑ i, α.A n (x i) (f.1 (a * (x i)⁻¹)) := by
  refine (finsum_eq_sum_of_support_subset _ (s := .image (fun i => ((a * (x i)⁻¹ : G) : G ⧸ Γ.J)) .univ) fun c ne => ?_).trans ?_
  · obtain ⟨i, k, -⟩ := h (c.out⁻¹ * a) (by_contra fun k => ne (by simp [E, k]))
    exact Finset.mem_image.2 ⟨i, by simp, (QuotientGroup.eq.2 (mul_assoc _ a _ ▸ k)).symm.trans c.out_eq'⟩
  rw [Finset.sum_image fun i _ j _ e => (h _ (m i)).unique (by simp) (by simpa [mul_assoc] using QuotientGroup.eq.1 e)]
  exact Finset.sum_congr rfl fun i _ => ((α.kerE n).term _).trans (by simp [E, m i])

theorem cv_U_eq_cv (h : α.Ker F) (h' : α.Ker F') (e : ∀ x ∈ Γ.D n, ∀ y ∈ Γ.SubgroupProductSet, ∀ r, F' (x * y) r = F y (α.A n x r)) (f) : α.cv F (α.U n f) = α.cv F' f := by
  have key (f : M) (s : ∀ g, f.1 g ≠ 0 → g ∈ Γ.D 0) (a) : α.cv F (α.U n f) a = α.cv F' f a := by
    have s' := α.U_supp le_rfl s n
    rw [zero_add] at s'
    by_cases m : a ∈ Γ.SubgroupProductSet
    · obtain ⟨x, hx, y, hy, rfl⟩ : ∃ x ∈ Γ.D n, ∃ y ∈ Γ.SubgroupProductSet, x * y = a :=
        let ⟨j, c, b, d, e⟩ := m; ⟨_, Γ.left c (Γ.t_mem n), _, Γ.mem_subgroupProductSet_of_mem_B (mul_mem (inv_mem (Γ.good n).mem) d), by simpa [mul_assoc]⟩
      have o := Γ.D_X (Γ.zero.2 (one_mem _))
      rw [h.key (fun g n => Γ.D_X (s' g n)) (Γ.D_X hx) hy, ← one_mul x, α.U_key (fun g n => Γ.D_X (s g n)) o hx, mul_assoc, h'.key (fun g n => Γ.D_X (s g n)) o m, e x hx y hy]
    · have z {F : G → W →ₗ[R] W'} (h : α.Ker F) {f : M} {n} (s : ∀ g, f.1 g ≠ 0 → g ∈ Γ.D n) : α.cv F f a = 0 :=
        by_contra fun k => let ⟨x, a, y, b, e⟩ := α.exists_mul_eq_of_convolution_ne_zero h.off k; m (e ▸ Γ.mul_mem_subgroupProductSet (s x a) b)
      rw [z h s', z h' s]
  rw [← α.sum_cut f, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl (QuotientGroup.forall_mk.2 fun x _ => funext fun a => ?_)
  rw [← mul_inv_cancel_left x a, ← h.lt, ← h'.lt, ← key _ fun g ne => Γ.zero.2 (by_contra fun k => ne (by simp [lt, cut, QuotientGroup.eq, k]))]
  exact congrArg (α.cv F · _) (Subtype.ext (funext fun _ => (α.kerE n).lt.symm))

variable (Γ M) in
def Y (n : ι → ℕ) : Submodule R M := ⟨⟨⟨{f | ∀ g, f.1 g ≠ 0 → g ∈ Γ.X n}, fun {f f'} a b g h => (support_add f.1 f'.1 h).elim (a g) (b g)⟩, by simp⟩,
  fun r f a g h => a g (right_ne_zero_of_smul (a := r) h)⟩

theorem graded : Graded α.U (Y Γ M) := by
  have out (g : G) (n) : (g : G ⧸ Γ.J).out ∈ Γ.X n ↔ g ∈ Γ.X n := let ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul Γ.J g; e ▸ Γ.right j.2
  refine ⟨⟨fun f => ?_, fun n m f => Subtype.ext (α.cv_U_eq_cv (α.kerE m) (α.kerE _) (fun _ a _ => α.E_mul a) f).symm⟩, fun m s => α.U_supp Γ.le s m,
    fun a k => ⟨α.cut {c | ∃ n, c.out ∈ Γ.X n ∧ n a < k}, fun {n f} s => ?_⟩, fun f => ?_⟩
  · ext a
    rw [α.U_eq (fun _ : Unit => 1) (by simp [Γ.zero]) (by simp [Γ.zero])]; simp [α.one.self_of_nhds]
  · ext g
    by_cases z : f.1 g = 0
    · split_ifs <;> simp [cut, z]
    have this (m) : g ∈ Γ.X m ↔ n = m := ⟨Γ.deg_eq (s g z), (· ▸ s g z)⟩
    split_ifs with h <;> simp only [cut, LinearMap.coe_mk, AddHom.coe_mk, Set.mem_setOf, out, this, exists_eq_left', h] <;> rfl
  obtain ⟨C, c, k⟩ := (α.mem.1 f.2).2
  refine (Γ.exists_far c).imp fun n h => α.sum_cut (α.U n f) ▸ sum_mem fun q ne => ?_
  obtain ⟨x, ne, y, m, e⟩ := α.U_ne ((α.fin (α.U n f)).mem_toFinset.1 ne)
  obtain ⟨c, a, j, b, rfl⟩ := k x ne
  obtain ⟨m, h⟩ := h c a _ (Γ.left b m)
  refine le_iSup (Y Γ M) m fun g ne => ?_
  obtain rfl : g = q := by_contra fun k => ne (if_neg k)
  rwa [← out, ← e, mul_assoc]

theorem exists_phi : ∃ F : G → W →ₗ[R] R, (∀ g ∉ Γ.SubgroupProductSet, F g = 0) ∧ F 1 = α.lam ∧ (∀ (b : Γ.B) g r, F (g * b) r = α.χ b * F g r) ∧
    ∀ n, ∀ x ∈ Γ.D n, ∀ y ∈ Γ.SubgroupProductSet, ∀ r, F (x * y) r = F y (α.A n x r) := by
  obtain ⟨F, off, h⟩ : ∃ F : G → W →ₗ[R] R, (∀ g ∉ Γ.SubgroupProductSet, F g = 0) ∧ ∀ x : Γ.J × Γ.B, F (x.1 * x.2) = α.χ x.2 • α.lam ∘ₗ α.A 0 x.1 := by
    refine ⟨extend (fun x : Γ.J × Γ.B => x.1.1 * x.2) (fun x => α.χ x.2 • α.lam ∘ₗ α.A 0 x.1) 0,
      fun g n => extend_apply' _ _ _ fun ⟨x, e⟩ => n ⟨_, x.1.2, _, x.2.2, e⟩, FactorsThrough.extend_apply ?_ _⟩
    rintro ⟨i, a⟩ ⟨j, b⟩ e
    obtain ⟨b, rfl⟩ := mul_right_surjective a b
    have e : i.1 = j * b := by simpa [← mul_assoc] using e
    have m : b.1 ∈ Γ.J := (mul_mem_cancel_left j.2).1 (e ▸ i.2)
    have := α.mul (Γ.zero.2 j.2) (Γ.zero.2 m)
    rw [add_zero] at this
    ext r; simp [e, this, α.hw 0 b (by simpa)]; ring
  replace h {j} (m : j ∈ Γ.J) (b : Γ.B) (r) : F (j * b) r = α.χ b * α.lam (α.A 0 j r) := LinearMap.congr_fun (h (⟨j, m⟩, b)) r
  have rt (b : Γ.B) (g r) : F (g * b) r = α.χ b * F g r := by
    by_cases m : g ∈ Γ.SubgroupProductSet
    · obtain ⟨j, m, c, k, rfl⟩ := m
      lift c to Γ.B using k
      rw [mul_assoc, ← Γ.B.coe_mul, h m, h m, map_mul]; ring
    · simp [off g m, off (g * b) fun ⟨j, a, c, k, e⟩ => m ⟨j, a, _, mul_mem k (inv_mem b.2), by simp [← mul_assoc, e]⟩]
  refine ⟨F, off, LinearMap.ext (by simpa [α.one.self_of_nhds] using h (one_mem _) 1), rt, ?_⟩
  rintro n x hx _ ⟨j, m, b, k, rfl⟩ r
  lift b to Γ.B using k
  obtain ⟨i, a, β, c, u, e⟩ := Γ.nf le_rfl ((Γ.right m).2 hx)
  rw [← mul_assoc, rt, h m, ← α.mul hx (Γ.zero.2 m), add_comm, ← e, mul_assoc, α.mul (Γ.zero.2 a) ((Γ.right c).2 (Γ.t_mem n)),
    h a ⟨_, mul_mem (Γ.good n).mem u⟩, α.hw n ⟨_, mul_mem (Γ.good n).mem u⟩ (by simpa)]

theorem lift {φ : G → R} (h : ∀ (b : Γ.B) g, φ (g * b) = α.χ b * φ g) (sm : ∀ᶠ x in 𝓝 1, ∀ g, φ (x * g) = φ g) (e : W) :
    ∃ n, ∃ f ∈ Y Γ M n, ∀ x ∈ Γ.X n, α.lam (f.1 x) = α.lam e * φ x := by
  obtain ⟨C, c, k⟩ := Γ.cpt
  have o : ∀ᶠ z in 𝓝 1, ∀ c ∈ C, φ (c * z) = φ c := c.eventually_forall_of_forall_eventually fun c _ =>
    ((Continuous.tendsto' (f := fun x : G × G => x.2 * x.1 * x.2⁻¹) (by fun_prop) (1, c) 1 (by simp)).eventually sm).mono fun x h => by simpa using h x.2
  obtain ⟨n, s⟩ := Γ.small _ (o.and (α.one.and (Γ.isOpen.mem_nhds Γ.J.one_mem)))
  have : ∀ q : G ⧸ Γ.J, ∃ f : G → W, ∀ x ∈ Γ.X n, x = q → α.lam (f x) = α.lam e * φ x ∧ ∀ j ∈ Γ.J, f (x * j) = α.A 0 j (f x) := fun q => by
    by_cases! m : ∀ x ∈ Γ.X n, x ≠ q
    · exact ⟨0, fun x a b => (m x a b).elim⟩
    obtain ⟨x, m, rfl⟩ := m
    obtain ⟨c, a, i, b, rfl⟩ := k n x m
    refine ⟨fun x => φ c • α.A n (c⁻¹ * x) e, (mul_left_surjective (c * Γ.t n)).forall.2 fun j _ q => ?_⟩
    have hj : j ∈ Γ.J := by simpa [mul_assoc, mul_mem_cancel_right b] using QuotientGroup.eq.1 q
    have d : _ ∈ Γ.D n := (Γ.right hj).2 (Γ.t_mem n)
    refine ⟨?_, fun i b => by simp [← α.mul d (Γ.zero.2 b), mul_assoc]⟩
    obtain ⟨z, ⟨o, l, hz⟩, u⟩ := s j hj
    replace d := Γ.left (Γ.J.inv_mem hz) d
    have e₁ := α.mul (Γ.zero.2 hz) d e
    have e₂ := h ⟨_, u⟩ (c * z)
    simp only [mul_assoc, mul_inv_cancel_left, zero_add, o c a, l] at e₁ e₂
    simp only [mul_assoc, inv_mul_cancel_left, e₁, e₂, map_smul]
    rw [α.hw n ⟨_, u⟩ (by simpa using Γ.of_B (Γ.D_X d) (one_mem _) (by simpa)), smul_eq_mul, Module.End.one_apply]; ring
  choose f hf using this
  refine ⟨n, ⟨fun x => if x ∈ Γ.X n then f x x else 0, α.mem.2 ⟨fun j m g => ?_, _, c.image (continuous_mul_const (Γ.t n)),
    fun g ne => Set.exists_mem_image.2 (k n g (ite_ne_right_iff.1 ne).1)⟩⟩, fun g ne => (ite_ne_right_iff.1 ne).1, fun x m => by simpa [m] using (hf _ x m rfl).1⟩
  simp only [Γ.right m, QuotientGroup.mk_mul_of_mem g m]; split_ifs with a
  exacts [(hf _ g a rfl).2 j m, (map_zero _).symm]

omit α in
open Sh CategoryTheory in
theorem main [Fintype ι] [DecidableEq ι] {H : Type} [Group H] {𝔅 : Set (G × H × R)} {𝔓 : Set (G × Unit × R)} {V : Rep.{0} R H} (α : Act Γ (indSub 𝔅 V)) {c : ι → R} {u : R}
    (ps : ∀ φ : G → R, φ ∈ indSub 𝔓 (.trivial R Unit R) ↔ (∀ (b : Γ.B) g, φ (g * b) = α.χ b * φ g) ∧ ∀ᶠ x in 𝓝 1, ∀ g, φ (x * g) = φ g)
    (d : ∀ a, c a ∣ u) (O : ι → ((ind 𝔅).obj V ⟶ (ind 𝔅).obj V)) (hO : ∀ a x, (O a).hom x = c a • (α.U (Pi.single a 1) x - x))
    (onto : ∃ e, α.lam e = u) (inj : ∃ m, ∀ r, α.lam r = 0 → u • α.A m (Γ.t m) r = 0) :
    ∃ f : kos.obj (.of (Sh.one.obj _) fun a => Sh.one.map (O a)) ⟶ Sh.one.obj ((ind 𝔓).obj (.trivial R Unit R)), IsIsogenyQuasiIsoUpToScalar (u * (u * (u * u) ^ 2 ^ Fintype.card ι)) f := by
  obtain ⟨F, off, o, rt, ml⟩ := α.exists_phi
  have h : α.Ker F := ⟨off, fun j m => ml 0 j (Γ.zero.2 m)⟩
  replace rt (f) (b : Γ.B) (g) : α.cv F f (g * b) = α.χ b * α.cv F f g := α.convolution_mul_eq_map (α.χ b • 1) (rt b)
  have key {n f x} (s : f ∈ Y Γ _ n) (m : x ∈ Γ.X n) : α.cv F f x = α.lam (f.1 x) := by simpa [o] using h.key s m (Γ.mem_subgroupProductSet_of_mem_B (one_mem _))
  have mem (f) : α.cv F f ∈ indSub 𝔓 (.trivial R Unit R) := (ps _).2 ⟨rt f, f.2.2.1.mono fun x e g => by rw [← h.lt, show α.lt x f = f from Subtype.ext (funext e)]⟩
  refine qIsog (M := (ind 𝔅).obj V) α.graded d O hO (Rep.ofHom ⟨(α.cv F).codRestrict _ mem, fun g => LinearMap.ext fun f => Subtype.ext (funext fun a => h.lt (x := g⁻¹) (f := f))⟩)
    (fun n f => Subtype.ext (α.cv_U_eq_cv h h (ml n) f)) (fun n f s z => inj.imp fun m k => Subtype.ext (funext fun g => by_contra fun ne => ne ?_)) fun φ => ?_
  · obtain ⟨x, a, j, b, rfl⟩ := α.U_supp Γ.le s m g (right_ne_zero_of_smul (a := u) ne)
    have hx := Γ.left a (Γ.t_mem n)
    change u • (α.U m f).1 _ = 0
    rw [α.eqv _ b, Γ.t_add, ← mul_assoc, α.U_key s hx (Γ.t_mem m), ← map_smul, k _ ((key s hx).symm.trans (congrFun (congrArg Subtype.val z) _)), map_zero]
  · obtain ⟨e, rfl⟩ := onto
    obtain ⟨eq, sm⟩ := (ps φ.1).1 φ.2
    obtain ⟨n, f, s, k⟩ := α.lift eq sm e
    refine ⟨f, Subtype.ext (funext fun g => ?_)⟩
    obtain ⟨x, m, b, rfl⟩ : ∃ x ∈ Γ.X n, ∃ b : Γ.B, x * b = g :=
      let ⟨k, _, a, b⟩ := Γ.iwasawaDecomposition₅.choose_spec.2 g; ⟨_, Γ.left a (Γ.t_mem n), ⟨_, mul_mem (inv_mem (Γ.good n).mem) b⟩, by simp [mul_assoc]⟩
    change α.cv F f _ = α.lam e * φ.1 _
    rw [rt, eq, key s m, k x m, mul_left_comm]

end ArtinAllFields.EF.An.OrdinaryResolution.Act
