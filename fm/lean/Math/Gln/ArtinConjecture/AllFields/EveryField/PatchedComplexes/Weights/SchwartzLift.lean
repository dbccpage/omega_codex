import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.CompactInduction
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Sh.WeightEigenvalues
open Function Filter Topology _root_.ArtinAllFields.Cx.Ind
variable {G k R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing k] [CommRing R] [Algebra k R] (H J : Subgroup G) (t : ℕ → G)

structure Contr : Prop where
  isOpen : IsOpen (J : Set G)
  isCompact : IsCompact (J : Set G)
  big : ∀ C, IsCompact C → ∀ᶠ n in atTop, ∀ h ∈ C, h ∈ H → t n * h * (t n)⁻¹ ∈ J
  small : ∀ V ∈ 𝓝 1, ∀ᶠ n in atTop, ∀ x, t n * x * (t n)⁻¹ ∈ J → ∃ h ∈ H, t n * h * (t n)⁻¹ ∈ J ∧ x * h ∈ V

def cls (n : ℕ) (c : G) : G ⧸ J := ↑(c * (t n)⁻¹)

structure Lifts (f : G → k) (g : ℕ → G ⧸ J → k) : Prop where
  eq : ∀ C, IsCompact C → ∀ᶠ n in atTop, ∀ c ∈ C, g n (cls J t n c) = f c
  supp : ∃ C, IsCompact C ∧ ∀ n, support (g n) ⊆ cls J t n '' C

variable {H J t} {f f' : G → k} {g g' : ℕ → G ⧸ J → k}

theorem cls_eq {n a b} : cls J t n a = cls J t n b ↔ t n * (a⁻¹ * b) * (t n)⁻¹ ∈ J := by simp [cls, QuotientGroup.eq, mul_assoc]
theorem cls_mul (n x a) : cls J t n (x * a) = x • cls J t n a := congrArg QuotientGroup.mk (mul_assoc ..)

theorem Lifts.op (a : Lifts J t f g) (b : Lifts J t f' g') (o : k → k → k) (z : o 0 0 = 0) : Lifts J t (fun x => o (f x) (f' x)) fun n q => o (g n q) (g' n q) := by
  obtain ⟨⟨C, c, s⟩, C', c', s'⟩ := And.intro a.2 b.2
  exact ⟨fun C c => ((a.1 C c).and (b.1 C c)).mono fun n h x m => congrArg₂ o (h.1 x m) (h.2 x m), _, c.union c',
    fun n => Set.image_union .. ▸ (support_binop_subset o z _ _).trans (Set.union_subset_union (s n) (s' n))⟩

theorem Lifts.unique (a : Lifts J t f g) (b : Lifts J t f g') : ∀ᶠ n in atTop, ∀ q, g n q = g' n q := by
  obtain ⟨e, C, c, s⟩ := a.op b (· - ·) (by simp)
  refine (e C c).mono fun n e q => not_not.1 fun ne => ?_
  obtain ⟨x, m, rfl⟩ := s n (sub_ne_zero.2 ne)
  exact ne (by simpa [sub_eq_zero] using e x m)

theorem Lifts.left (a : Lifts J t f g) (x : G) : Lifts J t (fun a => f (x⁻¹ * a)) fun n q => g n (x⁻¹ • q) := by
  obtain ⟨e, C, c, s⟩ := a
  refine ⟨fun C c => (e _ (c.smul x⁻¹)).mono fun n e y m => by rw [← cls_mul]; exact e _ ⟨y, m, rfl⟩, _, c.smul x, fun n q ne => ?_⟩
  obtain ⟨y, m, e⟩ := s n ne
  exact ⟨x * y, ⟨y, m, rfl⟩, by rw [cls_mul, e, smul_inv_smul]⟩

namespace Contr
variable (h : Contr H J t)
include h

theorem exists_lifts (i : IsInd (1 : H →* kˣ) f) : ∃ g : ℕ → G ⧸ J →₀ k, Lifts J t f (g ·) := by
  obtain ⟨C₀, c₀, su⟩ := i.cpt
  have := QuotientGroup.discreteTopology h.isOpen
  let g (n q) := if e : q ∈ cls J t n '' C₀ then f e.choose else 0
  have s (n) : support (g n) ⊆ cls J t n '' C₀ := support_subset_iff'.2 fun _ m => dif_neg m
  refine ⟨fun n => .ofSupportFinite (g n) ((c₀.image (QuotientGroup.continuous_mk.comp (continuous_mul_const (t n)⁻¹))).finite_of_discrete.subset (s n)), fun C c => ?_, C₀, c₀, s⟩
  have V : ∀ᶠ v in 𝓝 1, ∀ x ∈ C, f (x * v) = f x := c.eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [(i.lc.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, x), (i.lc.comp_continuous continuous_snd).eventually_eq ((1 : G), x)] with z a b
    exact a.trans (by simpa using b.symm)
  filter_upwards [h.small _ V, h.big _ (c.inv.mul c₀)] with n sm big x m
  simp only [Finsupp.ofSupportFinite_coe, g]
  split_ifs with e
  · obtain ⟨u, hu, -, v⟩ := sm _ (cls_eq.1 e.choose_spec.2.symm)
    generalize e.choose = y at v ⊢
    rw [← v x m]; simpa [mul_assoc] using (i.eqv y ⟨u, hu⟩).symm
  · by_contra ne
    obtain ⟨u, hu⟩ := su x (Ne.symm ne)
    exact e ⟨_, hu, (cls_eq.2 (big _ (Set.mul_mem_mul (Set.inv_mem_inv.2 m) hu) (by simp))).symm⟩

theorem sum_lifts (i : IsInd (1 : H →* kˣ) f) {g : ℕ → G ⧸ J →₀ k} (l : Lifts J t f (g ·)) :
    ∀ᶠ n in atTop, ∀ a, ((g n).sum fun q r => if ∃ u ∈ H, cls J t n (a * u) = q then r else 0) = f a := by
  obtain ⟨C₀, c₀, su⟩ := i.cpt
  obtain ⟨e, C, c, s⟩ := l
  have c' := c₀.union (c.mul h.isCompact)
  filter_upwards [e _ c', h.small _ (h.isOpen.mem_nhds J.one_mem), h.big _ (c'.inv.mul c')] with n e sm big a
  have key (q) (ne : g n q ≠ 0) : (∃ u ∈ H, cls J t n (a * u) = q) → ∃ u ∈ H, a * u ∈ C₀ ∪ C * J ∧ cls J t n (a * u) = q := by
    rintro ⟨u, hu, rfl⟩
    obtain ⟨x, m, e⟩ := s n ne
    obtain ⟨v, hv, j, k⟩ := sm _ (cls_eq.1 e)
    exact ⟨u * v, mul_mem hu hv, .inr ⟨x, m, _, k, by simp [mul_assoc]⟩, (cls_eq.2 (by simpa [mul_assoc] using j)).symm⟩
  by_cases ex : ∃ u ∈ H, a * u ∈ C₀ ∪ C * J
  · obtain ⟨u, hu, m⟩ := ex
    refine (Finsupp.sum_eq_single (cls J t n (a * u)) (fun q ne d => if_neg fun k => ?_) (by simp)).trans ?_
    swap
    · rw [if_pos ⟨u, hu, rfl⟩, e _ m]; simpa using i.eqv a ⟨u, hu⟩
    obtain ⟨v, hv, m', rfl⟩ := key q ne k
    exact d (cls_eq.2 (big _ (Set.mul_mem_mul (Set.inv_mem_inv.2 m') m) (by simpa [mul_assoc] using mul_mem (inv_mem hv) hu)))
  · rw [show f a = 0 from not_not.1 fun ne => (su a ne).elim fun u m => ex ⟨u, u.2, .inl m⟩]
    exact Finset.sum_eq_zero fun q m => if_neg fun k => let ⟨u, hu, m, _⟩ := key q (Finsupp.mem_support_iff.1 m) k; ex ⟨u, hu, m⟩
end Contr

variable {B : Subgroup G} (χ : B →* Rˣ) (w : R →ₗ[k] k)

structure IsUniv : Prop where
  one : ∀ b, w (χ b) = if χ b = 1 then 1 else 0
  inj : ∀ r s, (∀ b, w (χ b • r) = w (χ b • s)) → r = s
  fin : ∀ r, ∃ T : Finset B, ∀ b, w (χ b • r) ≠ 0 → ∃ c ∈ T, χ c = χ b

variable {χ w}

theorem IsUniv.isInd (u : IsUniv χ w) {f : G → R} (i : IsInd χ f) : IsInd (1 : χ.ker.map B.subtype →* kˣ) (w ∘ f) := by
  obtain ⟨C, c, su⟩ := i.cpt
  choose T hT using u.fin
  have fin : (f '' C).Finite := by
    let _ : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    exact (c.image i.lc.continuous).finite_of_discrete
  refine ⟨?_, i.lc.comp w, _, c.mul ((fin.biUnion fun r _ => (T r).finite_toSet).image Subtype.val).isCompact, fun a ne => ?_⟩
  · rintro a ⟨_, b, m : χ b = 1, rfl⟩; simp [i.eqv, m]
  obtain ⟨b, m⟩ := su a fun z => ne (by simp [z])
  obtain ⟨b', m', e⟩ := hT (f (a * b)) b⁻¹ (by simpa [i.eqv] using ne)
  exact ⟨⟨_, b * b', by simp [e], rfl⟩, _, m, b', ⟨_, Set.mem_biUnion ⟨_, m, rfl⟩ m', rfl⟩, mul_assoc ..⟩

theorem IsUniv.exists_gen (u : IsUniv χ w) (h : Contr H J t) (triv : ∀ b : B, b.1 ∈ J → χ b = 1) (n) (ht : t n ∈ B) :
    ∃ e : G ⧸ J → G → R, (∀ q, IsInd χ (e q)) ∧ (∀ x q a, e (x • q) a = e q (x⁻¹ * a)) ∧
      ∀ q a, w (e q a) = if ∃ u ∈ χ.ker.map B.subtype, cls J t n (a * u) = q then 1 else 0 := by
  obtain ⟨e, pos, neg⟩ : ∃ e : G ⧸ J → G → R, (∀ {q a} (b : B), cls J t n (a * b) = q → e q a = χ b⁻¹) ∧ ∀ {q a}, (¬ ∃ b : B, cls J t n (a * b) = q) → e q a = 0 := by
    refine ⟨fun q a => extend (fun b : B => cls J t n (a * b)) (fun b => (χ b⁻¹ : R)) 0 q, ?_, fun n => extend_apply' _ _ _ n⟩
    rintro _ a b rfl
    refine FactorsThrough.extend_apply (f := fun b : B => cls J t n (a * b)) (fun b c e => ?_) _ b
    have := triv (⟨_, ht⟩ * (b⁻¹ * c) * ⟨_, ht⟩⁻¹) (by simpa [mul_assoc] using cls_eq.1 e)
    simp only [map_mul, map_inv, mul_inv_cancel_comm, inv_mul_eq_one] at this
    simp [this]
  have left (x q a) : e (x • q) a = e q (x⁻¹ * a) := by
    have k (b : B) : cls J t n (x⁻¹ * a * b) = q ↔ cls J t n (a * b) = x • q := by rw [mul_assoc, cls_mul, inv_smul_eq_iff]
    obtain ⟨b, m⟩ | m := em (∃ b : B, cls J t n (a * b) = x • q)
    · rw [pos b m, pos b ((k b).2 m)]
    · rw [neg m, neg (by simpa only [k])]
  have := QuotientGroup.discreteTopology h.isOpen
  refine ⟨e, fun q => ⟨fun a c => ?_, lc_of_smooth ?_, _, h.isCompact.smul q.out, fun a ne => ?_⟩, left, fun q a => ?_⟩
  · obtain ⟨b, m⟩ | m := em (∃ b : B, cls J t n (a * b) = q)
    · rw [pos b m, pos (c⁻¹ * b) (by simpa [mul_assoc])]; simp [Units.smul_def, mul_comm]
    · rw [neg m, neg fun ⟨b, k⟩ => m ⟨c * b, by simpa [mul_assoc] using k⟩, smul_zero]
  · filter_upwards [(stabilizer_isOpen G q).mem_nhds (one_mem _)] with x (m : x • q = q) a
    simpa [m] using left x q (x * a)
  · obtain ⟨b, m⟩ := not_not.1 (mt neg ne)
    exact ⟨b * ⟨_, ht⟩⁻¹, (mem_leftCoset_iff _).2 (by simpa [mul_assoc] using QuotientGroup.eq.1 (q.out_eq'.trans m.symm))⟩
  split_ifs with ex
  · obtain ⟨_, ⟨b, k : χ b = 1, rfl⟩, m⟩ := ex
    rw [pos b m, u.one, if_pos (by simpa)]
  obtain ⟨b, m⟩ | m := em (∃ b : B, cls J t n (a * b) = q)
  · rw [pos b m, u.one, if_neg fun k => ex ⟨b, ⟨b, by simpa using k, rfl⟩, m⟩]
  · rw [neg m, map_zero]
end ArtinAllFields.EF.Sh.WeightEigenvalues
