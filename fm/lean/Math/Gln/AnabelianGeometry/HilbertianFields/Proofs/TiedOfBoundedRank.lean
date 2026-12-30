import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open MulAction
namespace BoundarySplittingRank
variable {G E : Type} [Group G] [MulAction G E]

theorem exists_family_separated_on_finset {M : Set E} {B : Subgroup G}
    (h : ∀ S : Finset E, (∀ y ∈ S, y ∈ M) → ∃ b ∈ B, (∀ y ∈ S, b • y = y) ∧ ∃ x ∈ M, b • x ≠ x) (n : ℕ) :
    ∃ (S : Finset E) (b : Fin n → G), (∀ y ∈ S, y ∈ M) ∧ (∀ i, b i ∈ B ∧ ∃ y ∈ S, y ≠ b i • y) ∧
      ∀ i j, i ≠ j → ∃ y ∈ S, b i • y ≠ b j • y := by
  classical
  induction n with
  | zero => exact ⟨∅, Fin.elim0, by simp, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨S, b, h1, h2, h3⟩ := ih
    obtain ⟨c, hc, h4, x, hx, h5⟩ := h S h1
    have k : ∀ i, ∃ y ∈ insert x S, c • y ≠ b i • y := fun i => by
      obtain ⟨y, hy, e⟩ := (h2 i).2
      exact ⟨y, Finset.mem_insert_of_mem hy, by rwa [h4 y hy]⟩
    refine ⟨insert x S, Fin.cons c b, fun y hy => (Finset.mem_insert.1 hy).elim (fun e => e ▸ hx) (h1 y), fun i => ?_, fun i j => ?_⟩
    · refine Fin.cases ⟨hc, x, Finset.mem_insert_self _ _, h5.symm⟩ (fun i => ?_) i
      obtain ⟨y, hy, e⟩ := (h2 i).2
      exact ⟨(h2 i).1, y, Finset.mem_insert_of_mem hy, e⟩
    · refine Fin.cases (Fin.cases (fun e => absurd rfl e) (fun j _ => k j) j) (fun i => ?_) i
      refine Fin.cases (fun _ => (k i).imp fun y e => ⟨e.1, e.2.symm⟩) (fun j e => ?_) j
      obtain ⟨y, hy, e⟩ := h3 i j fun z => e (congrArg Fin.succ z)
      exact ⟨y, Finset.mem_insert_of_mem hy, e⟩

theorem ker_toPermHom_orbit_eq_normalCore (x : E) : (toPermHom G (orbit G x)).ker = (stabilizer G x).normalCore := by
  ext g
  constructor
  · intro h b
    have := congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 h) 
      (⟨b⁻¹ • x, mem_orbit x b⁻¹⟩ : orbit G x))
    change g • b⁻¹ • x = b⁻¹ • x at this
    rw [mem_stabilizer_iff, mul_smul, mul_smul, this, smul_inv_smul]
  · intro h
    refine MonoidHom.mem_ker.2 (Equiv.ext ?_)
    rintro ⟨_, c, rfl⟩
    have := h c⁻¹
    rw [mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at this
    exact Subtype.ext this

theorem disjoint_conjugates_on_orbit {S : Finset E} {x : E} {a : G} (ha : ∀ c : G, (∃ y ∈ S, c • y ≠ y) → a • c • x = c • x) {g h : G}
    (e : ∃ y ∈ S, g • y ≠ h • y) : (toPermHom G (orbit G x) (g * a * g⁻¹)).Disjoint (toPermHom G (orbit G x) (h * a * h⁻¹)) := by
  rintro ⟨_, c, rfl⟩
  obtain ⟨y, hy, e⟩ := e
  have k : ∀ f : G, c • y ≠ f • y → (f * a * f⁻¹) • c • x = c • x := fun f q => by
    have := ha (f⁻¹ * c) ⟨y, hy, fun z => q (by rwa [mul_smul, inv_smul_eq_iff] at z)⟩
    rw [mul_smul] at this
    rw [mul_smul, mul_smul, this, smul_inv_smul]
  by_cases q : c • y = g • y
  · exact Or.inr (Subtype.ext (k h (q ▸ e)))
  · exact Or.inl (Subtype.ext (k g q))
end BoundarySplittingRank
open BoundarySplittingRank

theorem tiedOfBoundedRank_of_disjointPermutations (h1 : HilbertianFields.TiedOfFiniteDeterminingSet) (h2 : HilbertianFields.DisjointPermutationsExponentAndCard) : HilbertianFields.TiedOfBoundedRank := by
  intro G E _ _ M B nB r fo mv hr
  by_cases q : ∃ S : Finset E, (∀ y ∈ S, y ∈ M) ∧ ∀ b ∈ B, (∀ y ∈ S, b • y = y) → ∀ x ∈ M, b • x = x
  · obtain ⟨S, a, b⟩ := q
    exact h1 G E M B S fo mv a b
  push Not at q
  obtain ⟨S, b, s1, s2, s3⟩ := exists_family_separated_on_finset q (r + 1)
  refine ⟨S, ∅, s1, fun x hx a _ ha => ?_⟩
  by_contra ne
  have : Finite (orbit G x) := fo x
  have n1 : orderOf (toPermHom G (orbit G x) a) ≠ 1 := fun z => by
    have := congrArg Subtype.val (DFunLike.congr_fun (orderOf_eq_one_iff.1 z) (⟨x, mem_orbit_self x⟩ : orbit G x))
    exact ne this
  obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd n1
  have o := orderOf_pow_orderOf_div (orderOf_pos _).ne' pd
  rw [← map_pow] at o
  generalize orderOf (toPermHom G (orbit G x) a) / p = m at o
  have ha' : ∀ c : G, (∃ y ∈ S, c • y ≠ y) → a ^ m • c • x = c • x := fun c hc =>
    pow_mem (show a ∈ stabilizer G (c • x) from ha c hc) m
  generalize a ^ m = a' at o ha'
  have oc : ∀ g : G, orderOf (toPermHom G (orbit G x) (g * a' * g⁻¹)) = p := fun g => by
    rw [map_mul, map_mul, map_inv]
    exact ((MulAut.conj (toPermHom G (orbit G x) g)).orderOf_eq _).trans o
  obtain ⟨H, hH⟩ : ∃ H, H = Subgroup.closure (Set.range fun i => (1 * a' * 1⁻¹) * (b i * a' * (b i)⁻¹)⁻¹) := ⟨_, rfl⟩
  obtain ⟨d1, d2⟩ := h2 _ p (r + 1) (toPermHom G (orbit G x) (1 * a' * 1⁻¹)) (fun i => toPermHom G (orbit G x) (b i * a' * (b i)⁻¹))
    (H.map (toPermHom G (orbit G x))) pp (oc 1) (fun i => ⟨oc _, disjoint_conjugates_on_orbit ha' (by simpa only [one_smul] using (s2 i).2)⟩)
    (fun i j e => disjoint_conjugates_on_orbit ha' (s3 i j e)) (by
      rw [hH, MonoidHom.map_closure, ← Set.range_comp]
      exact congrArg (fun f => Subgroup.closure (Set.range f)) (funext fun i => (map_mul _ _ _).trans (by rw [map_inv]))) inferInstance
  have l := hr x hx p pp H (by
    rw [hH, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    have := mul_mem (nB.conj_mem _ (s2 i).1 a') (inv_mem (s2 i).1)
    have e : a' * b i * a'⁻¹ * (b i)⁻¹ = (1 * a' * 1⁻¹) * (b i * a' * (b i)⁻¹)⁻¹ := by group
    rw [e] at this
    exact this) fun h hh => by
      rw [← ker_toPermHom_orbit_eq_normalCore, MonoidHom.mem_ker, map_pow]
      exact d1 _ (Subgroup.mem_map_of_mem _ hh)
  rw [← ker_toPermHom_orbit_eq_normalCore, Subgroup.relIndex_ker] at l
  exact absurd (d2.trans l) (not_le.2 (Nat.pow_lt_pow_right pp.one_lt r.lt_succ_self))

end HilbertianFields.HilbertianProofs
