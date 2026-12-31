import Mathlib
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
variable {R Q X : Type} [CommRing R] [Group Q] [AddCommGroup X] [Module R X] (ρ : Representation R Q X) (𝒦 : Set (Submodule R X))

structure IsSheaf : Prop where
  move : ∀ g, ∀ k ∈ 𝒦, k.comap (ρ g) ∈ 𝒦
  cut : ∀ x y, ∃ z, ∀ k ∈ 𝒦, z - (if y ∈ k then x else 0) ∈ k
  compact : ∀ x : ℕ → X, (∀ k ∈ 𝒦, Monotone (x · ∈ k)) → (∀ k ∈ 𝒦, ∃ n, x n ∈ k) → ∃ n, ∀ k ∈ 𝒦, x n ∈ k

def conj (g : Q) : Module.End R X →+* Module.End R X where
  toFun e := ρ g * e * ρ g⁻¹
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]

@[simp] theorem conj_apply (g e x) : conj ρ g e x = ρ g (e (ρ g⁻¹ x)) := rfl

def eig (H : Subgroup Q) (Ξ : Set Rˣ) (k : Submodule R X) : Set X := {x | ∀ h ∈ H, ∀ χ ∈ Ξ, (∀ y, ρ h y - χ.1 • y ∈ k) → ρ h x = χ.1 • x}

variable {ρ 𝒦} (sh : IsSheaf ρ 𝒦) (sep : ∀ x, (∀ k ∈ 𝒦, x ∈ k) → x = 0)
include sep

theorem ext_stalk {x y : X} (h : ∀ k ∈ 𝒦, k.mkQ x = k.mkQ y) : x = y := sub_eq_zero.1 (sep _ fun k m => (Submodule.Quotient.eq k).1 (h k m))

include sh

theorem IsSheaf.atom (F t : Finset X) : ∃ e : Module.End R X, ∀ k ∈ 𝒦, ∀ x, k.mkQ (e x) = if ∀ y ∈ F, y ∈ k ↔ y ∈ t then k.mkQ x else 0 := by
  induction F using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert y F _ ih =>
    obtain ⟨e, h⟩ := ih
    choose c hc using (sh.cut · y)
    replace hc (k) (m : k ∈ 𝒦) (x) : k.mkQ (c x) = k.mkQ (if y ∈ k then x else 0) := (Submodule.Quotient.eq k).2 (hc x k m)
    obtain ⟨L, rfl⟩ : ∃ L : Module.End R X, L = c := ⟨⟨⟨c, fun _ _ => ext_stalk sep fun k m => by simp only [map_add, hc k m]; split_ifs <;> simp⟩,
      fun _ _ => ext_stalk sep fun k m => by simp only [map_smul, hc k m]; split_ifs <;> simp⟩, rfl⟩
    refine ⟨(if y ∈ t then L else 1 - L) * e, fun k m x => ?_⟩
    by_cases a : y ∈ t <;> by_cases b : y ∈ k <;> simp [-Submodule.mkQ_apply, a, b, hc k m, h k m]

variable {Ξ : Set Rˣ} (fin : Ξ.Finite) {Good : Set X → Prop} (gd : ∀ g S T, Set.MapsTo (ρ g) S T → Good T → Good S)
include fin gd

theorem IsSheaf.step (H : Subgroup Q) {F : Set X} (hF : F.Finite) (st : ∀ h ∈ H, ∀ x ∈ F, ρ h x ∈ F) : ∃ m : Multiset (Module.End R X),
    (∀ h ∈ H, m.map (conj ρ h) = m) ∧ (∀ e ∈ m, Good (e '' F)) ∧ ∀ k ∈ 𝒦, ∀ x, x ∈ k ∨ Good (eig ρ H Ξ k) → x - m.sum x ∈ k := by
  obtain ⟨E, hE⟩ := ((fin.prod (hF.prod hF)).image fun a => a.2.1 - a.1.1 • a.2.2).exists_finset
  have sE {h} (m : h ∈ H) {y} (hy : y ∈ E) : ρ h y ∈ E := by
    obtain ⟨a, k, rfl⟩ := (hE _).1 hy
    exact (hE _).2 ⟨(a.1, ρ h a.2.1, ρ h a.2.2), ⟨k.1, st h m _ k.2.1, st h m _ k.2.2⟩, by simp⟩
  have all {h} (m : h ∈ H) (P : X → Prop) : (∀ y ∈ E, P (ρ h y)) ↔ ∀ y ∈ E, P y := ⟨fun a y k => by simpa using a _ (sE (inv_mem m) k), fun a y k => a _ (sE m k)⟩
  choose e he using sh.atom sep E
  have mv (h t) (k) (m : k ∈ 𝒦) (x) : k.mkQ (ρ h (e t x)) = if ∀ y ∈ E, ρ h y ∈ k ↔ y ∈ t then k.mkQ (ρ h x) else 0 := by
    simpa [apply_ite ((k.comap (ρ h)).mapQ k (ρ h) le_rfl)] using congrArg ((k.comap (ρ h)).mapQ k (ρ h) le_rfl) (he t _ (sh.move h k m) x)
  have cj {h} (m : h ∈ H) (t) : conj ρ h (e t) = e (t.image (ρ h)) := LinearMap.ext fun x => ext_stalk sep fun k n => by
    rw [conj_apply, mv _ _ k n, he _ k n]
    refine if_congr (.trans ?_ (all m _)) (by simp) rfl
    simp only [(ρ.apply_bijective h).1.mem_finset_image]
  let T := E.powerset.filter fun t => Good (e t '' F)
  have hT {t} : t ∈ T ↔ t ⊆ E ∧ Good (e t '' F) := by simp [T]
  refine ⟨T.1.map e, fun h m => ?_, Multiset.forall_mem_map_iff.2 fun t k => (hT.1 k).2, fun k m x o => ?_⟩
  · have : T.map ⟨_, Finset.image_injective (ρ.apply_bijective h).1⟩ = T := Finset.map_eq_of_subset <| Finset.subset_iff.2 <| Finset.forall_mem_map.2 fun t k =>
      hT.2 ⟨Finset.image_subset_iff.2 fun y l => sE m ((hT.1 k).1 l), gd h⁻¹ _ _ (by
        rintro _ ⟨x, l, rfl⟩
        exact ⟨_, st _ (inv_mem m) x l, by simp [← cj m]⟩) (hT.1 k).2⟩
    conv_rhs => rw [← this]
    simp [cj m]
  refine (Submodule.Quotient.eq k).1 (Eq.symm ?_ : k.mkQ x = k.mkQ ((∑ t ∈ T, e t) x))
  simp only [LinearMap.sum_apply, map_sum, he _ k m]
  obtain o | o := o
  · simp [(Submodule.Quotient.mk_eq_zero k).2 o]
  refine (Finset.sum_eq_single_of_mem (E.filter (· ∈ k)) (hT.2 ⟨Finset.filter_subset .., gd 1 _ _ ?_ o⟩)
    fun t a n => if_neg fun b => n (by ext y; have := @(hT.1 a).1 y; have := b y; rw [Finset.mem_filter]; tauto)).trans (if_pos (by simp +contextual))
  rintro _ ⟨x, hx, rfl⟩ h hh χ hχ sc
  rw [map_one, Module.End.one_apply]
  have key (l : Submodule R X) (a : ∀ y ∈ E, y ∈ l ↔ y ∈ E.filter (· ∈ k)) (x) (hx : x ∈ F) : ρ h x - χ.1 • x ∈ l :=
    have := (hE _).2 ⟨(χ, _, x), ⟨hχ, st h hh x hx, hx⟩, rfl⟩
    (a _ this).2 (Finset.mem_filter.2 ⟨this, sc x⟩)
  have same (l : Submodule R X) (a : ∀ y ∈ E, y ∈ l ↔ y ∈ E.filter (· ∈ k)) (y) (hy : y ∈ E) : ρ h y ∈ l ↔ y ∈ l := by
    have : ρ h y - χ.1 • y ∈ l := by
      obtain ⟨b, q, rfl⟩ := (hE _).1 hy
      convert sub_mem (key l a _ q.2.1) (l.smul_mem b.1.1 (key l a _ q.2.2)) using 1
      simp only [map_sub, map_smul]; module
    rw [← l.sub_mem_iff_left this, sub_sub_cancel]; exact l.smul_mem_iff' χ
  refine ext_stalk sep fun l n => ?_
  rw [mv _ _ l n, map_smul, he _ l n]
  by_cases a : ∀ y ∈ E, y ∈ l ↔ y ∈ E.filter (· ∈ k)
  · rw [if_pos a, if_pos fun y q => (same l a y q).trans (a y q), ← map_smul]; exact (Submodule.Quotient.eq l).2 (key l a x hx)
  · rw [if_neg a, smul_zero]
    exact if_neg fun b => a fun y q => ((all hh fun y => ρ h y ∈ l ↔ y ∈ l).1 (same (l.comap (ρ h)) b) y q).symm.trans (b y q)

theorem IsSheaf.exists_sum (H : ℕ → Subgroup Q) (orb : ∀ i x, ((ρ · x) '' H i).Finite) (cov : ∀ k ∈ 𝒦, ∃ i, Good (eig ρ (H i) Ξ k)) {F : Set X} (hF : F.Finite) :
    ∃ m : Multiset (Module.End R X), (∀ h, (∀ i, h ∈ H i) → m.map (conj ρ h) = m) ∧ (∀ e ∈ m, Good (e '' F)) ∧ ∀ x ∈ F, m.sum x = x := by
  choose m inv good van using fun i (j : Module.End R X) => sh.step sep fin gd (H i) (hF.biUnion fun x _ => orb i (j x)) fun h a y hy => by
    obtain ⟨x, k, g, b, rfl⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_iUnion₂.2 ⟨x, k, h * g, mul_mem a b, by simp⟩
  obtain ⟨s, s0, s1⟩ : ∃ s : ℕ → Multiset (Module.End R X), s 0 = 0 ∧ ∀ i, s (i + 1) = s i + (m i (1 - (s i).sum)).map (· * (1 - (s i).sum)) :=
    ⟨fun n => n.rec 0 fun i s => s + (m i (1 - s.sum)).map (· * (1 - s.sum)), rfl, fun _ => rfl⟩
  have nx (i k) (a : k ∈ 𝒦) (x) (o : x - (s i).sum x ∈ k ∨ Good (eig ρ (H i) Ξ k)) : x - (s (i + 1)).sum x ∈ k := by
    rw [s1, Multiset.sum_add, Multiset.sum_map_mul_right, Multiset.map_id', LinearMap.add_apply, ← sub_sub]
    exact van i _ k a _ o
  have (x : X) : ∀ᶠ n in Filter.atTop, (s n).sum x = x := by
    have mo (k) (a : k ∈ 𝒦) : Monotone fun i => x - (s i).sum x ∈ k := monotone_nat_of_le_succ fun i o => nx i k a x (.inl o)
    obtain ⟨n, h⟩ := sh.compact _ mo fun k a => (cov k a).elim fun i o => ⟨_, nx i k a x (.inr o)⟩
    exact (Filter.eventually_ge_atTop n).mono fun i l => (sub_eq_zero.1 (sep _ fun k a => mo k a l (h k a))).symm
  obtain ⟨n, h⟩ := (hF.eventually_all.2 fun x _ => this x).exists
  refine ⟨s n, fun g a => ?_, ?_, h⟩ <;> clear h
  · induction n with
    | zero => simp [s0]
    | succ i ih =>
      rw [s1, Multiset.map_add, ih]
      conv_rhs => rw [← inv i _ g (a i)]
      simp [map_multiset_sum, ih]
  · induction n with
    | zero => simp [s0]
    | succ i ih =>
      simp only [s1, Multiset.mem_add, Multiset.mem_map]
      rintro e (a | ⟨e, a, rfl⟩)
      · exact ih e a
      refine gd 1 _ _ ?_ (good _ _ e a)
      rintro _ ⟨x, k, rfl⟩
      exact ⟨_, Set.mem_iUnion₂.2 ⟨x, k, 1, one_mem _, rfl⟩, by simp⟩

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
