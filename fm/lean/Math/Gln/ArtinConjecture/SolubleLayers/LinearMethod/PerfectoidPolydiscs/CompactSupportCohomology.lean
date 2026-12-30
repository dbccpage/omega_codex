import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.SoftComplexes.Leray
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Cx
variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup A] [AddCommGroup B] {𝒞 : Cx X A} {𝒟 : Cx Y B}
  {Z U V : Set X} {Z' : Set Y} {k n : ℤ} {a b : A}

variable (𝒞 𝒟) in
structure IsHom (f : Y → X) (Z' : Set Y) (n : ℤ) (T : A →+ B) : Prop where
  cont : Continuous f
  deg : ∀ k, ∀ a ∈ 𝒞.deg k, T a ∈ 𝒟.deg (k + n)
  reg : ∀ k, ∀ a ∈ 𝒞.deg k, ∀ y ∈ Z', a ∈ 𝒞.reg (f y) → T a ∈ 𝒟.reg y
  null : ∀ k, ∀ a ∈ 𝒞.deg k, ∀ y ∈ Z', a ∈ 𝒞.null (f y) → T a ∈ 𝒟.null y
  d : ∀ k, ∀ a ∈ 𝒞.deg k, ∀ y ∈ Z', a ∈ 𝒞.reg (f y) → 𝒟.d (T a) - T (𝒞.d a) ∈ 𝒟.null y

theorem Closed.zero : 𝒞.Closed Z k 0 := ⟨SoftComplexes.chain_zero, by simp [NullOn]⟩
theorem Closed.add (h : 𝒞.Closed Z k a) (h' : 𝒞.Closed Z k b) : 𝒞.Closed Z k (a + b) := ⟨SoftComplexes.chain_add h.1 h'.1, fun x m => SoftComplexes.meq (add_mem (h.2 x m) (h'.2 x m))⟩
theorem Closed.neg (h : 𝒞.Closed Z k a) : 𝒞.Closed Z k (-a) := ⟨SoftComplexes.chain_neg h.1, fun x m => SoftComplexes.meq (neg_mem (h.2 x m))⟩
theorem Closed.sub (h : 𝒞.Closed Z k a) (h' : 𝒞.Closed Z k b) : 𝒞.Closed Z k (a - b) := sub_eq_add_neg a b ▸ h.add h'.neg
theorem Exact.zero : 𝒞.Exact Z k 0 := ⟨zero_mem _, 0, SoftComplexes.chain_zero, by simp [NullOn]⟩
theorem Exact.add (h : 𝒞.Exact Z k a) (h' : 𝒞.Exact Z k b) : 𝒞.Exact Z k (a + b) := 
  let ⟨d, _, c, e⟩ := h; let ⟨d', _, c', e'⟩ := h'; ⟨add_mem d d', _, SoftComplexes.chain_add c c', fun x m => SoftComplexes.meq (add_mem (e x m) (e' x m))⟩
theorem Exact.neg (h : 𝒞.Exact Z k a) : 𝒞.Exact Z k (-a) := let ⟨d, _, c, e⟩ := h; ⟨neg_mem d, _, SoftComplexes.chain_neg c, fun x m => SoftComplexes.meq (neg_mem (e x m))⟩
theorem Exact.sub (h : 𝒞.Exact Z k a) (h' : 𝒞.Exact Z k b) : 𝒞.Exact Z k (a - b) := sub_eq_add_neg a b ▸ h.add h'.neg
theorem Closed.restrict (h : 𝒞.Closed Z k a) (hV : ClosedIn V Z) : 𝒞.Closed V k a := ⟨SoftComplexes.chain_res h.1 hV, fun x m => h.2 x (hV.choose_spec.2.le m).1⟩
theorem Exact.restrict (h : 𝒞.Exact Z k a) (hV : ClosedIn V Z) : 𝒞.Exact V k a := 
  ⟨h.1, h.2.imp fun _ h => ⟨SoftComplexes.chain_res h.1 hV, fun x m => h.2 x (hV.choose_spec.2.le m).1⟩⟩

open SoftComplexes

theorem IsHom.toOver {f : Y → X} {T : A →+ B} (hT : 𝒞.IsHom 𝒟 f Z' n T) (hf : Set.MapsTo f Z' Z)
    (proper : ∀ V ⊆ Z, IsCompact V → ∃ K ⊆ Z', IsCompact K ∧ ∀ y ∈ Z' \ K, f y ∈ V → ∀ k, ∀ a ∈ 𝒞.deg k, a ∈ 𝒞.reg (f y) → T a ∈ 𝒟.null y)
    {S : Type} {g : X → S} {g' : Y → S} (e : ∀ y ∈ Z', g (f y) = g' y) : SoftComplexes.Over 𝒞 𝒟 Z Z' g g' n T :=
  ⟨fun ⟨d, r, V, s, c, z⟩ => ⟨hT.deg _ _ d, fun y m => hT.reg _ _ d y m (r _ (hf m)), (proper V s c).imp fun _ h => ⟨h.1, h.2.1, fun y m =>
      (em _).elim (h.2.2 y m · _ _ d (r _ (hf m.1))) fun v => hT.null _ _ d y m.1 (z _ ⟨hf m.1, v⟩)⟩⟩,
    fun c z y m => hT.null _ _ c.deg y m.1 (z _ ⟨hf m.1, (e y m.1).trans m.2⟩), fun c y m => hT.d _ _ c.deg y m (c.reg _ (hf m))⟩

namespace IsSoft
variable (h𝒞 : 𝒞.IsSoft)
include h𝒞
theorem closed (h : 𝒞.Exact Z k a) : 𝒞.Closed Z k a := by
  obtain ⟨d, b, c, e⟩ := h
  have c := SoftComplexes.closed_d h𝒞 c
  simpa using c.add (b := a - 𝒞.d b) ⟨⟨sub_mem d c.deg, fun x m => h𝒞.le x (e x m), ∅, by simpa⟩, fun x m => h𝒞.d_null _ _ (e x m)⟩
theorem closed_extend (hU : U ⊆ Z) (h : 𝒞.Closed U k a) (h0 : 𝒞.NullOn (Z \ U) a) : 𝒞.Closed Z k a := 
  ⟨SoftComplexes.chain_extend h𝒞 hU h.1 h0, fun x m => (em _).elim (h.2 x) fun n => h𝒞.d_null _ _ (h0 x ⟨m, n⟩)⟩
variable [T3Space X] [T3Space Y]
theorem exact_extend (hU : OpenIn U Z) (h : 𝒞.Exact U k a) (h0 : 𝒞.NullOn (Z \ U) a) : 𝒞.Exact Z k a := by
  obtain ⟨O, o, rfl⟩ := hU
  obtain ⟨d, b, c, e⟩ := h
  obtain ⟨b', c', e', z, -⟩ := SoftComplexes.exists_cut h𝒞 c o fun _ m => m.1.2
  refine ⟨d, b', SoftComplexes.chain_extend h𝒞 Set.inter_subset_left c' fun x m => z x fun k => m.2 ⟨m.1, k⟩, fun x m => ?_⟩
  by_cases k : x ∈ O
  exacts [meq (add_mem (e x ⟨m, k⟩) (h𝒞.d_null _ _ (e' x ⟨m, k⟩))), sub_mem (h0 x ⟨m, (k ·.2)⟩) (h𝒞.d_null _ _ (z x k))]
theorem exists_extend (hU : OpenIn U Z) (h : 𝒞.Chain U k a) : ∃ b, 𝒞.Chain U k b ∧ 𝒞.NullOn U (a - b) ∧ 𝒞.NullOn (Z \ U) b := by
  obtain ⟨O, o, rfl⟩ := hU
  exact (SoftComplexes.exists_cut h𝒞 h o fun _ m => m.1.2).imp fun _ h => ⟨h.1, h.2.1, fun x m => h.2.2.1 x fun k => m.2 ⟨m.1, k⟩⟩
theorem chain_open (hU : OpenIn U Z) (h : 𝒞.Chain Z k a) (h0 : 𝒞.NullOn (Z \ U) a) : 𝒞.Chain U k a := by
  obtain ⟨O, -, rfl⟩ := hU
  exact ⟨h.deg, fun x m => h.reg x m.1, {x ∈ Z | a ∉ 𝒞.null x}, fun x m => of_not_not fun k => m.2 (h0 x ⟨m.1, k⟩), SoftComplexes.supp h𝒞 h,
    fun x m => of_not_not fun k => m.2 ⟨m.1.1, k⟩⟩
variable (hZ : IsSpace Z)
include hZ
theorem exists_lift (hV : ClosedIn V Z) (h : 𝒞.Chain V k a) : ∃ b, 𝒞.Chain Z k b ∧ 𝒞.NullOn V (a - b) := 
  SoftComplexes.lift h𝒞 hZ (fun _ m => (hV.choose_spec.2.le m).1) h

theorem exact_of_iInter {ι : Type} [Nonempty ι] {V : ι → Set X} (hV : ∀ i, ClosedIn (V i) Z) (hd : Directed (· ⊇ ·) V)
    (h : 𝒞.Closed Z k a) (h0 : 𝒞.Exact (⋂ i, V i) k a) : ∃ i, 𝒞.Exact (V i) k a := by
  choose F hF eq using id hV
  obtain ⟨d, b, c, e⟩ := h0
  obtain ⟨b', c', e'⟩ := SoftComplexes.lift h𝒞 hZ (Set.iInter_subset_of_subset (Classical.arbitrary ι) fun _ m => ((eq _).le m).1) c
  exact (SoftComplexes.null_of_iInter h𝒞 hV hd (SoftComplexes.chain_sub h.1 (SoftComplexes.closed_d h𝒞 c').1) fun x m => meq (add_mem (e x m) (h𝒞.d_null _ _ (e' x m)))).imp
    fun i z => ⟨d, b', SoftComplexes.chain_res c' (hV i), z⟩

theorem exact_of_fibres {g : X → Y} (hg : Continuous g) (low : ∀ y, ∀ j < k, 𝒞.Vanishes (Z ∩ g ⁻¹' {y}) j)
    (h : 𝒞.Closed Z k a) (h0 : ∀ y, 𝒞.Exact (Z ∩ g ⁻¹' {y}) k a) : 𝒞.Exact Z k a := 
  of_ex h𝒞 hg h.deg (Fine.lowest (from_zero h𝒞 hg) (fun j l => van h𝒞 hg hZ (low · j l)) h.1 fun y => (bd_iff h𝒞 hg hZ h.1).2 (h0 y))

theorem bij_of_fibres (h𝒟 : 𝒟.IsSoft) (hZ' : IsSpace Z') {f : Y → X} {T : A →+ B} (hT : 𝒞.IsHom 𝒟 f Z' n T) (hf : Set.MapsTo f Z' Z)
    (proper : ∀ V ⊆ Z, IsCompact V → ∃ K ⊆ Z', IsCompact K ∧ ∀ y ∈ Z' \ K, f y ∈ V → ∀ k, ∀ a ∈ 𝒞.deg k, a ∈ 𝒞.reg (f y) → T a ∈ 𝒟.null y)
    (h : ∀ x ∈ Z, ∀ k, 𝒞.Bij 𝒟 T {x} k (Z' ∩ f ⁻¹' {x}) (k + n)) (k : ℤ) : 𝒞.Bij 𝒟 T Z k Z' (k + n) := by
  have t := hT.toOver hf proper (g := id) (g' := f) fun _ _ => rfl
  have eq {x} (m : x ∈ Z) : Z ∩ id ⁻¹' {x} = {x} := by simpa
  refine t.bij h𝒞 h𝒟 hZ hZ' continuous_id hT.cont (fun x j _ a _ c e => ?_) (fun x j _ e c => ?_) <;> by_cases m : x ∈ Z
  · rw [eq m] at c ⊢; exact ((h x m j).exact a c).1 e
  · exact SoftComplexes.exact_congr .zero c.deg (by rintro y ⟨z, rfl⟩; exact (m z).elim)
  · obtain ⟨a, ha, z⟩ := (h x m j).surj e c
    obtain ⟨b, hb, w⟩ := SoftComplexes.lift h𝒞 hZ (by simpa) ha.1
    exact ⟨b, hb, fun y m => meq (sub_mem (ha.2 y m.2) (h𝒞.d_null _ _ (w y m.2))),
      SoftComplexes.exact_congr z (sub_mem c.deg (t.chain hb).deg) fun y m => meq (neg_mem (hT.null _ _ (sub_mem ha.deg hb.deg) y m.1 (w _ m.2)))⟩
  · exact ⟨0, SoftComplexes.chain_zero, by simp [NullOn], SoftComplexes.exact_congr .zero (meq c.deg) (by rintro y ⟨z, rfl⟩; exact (m (hf z)).elim)⟩
end IsSoft
end ArtinSoluble.L.BerkovichSpaces.Cx
