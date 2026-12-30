import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.SchwartzFunctions
import Gln.ArtinConjecture.AllFields.Chains.ListFormulas
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Cochains
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Bd.Loc
open Ch ArtinAllFields.Cx Lc
open Kron (IsTest IsDist Site)
open ArtinSoluble.Z.K (cob_cons cob_congr cob_add cob_mul cob_map)
variable {R V V' X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y] {S : Site V X R}
  {c c' h : List V → Set Y → R} {k : List V → Set X → Y → R} {s : List V} {U : Set X} (g : ℕ)

def fibrewiseCupProduct (c : List V → Set Y → R) (k : List V → Set X → Y → R) (s : List V) (U : Set X) : R :=
  integ (c (s.take (s.length - g))) (k (s.drop (s.length - (g + 1))) U)

omit [TopologicalSpace Y] in
@[simp] theorem zero_integ (f : Y → R) : integ (0 : Set Y → R) f = 0 := by simp [integ]

theorem cob_integ {μ : Set Y → R} (d : IsDist .univ μ) {f : List V → Y → R} (h : ∀ s, IsSch .univ (f s)) (s) :
    IsSch .univ (fun y => cob (f · y) s) ∧ cob (fun t => integ μ (f t)) s = integ μ fun y => cob (f · y) s := by
  induction s generalizing f with
  | nil => exact ⟨.zero, (integ_zero d.empty).symm⟩
  | cons x s ih =>
    obtain ⟨a, b⟩ := ih fun t => h (x :: t)
    exact ⟨(h s).minus a, by simp only [cob_cons, b, integ_sub d (h s) a]⟩

theorem cob_fibrewiseCupProduct (nil : c [] = 0) (d : ∀ s, IsDist .univ (c s)) (sch : ∀ s, IsSch .univ (k s U)) : cob (fibrewiseCupProduct g c k · U) s =
    fibrewiseCupProduct g (fun s W => cob (c · W) s) k s U + (-1) ^ (s.length + g) * fibrewiseCupProduct (g + 1) c (fun s U y => cob (k · U y) s) s U := by
  refine (coboundary_alexanderWhitney₂ g (m := fun t u => integ (c t) (k u U)) (by ext; simp [nil]) s).trans ?_
  simp [aw, fibrewiseCupProduct, integ_cob (fun t _ => d t) (sch _), (cob_integ (d _) sch _).2]

theorem fibrewiseCupProduct_left (u : R) (nil : h [] = 0) (d : ∀ s, IsDist .univ (h s)) (d' : ∀ s, c' s ∅ = 0) (sch : ∀ s, IsSch .univ (k s U))
    (cl : ∀ s y, cob (k · U y) s = 0) (e : ∀ s W, IsTest .univ W → c s W = u * c' s W + cob (h · W) s) :
    fibrewiseCupProduct g c k s U = u * fibrewiseCupProduct g c' k s U + cob (fibrewiseCupProduct g h k · U) s := by
  rw [cob_fibrewiseCupProduct g nil d sch]
  simp only [fibrewiseCupProduct, cl, integ_zero (d _).empty, mul_zero, add_zero]
  rw [integ_congr (sch _) fun W t _ => e _ W t, integ_add_left (by simp [d']) (by simp [(d _).empty]) (sch _), integ_mul_left (d' _) (sch _)]
  rfl

theorem fibrewiseCupProduct_dist (d : ∀ s, IsDist .univ (c s)) (sch : ∀ s U, IsTest .univ U → IsSch .univ (k s U)) (kd : ∀ s y, IsDist .univ (k s · y)) (s) :
    IsDist .univ (fibrewiseCupProduct g c k s) := fun U U' t t' j =>
  (congrArg _ (funext fun y => kd _ y U U' t t' j)).trans (integ_add (d _) (sch _ U t) (sch _ U' t'))

theorem fibrewiseCupProduct_cochain (dom : S.dom = .univ) (her : ∀ s t, S.allowed s → t ⊆ s → S.allowed t) (nil : c [] = 0) (d : ∀ s, IsDist .univ (c s))
    (sch : ∀ s U, IsTest .univ U → IsSch .univ (k s U)) (kd : ∀ s y, IsDist .univ (k s · y))
    (supp : ∀ s, S.allowed s → ∀ t ⊆ s, t ≠ [] → ∀ u U W, IsTest .univ U → Disjoint U (S.supp s) → IsTest .univ W →
      W ⊆ support (k u U) → c t W = 0)
    (sym : ∀ x ∈ S.sym, IsHomeomorph x.2.1 ∧ ∃ (e : Y → Y) (a : R), IsHomeomorph e ∧
      (∀ s W, IsTest .univ W → a * c (List.map x.1 s) (e '' W) = c s W) ∧
      ∀ s U y, S.allowed s → IsTest .univ U → x.2.2 * k (s.map x.1) (x.2.1 '' U) (e y) = a * k s U y) : S.IsCochain (fibrewiseCupProduct g c k) where
  nil := by ext; simp [fibrewiseCupProduct, nil]
  dist s _ := dom ▸ fibrewiseCupProduct_dist g d sch kd s
  supp s U a t j := integ_eq_zero (sch _ U t.univ) fun W w le => by
    by_cases n : s.take (s.length - g) = []
    · rw [n, nil]; rfl
    · exact supp s a _ (List.take_subset _ _) n _ U W t.univ j w le
  sym x m s U al t := by
    obtain ⟨hx, e, a, he, hc, hk⟩ := sym x m
    simp only [fibrewiseCupProduct, List.length_map, ← List.map_take, ← List.map_drop]
    rw [← smul_eq_mul, ← integ_smul (d _) (sch _ _ (test_image hx t.univ))]
    exact integ_move he.surjective (dist_image he (d _)) a (hc _) (sch _ U t.univ) fun y => hk _ U y (her _ _ al (List.drop_subset _ _)) t.univ

theorem dist_slice [T2Space X] [T2Space Y] {μ : Set X → R} (d : IsDist .univ μ) (y : Y) : IsDist .univ fun U : Set (Y × X) => μ {x | (y, x) ∈ U} :=
  fun _ _ t t' j => d _ _ (test_slice t y) (test_slice t' y) (j.preimage _)

theorem dist_pre {e : X → Y} (h : Topology.IsClosedEmbedding e) {μ : Set X → R} (d : IsDist .univ μ) : IsDist .univ fun U => μ (e ⁻¹' U) :=
  fun _ _ t t' j => d _ _ (test_pre h t) (test_pre h t') (j.preimage _)

theorem fibrewiseCupProduct_of_rect [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] {n : ℕ} {c' : List V → Set X → R} {m : Set (Y × X) → R} {h : List V → Set (Y × X) → R} (u : R)
    (d : ∀ s, IsDist .univ (c s)) (d' : ∀ s, IsDist .univ (c' s)) (deg : ∀ s, s.length ≠ n + 1 → c s = 0)
    (deg' : ∀ s, s.length ≠ g + 1 → c' s = 0) (dm : IsDist .univ m) (dh : ∀ s, IsDist .univ (h s))
    (e : ∀ U U', IsTest .univ U → IsTest .univ U' → m (U ×ˢ U') = u * c (s.take (n + 1)) U * c' (s.drop n) U' + cob (h · (U ×ˢ U')) s)
    {W} (t : IsTest .univ W) : m W = u * fibrewiseCupProduct g c (fun s W y => c' s {x | (y, x) ∈ W}) s W + cob (h · W) s := by
  have := ((fibrewiseCupProduct_dist (k := fun s W y => c' s {x | (y, x) ∈ W}) g d (fun s _ => isSchwartz_measure_fibre (fun _ => (d' s).empty) fun _ _ => .const _)
    (fun s => dist_slice (d' s)) s).const_mul u).add (.cob (s := s) fun t _ => dh t)
  rw [← Set.univ_prod_univ] at dm this t
  refine dm.ext_prod this t fun U U' a b _ => ?_
  have q (r) : (fun y => c' r {x | (y, x) ∈ U ×ˢ U'}) = fun y => if y ∈ U then c' r U' else 0 := by
    ext y; by_cases m : y ∈ U <;> simp [m, (d' r).empty]
  rw [e U U' a b, fibrewiseCupProduct, q, integ_ite (d _).empty, mul_assoc, smul_eq_mul]
  congr 2
  by_cases l : s.length = n + g + 1
  · congr 3 <;> omega
  · rw [deg' (s.drop n) (by simp; omega), deg (s.take (s.length - g)) (by simp; omega)]; simp

theorem exact_comb {a b x : List V → Set X → R} (ha : S.IsExact a) (hb : S.IsExact b) (u v : R)
    (e : ∀ s U, S.allowed s → IsTest S.dom U → x s U = u * a s U + v * b s U) : S.IsExact x := by
  obtain ⟨h, c, ha⟩ := ha
  obtain ⟨k, c', hb⟩ := hb
  exact ⟨_, Kron.AffineCocycles.cochain_comb c c' u v, fun s U al t => by rw [cob_add, cob_mul, cob_mul, e s U al t, ha s U al t, hb s U al t]⟩

theorem exact_pull {S' : Site V' Y R} {f e c} (m : Kron.AffineCocycles.Mor S S' f e) : S'.IsExact c → S.IsExact (Kron.AffineCocycles.pull f e c) :=
  fun ⟨_, c, k⟩ => ⟨_, m.cochain c, fun s _ a t => (k _ _ (m.allowed a) (Kron.AffineCocycles.test_preimage m.homeo m.dom t)).trans (cob_map _ _ s)⟩

open ArtinSoluble.Z.K (prism) in
theorem exact_prism {c : List (V × Bool) → Set X → R} (d : ∀ r, IsDist S.dom (c r)) (cl : ∀ r U, IsTest S.dom U → cob (c · U) r = 0)
    (supp : ∀ s r U, S.allowed s → (∀ v ∈ r, v.1 ∈ s) → IsTest S.dom U → Disjoint U (S.supp s) → c r U = 0)
    (sym : ∀ x ∈ S.sym, ∀ s r U, S.allowed s → (∀ v ∈ r, v.1 ∈ s) → IsTest S.dom U → x.2.2 * c (List.map (Prod.map x.1 id) r) (x.2.1 '' U) = c r U) :
    S.IsExact fun s U => c (s.map (·, true)) U - c (s.map (·, false)) U := by
  have z {s : List V} {a : List (V × Bool) → R} (h : ∀ r, (∀ v ∈ r, v.1 ∈ s) → a r = 0) : prism (·, false) (·, true) a s = 0 :=
    ArtinSoluble.Z.K.prism_mem (S := (⊥ : AddSubgroup R)) fun r k _ => h r fun v m => by obtain ⟨x, hx, rfl | rfl⟩ := k v m <;> exact hx
  have mp (f : V → V) (s : List V) (a : List (V × Bool) → R) :
      prism (·, false) (·, true) a (s.map f) = prism (·, false) (·, true) (fun r => a (r.map (Prod.map f id))) s := by
    induction s generalizing a <;> simp [prism, comp_def, *]
  refine ⟨fun s U => prism (·, false) (·, true) (c · U) s, ⟨rfl, fun s _ U U' t t' j => ?_, fun s U a t j => z fun r m => supp s r U a m t j,
    fun x hx s U a t => ?_⟩, fun s U _ t => ?_⟩
  · rw [← sub_eq_zero, ← sub_sub, ← ArtinSoluble.Z.K.prism_sub, ← ArtinSoluble.Z.K.prism_sub]
    exact z fun r _ => by simp [d r U U' t t' j]
  · rw [mp, ← AddMonoidHom.coe_mulLeft, ArtinSoluble.Z.K.map_prism, ← sub_eq_zero, ← ArtinSoluble.Z.K.prism_sub]
    exact z fun r m => sub_eq_zero.2 (sym x hx s r U a m t)
  · rw [ArtinSoluble.Z.K.cob_prism, z fun r _ => cl r U t, sub_zero]

end ArtinAllFields.Bd.Loc
