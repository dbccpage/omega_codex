import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Multiplicativity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Level

open Polynomial

namespace ArtinSoluble

variable {p : ℕ} {E : ImagQuad p} {K L : LimitField p} {S T Z : Set (Place p)}

namespace Selmer

theorem balanced_xi (hK : K ≤ E.E) (hS : IsLevel K S) : IsBalanced E K S (S \ E.P) :=
  .xi hK hS

theorem balanced_tilde (hK : K ≤ E.E) (hS : IsLevel K S) : IsBalanced E K S E.ConjugatePlaces :=
  .tilde hK hS

theorem balanced_compl (h : IsBalanced E K S Z) : IsBalanced E.star K S (S \ Z) :=
  ⟨h.le, h.level, stable_diff h.level.stable h.stable,
    E.star_Pbar_eq_P ▸ fun _ hw => ⟨h.level.pPlaces_subset (E.P_subset hw), fun hz => (h.upper hz).2 hw⟩,
    E.star_P ▸ fun _ hw => ⟨hw.1, fun hz => hw.2 (h.lower hz)⟩⟩

theorem balanced_mono (h : IsBalanced E K S Z) (hL : L ≤ K) : IsBalanced E L S Z :=
  ⟨hL.trans h.le, h.level.mono hL, h.stable.mono hL, h.lower, h.upper⟩

variable [Fact p.Prime] {A R ι ι' σ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype σ]
  {ρ : MatRep K.toSubgroup ι R} {ρ' : MatRep K.toSubgroup ι' R}

theorem span_selDet (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hρ : ρ.IsRep A S) :
    Ideal.span {ρ.selmerDetGenerator A S Z} = ρ.selmerDetIdeal A S Z :=
  hρ.span_selDet hZ

theorem selIdeal_prod (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hρ : ρ.IsRep A S) {κ : σ → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {r : ∀ i, MatRep K.toSubgroup (κ i) R} (hr : ∀ i, (r i).IsRep A S)
    (h : ∀ g, (ρ g).charpoly = ∏ i, (r i g).charpoly) : ρ.selmerDetIdeal A S Z = ∏ i, (r i).selmerDetIdeal A S Z := by
  classical
  refine selIdeal_prodRev hZ hρ hr fun g => ?_
  rw [← Matrix.reverse_charpoly, h, ← charpoly_blockDiagonal', Matrix.reverse_charpoly, charpolyRev_blockDiagonal']

theorem selIdeal_mul (hp : p ≠ 2) (hZ : IsBalanced E K S Z) [DecidableEq σ] {ρ'' : MatRep K.toSubgroup σ R}
    (hρ : ρ.IsRep A S) (hρ' : ρ'.IsRep A S) (hρ'' : ρ''.IsRep A S)
    (h : ∀ g, (ρ g).charpoly = (ρ' g).charpoly * (ρ'' g).charpoly) :
    ρ.selmerDetIdeal A S Z = ρ'.selmerDetIdeal A S Z * ρ''.selmerDetIdeal A S Z := by
  have := @selIdeal_prod p E K S Z _ A R ι Bool _ _ _ _ _ _ _ ρ hp hZ hρ
  simp only [Fintype.prod_bool, Bool.forall_bool] at this
  have := @this (fun b => match b with | false => σ | true => ι')
  have := @this (fun b => match b with | false => ‹Fintype σ› | true => ‹Fintype ι'›)
  have := @this (fun b => match b with | false => ‹DecidableEq σ› | true => ‹DecidableEq ι'›)
  have := @this (fun b => match b with | false => ρ'' | true => ρ')
  dsimp only at this
  exact this ⟨hρ'', hρ'⟩ h

theorem selIdeal_congr (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hρ : ρ.IsRep A S) (hρ' : ρ'.IsRep A S)
    (h : ∀ g, (ρ g).charpoly = (ρ' g).charpoly) : ρ.selmerDetIdeal A S Z = ρ'.selmerDetIdeal A S Z := by
  simpa using selIdeal_prod hp hZ hρ (fun _ : Unit => hρ') (by simpa using h)

omit [Fact p.Prime] [CA.IsCNL A] in
theorem isRep_induce (hS : IsStable K S) (hu : UnramOutside K L S) [DecidableEq σ] {t : σ → 𝔾 p}
    (ht : IsCosetReps K.toSubgroup L t) {r : MatRep L.toSubgroup ι R} (hr : r.IsRep A S) : (r.induce ht).IsRep A S :=
  isRep_induce' ht hS hu hr

theorem selIdeal_induce (hZ : IsBalanced E K S Z) (hu : UnramOutside K L S) [DecidableEq σ] {t : σ → 𝔾 p}
    (ht : IsCosetReps K.toSubgroup L t) {r : MatRep L.toSubgroup ι R} (hr : r.IsRep A S) :
    (r.induce ht).selmerDetIdeal A S Z = r.selmerDetIdeal A S Z :=
  selIdeal_induce' ht hZ.level.stable hZ.stable hu

theorem selIdeal_res_abelian (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hL : L.toSubgroup ≤ K) (hu : UnramOutside K L S)
    (hρ : ρ.IsRep A S) {O : Type} [CommRing O] [IsDomain O] (f : O →+* R) {η : σ → K.toSubgroup →* Oˣ}
    (hη : Function.Injective η) (hηL : ∀ i (g : K.toSubgroup), ↑g ∈ L → η i g = 1)
    (hσ : Fintype.card σ = L.toSubgroup.relIndex K) :
    (ρ.res hL).selmerDetIdeal A S Z = ∏ i, (ρ.twist ((Units.map f.toMonoidHom).comp (η i))).selmerDetIdeal A S Z := by
  classical
  obtain ⟨t, ht⟩ := exists_cosetReps hL hσ
  refine selIdeal_res_of hZ ht hu hρ _ (fun i g hg => by simp [hηL i g hg]) fun g => ?_
  rw [perm_map ht f, perm_abelian ht hη hηL]
  simp [Polynomial.map_prod]

theorem selIdeal_res_quadratic (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hL : L.toSubgroup ≤ K) (hu : UnramOutside K L S)
    (hρ : ρ.IsRep A S) (h2 : L.toSubgroup.relIndex K = 2) {ω : K.toSubgroup →* Rˣ}
    (h1 : ∀ g : K.toSubgroup, ↑g ∈ L → ω g = 1) (h1' : ∀ g : K.toSubgroup, ↑g ∉ L → ω g = -1) :
    (ρ.res hL).selmerDetIdeal A S Z = ρ.selmerDetIdeal A S Z * (ρ.twist ω).selmerDetIdeal A S Z := by
  classical
  let s : K.toSubgroup →* ℤˣ := .mk' (fun g => if g ∈ L.toSubgroup.subgroupOf K then 1 else -1) fun a b => by
    simp only [Subgroup.mul_mem_iff_of_index_two h2]
    split_ifs <;> first | rfl | tauto
  have s1 : ∀ g : K.toSubgroup, ↑g ∈ L → s g = 1 := fun g h => if_pos h
  have s2 : ∀ g : K.toSubgroup, ↑g ∉ L → s g = -1 := fun g h => if_neg h
  have hs : 1 ≠ s := fun e => by
    rw [Subgroup.relIndex_eq_one.2 fun g hg => by_contra fun h => by simpa [← e] using s2 ⟨g, hg⟩ h] at h2
    omega
  rw [selIdeal_res_abelian hp hZ hL hu hρ (Int.castRingHom R) (η := ![1, s]) (injective_pair_iff_ne.2 hs)
    (Fin.forall_fin_two.2 ⟨fun _ _ => rfl, s1⟩) h2.symm, Fin.prod_univ_two]
  congr 2
  · ext; simp
  · congr 1; ext g
    by_cases h : ↑g ∈ L
    · simp [s1 g h, h1 g h]
    · simp [s2 g h, h1' g h]

theorem selIdeal_res_pExt (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hL : IsGalPExt p K.toSubgroup L)
    (hu : UnramOutside K L S) (hρ : ρ.IsRep A S) (hR : (p : R) = 0) :
    (ρ.res hL.le).selmerDetIdeal A S Z = ρ.selmerDetIdeal A S Z ^ L.toSubgroup.relIndex K := by
  obtain ⟨t, ht⟩ := exists_cosetReps hL.le (Fintype.card_fin _)
  obtain ⟨n, hn⟩ := hL.pow_mem
  rw [selIdeal_res_of hZ ht hu hρ (fun _ : Fin (L.toSubgroup.relIndex K) => 1) (fun _ _ _ => rfl) fun g =>
    perm_pExt ht hR g fun k hk => hL.conj_mem k hk _ (hn g g.2), show ρ.twist 1 = ρ by ext; simp]
  simp

theorem selIdeal_level (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hT : IsLevel K T) (hST : S ⊆ T) (hρ : ρ.IsRep A S)
    {v : σ → Place p} (hv : IsReps K (T \ S) v) {φ : σ → K.toSubgroup} (hφ : ∀ i, (v i).IsFrob K (φ i)) :
    ρ.selmerDetIdeal A T (Z ∪ T \ S) = Ideal.span {∏ i, (1 - ρ (φ i)).det} * ρ.selmerDetIdeal A S Z := by
  classical
  obtain ⟨n, D, u, -, P, -⟩ := hρ.exists_square hZ
  obtain ⟨N, u', P', -⟩ := presents_level hZ.level.stable hT.stable hZ.stable (fun _ h => (hZ.upper h).1) hST
    (E.nonempty_Pbar.mono hZ.lower) hρ hv hφ P
  rw [MatRep.selmerDetIdeal, P'.symbolIdeal_eq, MatRep.selmerDetIdeal, P.symbolIdeal_eq, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_blockDiagonal, mul_comm, Ideal.span_singleton_mul_span_singleton]

theorem span_Xi_level (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) (hT : IsLevel K T) (hST : S ⊆ T) (hρ : ρ.IsRep A S)
    {v : σ → Place p} (hv : IsReps K (T \ S) v) {φ : σ → K.toSubgroup} (hφ : ∀ i, (v i).IsFrob K (φ i)) :
    Ideal.span {ρ.SelmerDeterminant A E T} = Ideal.span {(∏ i, (1 - ρ (φ i)).det) * ρ.SelmerDeterminant A E S} := by
  rw [← Ideal.span_singleton_mul_span_singleton, hρ.span_selDet (.xi hK hS), (hρ.mono hST).span_selDet (.xi hK hT),
    ← selIdeal_level hp (.xi hK hS) hT hST hρ hv hφ, Set.union_comm,
    Set.diff_union_diff_cancel hST (E.P_subset.trans hS.pPlaces_subset)]

theorem span_Xi_insert (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) (hρ : ρ.IsRep A S) {w : Place p} (hw : w ∉ S)
    {φ : K.toSubgroup} (hφ : w.IsFrob K φ) :
    Ideal.span {ρ.SelmerDeterminant A E (S ∪ w.prime K)} = Ideal.span {(1 - ρ φ).det * ρ.SelmerDeterminant A E S} := by
  simpa using span_Xi_level (T := S ∪ w.prime K) hp hK hS (hS.union (w.isPrimeSet_prime K)) Set.subset_union_left hρ (v := fun _ : Unit => w)
    ⟨fun _ => ⟨.inr (w.mem_prime_self K), hw⟩, fun _ h => ⟨(), h.1.resolve_left h.2⟩, fun _ _ _ _ _ => rfl⟩ fun _ => hφ

theorem selIdeal_tate (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hρ : ρ.IsRep A S) :
    (ρ.tate A).selmerDetIdeal A S (S \ Z) = ρ.selmerDetIdeal A S Z := by
  obtain ⟨n, D, u, u', P, P'⟩ := hρ.exists_square hZ
  rw [MatRep.selmerDetIdeal, P'.symbolIdeal_eq, MatRep.selmerDetIdeal, P.symbolIdeal_eq, Matrix.det_transpose]

omit [Fact p.Prime] [CA.IsCNL A] in
theorem selIdeal_conj {K L : Subgroup (𝔾 p)} (ρ : MatRep K ι R) (g : 𝔾 p) (h : ∀ x, g * x * g⁻¹ ∈ K ↔ x ∈ L)
    {S' Z' : Set (Place p)} (hS : ∀ w, g • w ∈ S ↔ w ∈ S') (hZ : ∀ w, g • w ∈ Z ↔ w ∈ Z') :
    (ρ.conj g fun x => (h x).2).selmerDetIdeal A S' Z' = ρ.selmerDetIdeal A S Z :=
  selIdeal_conj' ρ g h hS hZ

theorem XiTilde_conj_tate (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) (hρ : ρ.IsRep A S) {c : 𝔾 p} (hc : c ∉ E.E)
    (h : ∀ x, c * x * c⁻¹ ∈ K.toSubgroup ↔ x ∈ K.toSubgroup) (hcS : ∀ w, c • w ∈ S ↔ w ∈ S) :
    ((ρ.tate A).conj c fun x => (h x).2).XiTilde A E S = ρ.SelmerDeterminant A E S := by
  unfold MatRep.XiTilde MatRep.SelmerDeterminant MatRep.selmerDetGenerator
  rw [selIdeal_conj _ c h hcS fun _ => E.smul_mem_P hc, ← selIdeal_tate hp (.xi hK hS) hρ,
    Set.diff_diff_cancel_left (E.P_subset.trans hS.pPlaces_subset)]

theorem selIdeal_relax (hp : p ≠ 2) {Z' : Set (Place p)} (hZ : IsBalanced E K S Z) (hZ' : IsBalanced E K S Z')
    (hle : Z ⊆ Z') (hρ : ρ.IsRep A S)
    (h : ∀ w ∈ Z' \ Z, w.IsDeep K ∧ ∃ g : K.toSubgroup, w.IsFrob K g ∧ (1 - ρ g).det ∈ nonZeroDivisors R) :
    ρ.selmerDetIdeal A S Z = ρ.selmerDetIdeal A S Z' := by
  obtain ⟨k, v, hv⟩ := (hZ'.isPrimeSet.diff hZ.stable).exists_reps
  choose hd φ hφ hn using fun i => h _ (hv.mem i)
  have key : ∀ {E : ImagQuad p} {Z Z'} {ρ : MatRep K.toSubgroup ι R}, IsBalanced E K S Z → IsStable K Z' → Z ⊆ Z' →
      ρ.IsRep A S → IsReps K (Z' \ Z) v → (∀ i, (1 - ρ (φ i)).det ∈ nonZeroDivisors R) →
      ρ.selmerDetIdeal A S Z' ≤ ρ.selmerDetIdeal A S Z := by
    intro E Z Z' ρ hZ hZ' hle hρ hv hn x hx
    obtain ⟨n, D, u, -, P, -⟩ := hρ.exists_square hZ
    obtain ⟨y, hy, e⟩ := Ideal.span_singleton_mul_le_span_singleton_mul.1
      (euler_mul_strict_le hZ.stable hZ' hle (E.nonempty_Pbar.mono hZ.lower) hρ hv hφ hd P) x hx
    rwa [(mul_cancel_left_mem_nonZeroDivisors (prod_mem fun i _ => hn i)).1 e]
  refine le_antisymm ?_ (key hZ hZ'.stable hle hρ hv hn)
  rw [← selIdeal_tate hp hZ hρ, ← selIdeal_tate hp hZ' hρ]
  refine key (balanced_compl hZ') (balanced_compl hZ).stable (Set.diff_subset_diff_right hle)
    (hρ.tate hZ.level.pPlaces_subset) ?_ fun i => ?_
  · convert hv using 1
    ext w; have := @hZ'.upper w; simp only [Set.mem_diff] at this ⊢; tauto
  · have e : 1 - ρ (φ i) = (1 - ρ.tate A (φ i)).transpose * -ρ (φ i) := by
      rw [MatRep.tate_apply, epsChar_eq_one ((hd i).2 ⟨(hφ i).mem_D, (φ i).2⟩)]
      simp [sub_mul, ← map_mul]
    have := hn i
    rw [e, Matrix.det_mul, Matrix.det_transpose] at this
    exact (mul_mem_nonZeroDivisors.1 this).1

theorem XiTilde_eq_Xi (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) (hρ : ρ.IsRep A S)
    (h : ∀ w ∈ S \ pPlaces p, w.IsDeep K ∧ ∃ g : K.toSubgroup, w.IsFrob K g ∧ (1 - ρ g).det ∈ nonZeroDivisors R) :
    ρ.XiTilde A E S = ρ.SelmerDeterminant A E S := by
  unfold MatRep.XiTilde MatRep.SelmerDeterminant MatRep.selmerDetGenerator
  rw [selIdeal_relax hp (.tilde hK hS) (.xi hK hS) (IsBalanced.xi hK hS).lower hρ fun w hw =>
    h w ⟨hw.1.1, fun h => hw.2 ⟨h, hw.1.2⟩⟩]

end Selmer
end ArtinSoluble
