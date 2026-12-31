import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeSymbolDigitStatements
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FiltrationCharacteristic
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Filtration

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration PadicSections.MagnusFiltration.LetterRaisingWeights

noncomputable def WordEval {g : ℕ} {R : Type} [Ring R] (β : SL g → R) (s : IntWordComb (SL g)) : R :=
  s.sum fun l c => c • (l.map β).prod

theorem smul_mem_weightIdeal_add {p g w n t l : ℕ} {c : ℤ} (hc : (p : ℤ) ^ t ∣ c) {y : SurfaceWordRing p g w n}
    (hy : y ∈ J p g w n l) : c • y ∈ J p g w n (t + l) := by
  obtain ⟨d, rfl⟩ := hc
  rw [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_assoc]
  have h1 := pow_mem (p_mem p g w n) t
  rw [Nat.one_mul] at h1
  exact mul_mem h1 (mul_left_mem _ hy)

theorem wordEval_mem {p g w n : ℕ} {β : SL g → SurfaceWordRing p g w n} (hβ : ∀ a, β a ∈ J p g w n w)
    {k : ℕ} {s : IntWordComb (SL g)} (hs : s ∈ WordWeightFiltration p (fun _ => w) k) :
    WordEval β s ∈ J p g w n k := by
  unfold WordEval Finsupp.sum
  refine AddSubgroup.sum_mem _ fun l _ => ?_
  have h := smul_mem_weightIdeal_add (hs l) (list_mem β hβ l)
  rw [listWeight_const] at h
  refine anti ?_ h
  rw [Nat.mul_comm w]; generalize l.length * w = W; omega

theorem wordEval_sub {p g w n : ℕ} {β β' : SL g → SurfaceWordRing p g w n} (hβ : ∀ a, β a ∈ J p g w n w)
    (hβ' : ∀ a, β' a ∈ J p g w n w) {t : ℕ} (hd : ∀ a, β a - β' a ∈ J p g w n (w + t)) {k : ℕ}
    {s : IntWordComb (SL g)} (hs : s ∈ WordWeightFiltration p (fun _ => w) k) :
    WordEval β s - WordEval β' s ∈ J p g w n (k + t) := by
  unfold WordEval Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun l _ => ?_
  rw [← zsmul_sub]
  have h := smul_mem_weightIdeal_add (hs l) (prod_map_sub_prod_map_telescope_deg β β' hβ hβ' hd l)
  rw [listWeight_const] at h
  refine anti ?_ h
  rw [Nat.mul_comm w]; generalize l.length * w = W; omega

theorem wordEval_add {g : ℕ} {R : Type} [Ring R] (β : SL g → R) (s s' : IntWordComb (SL g)) :
    WordEval β (s + s') = WordEval β s + WordEval β s' := by
  unfold WordEval
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem wordEval_single {g : ℕ} {R : Type} [Ring R] (β : SL g → R) (l : List (SL g)) (c : ℤ) :
    WordEval β (Finsupp.single l c) = c • (l.map β).prod := by
  unfold WordEval
  exact Finsupp.sum_single_index (zero_smul _ _)

noncomputable def WordEvalHom {g : ℕ} {R : Type} [Ring R] (β : SL g → R) : IntWordComb (SL g) →+ R where
  toFun := WordEval β
  map_zero' := by simp [WordEval]
  map_add' := wordEval_add β

theorem wordEval_sub' {g : ℕ} {R : Type} [Ring R] (β : SL g → R) (s s' : IntWordComb (SL g)) :
    WordEval β (s - s') = WordEval β s - WordEval β s' :=
  map_sub (WordEvalHom β) s s'

theorem wordEval_zsmul {g : ℕ} {R : Type} [Ring R] (β : SL g → R) (c : ℤ) (s : IntWordComb (SL g)) :
    WordEval β (c • s) = c • WordEval β s :=
  map_zsmul (WordEvalHom β) c s

theorem backι_eq (p N g : ℕ) [Fact p.Prime]
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (a : SL g) :
    s3back p N g κ (FreeAlgebra.ι ℤ a) =
      ∑ i, padicIntRepresentative p N (κ.symm (Pi.single a 1) i) • FreeAlgebra.ι ℤ i := by
  unfold s3back; rw [FreeAlgebra.lift_ι_apply]

theorem backι_mem (p N g w n : ℕ) [Fact p.Prime]
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (a : SL g) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (FreeAlgebra.ι ℤ a)) ∈ J p g w n w := by
  rw [backι_eq, map_sum]
  exact AddSubgroup.sum_mem _ fun i _ => by
    rw [map_zsmul]; exact AddSubgroup.zsmul_mem _ (X_mem p g w n i) _

theorem mk_back_emb_eq_wordEval (p N g w n : ℕ) [Fact p.Prime]
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (s : IntWordComb (SL g)) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s)) =
      WordEval (fun a => SurfaceWordRing.mk p g w n (s3back p N g κ (FreeAlgebra.ι ℤ a))) s := by
  unfold wordCombToFreeAlgebra WordEval Finsupp.sum
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_zsmul, map_zsmul, freeAlgebraWord, map_list_prod, map_list_prod, List.map_map, List.map_map]
  rfl

theorem padicIntRepresentative_cast_eq_toZModPow (p : ℕ) [Fact p.Prime] {M N : ℕ} (h : M ≤ N) (z : ℤ_[p]) :
    ((padicIntRepresentative p N z : ℤ) : ZMod (p ^ M)) = PadicInt.toZModPow M z := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold padicIntRepresentative
  rw [Int.cast_natCast, ZMod.natCast_val, ← PadicInt.zmod_cast_comp_toZModPow M N h]
  rfl

theorem rep_dvd (p : ℕ) [Fact p.Prime] {M N N' : ℕ} (h : M ≤ N) (h' : M ≤ N')
    (z : ℤ_[p]) : (p : ℤ) ^ M ∣ padicIntRepresentative p N z - padicIntRepresentative p N' z := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (padicIntRepresentative p N z - padicIntRepresentative p N' z) (p ^ M)).1
    (by rw [Int.cast_sub, padicIntRepresentative_cast_eq_toZModPow p h, padicIntRepresentative_cast_eq_toZModPow p h', sub_self])
  simpa using this

theorem backι_sub (p g w n : ℕ) [Fact p.Prime] {M N N' : ℕ} (h : M ≤ N) (h' : M ≤ N')
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (a : SL g) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (FreeAlgebra.ι ℤ a)) -
      SurfaceWordRing.mk p g w n (s3back p N' g κ (FreeAlgebra.ι ℤ a)) ∈ J p g w n (w + M) := by
  rw [backι_eq, backι_eq, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [map_zsmul, map_zsmul, ← sub_smul]
  have := smul_mem_weightIdeal_add (rep_dvd p h h' (κ.symm (Pi.single a 1) i)) (X_mem p g w n i)
  rwa [Nat.add_comm] at this

theorem mk_adapted_mem_weightIdeal_of_mem_filtration (p N g w n : ℕ) [Fact p.Prime]
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) {k : ℕ} {s : IntWordComb (SL g)}
    (hs : s ∈ WordWeightFiltration p (fun _ => w) k) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s)) ∈ J p g w n k := by
  rw [mk_back_emb_eq_wordEval]; exact wordEval_mem (fun a => backι_mem p N g w n κ a) hs

theorem B_sub (p g w n : ℕ) [Fact p.Prime] {M N N' : ℕ} (h : M ≤ N) (h' : M ≤ N')
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) {k : ℕ} {s : IntWordComb (SL g)}
    (hs : s ∈ WordWeightFiltration p (fun _ => w) k) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s)) - SurfaceWordRing.mk p g w n (s3back p N' g κ (wordCombToFreeAlgebra s)) ∈
      J p g w n (k + M) := by
  rw [mk_back_emb_eq_wordEval, mk_back_emb_eq_wordEval]
  exact wordEval_sub (fun a => backι_mem p N g w n κ a)
    (fun a => backι_mem p N' g w n κ a) (fun a => backι_sub p g w n h h' κ a) hs

end MagnusRankThree
end PadicSections
