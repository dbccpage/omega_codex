import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.AnnihilatingLines
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.OverField
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenSkewSymmetry
import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.CocycleValues
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic

namespace ArtinSoluble.Bundle

open Matrix Lines MatRep Module Density Charts
open scoped symmDiff

variable {p n : ℕ} [Fact p.Prime] {ι ν A κ : Type} [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Field κ] [Algebra A κ] {K : LimitField p} {ρ ρ' : MatRep K.toSubgroup ν κ} {E : ImagQuad p} {S Z : Set (Place p)}

section

variable {Q : ι → Marked p} {ℓ e : ι → ν → κ} {J : Finset ι} {v v' : ι ⊕ ι → κ} (hL : ρ.Lined A E S Z Q ℓ)
include hL

theorem recip_chart (he : ρ.IsDualLines A Q ℓ e) (J : Finset ι) (hv : v ∈ ρ.lineSpace A S Z Q ℓ)
    (hv' : v' ∈ (ρ.tate A).lineSpace A S (S \ Z) Q e) :
    (v ∘ sel J) ⬝ᵥ (fun i => (if i ∈ J then -1 else 1) * v' (complementCoordinate J i)) =
      (v' ∘ sel J) ⬝ᵥ fun i => (if i ∈ J then -1 else 1) * v (complementCoordinate J i) := by
  rw [← sub_eq_zero, ← hL.reciprocity he (by simp) hv hv', dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp, sel, complementCoordinate]; split <;> ring

theorem exists_class (hJ : ρ.galVec A S Z Q ℓ (sel J) ≠ 0) (x : ι → κ) :
    ∃ h ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z, sf K Q ℓ h ∘ sel J = x := by
  obtain ⟨G, hG, -⟩ := hL.exists_chart hJ.isUnit
  obtain ⟨h, hh, e⟩ := hG.ge (frame_mulVec_mem J G x)
  exact ⟨h, hh, by rw [e, frame_mulVec_comp_chartCoordinate]⟩

theorem galVec_tate_ne_zero (he : ρ.IsDualLines A Q ℓ e) (reg : ∀ v ∈ Z, localInv ρ.lin v = ⊥)
    (reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥) (hJ : ρ.galVec A S Z Q ℓ (sel J) ≠ 0) :
    (ρ.tate A).galVec A S (S \ Z) Q e (sel J) ≠ 0 := by
  have hL' := hL.tate he
  refine (hL'.galVec_ne_zero_iff reg' _).2 fun k hk h0 => ?_
  have h1 : sf K Q e k = 0 := ext_chartCoordinate J (funext h0) (funext fun i => by
    obtain ⟨h, hh, a⟩ := exists_class hL hJ (Pi.single i 1)
    have := recip_chart hL he J ⟨h, hh, rfl⟩ ⟨k, hk, rfl⟩
    rw [a, show sf K Q e k ∘ sel J = 0 from funext h0, single_dotProduct] at this
    split at this <;> simpa using this)
  refine (selmer_eq_bot_iff (A := A) (Z := S \ Z ∪ primes K Q)).1 ?_
    ⟨hk.1, fun z hz => hz.elim (hk.2 z) ((trivialOn_primes_iff hL' hk.1).2 h1 z)⟩
  have := finiteDimensional_selmerCocycles hL' (S \ Z ∪ primes K Q)
  have : FiniteDimensional κ ((ρ.tate A).SelmerClasses A (S ∪ primes K Q) (S \ Z ∪ primes K Q)) := Module.Finite.map _ _
  obtain ⟨G, hG, -⟩ := hL.exists_chart hJ.isUnit
  have a : finrank κ (colSpan (frame J G)) ≤ _ := LinearMap.finrank_range_le _
  rw [colSpan_frame, ← hG, finrank_lineSpace hL fun h hh b => hL.mem_range_cobd hJ.isUnit hh fun i => congrFun b _,
    finrank_relaxed hL reg reg', finrank_fintype_fun_eq_card] at a
  exact Submodule.finrank_eq_zero.1 (by omega)

theorem minor_identity (he : ρ.IsDualLines A Q ℓ e) (hJ : ρ.galVec A S Z Q ℓ (sel J) ≠ 0) {w z : ι} (hwz : w ≠ z)
    (hw : w ∉ J) (hz : z ∉ J) (hv : v ∈ ρ.lineSpace A S Z Q ℓ ∧ v ∘ sel J = Pi.single w 1)
    (hv' : v' ∈ (ρ.tate A).lineSpace A S (S \ Z) Q e ∧ v' ∘ sel J = Pi.single w 1) :
    ρ.galVec A S Z Q ℓ (sel (J ∆ {w})) * ρ.galVec A S Z Q ℓ (sel (J ∆ {z})) -
      ρ.galVec A S Z Q ℓ (sel J) * ρ.galVec A S Z Q ℓ (sel (J ∆ {w, z})) =
      ρ.galVec A S Z Q ℓ (sel J) ^ 2 * (v (.inr z) * v' (.inr z)) := by
  obtain ⟨G, hG, hΔ⟩ := hL.exists_chart hJ.isUnit
  have a : ∀ I, ρ.galVec A S Z Q ℓ (sel (J ∆ I)) = ρ.galVec A S Z Q ℓ (sel J) * pminor G I := fun I => by
    rw [← pluckerVector₂_frame_symmDiff J]; exact congrFun hΔ _
  have b : v (.inr z) = G z w := by
    simpa [hv.2, complementCoordinate, hz] using congrFun (mem_graph.1 (hG.le hv.1)) z
  have c : v' (complementCoordinate J z) = G w z := by
    have := recip_chart hL he J (hG.ge (frame_mulVec_mem J G (Pi.single z 1))) hv'.1
    rw [frame_mulVec_comp_chartCoordinate, hv'.2] at this
    simpa [hw, hz] using this
  rw [complementCoordinate, if_neg hz] at c
  rw [a, a, a, b, c, principalMinor_eq_det_submatrix G (J := {w, z}) ![w, z] (by simpa [Function.Injective] using ⟨hwz, hwz.symm⟩)
    (by simp [eq_comm]), det_fin_two]
  simp; ring

end

variable {Q : Fin n → Marked p} {ℓ ℓ' : ν → κ} {q : Marked p} {J : Finset (Fin n)} {H : Subgroup K.toSubgroup} {g : K.toSubgroup}

theorem isNew_cons (hQ : IsNew K S Q) (hq : q.IsDeep K) (h : ∀ x : 𝔾 p, x • q.w ∉ S ∪ primes K Q) :
    IsNew K S (vecCons q Q) :=
  ⟨Fin.cases hq hQ.deep, Fin.cases (fun a => h 1 (.inl (by simpa using a))) hQ.not_mem, fun i j g hg e => by
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp only [cons_val_zero, cons_val_succ] at e
    · rfl
    · exact (h g (.inr (e ▸ mem_primes _ Q _))).elim
    · exact (h g⁻¹ (.inr (by rw [← e, inv_smul_smul]; exact mem_primes _ Q _))).elim
    · rw [hQ.inj _ _ g hg e]⟩

theorem cons_ne_zero (hL : ρ.Lined A E S Z (vecCons q Q) fun _ => ℓ) (hJ : ρ.galVec A S Z Q (fun _ => ℓ) (sel J) ≠ 0) :
    ρ.galVec A S Z (vecCons q Q) (fun _ => ℓ) (sel (J.map (Fin.succEmb n))) ≠ 0 := by
  obtain ⟨u, hu⟩ := hL.galVec_comp_embedding (Fin.succEmb n)
  exact right_ne_zero_of_mul fun a => hJ ((hu J).trans a)

theorem cons_class (hQ : IsNew K S (vecCons q Q)) {h w} (hh : h ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z ∧
    sf K Q (fun _ => ℓ) h ∘ sel J = Pi.single w 1) :
    sf K (vecCons q Q) (fun _ => ℓ) h ∈ ρ.lineSpace A S Z (vecCons q Q) (fun _ => ℓ) ∧
      sf K (vecCons q Q) (fun _ => ℓ) h ∘ sel (J.map (Fin.succEmb n)) = Pi.single w.succ 1 := by
  have hs : primes K.toSubgroup Q ⊆ primes K.toSubgroup (vecCons q Q) :=
    Set.iUnion_mono' fun i => ⟨i.succ, by rw [cons_val_succ]⟩
  refine ⟨⟨h, ⟨cocycles_mono (Set.union_subset_union_right S hs) hh.1.1, hh.1.2⟩, rfl⟩,
    funext (Fin.cases ?_ fun i => ?_)⟩
  · have := IsContCocycle.unr hh.1.1 _ (τ_mem (q := q) (hQ.deep 0) fun a => a.elim (hQ.not_mem 0) fun a => by
      obtain ⟨i, g, hg, e⟩ := Set.mem_iUnion.1 a
      exact i.succ_ne_zero (hQ.inj i.succ 0 g hg e))
    simp [sel, this]
  · by_cases a : i ∈ J <;> simpa [sel, a, Pi.single_apply] using congrFun hh.2 i

theorem exists_not_proportional (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hH : IsDeepCoset S H g)
    (hρ : ρ.IsRep A S) (hρ' : ρ'.IsRep A S)
    (reg : ∀ v ∈ Z, localInv ρ.lin v = ⊥ ∧ localInv ρ'.lin v = ⊥)
    (reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥ ∧ localInv (ρ'.tate A).lin v = ⊥)
    (hS : ∀ i, SahLemmaHypotheses (![ρ, ρ.tate A, ρ', ρ'.tate A] i).lin H) (hD : Distinct fun i => (![ρ, ρ.tate A, ρ', ρ'.tate A] i).lin)
    (hF : FrobeniusFree fun i => (![ρ, ρ.tate A, ρ', ρ'.tate A] i).lin)
    (hℓ : IsLineMat 1 (ρ g) ℓ 0 0) (hℓ' : IsLineMat 1 (ρ' g) ℓ' 0 0) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), (∀ i, Q i ∈ coset H g) ∧ ρ.Lined A E S Z Q (fun _ => ℓ) ∧
      ρ'.Lined A E S Z Q (fun _ => ℓ') ∧
      ¬ ∃ u : κ, ∀ J, ρ.galVec A S Z Q (fun _ => ℓ) (sel J) = u * ρ'.galVec A S Z Q (fun _ => ℓ') (sel J) := by
  by_contra! prop
  obtain ⟨e, he⟩ := hℓ.exists_fixed
  obtain ⟨e', he'⟩ := hℓ'.exists_fixed
  let 𝒞 : Set (Marked p) := {q | q ∈ coset H g ∧ q.w.I ≤ K ∧ q.w.tame q.τ = 1}
  have mk {n} {Q : Fin n → Marked p} (hN : IsNew K S Q) (hC : ∀ i, Q i ∈ 𝒞) {ρ : MatRep K.toSubgroup ν κ} {ℓ e}
      (hρ : ρ.IsRep A S) (hℓ : IsLineMat 1 (ρ g) ℓ 0 0) (he : ℓ ⬝ᵥ e = 1 ∧ ρ g *ᵥ e = e) (s : SahLemmaHypotheses ρ.lin H) :
      ρ.Lined A E S Z Q (fun _ => ℓ) ∧ ρ.IsDualLines A Q (fun _ => ℓ) fun _ => e :=
    ⟨⟨hp, hZ, hρ, hN, fun i => by rwa [apply_coset s (hC i).1]⟩, fun i => (hC i).2.1,
      fun i => by rw [apply_coset s (hC i).1, he.2], fun i ψ => by simp [(hC i).2.2, he.1]⟩
  obtain ⟨n, Q, J, w, hw, hN, hC, hJ⟩ : ∃ (n : ℕ) (Q : Fin n → Marked p) (J : Finset (Fin n)) (w : Fin n),
      w ∉ J ∧ IsNew K S Q ∧ (∀ i, Q i ∈ 𝒞) ∧ ρ.galVec A S Z Q (fun _ => ℓ) (sel J) ≠ 0 := by
    obtain ⟨n, Q, hC, hL, hJ⟩ := exists_galVec_ne_zero (seesPairs_coset hp hρ hH (hS 0) (hS 1) hℓ (X := ∅) (𝒞 := 𝒞) (by simp)
      fun _ a b c _ => ⟨a, b, c⟩) hp hZ hρ (fun v a => (reg v a).1) fun v a => (reg' v a).1
    obtain ⟨q, hq, hd, hI, ht, hn, -⟩ := exists_prime (A := A) (ν := ν) (κ := κ) hH (level hZ.level Q) Set.subset_union_left H.one_mem
    have hN := isNew_cons hL.new hd hn
    have hC : ∀ i, vecCons q Q i ∈ 𝒞 := Fin.cases ⟨hq, hI, ht⟩ hC
    exact ⟨_, _, _, 0, by simp, hN, hC, cons_ne_zero (mk hN hC hρ hℓ he (hS 0)).1 hJ⟩
  obtain ⟨L, D⟩ := mk hN hC hρ hℓ he (hS 0)
  obtain ⟨L', D'⟩ := mk hN hC hρ' hℓ' he' (hS 2)
  have hJ' : ρ'.galVec A S Z Q (fun _ => ℓ') (sel J) ≠ 0 := by
    obtain ⟨u, hu⟩ := prop n Q (fun i => (hC i).1) L L'
    exact right_ne_zero_of_mul (hu J ▸ hJ)
  have four : ∀ i, ∃ E, (![ρ, ρ.tate A, ρ', ρ'.tate A] i).Lined A E S (![Z, S \ Z, Z, S \ Z] i) Q (fun _ => ![ℓ, e, ℓ', e'] i) ∧
      (![ρ, ρ.tate A, ρ', ρ'.tate A] i).galVec A S (![Z, S \ Z, Z, S \ Z] i) Q (fun _ => ![ℓ, e, ℓ', e'] i) (sel J) ≠ 0 := by
    intro i; fin_cases i
    exacts [⟨_, L, hJ⟩, ⟨_, L.tate D, galVec_tate_ne_zero L D (fun v a => (reg v a).1) (fun v a => (reg' v a).1) hJ⟩,
      ⟨_, L', hJ'⟩, ⟨_, L'.tate D', galVec_tate_ne_zero L' D' (fun v a => (reg v a).2) (fun v a => (reg' v a).2) hJ'⟩]
  choose _ f1 f2 using four
  choose h hh using fun i => exists_class (f1 i) (f2 i) (Pi.single w 1)
  have hs : ∀ i, ![ℓ, e, ℓ', e'] i ⬝ᵥ h i (inK _ (Q w).τ) = 1 := fun i => by
    simpa only [Function.comp, sel, if_neg hw, sf_inl_eq_dotProduct, Pi.single_eq_same] using congrFun (hh i).2 w
  obtain ⟨γ, hγ, hne⟩ := exists_eval_line_ne_zero hS hD hF (J := fun _ => Unit) (fun i _ => h i)
    (fun i _ => IsContCocycle.mul (hh i).1.1) (fun i c ⟨x, hx⟩ => by
      have := congrArg (![ℓ, e, ℓ', e'] i ⬝ᵥ ·) (hx (inK _ (Q w).τ))
      simp only [lin_apply, ρ_τ (f1 i), Fintype.sum_unique, dotProduct_smul, hs] at this
      exact funext fun _ => by simpa using this)
    (fun i => dotProductBilin κ κ (![ℓ, e, ℓ', e'] i)) (fun i a => one_ne_zero ((hs i).symm.trans (LinearMap.congr_fun a _))) g
    (P := .X ⟨0, ()⟩ * .X ⟨1, ()⟩ - .X ⟨2, ()⟩ * .X ⟨3, ()⟩)
    fun a => by simpa using congrArg (MvPolynomial.eval fun s => ![1, 1, 0, 0] s.1) a
  obtain ⟨q, hq, hd, hI, ht, hn, hv⟩ := exists_prime (A := A) (ν := ν) (κ := κ) hH (level hZ.level Q) Set.subset_union_left hγ
  replace hN := isNew_cons hN hd hn
  replace hC : ∀ i, vecCons q Q i ∈ 𝒞 := Fin.cases ⟨hq, hI, ht⟩ hC
  obtain ⟨L, D⟩ := mk hN hC hρ hℓ he (hS 0)
  obtain ⟨L', D'⟩ := mk hN hC hρ' hℓ' he' (hS 2)
  have a := minor_identity L D (cons_ne_zero L hJ) w.succ_ne_zero (by simpa using hw) (by simp)
    (cons_class hN (hh 0)) (cons_class hN (hh 1))
  have a' := minor_identity L' D' (cons_ne_zero L' hJ') w.succ_ne_zero (by simpa using hw) (by simp)
    (cons_class hN (hh 2)) (cons_class hN (hh 3))
  obtain ⟨u, hu⟩ := prop _ _ (fun i => (hC i).1) L L'
  refine mul_ne_zero (pow_ne_zero 2 (cons_ne_zero L hJ)) hne ?_
  simp only [hu, sf_inr_eq_dotProduct, cons_val_zero, cons_val, fun i => hv _ _ (hh i).1.1, map_sub, map_mul, MvPolynomial.eval_X,
    dotProductBilin_apply_apply] at a a' ⊢
  linear_combination u ^ 2 * a' - a

end ArtinSoluble.Bundle
