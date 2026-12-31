import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part09

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial

namespace EquivariantTuples

theorem Col_mono₂ {K I I' J : Type} [Field K] (S : I ↪ K) (S' : I' ↪ K) (h : J → K[X])
    (hS : Set.range S ⊆ Set.range S') (hc : Col S h) : Col S' h := fun j k hjk =>
  ⟨(hc j k hjk).1, (hc j k hjk).2.1, fun r hr => hS ((hc j k hjk).2.2 r hr)⟩

theorem exists_embedding_Col_and_QS (hb : Base) (kit : EquivarianceFacts) (B : Fam) (K : Type) [Field K] (ι σ : K →+* ℂ) (E : Fam)
    (hP : Pre ι σ E B) (Cs : Set K[X]) (hW : WeaklyEquivariant ι σ E Cs) (L : Set K[X]) (hL : L.Finite)
    (hLC : L ⊆ Cs) (R : Set K) (hR : R.Finite) :
    ∃ (I : Type) (_ : Finite I) (_ : Nontrivial I) (S : I ↪ K), R ⊆ Set.range S ∧
      ∀ (J : Type) (g : J → K[X]), Function.Injective g → (∀ j, g j ∈ L) →
        Col S g ∧ IsEquivariantTuple ι σ E S g := by
  have : Finite L := hL.to_subtype
  obtain ⟨I0, _, _, S0, hc0, hq0⟩ := hW L Subtype.val (fun x => hLC x.2) Subtype.val_injective
  let U : Set K := Set.range S0 ∪ R
  have : Finite U := ((Set.finite_range S0).union hR).to_subtype
  let j : I0 ↪ U := ⟨fun i => ⟨S0 i, Or.inl ⟨i, rfl⟩⟩, fun a b e => S0.injective (congrArg Subtype.val e)⟩
  have : Nontrivial U := j.injective.nontrivial
  let S : U ↪ K := Function.Embedding.subtype _
  have hj : j.trans S = S0 := rfl
  have hm := kit.mo hb kit.rp B K ι σ E hP U L S Subtype.val
  have hc : Col S (Subtype.val : L → K[X]) :=
    Col_mono₂ S0 S _ (by rintro _ ⟨i, rfl⟩; exact ⟨j i, rfl⟩) hc0
  have hq := hm.1 I0 j (hj ▸ hc0) (hj ▸ hq0)
  refine ⟨U, inferInstance, inferInstance, S, fun r hr => ⟨⟨r, Or.inr hr⟩, rfl⟩, ?_⟩
  intro J g hg hgL
  let k : J ↪ L := ⟨fun a => ⟨g a, hgL a⟩, fun a b e => hg (congrArg Subtype.val e)⟩
  exact ⟨fun a b hab => hc (k a) (k b) (k.injective.ne hab), hm.2.1 J k hc hq⟩

theorem smul_eq_C_algebraMap_mul {F K : Type} [Field F] [Field K] [Algebra F K] (y : F) (p : K[X]) :
    y • p = C (algebraMap F K y) * p := by
  rw [← smul_eq_C_mul, algebraMap_smul]

theorem fundamentalGroupAction_eighth_holds : Q2 := by
  intro hb kit B F K _ _ _ ι σ E hP V w hw hcV hs hQ hW J _ h hh hi
  choose y e he hye using hh
  let a : J → K := fun j => algebraMap F K (y j)
  have hh : ∀ j, h j = C (a j) * w + e j := fun j => by rw [hye, smul_eq_C_algebraMap_mul]
  let t : J → J → K[X] := fun j k => (y j - y k)⁻¹ • (e k - e j)
  have ht : ∀ j k, a j = a k ∨ (a j - a k ≠ 0 ∧ e k - e j = (C (a j) - C (a k)) * t j k) := by
    intro j k
    by_cases hjk : y j = y k
    · left; simp only [a, hjk]
    · right
      refine ⟨sub_ne_zero.2 fun f => hjk ((algebraMap F K).injective f), ?_⟩
      rw [← C_sub, ← map_sub, ← smul_eq_C_algebraMap_mul, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 hjk), one_smul]
  let T : Set K[X] := insert 0 (insert 1 (Set.range fun x : J × J => t x.1 x.2))
  have hT : T.Finite := ((Set.finite_range _).insert 1).insert 0
  have hTV : ∀ f ∈ T, f ∈ V := by
    rintro f (rfl | rfl | ⟨x, rfl⟩)
    · exact V.zero_mem
    · simpa using hcV 1
    · exact V.smul_mem _ (V.sub_mem (he _) (he _))
  have : CharZero K := ι.charZero
  obtain ⟨c, hc⟩ := (hT.preimage (f := fun c : K => (C c : K[X])) C_injective.injOn).exists_notMem
  have : Finite T := hT.to_subtype
  have : Nontrivial T := ⟨⟨0, by simp [T]⟩, ⟨1, by simp [T]⟩, by simp⟩
  let φ : J → K[X][X] := fun j => C (C (a j)) * X + C (e j)
  have hφ : ∀ j q, (φ j).eval q = C (a j) * q + e j := by
    intro j q
    simp only [φ, eval_add, eval_mul, eval_C, eval_X]
  have hφw : (fun j => (φ j).eval w) = h := funext fun j => by rw [hφ, hh]
  have hκ : Function.Injective fun j => (φ j).eval (C c) := by
    intro j k f
    simp only [hφ] at f
    rcases ht j k with g | ⟨g0, g⟩
    · apply hi
      rw [hh, hh, g]
      rw [g] at f
      linear_combination f
    · exfalso
      apply hc
      have h1 : (C (a j) - C (a k) : K[X]) ≠ 0 := by
        rw [← C_sub]; exact C_ne_zero.2 g0
      have h2 : t j k = C c := mul_left_cancel₀ h1 (by linear_combination -f - g)
      exact Or.inr (Or.inr ⟨(j, k), h2⟩)
  obtain ⟨I1, _, _, S1, hS1⟩ := exists_finite_col_of_splits (Set.range h) (Set.finite_range h) (by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    have := hs (y j - y k) _ (V.sub_mem (he j) (he k))
    rwa [show (y j - y k) • w + (e j - e k) = h j - h k by rw [hye j, hye k, sub_smul]; ring] at this)
  let L : Set K[X] := insert w (insert (C c) (T ∪ Set.range fun j => (φ j).eval (C c)))
  have hL : L.Finite := ((hT.union (Set.finite_range _)).insert _).insert _
  obtain ⟨I, _, _, S, hR, hS⟩ := exists_embedding_Col_and_QS hb kit B K ι σ E hP _ hW L hL (by
    rintro f (rfl | rfl | hf | ⟨j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (hcV c)
    · exact Or.inr (hTV f hf)
    · right
      simp only [hφ]
      rw [← C_mul]
      exact V.add_mem (hcV _) (he j)) (Set.range S1) (Set.finite_range S1)
  have hC : Col S h := Col_mono₂ S1 S h hR (hS1 J h hi fun j => ⟨j, rfl⟩)
  refine ⟨I, inferInstance, inferInstance, S, hC, ?_⟩
  have h1 := hS _ _ (injective_option_elim_of_ne (Subtype.val : T → K[X]) Subtype.val_injective w
    fun x f => hw (f ▸ hTV _ x.2)) (by
      rintro (_ | x)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl x.2)))
  have h2 := hS _ _ (injective_option_elim_of_ne (Subtype.val : T → K[X]) Subtype.val_injective (C c)
    fun x f => hc (show C c ∈ T from f ▸ x.2)) (by
      rintro (_ | x)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl x.2)))
  have h3 := hS _ _ hκ fun j => Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))
  rw [← hφw]
  refine kit.gp hb kit.rp kit.pa kit.sq B K ι σ E hP I T J S Subtype.val w (C c) φ
    h1.1 h2.1 ?_ h1.2 h2.2 h3.2 (fun u F' _ _ => hQ T _ F' _ ?_)
  · intro ρ _ z p hz hp j k f
    by_contra hjk
    have h0 := eval_sub_ne_zero_of_col ρ S h hC z hz j k hjk
    have hev : ∀ j, ((φ j).map (mapRingHom ρ)).evalEval z p = ρ (a j) * p + (e j).eval₂ ρ z := by
      intro j
      simp only [φ, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, evalEval_add, evalEval_mul,
        evalEval_C, evalEval_X, coe_mapRingHom, eval_map, eval_C]
    simp only [hev] at f
    rcases ht j k with g | ⟨g0, g⟩
    · apply h0
      rw [g] at f
      rw [hh, hh, g]
      simp only [eval₂_sub, eval₂_add]
      linear_combination f
    · have hp' : p ≠ (t j k).eval₂ ρ z := hp ⟨t j k, Or.inr (Or.inr ⟨(j, k), rfl⟩)⟩
      have g' := congrArg (eval₂ ρ z) g
      have g1 : ρ (a j) - ρ (a k) ≠ 0 := by
        rw [← map_sub]; exact (map_ne_zero ρ).2 g0
      simp only [eval₂_sub, eval₂_mul, eval₂_C] at g'
      apply mul_ne_zero g1 (sub_ne_zero.2 hp')
      linear_combination f + g'
  · intro j
    refine ⟨y j, (e j).eval u, ?_⟩
    rw [smul_eq_C_algebraMap_mul]
    simp only [φ, a, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, coe_evalRingHom, eval_C]

end EquivariantTuples
end PadicSections.GrothendieckTeichmullerTheory
