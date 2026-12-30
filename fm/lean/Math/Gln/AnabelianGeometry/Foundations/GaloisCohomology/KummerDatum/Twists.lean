import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.MultiplicativeMaps

noncomputable section

namespace PadicSections
namespace G
namespace KummerTwistRatio

open KummerCharacterFamilies

variable {K : Type} [Field K]

def tHom (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (φ : HE.Cl K → HE.Cl K)
    (hφ : IsMultiplicativeOnConstants p φ) : LR K l →* LR K l where
  toFun u := by
    refine ⟨Units.mk0 (φ ((u : (HE.Cl K)ˣ) : HE.Cl K)) ?_, ?_⟩
    · intro h0
      obtain ⟨j, hj⟩ := lr_pow l u
      have := mk_pow p hp hφ (mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl j hj) (l ^ j)
      rw [hj, hφ.2, h0, zero_pow (pow_ne_zero _ hl.ne_zero)] at this
      exact one_ne_zero this
    · obtain ⟨j, hj⟩ := lr_pow l u
      refine ⟨j, Units.ext ?_⟩
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      rw [← mk_pow p hp hφ (mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl j hj), hj, hφ.2]
  map_one' := by apply Subtype.ext; apply Units.ext; simp [hφ.2]
  map_mul' a c := by
    apply Subtype.ext; apply Units.ext
    obtain ⟨i, hi⟩ := lr_pow l a
    obtain ⟨j, hj⟩ := lr_pow l c
    simp [hφ.1 _ (mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl i hi) _ (mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl j hj)]

theorem tHom_val (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (φ : HE.Cl K → HE.Cl K)
    (hφ : IsMultiplicativeOnConstants p φ) (u : LR K l) :
    (((tHom p l hp hl hpl φ hφ u : LR K l) : (HE.Cl K)ˣ) : HE.Cl K) =
      φ ((u : (HE.Cl K)ˣ) : HE.Cl K) := rfl

open Classical in
def tw (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (f : HE.Cl K → HE.Cl K) :
    FamiliesModLocallyTorsion K p l →* FamiliesModLocallyTorsion K p l :=
  if h : ∃ f', HE.IsInverseConstantAutPair p f f' then
    dMap p l (tHom p l hp hl hpl (Classical.choose h) (mk_of_aut p (Classical.choose_spec h)))
  else MonoidHom.id _

theorem dMap_inj (p l : ℕ) (φ : LR K l →* LR K l) (hφ : ∀ w, φ w = 1 → w = 1) :
    Function.Injective (dMap p l φ) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 : (QuotientGroup.mk (famMap l φ f) : FamiliesModLocallyTorsion K p l) = 1 := hx
  obtain ⟨n, hn, U, hU, h1U, hf⟩ := (mk_one_iff p l _).1 h1
  refine (mk_one_iff p l f).2 ⟨n, hn, U, hU, h1U, fun b hb g hg hgb => hφ _ ?_⟩
  rw [map_pow]; exact hf b hb g hg hgb

theorem tw_inj (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (f : HE.Cl K → HE.Cl K) :
    Function.Injective (tw p l hp hl hpl f) := by
  unfold tw
  split_ifs with h
  · apply dMap_inj
    intro w hw
    have hau := Classical.choose_spec h
    obtain ⟨j, hj⟩ := lr_pow l w
    have hwk := mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl j hj
    have h1 := congrArg (fun z : LR K l => ((z : (HE.Cl K)ˣ) : HE.Cl K)) hw
    simp only [tHom_val] at h1
    apply Subtype.ext; apply Units.ext
    have := (hau.2.2.1 _ hwk).1
    rw [h1, show ((1 : LR K l) : (HE.Cl K)ˣ) = 1 from rfl, Units.val_one, hau.2.2.2.1] at this
    rw [← this]; rfl
  · exact Function.injective_id

theorem tw_act (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (f : HE.Cl K → HE.Cl K)
    (s : HE.GK K) (x : FamiliesModLocallyTorsion K p l) : tw p l hp hl hpl f (dAct p l s x) = dAct p l s (tw p l hp hl hpl f x) := by
  unfold tw
  split_ifs with h
  · obtain ⟨F, rfl⟩ := QuotientGroup.mk_surjective x
    refine congrArg (QuotientGroup.mk (s := LocallyTorsionFamilies K p l)) ?_
    funext b g
    apply Subtype.ext; apply Units.ext
    show (Classical.choose h) (s _) = s ((Classical.choose h) _)
    obtain ⟨j, hj⟩ := lr_pow l (F b (s⁻¹ * g * s))
    exact mk_comm p l hp hl hpl (mk_of_aut p (Classical.choose_spec h)) (mk_of_g p s) j hj
  · rfl

theorem tw_frob (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (a a' c c' : HE.Cl K → HE.Cl K)
    (ha : HE.IsInverseConstantAutPair p a a') (hc : HE.IsInverseConstantAutPair p c c') (n : ℕ)
    (hfr : ∀ x : HE.Cl K, (∃ j : ℕ, x ^ (l ^ j) = 1) → a x = c (x ^ (p ^ n))) (u : FamiliesModLocallyTorsion K p l) :
    tw p l hp hl hpl a u ^ (p ^ n) = tw p l hp hl hpl c u := by
  have h1 : ∃ f', HE.IsInverseConstantAutPair p a f' := ⟨a', ha⟩
  have h2 : ∃ f', HE.IsInverseConstantAutPair p c f' := ⟨c', hc⟩
  unfold tw
  rw [dif_pos h1, dif_pos h2]
  obtain ⟨F, rfl⟩ := QuotientGroup.mk_surjective u
  refine (QuotientGroup.mk_pow (N := LocallyTorsionFamilies K p l) _ _).symm.trans ?_
  refine congrArg (QuotientGroup.mk (s := LocallyTorsionFamilies K p l)) ?_
  funext b g
  apply Subtype.ext; apply Units.ext
  have hA := Classical.choose_spec h1
  have hC := Classical.choose_spec h2
  obtain ⟨j, hj⟩ := lr_pow l (F b g)
  set v := (((F b g : LR K l) : (HE.Cl K)ˣ) : HE.Cl K) with hv
  have hvk : v ∈ HE.kSet (K := K) p := mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl j hj
  show ((Classical.choose h1) v) ^ (p ^ n) = (Classical.choose h2) v
  set x := (Classical.choose h1) v with hx
  have hxj : x ^ (l ^ j) = 1 := by
    rw [hx, ← mk_pow p hp (mk_of_aut p hA) hvk, hj, (mk_of_aut p hA).2]
  have hax : a x = v := (hA.2.2.1 v hvk).1
  have hv2 : v = c (x ^ (p ^ n)) := by rw [← hax]; exact hfr x ⟨j, hxj⟩
  rw [hv2, (hC.2.2.1 _ (constants_pow_mem₂ p hp (mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl j hxj) _)).2]

end KummerTwistRatio
end G
end PadicSections
