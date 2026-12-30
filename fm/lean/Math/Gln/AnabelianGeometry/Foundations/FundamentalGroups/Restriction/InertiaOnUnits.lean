import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Monotone
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerSurjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow

noncomputable section

namespace PadicSections
namespace G
namespace UniformizerRootLayer

open B

theorem roots {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) {b : ℕ} {ze : k} (hze : IsPrimitiveRoot ze (l ^ b)) :
    ∃ z : ℕ → k, twRoots k l z ∧ z b = ze := by
  obtain ⟨z₀, hz₀⟩ := exists_compatible_primitive_roots hl hlk
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine ⟨z₀, hz₀, ?_⟩
    have h1 := (hz₀ 0).1
    simp only [pow_zero] at h1 hze
    rw [IsPrimitiveRoot.one_right_iff] at h1 hze
    rw [h1, hze]
  · have hpos : 0 < l ^ b := pow_pos hl.pos b
    haveI : NeZero (l ^ b) := ⟨hpos.ne'⟩
    obtain ⟨i, -, rfl⟩ := (hz₀ b).1.eq_pow_of_pow_eq_one hze.pow_eq_one
    have hcop : i.Coprime (l ^ b) := ((hz₀ b).1.pow_iff_coprime hpos i).1 hze
    have hcl : i.Coprime l := Nat.Coprime.coprime_dvd_right (dvd_pow_self l hb.ne') hcop
    refine ⟨fun a => z₀ a ^ i, fun a => ⟨(hz₀ a).1.pow_of_coprime i (Nat.Coprime.pow_right a hcl), ?_⟩, rfl⟩
    show (z₀ (a + 1) ^ i) ^ l = z₀ a ^ i
    rw [← pow_mul, mul_comm i l, pow_mul, (hz₀ a).2]

theorem unif {k L T : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra L T]
    (W : ValuationSubring T) (V : HPlace k L) (hV : W.comap (algebraMap L T) = V.1) {t t' : L}
    (ht : IsUnif V t) (ht' : IsUnif V t') :
    W.valuation (algebraMap L T t) = W.valuation (algebraMap L T t') := by
  have e := comap_valuation_isEquiv (algebraMap L T) W
  rw [hV] at e
  exact le_antisymm ((e t t').1 (ht'.2 t ht.1)) ((e t' t).1 (ht.2 t' ht'.1))

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def below (hb : twBase k L A l) (W : towerPlace k L A l S) : HPlace k L :=
  haveI := (galois_towerGroup_isProL k L A l S hb).1
  ⟨W.1.comap (algebraMap L _), fun c => ValuationSubring.mem_comap.2 (W.2.2 c),
    valuationSubring_comap_ne_top₂ W.1 W.2.1⟩

theorem below_eq (hb : twBase k L A l) (W : towerPlace k L A l S) :
    W.1.comap (algebraMap L _) = (below hb W).1 := rfl

theorem layer (hb : twBase k L A l) (W : towerPlace k L A l S) (V : HPlace k L)
    (hV : W.1.comap (algebraMap L _) = V.1) {t : L} (ht : IsUnif V t) (y : twT k L A l S) :
    ∃ (π : twT k L A l S) (e : ℕ), π ≠ 0 ∧
      (y ≠ 0 → ∃ j : ℤ, W.1.valuation y = W.1.valuation π ^ j) ∧
      W.1.valuation (algebraMap L _ t) = W.1.valuation π ^ (l ^ e) ∧
      (y ∈ W.1 → ∃ c : k, W.1.valuation (y - algebraMap L _ (algebraMap k L c)) < 1) := by
  obtain ⟨hgal, -, -, hN⟩ := galois_towerGroup_isProL k L A l S hb
  obtain ⟨hk0, hL, -, -, hl, -⟩ := hb
  haveI := hgal; haveI := hk0
  obtain ⟨K, hK1, hK2, hyK⟩ := exists_finite_galois_layer_mem (L := L) y
  haveI := hK1; haveI := hK2
  obtain ⟨π, e, c, -, hπ0, -, hval, hte, hres, -, -⟩ :=
    exists_uniformizer_on_layer hL hl hN W.1 W.2.1 (fun c => W.2.2 c) V hV ht K
  exact ⟨π, e, hπ0, fun hy => hval y hyK hy, hte, fun hyW => hres y hyK hyW⟩

theorem unit (hb : twBase k L A l) (W : towerPlace k L A l S) (s : towerGaloisGroup₂ k L A l S) (hs : s ∈ twStab W)
    (u : twT k L A l S) (hu : W.1.valuation u = 1) : W.1.valuation (s u / u - 1) < 1 := by
  haveI := hb.1
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k L hb.2.1).2.1 (below hb W)
  have hs' : ∀ a, s a ∈ W.1 ↔ a ∈ W.1 := hs
  refine valuation_aut_div_unit_sub_one_lt_one W.1 (⊤ : IntermediateField L (twT k L A l S)) (fun c => W.2.2 c) ?_ s
    (fun x _ => hs' x) IntermediateField.mem_top hu
  intro w _ hw
  obtain ⟨-, -, -, -, -, hres⟩ := layer hb W (below hb W) (below_eq hb W) ht w
  exact hres hw

end UniformizerRootLayer
end G
end PadicSections
