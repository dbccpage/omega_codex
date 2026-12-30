import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Level
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicColumnMatrices
open ArtinAllFields ArtinAllFields.EisensteinLadder ArtinSoluble

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}

theorem mem_add_v (S : F.Lev) (v : Place p) : v ∈ S.add v := by
  first | exact Fld.Lev.mem_add_self | exact S.mem_add_self v | exact Fld.Lev.mem_add_self S v

theorem pow_congr_pKer {g g' : 𝔾 p} (hg : g ∈ F.G) (h : g⁻¹ * g' ∈ pKer S) (k : ℕ) : (g ^ k)⁻¹ * g' ^ k ∈ pKer S := by
  induction k with
  | zero => simp [one_mem]
  | succ k ih =>
    have e : (g ^ (k + 1))⁻¹ * g' ^ (k + 1) = g⁻¹ * ((g ^ k)⁻¹ * g' ^ k) * g⁻¹⁻¹ * (g⁻¹ * g') := by
      rw [pow_succ, pow_succ]; group
    rw [e]
    exact mul_mem (conj_mem_pKer (inv_mem hg) ih) h

theorem frob_pow {v : Place p} {w : Place p} {g φ : 𝔾 p} {k : ℕ} (hv : FrobIs S v g) (hφ : FrobIs S v φ)
    (hw : FrobIs S w (φ ^ k)) : FrobIs S w (g ^ k) :=
  hw.iff.2 (pow_congr_pKer hφ.mem (hφ.iff.1 hv) k)

theorem same_frob {u x : Place p} {g g' : 𝔾 p} (hu : FrobIs S u g') (hx : FrobIs S x g') (hg : FrobIs S x g) :
    FrobIs S u g := hu.iff.2 (hx.iff.1 hg)

theorem frobIs_of_frob {v : Place p} {φ : 𝔾 p} (hv : v ∉ S) (hφ : v.IsFrob F.G φ) : FrobIs S v φ :=
  ⟨hv, φ, hφ, by simp [one_mem]⟩

theorem frobIs_mem {F' : Fld E} {v : Place p} {g : 𝔾 p} (h : FrobIs S v g) (hs : v.Split F.G F'.G) (hk : pKer S ≤ F'.G) :
    g ∈ F'.G := by
  obtain ⟨-, φ, hφ, hgk⟩ := h
  have h1 : φ ∈ F'.G := hs ⟨hφ.mem_D, hφ.mem⟩
  have := mul_mem h1 (inv_mem (hk hgk))
  simpa [← mul_assoc] using this

theorem not_finite_up (le : S ≤ T) {g : F.G} (h : ¬ IsOfFinOrder (S.toCl g)) : ¬ IsOfFinOrder (T.toCl g) := by
  intro hf
  rw [isOfFinOrder_iff_pow_eq_one] at hf h
  obtain ⟨k, hk, e⟩ := hf
  refine h ⟨k, hk, ?_⟩
  rw [← Fld.Lev.Sd.lower_toCl le g, ← map_pow, e, map_one]

theorem toCl_eq {g h : F.G} (e : (g : 𝔾 p)⁻¹ * h ∈ pKer S) : S.toCl g = S.toCl h := by
  have := toCl_pKer (g := g⁻¹ * h) (by simpa using e)
  rwa [map_mul, map_inv, inv_mul_eq_one] at this

theorem not_finite_frob {w : Place p} {g : 𝔾 p} (hw : FrobIs S w g) (hD : ∃ g₀ : F.G, ↑g₀ ∈ w.D ∧ ¬ IsOfFinOrder (S.toCl g₀)) :
    ¬ IsOfFinOrder (S.toCl ⟨g, hw.mem⟩) := by
  obtain ⟨g₀, hg₀, hinf⟩ := hD
  obtain ⟨hS, φ, hφ, hk⟩ := hw
  rw [toCl_eq (h := ⟨φ, hφ.mem⟩) hk]
  intro hf
  rw [isOfFinOrder_iff_pow_eq_one] at hf hinf
  obtain ⟨k, hk0, e⟩ := hf
  refine hinf ⟨k, hk0, ?_⟩
  let K : Subgroup F.G :=
    { carrier := {x | S.toCl x ^ k = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        show S.toCl (a * b) ^ k = 1
        rw [map_mul, mul_pow, show S.toCl a ^ k = 1 from ha, show S.toCl b ^ k = 1 from hb, one_mul]
      inv_mem' := fun {a} ha => by
        show S.toCl a⁻¹ ^ k = 1
        rw [map_inv, inv_pow, show S.toCl a ^ k = 1 from ha, inv_one] }
  have hc : IsClosed (K.map F.G.subtype : Set (𝔾 p)) :=
    isClosed_map_subtype (H := K) (isClosed_eq ((map_continuous S.toCl).pow k) continuous_const)
  have hI : w.I ⊓ F.G ≤ K.map F.G.subtype := fun x hx =>
    ⟨⟨x, hx.2⟩, show S.toCl _ ^ k = 1 by rw [toCl_pKer (inertia_le_pKer hS hx), one_pow], rfl⟩
  obtain ⟨y, hy, ey⟩ := Place.IsFrob.D_le hφ hc hI ⟨⟨φ, hφ.mem⟩, e, rfl⟩ ⟨hg₀, g₀.2⟩
  obtain rfl : y = g₀ := Subtype.ext ey
  exact hy

end ArtinAllFieldsProofs.CyclicColumnMatrices
