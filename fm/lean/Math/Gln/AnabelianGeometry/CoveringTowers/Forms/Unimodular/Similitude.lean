import Gln.AnabelianGeometry.CoveringTowers.First.Symplectic
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Monsky
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level
import Gln.AnabelianGeometry.CoveringTowers.Traces.Centralizer

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular

open Matrix

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (ρ : FullRepresentation p g G)

theorem multiplier_eq_one (hg : 0 < g) {γ : G} (hγ : ρ.hom γ ∈ symplecticGroup (Fin g) ℤ_[p]) :
    ρ.multiplier γ = 1 := by
  simpa [J] using congr($((ρ.similitude γ).symm.trans hγ) (.inr ⟨0, hg⟩) (.inl ⟨0, hg⟩))

theorem det_hom (γ : G) : (ρ.hom γ).det = ρ.multiplier γ ^ g := by
  have hc : ρ.multiplier γ * ρ.multiplier γ⁻¹ = 1 := by simp [← map_mul]
  let D : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p] := fromBlocks 1 0 0 (ρ.multiplier γ⁻¹ • 1)
  have hD : D * ρ.hom γ ∈ symplecticGroup (Fin g) ℤ_[p] := SymplecticGroup.mem_iff.2 <| calc
    _ = D * (ρ.hom γ * J (Fin g) ℤ_[p] * (ρ.hom γ)ᵀ) * Dᵀ := by simp only [transpose_mul, mul_assoc]
    _ = _ := by
      rw [ρ.similitude, Matrix.mul_smul, Matrix.smul_mul]
      simp [D, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, smul_smul, hc]
  simpa [D, ← mul_assoc, ← mul_pow, hc] using
    congr(ρ.multiplier γ ^ g * $(SymplecticGroup.det_eq_one hD))

theorem exists_vecMul_eq (hg : 0 < g) {w : Fin g ⊕ Fin g → ℤ_[p]} {i} (hw : IsUnit (w i)) (γ : G) :
    ∃ δ, ρ.multiplier δ = ρ.multiplier γ ∧ w ᵥ* ρ.hom δ = w := by
  have hv : ∃ j, IsUnit ((w ᵥ* ρ.hom γ) j) := by
    have : IsUnit ((w ᵥ* ρ.hom γ ᵥ* ρ.hom γ⁻¹) i) := by simpa [← map_mul] using hw
    change IsUnit (∑ j, (w ᵥ* ρ.hom γ) j * ρ.hom γ⁻¹ j i) at this
    obtain ⟨j, -, hj⟩ := IsLocalRing.exists_of_isUnit_sum this
    exact ⟨j, isUnit_of_mul_isUnit_left hj⟩
  obtain ⟨A, hA, hAw⟩ := Symplectic.exists_mulVec_eq hv ⟨i, hw⟩
  obtain ⟨δ, hδ⟩ := ρ.full _ (SymplecticGroup.transpose_mem hA)
  refine ⟨γ * δ, ?_, by rw [map_mul, ← vecMul_vecMul, hδ, vecMul_transpose, hAw]⟩
  rw [map_mul, multiplier_eq_one ρ hg (γ := δ) (hδ ▸ SymplecticGroup.transpose_mem hA), mul_one]

theorem exists_linearForm {T ι : Type} [CommGroup T] [TopologicalSpace T] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (b : T ≃ₜ* Multiplicative (ι → ℤ_[p])) {χ : T →* PadicAlgCl p}
    (hχ : IsOpen (χ.ker : Set T)) : ∃ (w : ι → ℤ_[p]) (i : ι) (f : ℤ_[p] → PadicAlgCl p),
      w i = 1 ∧ ∀ x, χ x = f (w ⬝ᵥ (b x).toAdd) := by
  have := IsFree.of_equiv_pi b
  obtain ⟨_, _, -⟩ := IsFree.profinite p T
  let y (i : ι) : T := b.symm (.ofAdd (Pi.single i 1))
  obtain ⟨i, hi⟩ := Iwasawa.Monsky.exists_generator hχ y
  choose m hm using hi
  have hc : Continuous χ := by
    simpa [Function.comp_def] using (Iwasawa.continuous_eval_character hχ).comp Iwasawa.continuous_of
  refine ⟨Function.update (fun j => m j) i 1, i, fun a => χ (IsFree.powerMap a (y i)), by simp, ?_⟩
  intro x
  refine (IsBasis.of_equiv b).induction_on (P := fun x => χ x = χ (IsFree.powerMap (_ ⬝ᵥ (b x).toAdd) _))
    x (isClosed_eq hc (hc.comp (IsFree.continuous_powerMap
      (continuous_const.dotProduct (continuous_toAdd.comp b.continuous)) continuous_const)))
    (by simp) (fun j => ?_) fun s t hs ht => by simp [IsFree.powerMap_add, ← hs, ← ht]
  by_cases hj : j = i
  · simp [hj, y]
  · simpa [hj] using (hm j).symm

variable {ρ} {X : Level p g k G}

def act (e : X.group) : Layer X.kernel →ₜ* Layer X.kernel :=
  Layer.act X.kernel ⟨e, Subgroup.le_normalizer_of_normal (Subgroup.mem_top e)⟩

abbrev stabilizer (χ : Layer X.kernel →* PadicAlgCl p) : Subgroup X.group :=
  characterStabilizer (χ.comp (Layer.mk X.kernel).toMonoidHom)

variable {χ : Layer X.kernel →* PadicAlgCl p} {e : X.group}

theorem mem_stabilizer : e ∈ stabilizer χ ↔ ∀ x, χ (act e x) = χ x :=
  mem_characterStabilizer_layer_iff.trans ⟨fun h => h.2, fun h => ⟨_, h⟩⟩

theorem mem_stabilizer_pow (he : e ∈ stabilizer χ) (j : ℕ) : e ∈ stabilizer (χ ^ j) :=
  mem_stabilizer.2 fun x => congr($(mem_stabilizer.1 he x) ^ j)

variable (h : Standing ρ X)
include h

theorem exists_coordinates : ∃ b : Layer X.kernel ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]),
    ∀ e x, (b (act e x)).toAdd = ρ.hom (X.proj e) *ᵥ (b x).toAdd :=
  (Level.exists_layerEquiv h.liesOver).imp fun _ hb e =>
    hb e fun x hx => Subgroup.Normal.conj_mem inferInstance x hx e

theorem isFree_layer : IsFree p (Layer X.kernel) :=
  .of_equiv_pi (exists_coordinates h).choose

theorem nontrivial_layer : Nontrivial (Layer X.kernel) :=
  ⟨_, _, (IsBasis.of_equiv (exists_coordinates h).choose).ne_one (.inl ⟨1, h.genus⟩)⟩

theorem mem_layerCentralizer_of_eq_one (he : ρ.hom (X.proj e) = 1) : e ∈ layerCentralizer X.kernel := by
  obtain ⟨b, hb⟩ := exists_coordinates h
  exact ⟨_, show act e = _ from ContinuousMonoidHom.ext fun x => b.injective <|
    Multiplicative.toAdd.injective <| (hb e x).trans (by simp [he])⟩

theorem act_of_eq_neg_one (he : ρ.hom (X.proj e) = -1) (x : Layer X.kernel) : act e x = x⁻¹ := by
  obtain ⟨b, hb⟩ := exists_coordinates h
  exact b.injective <| Multiplicative.toAdd.injective <| (hb e x).trans (by simp [he, neg_mulVec])

theorem exists_mem_stabilizer (hχ : IsOpen (χ.ker : Set (Layer X.kernel))) (γ : G) :
    ∃ e ∈ stabilizer χ, ρ.multiplier (X.proj e) = ρ.multiplier γ := by
  obtain ⟨b, hb⟩ := exists_coordinates h
  have : Nonempty (Fin g) := ⟨1, h.genus⟩
  obtain ⟨w, i, f, hw, hf⟩ := exists_linearForm b hχ
  obtain ⟨e, hc, he⟩ := X.proj_surjective.exists.1
    (exists_vecMul_eq ρ (two_pos.trans_le h.genus) (w := w) (hw ▸ isUnit_one) γ)
  refine ⟨e, mem_stabilizer.2 fun x => ?_, hc⟩
  rw [hf, hf, hb, dotProduct_mulVec, he]

end MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular
