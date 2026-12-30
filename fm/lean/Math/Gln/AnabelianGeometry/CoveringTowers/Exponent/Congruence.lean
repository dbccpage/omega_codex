import Gln.AnabelianGeometry.CoveringTowers.Exponent.DehnTwist
import Gln.AnabelianGeometry.CoveringTowers.Exponent.Ratio
import Gln.AnabelianGeometry.CoveringTowers.Generic.Main
import Gln.AnabelianGeometry.CoveringTowers.Traces.Main

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exponent

open Iwasawa IsFree

variable {p g k : ℕ} [hp : Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {V W : Family p X.group} {U : Cover X} {z : Layer U.subgroup}

theorem exists_discriminant (h : Standing ρ X) (hk : 2 ≤ k) (hV : IsIntegralFamily ρ X V) (hz : z ≠ 1)
    {s : Set X.group} (hs : s ∈ large p X.group) :
    ∃ (n : ℕ) (c : Fin n × Fin n → X.group), 2 ≤ n ∧ n = (2 * g - 2) * U.subgroup.relIndex X.kernel ∧
      (∀ i, c i ∈ s) ∧ (Matrix.of fun i j =>
        (Ideal.Quotient.mk _ (V.interpolant U.subgroup (c i * c j)) : DivisorRing p z)).det ≠ 0 := by
  obtain ⟨R⟩ := (realizationStep h hk V hV).1 U
  obtain ⟨d, hd, hspan⟩ := (R.good s hs).exists_not_dvd (a := equation p z) fun hu =>
    one_ne_zero (α := DivisorRing p z) ((Ideal.Quotient.eq_zero_iff_dvd _ 1).2 hu.dvd)
  obtain ⟨χ, hχ⟩ := not_forall.1
    (mt (eq_zero_of_forall_value hz _) (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1 hd))
  obtain ⟨F⟩ := R.complex.nonempty_fibre_eval χ.isOpen χ.ne_one
  let x (n : {n : R.domain // n.1 ∈ s}) := F.matrix (R.rep n)
  have hx : Submodule.span (PadicAlgCl p) (Set.range x) = ⊤ := by
    rw [eq_top_iff, ← F.span_matrix, Submodule.span_le, Set.range_subset_iff]
    intro f
    have : F.matrix (d • f) ∈ Submodule.span (PadicAlgCl p) (Set.range x) := by
      refine Submodule.span_induction (p := fun f _ => F.matrix f ∈ Submodule.span _ (Set.range x)) ?_
        (by simp) (fun _ _ _ _ ha hb => ?_) (fun _ _ _ ha => ?_) (hspan f)
      · rintro _ ⟨n, hn, rfl⟩
        exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
      · rw [map_add]
        exact add_mem ha hb
      · rw [F.matrix_smul]
        exact Submodule.smul_mem _ _ ha
    rw [F.matrix_smul] at this
    exact (Submodule.smul_mem_iff _ hχ).1 this
  obtain ⟨c, hc⟩ := (Burnside.span_eq_top_iff_discriminant_ne_zero x).1 hx
  obtain ⟨b, hb⟩ := U.exists_isBasis (one_le_two.trans h.genus) h.depth
  refine ⟨_, fun i => (c i).1.1, Nat.le_sub_of_add_le R.complex.four_le,
    by simp [R.complex.rank_eq_card hb], fun i => (c i).2, fun h0 => hc ?_⟩
  rw [← χ.value.map_zero, ← h0, RingHom.map_det, Burnside.discriminant]
  congr 1
  ext i j
  simp only [Matrix.of_apply, x, ← map_mul, F.trace_matrix, (Crowell.hasTrace_iff _).1 (R.hasTrace _)]
  rfl

variable (z) in
def fixer : Subgroup X.group :=
  ⨅ χ : Point p z, characterStabilizer (χ.char.comp (Layer.mk _).toMonoidHom)

theorem fixer_le (χ : Point p z) :
    fixer z ≤ characterStabilizer (χ.char.comp (Layer.mk _).toMonoidHom) :=
  iInf_le _ χ

variable (V z) in
def restrictedTrace (m : ℤ_[p]ˣ) (e : fixer z) : DivisorRing p z :=
  Ideal.Quotient.mk _ (map p (powerMap m.1) (V.interpolant U.subgroup e))

variable (h : Standing ρ X) (hV : IsIntegralFamily ρ X V)
include h hV

theorem value_restrictedTrace (m : ℤ_[p]ˣ) (χ : Point p z) (e : fixer z) :
    χ.value (restrictedTrace V z m e) = V.member ((χ.pow m).char.comp (Layer.mk _).toMonoidHom) e :=
  (eval_map χ.char χ.isOpen _ _).trans
    (interpolationStep h V hV U e _ (χ.pow m).isOpen (χ.pow m).ne_one (fixer_le _ e.2))

theorem isTraceAt_restrictedTrace (m : ℤ_[p]ˣ) {n : ℕ}
    (hn : n = (2 * g - 2) * U.subgroup.relIndex X.kernel) :
    IsTraceAt Point.value n (restrictedTrace V z m) := fun χ => by
  obtain ⟨r, -, hr⟩ := hV.exists_representation U.isOpenIn
    (Layer.isOpen_ker_comp_mk_iff.2 (χ.pow m).isOpen) (mt Layer.comp_mk_eq_one_iff.1 (χ.pow m).ne_one) hn
  exact ⟨r.toMonoidHom.comp (Subgroup.inclusion (fixer_le _)), fun e =>
    (value_restrictedTrace h hV m χ e).trans (hr (Subgroup.inclusion (fixer_le _) e))⟩

theorem value_comp_restrictedTrace (m : ℤ_[p]ˣ) {ξ : U.normalizer} (hξ : Layer.act _ ξ z = z)
    {e : fixer z} {u : U.subgroup} (hu : ξ.1 * e * ξ.1⁻¹ = u * e) (χ : Point p z) :
    (χ.comp hξ).value (restrictedTrace V z m e) =
      χ.char (powerMap m.1 (Layer.mk _ u)) * χ.value (restrictedTrace V z m e) := by
  rw [value_restrictedTrace h hV, value_restrictedTrace h hV,
    ← hV.member_conj U.isOpenIn (Layer.isOpen_ker_comp_mk_iff.2 ((χ.comp hξ).pow m).isOpen) ξ
      (U₀ := U.subgroup) ξ.2 (χ₀ := (χ.pow m).char.comp (Layer.mk _).toMonoidHom)
      fun x => congrArg χ.char (map_powerMap (Layer.act _ ξ) m.1 (Layer.mk _ x)).symm,
    hu, hV.member_mul_left U.isOpenIn (Layer.isOpen_ker_comp_mk_iff.2 (χ.pow m).isOpen)]
  rfl

theorem dvd_sub_one (hk : 2 ≤ k) (hW : IsIntegralFamily ρ X W) {m : ℤ_[p]ˣ}
    (hm : IsAdamsImage X m V.interpolant W.interpolant) : (p : ℤ_[p]) ∣ m - 1 := by
  obtain ⟨U, ξ, e, z, χ₁, hξ, h₁, he, hcomm⟩ := nonempty_dehnTwist h hk
  have hz : z ≠ 1 := fun h => χ₁.primitive.ne_one hp.out.one_lt (by simp [h])
  obtain ⟨f, hf, hτ⟩ := hm U
  obtain rfl := hf.eq_powerMap
  obtain ⟨C, _, -, hC, hCs⟩ := Large.exists_subgroup
    (hτ.and (hcomm.and (Filter.eventually_mem_set.2 (layerCentralizer_mem_large h U))))
  obtain ⟨n, c, hn2, hn, hc, hD⟩ := exists_discriminant h hk hV hz hC
  have : NeZero n := ⟨by omega⟩
  have hκ : Fintype.card (Fin n × Fin n) = n ^ 2 := by simp [sq]
  let c' (i) : fixer z :=
    ⟨c i, Subgroup.mem_iInf.2 fun _ => layerCentralizer_le_characterStabilizer _ (hCs (hc i)).2.2⟩
  let e' : fixer z := ⟨e, Subgroup.mem_iInf.2 fun χ => mem_characterStabilizer_layer_iff.2 ⟨e.2, he χ⟩⟩
  have hV1 (x) : restrictedTrace V z 1 x = Ideal.Quotient.mk _ (V.interpolant U.subgroup x) :=
    congrArg _ (map_eq_self powerMap_one _)
  have hVW (x) (hx : x ∈ C.subgroupOf (fixer z)) : restrictedTrace W z m x = restrictedTrace V z 1 x := by
    rw [hV1, (hCs (a := x.1) hx).1, restrictedTrace]
  have hDV : (Matrix.of fun i j => restrictedTrace V z 1 (c' i * c' j)).det ≠ 0 := by
    simp only [hV1]
    exact hD
  have hDW : (Matrix.of fun i j => restrictedTrace W z m (c' i * c' j)).det ≠ 0 := by
    simpa only [fun i j => hVW (c' i * c' j) (C.mul_mem (hc i) (hc j))] using hDV
  have hφ := eq_zero_of_forall_value (p := p) hz
  have htV := isTraceAt_restrictedTrace (z := z) h hV 1 hn
  have htW := isTraceAt_restrictedTrace (z := z) h hW m hn
  obtain ⟨i, hi⟩ := htV.exists_ne_zero hφ hκ hDV e'
  obtain ⟨u, hu, hprim⟩ := (hCs (hc i)).2.1
  have key := apply_eq_of_associated hξ χ₁ h₁ hi
    (associated_of_dvd_dvd (htW.dvd (c := c') htV hφ hVW hκ hc hDV _)
      (htV.dvd (c := c') htW hφ (fun x hx => (hVW x hx).symm) hκ hc hDW _))
    (value_comp_restrictedTrace h hW m hξ (e := e' * c' i) hu)
    (value_comp_restrictedTrace h hV 1 hξ (e := e' * c' i) hu)
  refine (Point.apply_powerMap_eq_one_iff ⟨χ₁.char, χ₁.isOpen, hprim⟩).1 ?_
  change χ₁.char _ = 1
  rw [powerMap_sub, map_div, key, ← map_div, Units.val_one, div_self', map_one]

end MainClauses.AnabelianReciprocity.Tower.Exponent
