import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Limits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundaryValues
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {G I : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

theorem Coef.eventually_mem (a : PadicAlgCl p) : ∃ d : ℕ, d ≠ 0 ∧ ∀ᶠ C : Coef p in atTop, d * (a : ℂ_[p]) ∈ C.Br := by
  obtain ⟨n, h⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Z.WittSubring.norm_p (p := p))).mul_const (a : ℂ_[p])).norm.eventually_le_const
    (u := 1) (by simp)).exists
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ((p : PadicAlgCl p) ^ n * a))
  let C : Coef p := ⟨.adjoin ℚ_[p] {(p : PadicAlgCl p) ^ n * a}⟩
  have e : IsClosedDiscreteValuationRing.em C.E ⟨_, IntermediateField.mem_adjoin_simple_self _ _⟩ = (p : ℂ_[p]) ^ n * a := by
    show algebraMap (PadicAlgCl p) ℂ_[p] (_ * _) = _
    rw [map_mul, map_pow, map_natCast]; rfl
  refine ⟨p ^ n, pow_ne_zero _ hp.1.ne_zero, (eventually_ge_atTop C).mono fun _ k => Br_le_Br_of_le k (Oc_le_Br ?_)⟩
  rw [Nat.cast_pow, mem_integersInComplexPadic]
  exact ⟨_, by rwa [← IsClosedDiscreteValuationRing.norm_em, e], e⟩

theorem val_smul {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [PComplete p R] {ι : R →+* ℂ_[p]} (h : IsPoint ι) (a : R)
    {F : E.𝔸 R} (o : F.IsOver) : (a • F).IsOver ∧ ∀ᶠ χ in E.near ℂ_[p], E.val ι (a • F) χ = ι a * E.val ι F χ := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R (Iwasawa R G)]
  refine ⟨(Bdry.isOver_algebraMap _).mul o, ?_⟩
  filter_upwards [E.val_mul h (Bdry.isOver_algebraMap (algebraMap R _ a)) o, E.val_algebraMap h] with χ e k
  rw [e, k, ev_algebraMap]

namespace Coord
variable (κ : Coord E) (f : Chars G ℂ_[p] → ℂ_[p]) (c : ℂ_[p])

def Rep₀ : Prop := ∀ᶠ C : Coef p in atTop, ∃ F : E.𝔸 C.Br, F.IsOver ∧ (∀ᶠ χ in E.near ℂ_[p], E.val C.Br.subtype F χ = f χ) ∧ (κ.fn C F).1 = c

def Rep : Prop := ∃ d : ℕ, d ≠ 0 ∧ κ.Rep₀ (fun χ => d * f χ) (d * c)

variable {κ f c} {f' : Chars G ℂ_[p] → ℂ_[p]} {c' a : ℂ_[p]}

theorem Rep₀.add (h : κ.Rep₀ f c) (k : κ.Rep₀ f' c') : κ.Rep₀ (fun χ => f χ + f' χ) (c + c') := by
  filter_upwards [h, k] with C ⟨F, o, v, e⟩ ⟨F', o', v', e'⟩
  refine ⟨F + F', o.add o', ?_, by rw [map_add, Subring.coe_add, e, e']⟩
  filter_upwards [v, v', E.val_add C.isPoint_unramifiedCompositumRing o o'] with χ a b c using by rw [c, a, b]

theorem Rep₀.mul (h : κ.Rep₀ f c) (k : ∀ᶠ C : Coef p in atTop, a ∈ C.Br) : κ.Rep₀ (fun χ => a * f χ) (a * c) := by
  filter_upwards [h, k] with C ⟨F, o, v, e⟩ m
  have k := val_smul C.isPoint_unramifiedCompositumRing ⟨a, m⟩ o
  refine ⟨_, k.1, ?_, by rw [map_smul, smul_eq_mul, Subring.coe_mul, e]⟩
  filter_upwards [v, k.2] with χ a b using by rw [b, a]; rfl

theorem Rep.add (h : κ.Rep f c) (k : κ.Rep f' c') : κ.Rep (fun χ => f χ + f' χ) (c + c') := by
  obtain ⟨⟨d, d0, h⟩, e, e0, k⟩ := And.intro h k
  refine ⟨d * e, mul_ne_zero d0 e0, ?_⟩
  simpa only [Nat.cast_mul, mul_add, mul_assoc, mul_left_comm (e : ℂ_[p]) d] using
    (h.mul (.of_forall fun _ => natCast_mem _ e)).add (k.mul (.of_forall fun _ => natCast_mem _ d))

variable (p) in
abbrev alg : Subfield ℂ_[p] := (algebraMap (PadicAlgCl p) ℂ_[p]).fieldRange

theorem Rep.mul (k : a ∈ alg p) (h : κ.Rep f c) : κ.Rep (fun χ => a * f χ) (a * c) := by
  obtain ⟨a, (rfl : (a : ℂ_[p]) = _)⟩ := k
  obtain ⟨⟨d, d0, h⟩, e, e0, k⟩ := And.intro h (Coef.eventually_mem a)
  exact ⟨e * d, mul_ne_zero e0 d0, by simpa only [Nat.cast_mul, mul_mul_mul_comm (e : ℂ_[p]) d] using h.mul k⟩

theorem Rep.mul_const (k : a ∈ alg p) (h : κ.Rep f c) : κ.Rep (fun χ => f χ * a) (c * a) := by
  simpa only [mul_comm a] using h.mul k

variable (κ) in
theorem rep {C : Coef p} {F : E.𝔸 C.Br} (o : F.IsOver) : κ.Rep (E.val C.Br.subtype F) (κ.fn C F) := by
  refine ⟨1, one_ne_zero, (eventually_ge_atTop C).mono fun C' h => ⟨E.spec (Coef.inclusionBreveRing h) F, Edge.isOver_map _ _ o, ?_, ?_⟩⟩
  · have : C'.Br.subtype.comp (Coef.inclusionBreveRing h) = C.Br.subtype := RingHom.ext (Coef.coe_inclusionBreveRing h)
    simpa only [Nat.cast_one, one_mul, this] using E.val_spec (C := ℂ_[p]) C'.isPoint_unramifiedCompositumRing (Coef.inclusionBreveRing h) o
  · rw [κ.spec, Coef.coe_inclusionBreveRing, Nat.cast_one, one_mul]

theorem Rep.sum {s : Finset I} {f : I → Chars G ℂ_[p] → ℂ_[p]} {c : I → ℂ_[p]} (h : ∀ i, κ.Rep (f i) (c i)) :
    κ.Rep (fun χ => ∑ i ∈ s, f i χ) (∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [zero_mul, Finset.sum_empty] using (κ.rep (C := ⊥) (Bdry.isOver_algebraMap 0)).mul (zero_mem _)
  | cons i s _ k => simpa only [Finset.sum_cons] using (h i).add k

theorem Rep.unique (h : κ.Rep f c) (k : κ.Rep f' c') {N : Subgroup G} (hN : ∀ g ∈ N, g ∈ κ.U ∧ E.ℓ g = 1) (z : Roots p ℂ_[p])
    {δ : Chars G ℂ_[p]} (hδ : ∀ g ∈ N, δ g = 1) (e : ∀ ξ : Chars G ℂ_[p], IsOfFinOrder ξ → (∀ g ∈ N, ξ g = 1) →
      ∃ᶠ n in atTop, f (E.θ z n * (δ * ξ)) = f' (E.θ z n * (δ * ξ))) : c = c' := by
  obtain ⟨d, d0, h⟩ := h.add (k.mul (neg_mem (one_mem _)))
  obtain ⟨C, F, o, v, k⟩ := Eventually.exists h
  rw [κ.eq_zero hN o z hδ fun ξ a b => (e ξ a b).mp <| ((E.tendsto_θ_mul z _).eventually v).mono fun n a b => a.trans (by simp [b])] at k
  simpa [d0, add_neg_eq_zero] using k

end Coord
end ArtinSoluble.L.Fam
