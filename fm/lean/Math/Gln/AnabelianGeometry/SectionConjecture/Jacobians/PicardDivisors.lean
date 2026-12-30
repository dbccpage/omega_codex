import Gln.AnabelianGeometry.SectionConjecture.Jacobians.PicardDefs

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac.Picard
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative

section
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

def listDiv (P : List (Pl κ F)) : Div κ F := (P.map fun V => Finsupp.single V (1 : ℤ)).sum

theorem listDiv_cons (V : Pl κ F) (P : List (Pl κ F)) : listDiv (V :: P) = Finsupp.single V 1 + listDiv P := by simp [listDiv]

theorem listDiv_append (P Q : List (Pl κ F)) : listDiv (P ++ Q) = listDiv P + listDiv Q := by simp [listDiv]

theorem deg_add' (D E : Div κ F) : deg (D + E) = deg D + deg E := Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem deg_listDiv (P : List (Pl κ F)) : deg (listDiv P) = P.length := by
  induction P with
  | nil => simp [listDiv, deg]
  | cons V P ih => rw [listDiv_cons, deg_add', ih]; simp [deg, add_comm]

theorem exists_listDiv (D : Div κ F) : ∃ P Q : List (Pl κ F), D + listDiv Q = listDiv P := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨[], [], zero_add _⟩
  | add D E hD hE =>
    obtain ⟨P, Q, h⟩ := hD
    obtain ⟨P', Q', h'⟩ := hE
    exact ⟨P ++ P', Q ++ Q', by rw [listDiv_append, listDiv_append, add_add_add_comm, h, h']⟩
  | single V n =>
    refine ⟨List.replicate n.toNat V, List.replicate (-n).toNat V, ?_⟩
    simp only [listDiv, List.map_replicate, List.sum_replicate, Finsupp.smul_single, ← Finsupp.single_add]
    congr 1
    simp only [nsmul_eq_mul]
    omega

theorem map_listDiv {G : Type} [Monoid G] (s : Multiplicative (Div κ F) →* G) (P : List (Pl κ F)) :
    s (ofAdd (listDiv P)) = (P.map fun V => s (ofAdd (Finsupp.single V 1))).prod := by
  induction P with
  | nil => exact map_one s
  | cons V P ih => rw [listDiv_cons, ofAdd_add, map_mul, ih]; rfl

theorem val_le {R : Type} [CommRing R] (V : ValuationSubring F) (ζ : R →+* V) (I J : Ideal R) (a b : V) (g h : F)
    (ha : I.map ζ = Ideal.span {a}) (hb : J.map ζ = Ideal.span {b}) (H : ∀ j ∈ J, ∃ i ∈ I, h * ζ j = g * ζ i) :
    V.valuation (h * b) ≤ V.valuation (g * a) := by
  have hb' : b ∈ Ideal.span (ζ '' J) := by
    change b ∈ J.map ζ
    rw [hb]; exact Ideal.mem_span_singleton_self b
  clear hb
  induction hb' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    obtain ⟨i, hi, e⟩ := H j hj
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (ha ▸ Ideal.mem_map_of_mem ζ hi)
    rw [e, ← hu, MulMemClass.coe_mul, mul_left_comm, map_mul]
    exact mul_le_of_le_one_left' (V.valuation_le_one u)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [AddMemClass.coe_add, mul_add]
    exact Valuation.map_add_le _ hx hy
  | smul u x _ hx =>
    rw [smul_eq_mul, MulMemClass.coe_mul, mul_left_comm, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one u)).trans hx

theorem map_prod_ideal {X : Scheme.{0}} (I : Pl κ F → X.IdealSheafData) (V : Pl κ F) (U : X.affineOpens) (ζ : Γ(X, U) →+* V.1) (τ : V.1)
    (h₁ : ((I V).ideal U).map ζ = Ideal.span {τ}) (h₂ : ∀ W, W ≠ V → ((I W).ideal U).map ζ = ⊤) (P : List (Pl κ F)) :
    ∃ n : ℕ, listDiv P V = n ∧ ((P.map I).prod.ideal U).map ζ = Ideal.span {τ ^ n} := by
  induction P with
  | nil =>
    refine ⟨0, rfl, ?_⟩
    rw [pow_zero, Ideal.span_singleton_one]
    exact Ideal.map_top ζ
  | cons W P ih =>
    obtain ⟨n, hn, h⟩ := ih
    rw [listDiv_cons, List.map_cons, List.prod_cons, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul, h, Finsupp.add_apply, hn]
    by_cases hW : W = V
    · subst hW
      exact ⟨n + 1, by simp [add_comm], by rw [h₁, Ideal.span_singleton_mul_span_singleton, pow_succ']⟩
    · exact ⟨n, by simp [Finsupp.single_eq_of_ne' hW], by rw [h₂ W hW, Ideal.top_mul]⟩

theorem value_comp {X Y : Scheme.{0}} {x : Spec (.of F) ⟶ X} {V : Pl κ F} {y : Spec (.of κ) ⟶ X} (h : Value x V y) (f : X ⟶ Y) :
    Value (x ≫ f) V (y ≫ f) := by
  obtain ⟨z, ev, h₁, h₂, h₃⟩ := h
  exact ⟨z ≫ f, ev, h₁, by rw [← Category.assoc, h₂], by rw [← Category.assoc, h₃]⟩
end

theorem picard_of (h₁ : PicVariety) (h₂ : PicRatio) (h₃ : PicLocal) (hv : StValue) (hm : StModel) (hd : StDivisor) : StPicard := by
  intro κ F _ _ _ _ _ hF
  obtain ⟨C, ξ, hC⟩ := hm.model κ F hF
  obtain ⟨pt, hpt⟩ := hm.points κ F hF C ξ hC
  obtain ⟨hinf, hdis⟩ := hd.discrete κ F hF
  have := hC.proper; have := hC.smooth; have := hC.integral; have := hC.field
  obtain ⟨A, a, hA⟩ := h₁ κ C (pt (Classical.arbitrary _))
  obtain ⟨s, hs, -⟩ := hv.sum κ F hF κ A (ξ ≫ a)
  have hsV : ∀ V, s (ofAdd (Finsupp.single V 1)) = pt V ≫ a := fun V => by
    obtain ⟨y, hy⟩ := hv.unique κ F hF κ A.X (ξ ≫ a) V
    exact Over.OverMorphism.ext (((hy _).1 (hs V)).trans ((hy _).1 (value_comp (hpt V) a.left)).symm)
  refine ⟨A, ξ ≫ a, s, hs, fun D h0 h1 => ?_⟩
  obtain ⟨P, Q, hPQ⟩ := exists_listDiv D
  have hl : (Q.map pt).length = (P.map pt).length := by
    have := congrArg deg hPQ
    rw [deg_add', h0, zero_add, deg_listDiv, deg_listDiv] at this
    simpa using this
  have hp : ((Q.map pt).map (· ≫ a)).prod = ((P.map pt).map (· ≫ a)).prod := by
    have := congrArg (fun E => s (ofAdd E)) hPQ
    simp only [ofAdd_add, map_mul, h1, _root_.one_mul, map_listDiv, hsV] at this
    rw [List.map_map, List.map_map]
    exact this
  have hiso := hA _ _ hl hp
  rw [List.map_map, List.map_map] at hiso
  have : IsIso (specOver κ κ).hom := by
    change IsIso (Spec.map (CommRingCat.ofHom (RingHom.id κ)))
    rw [CommRingCat.ofHom_id]; infer_instance
  let π := pullback.fst C.hom (specOver κ κ).hom
  have : IsIntegral (pullback C.hom (specOver κ κ).hom) := IsIntegral.of_isIso (inv π)
  obtain ⟨g, hg, hIJ⟩ := h₂ _ _ _ hiso
  have : SmoothOfRelativeDimension 1 (π ≫ C.hom) := inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)
  have hπ : ∀ x : C.left, IsIso ((inv π).stalkMap x) := fun x => inferInstance
  obtain ⟨e, he⟩ := h₃ κ F _ (π ≫ C.hom) (ξ.left ≫ inv π) (fun V => graph (pt V))
    (by rw [Scheme.stalkClosedPointTo_comp]; exact IsIso.comp_isIso' (hπ _) hC.field)
    (fun V => by
      have : graph (pt V) = (pt V).left ≫ inv π := by rw [IsIso.eq_comp_inv]; exact graphOver_fst _ _ _
      rw [this]; exact value_comp (hpt V) _)
    (fun V => isClosedImmersion_graphOver _ _ _)
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨e g, (map_ne_zero e).2 hg, fun V t ht => ?_⟩)
  obtain ⟨U, _, ζ, hζ, hmax, htop⟩ := he V
  obtain ⟨-, t', ht0, ht'⟩ := hdis V
  have hv0 : V.1.valuation t ≠ 0 := fun h => ht0 ((map_eq_zero _).1 (le_zero_iff.1 (h ▸ ht.2 t' ht'.1)))
  let τ : V.1 := ⟨t, (V.1.valuation_le_one_iff t).1 ht.1.le⟩
  have hτ : IsLocalRing.maximalIdeal V.1 = Ideal.span {τ} := by
    refine le_antisymm (fun u hu => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ((V.1.valuation_lt_one_iff τ).2 ht.1))
    obtain ⟨w, hw⟩ := (V.1.valuation_le_iff _ _).1 (ht.2 u ((V.1.valuation_lt_one_iff u).1 hu))
    exact Ideal.mem_span_singleton'.2 ⟨w, Subtype.ext hw⟩
  obtain ⟨m, hm₁, hm₂⟩ := map_prod_ideal (fun W => (graph (pt W)).ker) V U ζ τ (hmax.trans hτ) htop P
  obtain ⟨n, hn₁, hn₂⟩ := map_prod_ideal (fun W => (graph (pt W)).ker) V U ζ τ (hmax.trans hτ) htop Q
  have l₁ := val_le V.1 ζ _ _ _ _ (e g) 1 hn₂ hm₂ fun j hj => by
    obtain ⟨i, hi, h⟩ := (hIJ U).2 j hj
    exact ⟨i, hi, by rw [_root_.one_mul, hζ, hζ, h, map_mul]⟩
  have l₂ := val_le V.1 ζ _ _ _ _ 1 (e g) hm₂ hn₂ fun i hi => by
    obtain ⟨j, hj, h⟩ := (hIJ U).1 i hi
    exact ⟨j, hj, by rw [_root_.one_mul, hζ, hζ, h, map_mul]⟩
  have l := le_antisymm l₂ l₁
  have hD : D V = m - n := by
    have := congrArg (fun E : Div κ F => E V) hPQ
    simp only [Finsupp.add_apply, hm₁, hn₁] at this
    omega
  simp only [_root_.one_mul, map_mul, SubmonoidClass.coe_pow, map_pow, τ] at l
  rw [hD, zpow_sub₀ hv0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ hv0), l]

end SectionsAndComplements.Jac.Picard
