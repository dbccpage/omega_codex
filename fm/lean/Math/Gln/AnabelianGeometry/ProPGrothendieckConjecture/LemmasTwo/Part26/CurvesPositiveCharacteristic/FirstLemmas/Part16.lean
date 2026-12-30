import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Differentials.Residue

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {k F E : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {ρ : Qb p → k}
  {d : Derivation k E E} {r : F → E} (h : IsResidueFieldOf v D L ρ d r) {W : ValuationSubring F} {V : Place k E} {a b : F}
include h
theorem residue_map_eq_zero_iff_lt_one (m : a ∈ L) (l : v a ≤ 1) : r a = 0 ↔ v a < 1 := (h.1 a m a m l l).2.2.1
theorem abs_div_le_one_and_residue_div (m : a ∈ L) (l : v a ≤ 1) (n : b ∈ L) (e : v b = 1) : v (a / b) ≤ 1 ∧ r b ≠ 0 ∧ r (a / b) = r a / r b := by
  have c : v (a / b) ≤ 1 := by rwa [map_div₀, e, div_one]
  have o : r b ≠ 0 := fun o => ((residue_map_eq_zero_iff_lt_one h n e.le).1 o).ne e
  exact ⟨c, o, by rw [eq_div_iff o, ← (h.1 _ (div_mem m n) b n c e.le).2.1, div_mul_cancel₀ _ fun z => by simp [z] at e]⟩
theorem residue_map_one : r 1 = 1 := by
  obtain ⟨-, o, e⟩ := abs_div_le_one_and_residue_div h (one_mem L) (map_one v).le (one_mem L) (map_one v)
  rwa [div_one, div_self o] at e
theorem exists_surjective_residue_ringHom (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) : ∃ (A : Subring F) (π : A →+* E), (∀ a, a ∈ A ↔ a ∈ L ∧ v a ≤ 1) ∧ Function.Surjective π ∧ ∀ a, π a = r a := by
  obtain ⟨A, -, -, -, -, hA, -⟩ := s0_res hv (by rw [s0_nat hc]; exact Padic.norm_p_lt_one : v (p : F) < 1) L.toSubfield
  have q := fun a b : A => h.1 a ((hA a).1 a.2).1 b ((hA b).1 b.2).1 ((hA a).1 a.2).2 ((hA b).1 b.2).2
  exact ⟨A, ⟨⟨⟨fun a => r a, residue_map_one h⟩, fun a b => (q a b).2.1⟩, (q 0 0).2.2.1.2 (by simp), fun a b => (q a b).1⟩, hA,
    fun z => let ⟨a, m, l, e⟩ := h.2.2 z; ⟨⟨a, (hA a).2 ⟨m, l⟩⟩, e⟩, fun _ => rfl⟩
theorem exists_valuationSubring_over_residue_place (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (V : Place k E) : ∃ W, ValuationLiesOverPlace v L r W V := by
  obtain ⟨A, π₀, hA, rs, e₀⟩ := exists_surjective_residue_ringHom h hv hc
  obtain ⟨O, E', _, _, π, hO, -, h0⟩ := s0_res hv (by rw [s0_nat hc]; exact Padic.norm_p_lt_one : v (p : F) < 1) ⊤
  simp only [Subfield.mem_top, true_and] at hO
  have l : A ≤ O := fun a m => (hO a).2 ((hA a).1 m).2
  obtain ⟨ι, t⟩ : ∃ ι : E →+* E', ∀ a, ι (π₀ a) = π (Subring.inclusion l a) :=
    ⟨_, π₀.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv rs) ⟨π.comp (Subring.inclusion l), fun a m => (h0 _).2 ((residue_map_eq_zero_iff_lt_one h ((hA a).1 a.2).1 ((hA a).1 a.2).2).1 (e₀ a ▸ m))⟩⟩
  obtain ⟨Z, z⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension ι V.1
  have s : ∀ a, v a < 1 → a ∈ (Z.toSubring.comap π).map O.subtype := fun a m => ⟨⟨a, (hO a).2 m.le⟩, show π _ ∈ Z from ((h0 ⟨a, (hO a).2 m.le⟩).2 m).symm ▸ Z.zero_mem, rfl⟩
  have e : ∀ a ∈ L, v a ≤ 1 → (a ∈ (Z.toSubring.comap π).map O.subtype ↔ r a ∈ V.1) := fun a m o => by
    rw [← z, ValuationSubring.mem_comap, ← e₀ ⟨a, (hA a).2 ⟨m, o⟩⟩, t]
    exact Subring.mem_map.trans ⟨fun ⟨b, n, e⟩ => (Subtype.ext e : b = Subring.inclusion l ⟨a, (hA a).2 ⟨m, o⟩⟩) ▸ n, fun m => ⟨_, m, rfl⟩⟩
  refine ⟨⟨(Z.toSubring.comap π).map O.subtype, fun a => ?_⟩, ⟨?_, s, fun c m => ?_, ?_⟩, e⟩
  · rcases lt_trichotomy (v a) 1 with m | m | m
    · exact .inl (s a m)
    · have a0 : a ≠ 0 := fun e => by simp [e] at m
      let b : O := ⟨a, (hO a).2 m.le⟩
      let c : O := ⟨a⁻¹, (hO _).2 (by rw [map_inv₀, m, inv_one])⟩
      have : π c = (π b)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_one π]; exact congrArg π (Subtype.ext (inv_mul_cancel₀ a0)))
      exact (Z.mem_or_inv_mem (π b)).imp (fun m => ⟨b, m, rfl⟩) fun m => ⟨c, show π c ∈ Z from this ▸ m, rfl⟩
    · exact .inr (s _ ((map_inv₀ v a).trans_lt (inv_lt_one_of_one_lt₀ m)))
  · rintro _ ⟨b, -, rfl⟩
    exact (hO _).1 b.2
  · exact (e _ (L.algebraMap_mem c) ((hc c).trans_le m)).2 (h.2.1 c m ▸ V.2.1 _)
  · obtain ⟨b, m⟩ := not_forall.1 fun m => V.2.2 (top_unique fun b _ => m b)
    obtain ⟨a, n, o, rfl⟩ := h.2.2 b
    exact ⟨a, o, fun i => m ((e a n o).1 i)⟩
theorem exists_residue_place_under_valuationSubring (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (c : IsConstantResidueMap ρ) (P : IsSpecialFibrePoint₂ p v W) (m : a ∈ L) (l : v a ≤ 1) (n : a ∉ W) : ∃ V : Place k E, ValuationLiesOverPlace v L r W V := by
  obtain ⟨A, π, hA, rs, e₀⟩ := exists_surjective_residue_ringHom h hv hc
  have e : ∀ a ∈ L, v a ≤ 1 → (a ∈ W ↔ r a ∈ (W.toSubring.comap A.subtype).map π) := fun a m o => ⟨fun i => ⟨⟨a, (hA a).2 ⟨m, o⟩⟩, i, e₀ _⟩, fun ⟨b, i, e⟩ => by
    have u := (hA _).1 (⟨a, (hA a).2 ⟨m, o⟩⟩ - b : A).2
    simpa using add_mem (P.2.1 _ ((residue_map_eq_zero_iff_lt_one h u.1 u.2).1 (by rw [← e₀, map_sub, e, e₀, sub_self]))) (show b.1 ∈ W from i)⟩
  refine ⟨⟨⟨(W.toSubring.comap A.subtype).map π, fun z => ?_⟩, fun z => ?_, fun t => n ((e a m l).2 (t.ge trivial))⟩, P, e⟩
  · obtain ⟨b, m, l, rfl⟩ := h.2.2 z
    rcases l.eq_or_lt with o | o
    · obtain ⟨c1, -, c2⟩ := abs_div_le_one_and_residue_div h (one_mem L) (map_one v).le m o
      rw [residue_map_one h, one_div, one_div] at c2
      rw [one_div] at c1
      exact (W.mem_or_inv_mem b).imp (e b m l).1 fun i => c2 ▸ (e _ (inv_mem m) c1).1 i
    · exact .inl ((e b m l).1 (P.2.1 b o))
  · obtain ⟨b, l, rfl⟩ := c.2 z
    exact h.2.1 b l ▸ (e _ (L.algebraMap_mem b) ((hc b).trans_le l)).1 (P.2.2.1 b l)
variable (o : ValuationLiesOverPlace v L r W V)
include o
theorem valuation_lt_one_iff_valuation_residue_lt_one (m : a ∈ L) (l : v a ≤ 1) : W.valuation a < 1 ↔ V.1.valuation (r a) < 1 := by
  rcases l.eq_or_lt with e | e
  · obtain ⟨c1, c0, c2⟩ := abs_div_le_one_and_residue_div h (one_mem L) (map_one v).le m e
    rw [residue_map_one h, one_div, one_div] at c2
    rw [one_div] at c1
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, valuation_lt_one_iff_eq_zero_or_inv_notMem, ← c2, ← o.2 _ (inv_mem m) c1, or_iff_right c0, or_iff_right fun z => by simp [z] at e]
  · exact iff_of_true (valuation_lt_one_of_abv_lt_one o.1 e) (by simp [(residue_map_eq_zero_iff_lt_one h m l).2 e])
theorem isUnif_residue_of_uniformizer (u : IsParameterAt L W b) (e : v b = 1) : IsUnif V (r b) := by
  have b0 : b ≠ 0 := fun z => by simp [z] at e
  refine ⟨fun z => ((residue_map_eq_zero_iff_lt_one h u.1 e.le).1 z).ne e, (valuation_lt_one_iff_valuation_residue_lt_one h o u.1 e.le).1 u.2.1, fun z i => ?_⟩
  obtain ⟨a, m, l, rfl⟩ := h.2.2 z
  obtain ⟨c1, c0, c2⟩ := abs_div_le_one_and_residue_div h m l u.1 e
  have := u.2.2 a m ((valuation_lt_one_iff_valuation_residue_lt_one h o m l).2 i)
  rw [← div_le_one₀ (by simpa [pos_iff_ne_zero] using b0), ← map_div₀, W.valuation_le_one_iff, o.2 _ (div_mem m u.1) c1, c2] at this
  rwa [← div_le_one₀ (by simpa [pos_iff_ne_zero] using c0), ← map_div₀, V.1.valuation_le_one_iff]
end
theorem reductionPointsAndForms_holds : ReductionPointsAndForms := by
  intro p _ F _ _ v D L p2 hv hc g x gn ga dx gd k _ _ ρ Y d r K c h hK
  obtain ⟨-, ch⟩ := d0_chart p F v D L p2 hv hc g x gn ga dx gd
  have H : ∀ W, IsSpecialFibrePoint₂ p v W → (∃ s, IsParameterAt L W s) ∧ ∀ s, IsParameterAt L W s → v s = 1 := fun W pt => by
    obtain ⟨y, e, hy⟩ : ∃ y, (y = x ∨ y = x⁻¹) ∧ y ∈ W := (W.mem_or_inv_mem x).elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
    exact ⟨((ch y e).2 W pt hy).par.imp fun _ o => o.2, fun s => ((ch y e).2 W pt hy).un1⟩
  have dn : ∀ W, IsSpecialFibrePoint₂ p v W → ∃ V : Place k Y.F, ValuationLiesOverPlace v L r W V := fun W pt => by
    obtain ⟨⟨s, u⟩, e⟩ := H W pt
    exact exists_residue_place_under_valuationSubring h hv hc c pt (inv_mem u.1) (by simp [e s u]) (((valuation_lt_one_iff_eq_zero_or_inv_notMem W s).1 u.2.1).resolve_left fun z => by simpa [z] using e s u)
  have key : ∀ W (V : Place k Y.F) s, ValuationLiesOverPlace v L r W V → IsParameterAt L W s → v (D s) = 1 ∧ ∀ ξ ∈ L, v ξ ≤ 1 → (ξ / D s ∈ W ↔ OrderAtPlaceBound V (-K V) (r ξ)) := fun W V s o u => by
    have e := (H W o.1).2 s u
    have i := isUnif_residue_of_uniformizer h o u e
    obtain ⟨m, l⟩ := gd.1.2.2.2.2 s u.1
    rw [dx, map_one, mul_one, e] at l
    have t := (h.1 s u.1 s u.1 e.le e.le).2.2.2
    have e' := l.eq_of_not_lt fun z => (hK V _ i).1 (t.trans ((residue_map_eq_zero_iff_lt_one h m l).2 z))
    refine ⟨e', fun ξ n q => ?_⟩
    obtain ⟨c1, -, c2⟩ := abs_div_le_one_and_residue_div h n q m e'
    rw [o.2 _ (div_mem n m) c1, c2, ← t, sd_0, sd_div hK i, zero_sub]
  refine ⟨dn, exists_valuationSubring_over_residue_place h hv hc, fun ξ m => ⟨fun o => ?_, fun o => ⟨m, fun W s pt u => ?_⟩⟩⟩
  · have t : ∀ V : Place k Y.F, v ξ ≤ 1 ∧ OrderAtPlaceBound V (-K V) (r ξ) := fun V => by
      obtain ⟨W, w⟩ := exists_valuationSubring_over_residue_place h hv hc V
      obtain ⟨s, u⟩ := (H W w.1).1
      obtain ⟨e, f⟩ := key W V s w u
      have a := w.1.1 _ (o.2 W s w.1 u)
      rw [map_div₀, e, div_one] at a
      exact ⟨a, (f ξ m a).1 (o.2 W s w.1 u)⟩
    exact ⟨AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_place.elim fun V => (t V).1, mem_riemannRochSpace_iff_forall_ord_ge.2 fun V => (t V).2⟩
  · obtain ⟨V, w⟩ := dn W pt
    exact ((key W V s w u).2 ξ m o.1).2 (mem_riemannRochSpace_iff_forall_ord_ge.1 o.2 V)
theorem reductionPointsAndForms_of_basicStatement (_ : ReductionBasicStatement) : ReductionPointsAndForms := reductionPointsAndForms_holds
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
