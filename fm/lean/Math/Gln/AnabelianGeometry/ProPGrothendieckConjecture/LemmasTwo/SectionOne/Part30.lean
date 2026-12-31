import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Multiplicative Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {l : ℕ} {D : Type} [Group D] [TopologicalSpace D] {Y : LeafData₃ S l D} {O : Subgroup P}
theorem continuous_oneParameter_ext {G : Type} [Group G] [TopologicalSpace G] [T2Space G] {f g : ℤ_[p] → G} (cf : Continuous f) (cg : Continuous g)
    (af : ∀ s t, f (s + t) = f s * f t) (ag : ∀ s t, g (s + t) = g s * g t) (h : f 1 = g 1) : f = g := by
  refine PadicInt.denseRange_natCast.equalizer cf cg (funext fun n => ?_)
  have f0 : f 0 = 1 := by simpa using af 0 0
  have g0 : g 0 = 1 := by simpa using ag 0 0
  induction n with
  | zero => simp [f0, g0]
  | succ n ih =>
    simp only [Function.comp_apply, Nat.cast_succ] at ih ⊢
    rw [af, ag, ih, h]
theorem continuous_placeOverZeroOneInfinity [IsTopologicalGroup P] (a : AbsoluteGenusZero.Cusp₂ S) : Continuous a.1 := by
  obtain ⟨i, q, h⟩ := a.2
  rw [show a.1 = fun t => q * S.c i (ofAdd t) * q⁻¹ from funext h]
  exact (continuous_const.mul ((S.c i).continuous_toFun.comp continuous_ofAdd)).mul continuous_const
theorem cusp_apply_mem_sUnion_ik (a : AbsoluteGenusZero.Cusp₂ S) (t) : a.1 t ∈ ⋃₀ CuspGroups₄ S := by
  obtain ⟨i, q, h⟩ := a.2
  exact ⟨_, Or.inr ⟨i, q, rfl⟩, ofAdd t, (h t).symm⟩
theorem eq_one_or_cusp_apply_of_mem_sUnion_ik {x : P} (h : x ∈ ⋃₀ CuspGroups₄ S) : x = 1 ∨ ∃ (a : AbsoluteGenusZero.Cusp₂ S) (t : _), x = a.1 t := by
  obtain ⟨H, rfl | ⟨i, q, rfl⟩, m⟩ := h
  · exact .inl m
  · obtain ⟨t, rfl⟩ := m
    exact .inr ⟨⟨fun t => q * S.c i (ofAdd t) * q⁻¹, i, q, fun _ => rfl⟩, toAdd t, rfl⟩
def cuspMapsToMark (Y : LeafData₃ S l D) (ρ : O →* D) (c : AbsoluteGenusZero.Cusp₂ S) (i : Fin (l + 1)) : Prop :=
  ∃ (k : ℕ) (q : D), (∀ t, c.1 t ∈ O ↔ (p : ℤ_[p]) ^ k ∣ t) ∧ ∀ t (y : O), y.1 = c.1 (p ^ k * t) → ρ y = q * Y.T.c i (ofAdd (Y.u.1 * t)) * q⁻¹
theorem cuspMapsToMark_of_same_class {ρ : O →* D} {c c' : AbsoluteGenusZero.Cusp₂ S} {i} (h : cuspMapsToMark Y ρ c i) (e : AbsoluteGenusZero.SameCuspClass O c' c) : cuspMapsToMark Y ρ c' i := by
  obtain ⟨k, q, m, f⟩ := h
  obtain ⟨v, hv, rfl⟩ := e
  have e : ∀ t, (v • c).1 t = v * c.1 t * v⁻¹ := fun _ => rfl
  refine ⟨k, ρ ⟨v, hv⟩ * q, fun t => ?_, fun t y hy => ?_⟩
  · rw [e, ← m]
    exact ⟨fun h => by simpa [mul_assoc] using O.mul_mem (O.mul_mem (O.inv_mem hv) h) hv, fun h => O.mul_mem (O.mul_mem hv h) (O.inv_mem hv)⟩
  · have mm : c.1 (p ^ k * t) ∈ O := (m _).2 (dvd_mul_right _ _)
    have : y = ⟨v, hv⟩ * ⟨_, mm⟩ * ⟨v, hv⟩⁻¹ := Subtype.ext (by rw [hy, e]; rfl)
    rw [this, map_mul, map_mul, map_inv, f t ⟨_, mm⟩ rfl]
    simp [mul_assoc]
theorem cuspMapsToMark_succAbove [Pf P] (L : AbsoluteGenusZero.LayerProperties S O) (hA : Y.LeafInLayer O) {d} {ρ : O →* D} (hR : Y.FillsOtherClasses d ρ) (j) : cuspMapsToMark Y ρ (Y.a j) (Y.z.succAbove j) := by
  obtain ⟨k, g, m, -⟩ := L.cusp (Y.a j)
  have key : (fun t => (Y.a j).1 (p ^ k * t)) = fun t => Y.i (Y.T.c (Y.z.succAbove j) (ofAdd (Y.u.1 * t))) :=
    continuous_oneParameter_ext ((continuous_placeOverZeroOneInfinity _).comp (continuous_const.mul continuous_id)) (Y.i.continuous_toFun.comp ((Y.T.c _).continuous_toFun.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id))))
      (fun s t => by rw [mul_add, AbsoluteGenusZero.cusp_map_add]) (fun s t => by rw [mul_add, ofAdd_add, map_mul, map_mul]) (by simp only [mul_one]; rw [← g, hA.2.2.1 j])
  refine ⟨k, 1, m, fun t y hy => ?_⟩
  rw [hR.2.1 _ y (hy.trans (congrFun key t))]; simp
theorem cuspMapsToMark_node [IsTopologicalGroup P] [Pf D] (L : AbsoluteGenusZero.LayerProperties S O) {d} {ρ : O →* D} (hR : Y.FillsOtherClasses d ρ) (hN : Y.MapsToNode d ρ) : cuspMapsToMark Y ρ d Y.z := by
  obtain ⟨k, g, m, -⟩ := L.cusp d
  have mm : ∀ t, d.1 (p ^ k * t) ∈ O := fun t => (m _).2 (dvd_mul_right _ _)
  obtain ⟨q, hq⟩ := isConj_iff.1 (hN ⟨_, mm 1⟩ (by simp [g])).symm
  have key : (fun t => ρ ⟨_, mm t⟩) = fun t => q * Y.T.c Y.z (ofAdd (Y.u.1 * t)) * q⁻¹ :=
    continuous_oneParameter_ext (hR.1.comp (((continuous_placeOverZeroOneInfinity d).comp (continuous_const.mul continuous_id)).subtype_mk _))
      ((continuous_const.mul ((Y.T.c _).continuous_toFun.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id)))).mul continuous_const)
      (fun s t => by rw [← map_mul]; exact congrArg ρ (Subtype.ext (by simp [mul_add, AbsoluteGenusZero.cusp_map_add]))) (fun s t => by simp [mul_add, ofAdd_add]) (by simpa using hq.symm)
  exact ⟨k, q, m, fun t y hy => by rw [show y = ⟨_, mm t⟩ from Subtype.ext hy]; exact congrFun key t⟩
theorem auxMarkingOrReciprocity_holds : QuotientMarking := by
  intro p _ n P _ _ _ S l D _ _ _ Y O hA d ρ hO hR hN
  have L : AbsoluteGenusZero.LayerProperties S O := (AbsoluteGenusZero.layersGenusZero_holds p n P S O hA.1).2.1
  have Ia := fun j => cuspMapsToMark_succAbove L hA hR j
  have Id := cuspMapsToMark_node L hR hN
  have Iall : ∀ i, ∃ c, cuspMapsToMark Y ρ c i := fun i => by
    rcases Fin.eq_self_or_eq_succAbove Y.z i with rfl | ⟨j, rfl⟩
    exacts [⟨d, Id⟩, ⟨_, Ia j⟩]
  let iO : D → O := fun x => ⟨Y.i x, hA.2.1 x⟩
  have ri : ∀ x, ρ (iO x) = x := fun x => hR.2.1 x _ rfl
  have gk : ∀ y : O, (∃ (c : AbsoluteGenusZero.Cusp₂ S) (t : _), y.1 = c.1 t ∧ Y.IsLeafCusp O c ∧ ¬ AbsoluteGenusZero.SameCuspClass O c d) → ρ y = 1 := fun y hy => by
    have : y ∈ (ρ.ker : Set O) := hR.2.2 ▸ subset_closure (Subgroup.subset_closure hy)
    exact this
  refine ⟨⟨Set.Subset.antisymm ?_ ?_, ?_⟩, fun β hβ => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases eq_one_or_cusp_apply_of_mem_sUnion_ik hy with h1 | ⟨c, t, ht⟩
    · rw [show y = 1 from Subtype.ext h1, map_one]; exact ⟨{1}, Or.inl rfl, rfl⟩
    · have im : ∀ i, cuspMapsToMark Y ρ c i → ρ y ∈ ⋃₀ CuspGroups₄ Y.T := fun i ⟨k, q, m, f⟩ => by
        obtain ⟨s, rfl⟩ := (m t).1 (ht ▸ y.2)
        exact ⟨_, Or.inr ⟨i, q, rfl⟩, _, (f s y ht).symm⟩
      by_cases h : ∃ j, AbsoluteGenusZero.SameCuspClass O c (Y.a j)
      · obtain ⟨j, hj⟩ := h; exact im _ (cuspMapsToMark_of_same_class (Ia j) hj)
      by_cases h' : AbsoluteGenusZero.SameCuspClass O c d
      · exact im _ (cuspMapsToMark_of_same_class Id h')
      · rw [gk y ⟨c, t, ht, fun j hj => h ⟨j, hj⟩, h'⟩]; exact ⟨{1}, Or.inl rfl, rfl⟩
  · rintro x ⟨H, rfl | ⟨i, q, rfl⟩, hx⟩
    · exact ⟨1, ⟨{1}, Or.inl rfl, rfl⟩, by rw [map_one]; exact hx.symm⟩
    · obtain ⟨t, rfl⟩ := hx
      obtain ⟨c, k, q', m, f⟩ := Iall i
      have mm := (m (p ^ k * (Y.u⁻¹.1 * toAdd t))).2 (dvd_mul_right _ _)
      refine ⟨iO (q * q'⁻¹) * ⟨_, mm⟩ * (iO (q * q'⁻¹))⁻¹, cusp_apply_mem_sUnion_ik ((iO (q * q'⁻¹)).1 • c) _, ?_⟩
      rw [map_mul, map_mul, map_inv, ri, f _ ⟨_, mm⟩ rfl]
      simp [mul_assoc]
  · rw [hR.2.2]
    exact closure_mono (SetLike.coe_subset_coe.2 (Subgroup.closure_mono fun y hy => ⟨by obtain ⟨c, t, h, -⟩ := hy; exact h ▸ cusp_apply_mem_sUnion_ik c t, gk y hy⟩))
  · have bm : ∀ x : O, β.1.1 x ∈ O := fun x => by
      have := Subgroup.mem_map_of_mem β.1.1.toMonoidHom x.2
      rw [show O.map β.1.1.toMonoidHom = O from hβ.1] at this; exact this
    let b : O →* O := (β.1.1.toMonoidHom.comp O.subtype).codRestrict O bm
    have cb : Continuous b := (β.2.1.comp continuous_subtype_val).subtype_mk _
    have bk : ∀ x, ρ x = 1 → ρ (b x) = 1 := by
      have cl : IsClosed ((ρ.ker.comap b : Subgroup O) : Set O) := isClosed_singleton.preimage (hR.1.comp cb)
      have le : (ρ.ker : Set O) ⊆ (ρ.ker.comap b : Subgroup O) := by
        rw [hR.2.2]
        refine closure_minimal (SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 ?_)) cl
        rintro y ⟨c, t, ht, oc, nd⟩
        have kc := hβ.2 c
        exact gk (b y) ⟨β.1.2.2 c, β.1.2.1 * t, (congrArg β.1.1 ht).trans (β.2.2.2 c t), fun j hj => oc j (kc.symm.trans hj), fun h => nd (kc.symm.trans h)⟩
      exact fun x hx => le hx
    have sc : ∀ x, ρ (b x) = ρ (b (iO (ρ x))) := fun x => by
      have : x = iO (ρ x) * ((iO (ρ x))⁻¹ * x) := by group
      conv_lhs => rw [this]
      rw [map_mul, map_mul, bk ((iO (ρ x))⁻¹ * x) (by rw [map_mul, map_inv, ri, inv_mul_cancel]), mul_one]
    have cj : ∀ i, IsConj (Y.T.c i (ofAdd β.1.2.1.1)) (ρ (b (iO (Y.T.c i (ofAdd 1))))) := fun i => by
      obtain ⟨c, k, q, m, f⟩ := Iall i
      obtain ⟨v, hv, ev⟩ := hβ.2 c
      have mm : ∀ t, c.1 (p ^ k * t) ∈ O := fun t => (m _).2 (dvd_mul_right _ _)
      have e1 : Y.T.c i (ofAdd 1) = ρ ((iO q)⁻¹ * ⟨_, mm Y.u⁻¹.1⟩ * iO q) := by
        rw [map_mul, map_mul, map_inv, ri, f _ ⟨_, mm _⟩ rfl]; simp [mul_assoc]
      have e2 : b ⟨_, mm Y.u⁻¹.1⟩ = ⟨v, hv⟩ * ⟨_, mm (β.1.2.1.1 * Y.u⁻¹.1)⟩ * ⟨v, hv⟩⁻¹ := Subtype.ext (by
        show β.1.1 (c.1 _) = v * c.1 _ * v⁻¹
        rw [β.2.2.2, ev, mul_left_comm]; rfl)
      have e3 : Y.u.1 * (β.1.2.1.1 * Y.u⁻¹.1) = β.1.2.1.1 := by rw [mul_left_comm, Units.mul_inv, mul_one]
      rw [e1, ← sc]
      simp only [map_mul, map_inv, e2]
      rw [f _ ⟨_, mm _⟩ rfl, e3]
      exact isConj_iff.2 ⟨(ρ (b (iO q)))⁻¹ * (ρ ⟨v, hv⟩ * q), by group⟩
    exact ⟨fun x => ρ (b (iO x)), ⟨fun i => ⟨i, cj i⟩, fun _ _ _ _ => by simp [ProPSurfaceGroup.om]⟩, cj _, fun x y hy => by rw [show y = b x from Subtype.ext hy]; exact sc x⟩
end ProPGrothendieck.MotivicMarkedExtensions
