import Gln.AnabelianGeometry.SectionConjecture.Places.RiemannRochConsequences

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical
open Filter Module
open scoped Pointwise

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem finrank_adjoin_map (f : F) : finrank k⟮algebraMap F L f⟯ L = finrank k⟮f⟯ F * finrank F L := by
  have h : k⟮f⟯.map (IsScalarTower.toAlgHom k F L) = k⟮algebraMap F L f⟯ := by simp [IntermediateField.adjoin_map]
  rw [finrank_mul_finrank, ← h]
  exact (Algebra.finrank_eq_of_equiv_equiv (k⟮f⟯.equivMap (IsScalarTower.toAlgHom k F L)).toRingEquiv (.refl L) rfl).symm

theorem IsCurve.of_finite [IsAlgClosed k] [FiniteDimensional F L] (hc : IsCurve k F) : IsCurve k L where
  finite := by
    obtain ⟨t, ht, hf⟩ := hc.finite
    refine ⟨algebraMap F L t, (transcendental_algebraMap_iff (algebraMap F L).injective).2 ht, .of_finrank_pos ?_⟩
    rw [finrank_adjoin_map]
    exact Nat.mul_pos finrank_pos finrank_pos
  const a ha := minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral))

theorem IsPlace.comap [Algebra.IsAlgebraic F L] {w : ValuationSubring L} (hw : IsPlace k w) :
    IsPlace k (w.comap (algebraMap F L)) where
  ne h := hw.ne (top_le_iff.1 fun x _ => by
    have h1 : IsIntegral (Algebra.adjoin F {(0 : L)}) x := (Algebra.IsIntegral.isIntegral (R := F) x).tower_top
    exact (isIntegral_iff_places 0 x).1 h1 ⟨w, hw.ne, fun a => show a ∈ w.comap _ by rw [h]; trivial⟩ (zero_mem _))
  mem a := by
    show algebraMap F L _ ∈ w
    rw [← IsScalarTower.algebraMap_apply]; exact hw.mem a

theorem ram_spec {w : ValuationSubring L} (hw : IsDiscreteValuationRing w)
    (hv : IsDiscreteValuationRing (w.comap (algebraMap F L))) :
    0 < ram F w ∧ ∀ f : F, ord w (algebraMap F L f) = ram F w * ord (w.comap (algebraMap F L)) f := by
  obtain ⟨e, he, H⟩ := ord_map hv (algebraMap F L) hw fun _ => Iff.rfl
  obtain ⟨π, hπ⟩ := exists_ord_eq_one hv
  have : ram F w = e := by
    refine IsLeast.csInf_eq ⟨⟨he, π, by rw [H, hπ, mul_one]⟩, ?_⟩
    rintro n ⟨hn, f, hf⟩
    exact Nat.le_of_dvd hn (Int.natCast_dvd_natCast.1 ⟨_, hf.symm.trans (H f)⟩)
  exact this ▸ ⟨he, H⟩

theorem ord_stab {w : ValuationSubring L} (hw : IsDiscreteValuationRing w) {σ : L ≃ₐ[F] L} (hσ : σ ∈ stab F w) (x : L) :
    ord w (σ x) = ord w x := ord_map_of_surjective hw (σ : L →+* L) σ.surjective hw hσ x

theorem map_const (σ : L ≃ₐ[F] L) (a : k) : σ (algebraMap k L a) = algebraMap k L a := by
  rw [IsScalarTower.algebraMap_apply k F L, σ.commutes]

theorem nonunits_stab {w : ValuationSubring L} {σ : L ≃ₐ[F] L} (hσ : σ ∈ stab F w) {x : L} (hx : x ∈ w.nonunits) :
    σ x ∈ w.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or] at hx ⊢
  rw [← map_inv₀, hσ]; simpa using hx

theorem stab_iff_inertial (hL : RiemannRochForCurve k L) (w : Place k L) (σ : L ≃ₐ[F] L) : σ ∈ stab F w.1 ↔ Inertial w.1 σ := by
  refine ⟨fun h => ⟨h, fun x hx => ?_⟩, fun h => h.1⟩
  obtain ⟨a, ha⟩ := hL.value w x hx
  have := sub_mem (nonunits_stab h ha) ha
  simpa [map_const] using this

theorem eq_one_of_fix (hL : RiemannRochForCurve k L) (w : Place k L) {σ : L ≃ₐ[F] L} (hσ : σ ∈ stab F w.1) {π : L}
    (hπ : ord w.1 π = 1) (h : σ π = π) : σ = 1 := by
  have hw := hL.isDiscreteValuationRingPlace w
  have h0 : π ≠ 0 := ne_zero_of_ord (by rw [hπ]; simp)
  have H (n : ℕ) : ∀ x ∈ w.1, σ x - x = 0 ∨ n ≤ ord w.1 (σ x - x) := by
    induction n with
    | zero => exact fun x hx => .inr ((mem_iff_ord hw).1 (sub_mem ((hσ x).2 hx) hx))
    | succ n ih =>
      intro x hx
      obtain ⟨a, ha⟩ := hL.value w x hx
      have h1 : (x - algebraMap k L a) / π ∈ w.1 := by
        rcases eq_or_ne (x - algebraMap k L a) 0 with e | e
        · simp [e]
        · have := ((mem_nonunits_iff_ord hw).1 ha).resolve_left e
          exact (ord_le_iff hw h0 e).1 (by omega)
      have e : σ ((x - algebraMap k L a) / π) - (x - algebraMap k L a) / π = (σ x - x) / π := by
        rw [map_div₀, map_sub, map_const, h]; ring
      have := ih _ h1
      rcases eq_or_ne (σ x - x) 0 with e0 | e0
      · exact .inl e0
      rw [e, ord_div e0 h0] at this
      have := this.resolve_left (div_ne_zero e0 h0)
      right; push_cast; omega
  have H2 (x) (hx : x ∈ w.1) : σ x = x :=
    sub_eq_zero.1 ((H ((ord w.1 (σ x - x)).toNat + 1) x hx).resolve_right (by push_cast; omega))
  ext x
  rcases w.1.mem_or_inv_mem x with hx | hx
  · exact H2 x hx
  · simpa using H2 _ hx

theorem isCyclic_stab [CharZero k] [FiniteDimensional F L] (hL : RiemannRochForCurve k L) (w : Place k L) : IsCyclic (stab F w.1) := by
  have hw := hL.isDiscreteValuationRingPlace w
  obtain ⟨π, hπ⟩ := exists_ord_eq_one hw
  have h0 : π ≠ 0 := ne_zero_of_ord (by rw [hπ]; simp)
  have hm (σ : stab F w.1) : σ.1 π / π ∈ w.1 := (ord_le_iff hw h0 (by simpa using h0)).1 (ord_stab hw σ.2 π).ge
  choose c hc using fun σ => hL.value w _ (hm σ)
  have mul {x y : L} (hx : x ∈ w.1.nonunits) (hy : y ∈ w.1) : x * y ∈ w.1.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff] at hx ⊢
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((w.1.valuation_le_one_iff y).2 hy)).trans_lt hx
  let χ : stab F w.1 →* k :=
    { toFun := c
      map_one' := value_unique w (hc 1) (by simp [h0])
      map_mul' σ τ := value_unique w (hc _) (by
        have h1 : σ.1 π ≠ 0 := by simpa using h0
        convert add_mem (mul (nonunits_stab σ.2 (hc τ)) (hm σ)) (mul (hc σ) (w.2.mem (c τ))) using 1
        simp only [map_sub, map_div₀, map_const, map_mul, Subgroup.coe_mul, AlgEquiv.mul_apply]
        field_simp; ring) }
  refine isCyclic_of_injective_ringHom χ ((injective_iff_map_eq_one χ).2 fun σ hσ => ?_)
  have := Fintype.ofFinite χ.ker
  have hfix : σ.1 (∑ τ : χ.ker, τ.1.1 π) = ∑ τ : χ.ker, τ.1.1 π := by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨σ, hσ⟩ : χ.ker)) _ _ fun _ => rfl
  refine Subtype.ext (eq_one_of_fix hL w σ.2 ?_ hfix)
  have e : ∑ τ : χ.ker, τ.1.1 π = π * (algebraMap k L (Fintype.card χ.ker) + ∑ τ : χ.ker, (τ.1.1 π / π - 1)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]; simp; field_simp
  have h1 : ∑ τ : χ.ker, (τ.1.1 π / π - 1) ∈ w.1.nonunits := sum_mem fun τ _ => by
    have := hc τ.1
    rwa [show c τ.1 = 1 from τ.2, map_one] at this
  rw [mem_nonunits_iff_ord hw, ← ord_const w (Fintype.card χ.ker)] at h1
  have h2 := ord_add_eq_left hw ((map_ne_zero _).2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) h1
  rw [e, ord_mul h0 h2.1, h2.2, ord_const, hπ, add_zero]

theorem card_stab [Infinite k] [FiniteDimensional F L] [IsGalois F L] (hc : IsCurve k F) (hF : RiemannRochForCurve k F) (hL : RiemannRochForCurve k L)
    (conj : ∀ w w' : ValuationSubring L, w.comap (algebraMap F L) = w'.comap (algebraMap F L) →
      ∃ σ : L ≃ₐ[F] L, ∀ x, σ x ∈ w' ↔ x ∈ w) (w : Place k L) : Nat.card (stab F w.1) = ram F w.1 := by
  let dn (u : Place k L) : Place k F := ⟨_, u.2.comap⟩
  have sp (u : Place k L) := ram_spec (hL.isDiscreteValuationRingPlace u) (hF.isDiscreteValuationRingPlace (dn u))
  obtain ⟨n, ⟨f, hf, hreg⟩, hn⟩ := ((onePole hF (dn w)).and (eventually_gt_atTop 0)).exists
  have ht : Transcendental k f := hc.transcendental_of_ord (w := dn w) (by omega)
  obtain ⟨-, D, hD, hd⟩ := hF.poles f ht
  obtain ⟨-, E, hE, he⟩ := hL.poles (algebraMap F L f) ((transcendental_algebraMap_iff (algebraMap F L).injective).2 ht)
  have hD1 : D = Finsupp.single (dn w) (n : ℤ) := by
    ext v
    rcases eq_or_ne v (dn w) with rfl | h
    · simp [hD, hf]
    · have := (mem_iff_ord (hF.isDiscreteValuationRingPlace v)).1 (hreg v h)
      rw [hD, Finsupp.single_eq_of_ne h]; omega
  rw [hD1, deg_eq, Finsupp.degree_single] at hd
  have hw : ord w.1 (algebraMap F L f) = -(ram F w.1 * n) := by rw [(sp w).2, show ord (w.1.comap _) f = _ from hf]; ring
  have hpos : (0 : ℤ) < ram F w.1 * n := by have := (sp w).1; positivity
  have car (u : Place k L) (σ : L ≃ₐ[F] L) (h : ∀ x, σ x ∈ u.1 ↔ x ∈ w.1) : E u = ram F w.1 * n := by
    have := ord_map_of_surjective (hL.isDiscreteValuationRingPlace w) (σ : L →+* L) σ.surjective (hL.isDiscreteValuationRingPlace u) h (algebraMap F L f)
    rw [RingHom.coe_coe, σ.commutes] at this
    rw [hE]; omega
  have sup (u : Place k L) (hu : u ∈ E.support) : ∃ σ : L ≃ₐ[F] L, ∀ x, σ x ∈ u.1 ↔ x ∈ w.1 := by
    refine conj _ _ (congrArg Subtype.val (show dn w = dn u from by_contra fun h => ?_))
    have : algebraMap F L f ∈ u.1 := hreg _ (Ne.symm h)
    rw [mem_iff_ord (hL.isDiscreteValuationRingPlace u)] at this
    rw [Finsupp.mem_support_iff, hE] at hu
    omega
  have smul (σ : L ≃ₐ[F] L) (u : ValuationSubring L) : σ • w.1 = u ↔ ∀ x, σ x ∈ u ↔ x ∈ w.1 := by
    constructor
    · rintro rfl x; exact ValuationSubring.smul_mem_pointwise_smul_iff
    · intro h; ext x
      obtain ⟨x, rfl⟩ := σ.surjective x
      exact ValuationSubring.smul_mem_pointwise_smul_iff.trans (h x).symm
  have hs : MulAction.stabilizer (L ≃ₐ[F] L) w.1 = stab F w.1 := by ext σ; exact smul σ _
  have ho : MulAction.orbit (L ≃ₐ[F] L) w.1 = Subtype.val '' (E.support : Set (Place k L)) := by
    ext u
    constructor
    · rintro ⟨σ, h⟩
      have h := (smul σ u).1 h
      have hu : IsPlace k u := ⟨fun e => w.2.ne (top_le_iff.1 fun x _ => (h x).1 (by rw [e]; trivial)),
        fun a => map_const σ a ▸ (h _).2 (w.2.mem a)⟩
      exact ⟨⟨u, hu⟩, Finsupp.mem_support_iff.2 (by rw [car _ σ h]; exact hpos.ne'), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨σ, h⟩ := sup u hu
      exact ⟨σ, (smul σ _).2 h⟩
  have h1 := (stab F w.1).card_mul_index
  rw [IsGalois.card_aut_eq_finrank, ← congrArg Subgroup.index hs, MulAction.index_stabilizer, ho,
    Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at h1
  rw [Finsupp.sum, Finset.sum_congr rfl fun u hu => (sup u hu).elim (car u), Finset.sum_const, finrank_adjoin_map, ← h1,
    nsmul_eq_mul] at he
  push_cast at he
  rw [← hd] at he
  have h2 : (E.support.card : ℤ) * n ≠ 0 := by
    have : 0 < finrank F L := finrank_pos
    have : E.support.card ≠ 0 := fun e => by rw [e] at h1; omega
    positivity
  exact_mod_cast mul_left_cancel₀ h2 (show _ * (Nat.card (stab F w.1) : ℤ) = _ * (ram F w.1 : ℤ) by linarith)

end SectionsAndComplements.FunctionField₂
