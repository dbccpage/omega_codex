import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.DifferentialClosure
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.OrbitRank
import Gln.AbelianVarieties.MumfordTate.TateForms.FieldTheory.TranscendenceDegree.Tower
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.HilbertFunction

open Complex Matrix IntermediateField
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw

def slotPairEquiv (k : ℕ) : Fin k × Fin (2 * 1) ≃ Fin (2 * k) where
  toFun a := ⟨2 * a.1 + a.2, by have := a.1.2; have := a.2.2; omega⟩
  invFun s := (⟨s / 2, by have := s.2; omega⟩, ⟨s % 2, by omega⟩)
  left_inv a := by have := a.2.2; ext <;> simp <;> omega
  right_inv s := by ext; simp; omega

theorem tensor_on_power_family {g k : ℕ} {S : Type} [CommRing S] (M : Mx g S) (e : TensorCoordinates₂ g 1 ℤ) (s) :
    slotwiseTensorAction (fun _ => M) (fun t => ((pow e k t : ℤ) : S)) s = ∏ t : Fin k, slotwiseTensorAction (fun _ => M) (fun t => (e t : S)) fun u => s (slotPairEquiv k (t, u)) := by
  simp only [slotwiseTensorAction, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Fintype.sum_equiv (((slotPairEquiv k).arrowCongr (Equiv.refl _)).symm.trans (Equiv.curry _ _ _)) _ _ fun b => ?_
  rw [Finset.prod_mul_distrib, ← (slotPairEquiv k).prod_comp, Fintype.prod_prod_type, pow, Int.cast_prod]
  rfl

theorem isAlgebraic_map_of_isIntegral_closure {A L E : Type} [CommRing A] [Field L] [Field E] [Algebra L E] {G : Set A} {R : Subring A} (le : Subring.closure G ≤ R)
    (ψ : R →+* E) (h : ∀ v : R, v.1 ∈ G → IsAlgebraic L (ψ v)) (f : R) (hf : IsIntegral (Subring.closure G) f.1) : IsAlgebraic L (ψ f) := by
  obtain ⟨P, m, e⟩ := hf
  let M := algebraicClosure L E
  have q : Subring.closure G ≤ (M.toSubring.comap ψ).map R.subtype := Subring.closure_le.2 fun v hv =>
    ⟨⟨v, le (Subring.subset_closure hv)⟩, mem_algebraicClosure_iff.2 (h _ hv), rfl⟩
  let j : Subring.closure G →+* M := (ψ.comp (Subring.inclusion le)).codRestrict M fun f => by
    obtain ⟨u, hu, e⟩ := q f.2
    obtain rfl : u = Subring.inclusion le f := Subtype.ext e
    exact hu
  have e1 : P.eval₂ (Subring.inclusion le) f = 0 := Subtype.ext ((Polynomial.hom_eval₂ P _ R.subtype _).trans e)
  have e2 : IsIntegral M (ψ f) := ⟨P.map j, m.map j, by
    rw [Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ P _ ψ _).symm.trans (by rw [e1, map_zero])⟩
  exact (isIntegral_trans (R := L) _ e2).isAlgebraic

variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {io : ℂ →+* ℂ_[p]}

theorem isAlgebraic_values_over_adjoin (h : Std Φ K l) {z x} (hz : z ∈ Φ.T) (hg : Φ.Good io z) (hx : Φ.Near io z x) :
    ∀ w ∈ insert (Φ.val io z x Φ.a) (io '' K ∪ Set.range x), IsAlgebraic (adjoin ℚ (Set.range x)) w := by
  have := h.fin
  have c : ∀ c ∈ K, IsAlgebraic (adjoin ℚ (Set.range x)) (io c) := fun c hc =>
    ((isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨c, hc⟩ : K))).algHom io.toRatAlgHom).tower_top _
  have y : ∀ i, IsAlgebraic (adjoin ℚ (Set.range x)) (x i) := fun i =>
    isAlgebraic_algebraMap (⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))
  rintro _ (rfl | ⟨w, hw, rfl⟩ | ⟨i, rfl⟩)
  · obtain ⟨ψ, hψ⟩ := val_reg h io hz hg hx
    obtain ⟨k, _, A, _, m, e, -⟩ := a_root h
    let a : RegK Φ K := ⟨fun τ => Φ.a τ, Subring.subset_closure (.inr (.inl rfl))⟩
    have e3 := isAlgebraic_map_of_isIntegral_closure (L := adjoin ℚ (Set.range x)) pol_le ψ (fun v hv => by
      rw [(hψ _).1]
      rcases hv with ⟨w, hw, e⟩ | ⟨i, e⟩
      · rw [show v.1 = cst Φ w from e, val_cst h.fam io hz]; exact c w (mem_localizedIntegers_one_iff.1 hw).1
      · rw [← e, value_extendZero_coordinate h.fam io hz]; exact y i) (Φ.b ^ k * a) (by
        rw [show (Φ.b ^ k * a).1 = fun τ : Φ.T => Φ.b ^ k * Φ.a τ from funext fun τ => by simp [a]]
        exact ⟨A, m, e⟩)
    rw [map_mul, map_pow, map_natCast, (hψ a).1, val_res h.fam io hz] at e3
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 h.fam.toBase.b_dvd.2.1)))
      ((isAlgebraic_nat _).pow _) e3
  · exact c w hw
  · exact y i

theorem trdeg_eq_trdeg_adjoin_range_of_near (h : Std Φ K l) {z x} (hz : z ∈ Φ.T) (hg : Φ.Good io z) (hx : Φ.Near io z x) {K'} (le : K' ≤ K) :
    Algebra.trdeg ℚ (Φ.Kx io K' z x) = Algebra.trdeg ℚ (adjoin ℚ (Set.range x)) :=
  le_antisymm (trdeg_adjoin_le_of_isAlgebraic_image (RingHom.id _) _ _ fun w hw => by
      rw [RingHom.coe_id, Set.image_id]
      exact isAlgebraic_values_over_adjoin h hz hg hx w (Set.insert_subset_insert (Set.union_subset_union_left _ (Set.image_mono le)) hw))
    (trdeg_le_of_injective (inclusion (adjoin.mono _ _ _ fun _ h => .inr (.inr h))) (inclusion_injective _))

theorem pairs_transcendence_degree_holds : DeStmt := by
  classical
  intro Sd c rat sh K₀ n g l _ Φ F K p s _ io z x e q ⟨hg, hx, cl, td⟩ sd orb
  obtain ⟨C, hC⟩ := sh K₀ n g l Φ F
  choose K' le fin sd using sd
  have hz := (rat _ _ _ _ _ _ _ _ _ (sd 0)).1
  have S : ∀ k, Std Φ (K' k) l := fun k => ⟨F, le_sup_left.trans (rat _ _ _ _ _ _ _ _ _ (sd k)).2, fin k⟩
  rw [trdeg_eq_trdeg_adjoin_range_of_near (S 0) hz hg hx (le 0)] at td
  rw [← trdeg_adjoin_tower, td]
  let w := fun t => Φ.val io z x (Φ.deRhamFormOfTensor e t)
  rcases lt_or_ge (Algebra.trdeg (adjoin ℚ (Set.range x)) (adjoin (adjoin ℚ (Set.range x)) (Set.range w))) Cardinal.aleph0 with hf | hf; swap
  · exact (Cardinal.natCast_lt_aleph0 (n := s + 1)).le.trans' (by simp) |>.trans (hf.trans (le_add_self.trans le_add_self))
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 hf
  obtain ⟨C', hC'⟩ := HeightLimitLattices.Hi.hilb_le w t ht.le
  have : s ≤ c + t := HeightLimitLattices.Hi.le_of_growth (e := s) (C := C * C') fun δ => by
    have := fin (s * δ)
    have : NumberField (K' (s * δ)) := {}
    obtain ⟨γ, hγ⟩ := orbitRank (fun (γ : Φ.Gal (l := l) io (K' (s * δ)) z x) t => act γ.1 e (q t))
      (fun f i hf h => orb _ (le _) (fin _) f i hf fun γ m => h ⟨γ, m⟩) δ
    obtain ⟨C₀, sl⟩ := hg.2.2.2
    obtain ⟨U, hU, dim⟩ := hull (L₀ := adjoin ℚ (Set.range x)) (L := Φ.Kx io (K' (s * δ)) z x)
      (fun c => ⟨⟨c, adjoin.mono _ _ _ (fun _ h => .inr (.inr h)) c.2⟩, rfl⟩)
      {y | ∃ d : _ → ℕ, ∑ i, d i ≤ s * δ ∧ y = ∏ i, w i ^ d i}
      (((Set.finite_Iic fun _ => s * δ).image fun d : _ → ℕ => ∏ i, w i ^ d i).subset fun _ ⟨d, hd, e⟩ =>
        ⟨d, fun i => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hd, e.symm⟩)
      (fun b => Φ.val io z x (Φ.deRhamFormOfTensor (pow e (s * δ)) b)) fun b => by
        let r := fun (t : Fin (s * δ)) u => b (slotPairEquiv _ (t, u))
        refine ⟨fun i => (Finset.univ.filter fun t => r t = i).card, ?_, ?_⟩
        · rw [← Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _]; simp
        · have e1 := map_prod (valHom hx) (fun t => ⟨_, (F.value_deRham_eq_tensorPower hz sl hx e (r t)).1⟩) Finset.univ
          refine Eq.trans (Eq.trans (congrArg _ (funext fun y => ?_)) e1) ?_
          · simp only [SubmonoidClass.coe_finsetProd, Finset.prod_apply, deRhamFormOfTensor, tensor_on_power_family, Finset.prod_mul_distrib]
            simp [r]
          · rw [← Finset.prod_fiberwise Finset.univ r]
            exact Finset.prod_congr rfl fun i _ => Finset.prod_eq_pow_card fun t ht => congrArg w (Finset.mem_filter.1 ht).2
    have := hC (K' (s * δ)) p _ io z x _ U _ (fun t => (γ t).1) (sd _)
      ⟨hg, hx, ⟨fun i => closure_mono (Set.image_mono (le _)) (cl.1 i), cl.2⟩, (trdeg_eq_trdeg_adjoin_range_of_near (S _) hz hg hx le_rfl).trans td⟩ (fun t => (γ t).2)
      (.of_comp (LinearMap.funLeft ℤ_[l] ℤ_[l] fun (a : Fin (s * δ) → Fin (s + 1)) j => q (a ((slotPairEquiv _).symm j).1) ((slotPairEquiv _).symm j).2) (by
        convert hγ using 1
        funext t a
        simp only [Function.comp, LinearMap.funLeft_apply, act, tensor_on_power_family, Equiv.symm_apply_apply])) hU
    refine this.trans ((Nat.mul_le_mul_left _ (dim.trans (hC' _))).trans_eq ?_)
    ring
  rw [ht]; norm_cast; omega

end MumfordTateTateForms.LG
