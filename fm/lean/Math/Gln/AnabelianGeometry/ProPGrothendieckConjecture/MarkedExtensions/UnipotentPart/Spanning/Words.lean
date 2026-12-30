import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Spanning.HomologicallyTrivialWords

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Filter Topology Matrix PowerSeries ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceGroupOuterActions.M ProPGrothendieck.MeasureValuedCocycles
open scoped MvPowerSeries.WithPiTopology
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime]
theorem padicInt_cast_injective : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
theorem words_isClosedEmbedding : IsClosedEmbedding (X := MvPowerSeries Unit ℤ_[p]) (Y := MvPowerSeries Unit ℂ_[p]) (PowerSeries.map (zC p)) := by
  have : CompactSpace (MvPowerSeries Unit ℤ_[p]) := Pi.compactSpace
  exact Continuous.isClosedEmbedding (continuous_pi fun I => ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (continuous_apply I)) (PowerSeries.map_injective _ padicInt_cast_injective)
theorem b1_ad {K A : Type} [Field K] [Ring A] [Algebra K A] {C : Type} [CommRing C] [Algebra K C] (F : A →ₐ[K] Matrix (Fin 2) (Fin 2) C) {x t : A} {a s : C}
    (hx : F x = !![1, a; 0, 0]) (ht : F t = !![0, s; 0, 0]) (m : ℕ) : F ((fun t => ⁅x, t⁆)^[m] t) = !![0, s; 0, 0] := by
  induction m with
  | zero => exact ht
  | succ m i =>
    rw [Function.iterate_succ_apply', Ring.lie_def, map_sub, map_mul, map_mul, i, hx]
    ext k l; fin_cases k <;> fin_cases l <;> simp
theorem b1_fr (la : LA) (Y : SurfaceGroupOuterActions.Fr p) : ∃ (s : Fin Y.g) (θ : Y.Q →* ℤ_[p]⟦X⟧) (u : Y.E) (z : Y.Q → ℤ_[p]⟦X⟧), Continuous (Y := MvPowerSeries Unit ℤ_[p]) θ ∧
    (∀ i, θ (Y.z i) = if i = .inl s then 1 + X else 1) ∧ u ∈ Y.G ∧ (∀ (l : Y.Q →ₜ* Multiplicative ℤ_[p]) x, l (Y.κ u x) = l x) ∧
    IsContinuousCocycle₃ (R := MvPowerSeries Unit ℤ_[p]) θ z ∧ ∃ x y, θ x = 1 ∧ θ y = 1 ∧ z (Y.κ u x) * z y ≠ z (Y.κ u y) * z x := by
  classical
  have an := an_holds₂
  have rp := rp_of_an an
  have gr := wordGrading_of an (li_of_an an)
  have fm := gradedRingOneRelation_of_of an rp
  obtain ⟨n, n1, o, M, δ, ⟨m1, ⟨⟨w, sy⟩, hd⟩, m2⟩, ns⟩ := nonscalarOffHandleTermExists_of_nonScalarLeadingTerm (sk_of an (k0_of an) fm (actionBySymplecticSimilitudes_of_characterCoordinates padicCharacterCoordinates_holds)) fm gr (sz_main sp_holds₃) (ns_of_an_of_rp_of_gr an rp gr) p Y
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' n1
  by_contra! H
  refine ns ?_
  have : Nontrivial (Fin Y.g) := Fin.nontrivial_iff_two_le.2 Y.sf.1
  obtain ⟨o', ne⟩ := exists_ne o
  let i0 : indexAwayFrom o := ⟨.inl o', ne⟩
  obtain ⟨ch, -, ⟨h, m⟩, -⟩ := exists_character_cocycle_family rp o (.inl o) (by simp)
  choose! c z using fun v n => show ∃ c, nbG c ∧ (∀ x y, c (x * y) = c x + ch x * c y) ∧ ∀ k, c (Y.z k) = if k = v then 1 else 0 by
    obtain ⟨ch', c, ⟨h', m'⟩, z⟩ := exists_character_cocycle_family rp o v n
    exact ⟨c, (show ch' = ch from MonoidHom.ext (mk_ind Y.pro Y.sf (ch'.eqLocusM ch) (mk_cl (fun I => continuous_of_ac (m'.mem I)) fun I => continuous_of_ac (m.mem I)) fun k => (h' k).trans (h k).symm)) ▸ z⟩
  have z' : ∀ v : indexAwayFrom o, isCocycleIn ch (nbS Y) (c v) := fun v => ⟨(z _ (indexAwayFrom_ne_inr_and_ne_inl v).1).1.mem, (z _ (indexAwayFrom_ne_inr_and_ne_inl v).1).2.1⟩
  let ι := PowerSeries.map (zC p)
  have inj : Function.Injective ι := words_isClosedEmbedding.injective
  have cn : ∀ {d}, d ∈ nbS Y → Continuous (Y := MvPowerSeries Unit ℂ_[p]) d := fun a => continuous_pi fun I => continuous_of_ac (a I)
  have r1 : ∀ q, ch q ∈ ι.range := mk_ind Y.pro Y.sf (ι.range.toSubmonoid.comap ch) (words_isClosedEmbedding.isClosed_range.preimage (cn m.mem)) fun k =>
    ⟨if k = .inl o then 1 + X else 1, .symm ((h k).trans (by split_ifs <;> simp [ι]))⟩
  choose θ hθ using r1
  obtain ⟨θ, rfl⟩ : ∃ θ' : Y.Q →* ℤ_[p]⟦X⟧, θ' = θ := ⟨⟨⟨θ, inj (by simp [hθ])⟩, fun x y => inj (by simp [hθ])⟩, rfl⟩
  have tz : ∀ i, θ (Y.z i) = if i = .inl o then 1 + X else 1 := fun k => inj ((hθ _).trans ((h k).trans (by split_ifs <;> simp [ι])))
  have ct : ∀ {d} {e : Y.Q → ℤ_[p]⟦X⟧}, d ∈ nbS Y → (∀ q, ι (e q) = d q) → Continuous (Y := MvPowerSeries Unit ℤ_[p]) e := fun a b =>
    words_isClosedEmbedding.isInducing.continuous_iff.2 ((cn a).congr fun q => (b q).symm)
  have key := eq_scalar_of_row_pair_sums (M := fun u v : indexAwayFrom o => algebraMap ℚ_[p] ℂ_[p] (M u v)) (fun v v' => by
    let ξ : Y.I → ℂ_[p] := fun k => (if k = v then 1 else 0) + if k = v' then 1 else 0
    have y : isCocycleIn ch (nbS Y) (c v + c v') := ⟨add_mem (z' v).1 (z' v').1, fun a b => by simp only [Pi.add_apply, (z' _).2]; ring⟩
    have y1 : ∀ k, (c v + c v') (Y.z k) = C (ξ k) := fun k => by simp [ξ, (z _ (indexAwayFrom_ne_inr_and_ne_inl _).1).2.2, apply_ite C]
    generalize c v + c v' = d at y y1
    have r2 : ∀ q, d q ∈ ι.range := mk_ind Y.pro Y.sf ⟨⟨{q | d q ∈ ι.range}, fun {a b} s t => by
      rw [Set.mem_ofPred_eq, y.2]; exact add_mem s (mul_mem ⟨_, hθ a⟩ t)⟩, ⟨0, by simpa [eq_comm] using y.2 1 1⟩⟩ (words_isClosedEmbedding.isClosed_range.preimage (cn y.1)) fun k =>
      ⟨(if k = v then 1 else 0) + if k = v' then 1 else 0, .symm ((y1 k).trans (by simp [ξ, apply_ite C, apply_ite ι]))⟩
    choose e he using r2
    have e1 : ∀ u : indexAwayFrom o, ev w (fun q => coeff (n + 1) (d q)) (Y.z u) = algebraMap ℚ_[p] ℂ_[p] (M u v) + algebraMap ℚ_[p] ℂ_[p] (M u v') := fun u => by
      rw [ev_coeff_cocycle_eq_lift h m.mem y y1 sy hd, m2 _ (indexAwayFrom_ne_inr_and_ne_inl u).1, b1_ad _ (a := ξ (.inl o)) (s := algebraMap ℚ_[p] ℂ_[p] (M u v) + algebraMap ℚ_[p] ℂ_[p] (M u v')) (by simp)]
      · rfl
      · have : M u (.inl o) = 0 := by_contra fun n => (m1 _ _ n).2 rfl
        ext k l
        simp only [map_sum, map_smul, FreeAlgebra.lift_ι_apply, Matrix.sum_apply, Matrix.smul_apply]
        fin_cases k <;> fin_cases l <;>
          simp [ξ, Pi.single_apply, this, Algebra.smul_def, mul_add, Finset.sum_add_distrib, -Fintype.sum_sum_type]
    have e2 : ∀ u : indexAwayFrom o, ev w (fun q => coeff (n + 1) (d q)) (Y.z u) * ξ v = ev w (fun q => coeff (n + 1) (d q)) (Y.z v) * ξ u := fun u => by
      refine Submodule.span_induction (p := fun f _ => f (Y.z u) * ξ v = f (Y.z v) * ξ u) ?_ (by simp) (fun a b _ _ s t => by simp only [Pi.add_apply, add_mul, s, t])
        (fun r a _ s => by simp only [Pi.smul_apply, smul_mul_assoc, s]) (b1_span la w (n + 1) (fun f => b1_kill sy hd) (pl_coeff_of_cocycle h m.mem y _) fun q => ⟨(coeff (n + 1) (e q) : ℤ_[p]), by rw [← he]; rfl⟩)
      rintro _ ⟨x, x1, x2, rfl⟩
      have := congrArg (fun t => coeff (n + 1) (ι t)) (H o θ x e (ct m.mem hθ) tz x1 x2 ⟨ct y.1 he, fun a b => inj (by
        rw [he, y.2, ← he, ← he, ← hθ, ← map_mul, ← map_add])⟩ (Y.z u) (Y.z v) (by simp [tz, (indexAwayFrom_ne_inr_and_ne_inl u).2]) (by simp [tz, (indexAwayFrom_ne_inr_and_ne_inl v).2]))
      simp only [map_mul, he, y1, coeff_mul_C] at this
      simp only [Pi.sub_apply, Function.comp_apply, y1, coeff_succ_C, sub_zero, this]
    have n0 : ξ v ≠ 0 := by simp only [ξ, if_true]; split_ifs <;> norm_num
    refine ⟨ev w (fun q => coeff (n + 1) (d q)) (Y.z v) / ξ v, fun u => ?_⟩
    rw [← e1, div_mul_eq_mul_div, eq_div_iff n0, e2]
    simp only [ξ, Subtype.ext_iff]) i0
  refine ⟨M i0 i0, fun i k hi => ?_⟩
  rw [scalar_apply, diagonal_apply]
  by_cases hk : k.elim id id = o
  · rw [if_neg fun e : i = k => hi (e ▸ hk)]
    exact by_contra fun n => (m1 _ _ n).2 hk
  · refine (algebraMap ℚ_[p] ℂ_[p]).injective ((key ⟨i, hi⟩ ⟨k, hk⟩).trans ?_)
    simp only [Subtype.mk.injEq, apply_ite (algebraMap ℚ_[p] ℂ_[p]), map_zero]
theorem b1_of (la : LA) : B1 := by
  intro p _ g X W hp ax hZ hχ hD
  obtain ⟨a1, -, a3, -, a5, a6, -, ⟨⟨x, q⟩, a8⟩, a9, -⟩ := ax
  have hI : X.HasInfiniteOrderExponent := ⟨X.M.π x, fun f => by
    obtain ⟨q1, q2, -⟩ := a9 x q a8
    obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 f
    have : q ^ n = 1 := by
      rw [← q2, ← norm_pow, ← map_pow, ← map_pow, ← PadicInt.coe_pow, ← Units.val_pow_eq_pow_val, hχ, show (X.χ.comp X.M.π.toMonoidHom x) ^ n = 1 from e]; simp
    exact (one_lt_pow₀ q1 n0.ne').ne' this⟩
  have hG : X.IsGeometricSubgroup W.G := ⟨a1, a3, fun q => a5 (hZ ▸ (X.M.ex _).2 ⟨q, rfl⟩), fun d h => (hχ ▸ a6 h :)⟩
  obtain ⟨s, θ, u, z, h⟩ := b1_fr la (den_F X hp W.G hI hG hD)
  exact ⟨s, θ, u.1, z, h⟩
end ProPGrothendieck.MarkedExtensions₂.B
