import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.U.M (tower_mem_fixedField_iff₂)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.T.B (h0R)
open PowerSeries
variable {p : ℕ} [hp : Fact p.Prime]
theorem c2_gr {κ : Type} [CommRing κ] [IsDomain κ] {ρ : h0R p →+* κ} (hρ : ∀ f, ρ f = 0 ↔ ∀ n, ‖coeff n f.1‖ < 1) {P : (h0R p)[X]} (P1 : P.Monic) (P0 : ρ (P.coeff 0) ≠ 0) {f} (m : f ∈ h0R p) {c : Qb p} (c0 : 0 < ‖c‖)
    (rt : P.eval₂ (h0R p).subtype (PowerSeries.C c⁻¹ * f) = 0) : IsGreatest (Set.range fun n => ‖coeff n f‖) ‖c‖ := by
  have fd := CurveTowers.T.B.h0_adj m
  obtain ⟨k, hk⟩ : ∃ k, ∀ n, ‖coeff n f‖ ≤ ‖coeff k f‖ := (eq_or_ne f 0).elim (fun o => ⟨0, by simp [o]⟩) fun o => by
    obtain ⟨k, _, _, _, _, _, _, _, q, _⟩ := CurveTowers.T.B.h0_fac m o
    exact ⟨k, q⟩
  have ev : ∀ (P : (h0R p)[X]) (g : h0R p), P.eval₂ (h0R p).subtype g.1 = 0 → (P.map ρ).eval (ρ g) = 0 := fun P g e => by
    rw [eval_map_apply, show P.eval g = 0 from Subtype.ext ((eval₂_at_apply (h0R p).subtype g).symm.trans e), map_zero]
  suffices ‖coeff k f‖ = ‖c‖ from ⟨⟨k, this⟩, by rintro _ ⟨n, rfl⟩; exact (hk n).trans_eq this⟩
  refine le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
  · have γ0 := c0.trans l
    have l' : ‖c / coeff k f‖ < 1 := by rwa [norm_div, div_lt_one γ0]
    have := ev _ ⟨_, CurveTowers.T.B.h0_sc (c := (coeff k f)⁻¹) (fun n => by rw [norm_inv]; exact inv_mul_le_one_of_le₀ (hk n) γ0.le) fd⟩ (Eq.trans (congrArg (Polynomial.eval₂ (h0R p).subtype · (P.scaleRoots ⟨_, CurveTowers.T.B.h0_C l'.le⟩)) (show PowerSeries.C (coeff k f)⁻¹ * f = PowerSeries.C (c / coeff k f) * (PowerSeries.C c⁻¹ * f) by
      rw [← mul_assoc, ← map_mul, div_mul_eq_mul_div, mul_inv_cancel₀ (norm_pos_iff.1 c0), one_div])) (scaleRoots_eval₂_eq_zero _ (s := ⟨_, CurveTowers.T.B.h0_C l'.le⟩) rt))
    rw [map_scaleRoots _ _ _ (by rw [P1.leadingCoeff, map_one]; exact one_ne_zero), (hρ ⟨_, CurveTowers.T.B.h0_C l'.le⟩).2 fun n => by rw [PowerSeries.coeff_C]; split_ifs; exacts [l', by simp], scaleRoots_zero, (P1.map ρ).leadingCoeff, one_smul, eval_pow, eval_X] at this
    exact ((hρ _).1 (pow_eq_zero_iff'.1 this).1 k).ne (by rw [PowerSeries.coeff_C_mul, inv_mul_cancel₀ (norm_pos_iff.1 γ0), norm_one])
  have q : ∀ n, ‖c⁻¹‖ * ‖coeff n f‖ < 1 := fun n => by rw [norm_inv, inv_mul_lt_one₀ c0]; exact (hk n).trans_lt l
  have := ev _ ⟨_, CurveTowers.T.B.h0_sc (fun n => (q n).le) fd⟩ rt
  rw [(hρ _).2 fun n => by rw [PowerSeries.coeff_C_mul, norm_mul]; exact q n, ← coeff_zero_eq_eval_zero, Polynomial.coeff_map] at this
  exact P0 this
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s t : F} (dk : IsDiscParameter₂ v D L W s) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (rd : ResidueNotPthPower v L s)
include dk na vc rd
theorem exists_powerSeries_expansion_hom {y} (m : y ∈ firstAuxiliarySubring W t) (h : s = t * y) (uq : ∀ b : Qb p, ∀ a ∈ secondAuxiliarySubring p W t, algebraMap _ _ b + t * a = 0 → b = 0) : ∃ φ : secondAuxiliarySubring p W t →+* (Qb p)⟦X⟧, (∀ (c : Qb p) a b, a.1 = algebraMap _ _ c + t * b.1 → φ a = PowerSeries.C c + PowerSeries.X * φ b) ∧
    ∀ a, a.1 ∈ firstAuxiliarySubring W t → φ a ∈ h0R p := by
  have s0 : s ≠ 0 := fun o => by simpa [o] using abv_sub_algebraMap_eq_one na vc rd 0 (by simp)
  have ⟨_, _, mA, _, fr, sA, φ₀, φs, hφ, ex, _⟩ := dk
  obtain ⟨V, z, a⟩ := ex 0 (by simp)
  let ι : Qb p →+* secondAuxiliarySubring p W t := (algebraMap _ F).codRestrict _ fun c => Subring.subset_closure (.inr (.inr ⟨c, rfl⟩))
  have tA : t ∈ firstAuxiliarySubring W t := Subring.subset_closure (.inl rfl)
  obtain ⟨φ, r⟩ := exists_ringHom_powerSeries_expansion ι (.id _) ⟨t, c2_AB tA⟩ (fun x => by
      obtain ⟨_, ⟨b, rfl⟩, x', u, w⟩ := secondAuxiliarySubring_exists_const_add_mul dk na vc rd z a (c := 0) m (by simpa using h) x x.2
      exact ⟨b, ⟨x', u⟩, Subtype.ext (w.trans (by rw [map_zero, sub_zero]; rfl))⟩) fun c b e => by
    obtain rfl := uq c b b.2 (congrArg Subtype.val e)
    exact ⟨rfl, (mul_eq_zero.1 (by rwa [map_zero, zero_add] at e)).resolve_left fun o => left_ne_zero_of_mul (h ▸ s0) (congrArg Subtype.val o)⟩
  replace r : ∀ (c : Qb p) a b, a.1 = algebraMap _ _ c + t * b.1 → φ a = PowerSeries.C c + PowerSeries.X * φ b := fun c a b e => (congrArg φ (Subtype.ext e)).trans (r c b)
  refine ⟨φ, r, fun x mx => ?_⟩
  have sp : ∀ a : W.A, ∃ (b : Qb p) (a' : W.A), a.1 = algebraMap _ _ b + s * a' ∧ ‖b‖ ≤ 1 ∧ φ₀ a = PowerSeries.C b + PowerSeries.X * φ₀ a' := fun a => by
    obtain ⟨b, a', u, w⟩ := CurveTowers.T.B.layerCount_sp dk s0 a.2
    have e : (a - ⟨s, sA⟩ * ⟨_, u⟩ : W.A).1 = algebraMap _ _ b := sub_eq_of_eq_add w
    exact ⟨b, ⟨_, u⟩, w, by rw [← vc, ← e]; exact ((mA _).1 (Subtype.property _)).2.1, by rw [← (hφ _).1 b e, map_sub, map_mul, φs, sub_add_cancel]⟩
  let G : IntermediateField ℚ_[p] (Qb p) → Subring F := fun K => .closure (insert t (Subtype.val '' {a : W.A | ∀ n, coeff n (φ₀ a) ∈ K}))
  have Gm : Monotone G := fun K K' l => Subring.closure_mono (Set.insert_subset_insert (Set.image_mono fun a o n => l (o n)))
  have GA : ∀ K, G K ≤ secondAuxiliarySubring p W t := fun K => Subring.closure_mono (Set.insert_subset_insert (by rintro _ ⟨a, -, rfl⟩; exact .inl a.2))
  have g2 : ∀ {x y}, (∃ K : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K ∧ x ∈ G K) → (∃ K : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K ∧ y ∈ G K) → ∃ K : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K ∧ x ∈ G K ∧ y ∈ G K := fun ⟨K, _, u⟩ ⟨K', _, w⟩ => ⟨K ⊔ K', inferInstance, Gm le_sup_left u, Gm le_sup_right w⟩
  have g1 : ∀ x ∈ firstAuxiliarySubring W t, ∃ K : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K ∧ x ∈ G K := fun x o => Subring.closure_induction (by
      rintro x (rfl | o)
      exacts [⟨⊥, inferInstance, Subring.subset_closure (.inl rfl)⟩, ⟨_, (hφ ⟨x, o⟩).2.2.1, Subring.subset_closure (.inr ⟨⟨x, o⟩, fun n => subset_adjoin _ _ ⟨n, rfl⟩, rfl⟩)⟩]) ⟨⊥, inferInstance, zero_mem _⟩ ⟨⊥, inferInstance, one_mem _⟩
    (fun _ _ _ _ u w => (g2 u w).imp fun _ => And.imp_right fun o => add_mem o.1 o.2) (fun _ _ u => u.imp fun _ => And.imp_right neg_mem) (fun _ _ _ _ u w => (g2 u w).imp fun _ => And.imp_right fun o => mul_mem o.1 o.2) o
  obtain ⟨K, fd, u, w⟩ := g2 (g1 x mx) (g1 y m)
  have dv := closure_exists_eq_add_mul (G := insert t (Subtype.val '' {a : W.A | ∀ n, coeff n (φ₀ a) ∈ K})) (O := (U.M.intermediateFieldIntegers K).map (algebraMap _ F)) (τ := t) (by
    rintro _ ⟨c, o, rfl⟩
    exact Subring.subset_closure (.inr ⟨⟨_, algebraMap_mem_discRing_of_norm_le_one₂ dk vc o.2⟩, fun n => by rw [(hφ _).1 c rfl, PowerSeries.coeff_C]; split_ifs; exacts [o.1, zero_mem _], rfl⟩)) (by
    rintro x (rfl | ⟨a, o, rfl⟩)
    · exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩
    obtain ⟨b, a', x, b1, q⟩ := sp a
    exact ⟨_, ⟨b, ⟨by simpa [q] using o 0, b1⟩, rfl⟩, _, mul_mem w (Subring.subset_closure (.inr ⟨a', fun n => by simpa [q, coeff_succ_X_mul, PowerSeries.coeff_C] using o (n + 1), rfl⟩)), by rw [x, h, mul_assoc]⟩)
  have : ∀ n (x : secondAuxiliarySubring p W t), x.1 ∈ G K → coeff n (φ x) ∈ U.M.intermediateFieldIntegers K := fun n => n.rec (fun x o => by
      obtain ⟨_, ⟨b, o, rfl⟩, x', u, w⟩ := dv x o
      rw [r b x ⟨x', GA K u⟩ w]; simpa using o) fun n q x o => by
    obtain ⟨_, ⟨b, o, rfl⟩, x', u, w⟩ := dv x o
    rw [r b x ⟨x', GA K u⟩ w]; simpa [coeff_succ_X_mul, PowerSeries.coeff_C] using q _ u
  exact ⟨fun n => (this n _ u).2, K, fd, fun n => (this n _ u).1⟩
set_option maxHeartbeats 400000 in
theorem c2_em (le : L ≤ L') (tL : t ∈ L') (gen : ∀ S : Subfield F, (∀ a ∈ L, a ∈ S) → t ∈ S → ∀ a ∈ L', a ∈ S) (vl : ∀ a ∈ L', ∃ c : Qb p, ‖c‖ = v a) {R : W.A[X]} {n : ℕ} (hR : ∀ i, v (R.coeff i) < 1) (eq : s = t ^ n + R.eval₂ W.A.subtype t)
    {y} (m : y ∈ firstAuxiliarySubring W t) (h : s = t * y) (uq : ∀ b : Qb p, ∀ a ∈ secondAuxiliarySubring p W t, algebraMap _ _ b + t * a = 0 → b = 0) (cp : ∀ a ∈ secondAuxiliarySubring p W t, v a = 1 → ∃ P : W.A[X], P.Monic ∧ P.eval₂ W.A.subtype a = 0 ∧ v (P.coeff 0) = 1) : CurveTowers.T.B.HasIsometricExpansion v L' (firstAuxiliarySubring W t) t := by
  have s0 : s ≠ 0 := fun o => by simpa [o] using abv_sub_algebraMap_eq_one na vc rd 0 (by simp)
  have ⟨_, _, mA, _, fr, sA, φ₀, φs, hφ, ex, _⟩ := dk
  obtain ⟨φ, r, hR0⟩ := exists_powerSeries_expansion_hom dk na vc rd m h uq
  let ι : Qb p →+* secondAuxiliarySubring p W t := (algebraMap _ F).codRestrict _ fun c => Subring.subset_closure (.inr (.inr ⟨c, rfl⟩))
  have lA : W.A ≤ firstAuxiliarySubring W t := fun a o => Subring.subset_closure (.inr o)
  have tA : t ∈ firstAuxiliarySubring W t := Subring.subset_closure (.inl rfl)
  have φc : ∀ c, φ (ι c) = PowerSeries.C c := fun c => (r c _ 0 ((add_zero _).symm.trans (congrArg _ (mul_zero t).symm))).trans (by simp)
  have φt : φ ⟨t, c2_AB tA⟩ = PowerSeries.X := (r 0 _ 1 (by simp)).trans (by simp)
  have sp : ∀ a : W.A, ∃ (b : Qb p) (a' : W.A), a.1 = algebraMap _ _ b + s * a' ∧ ‖b‖ ≤ 1 ∧ φ₀ a = PowerSeries.C b + PowerSeries.X * φ₀ a' := fun a => by
    obtain ⟨b, a', u, w⟩ := CurveTowers.T.B.layerCount_sp dk s0 a.2
    have e : (a - ⟨s, sA⟩ * ⟨_, u⟩ : W.A).1 = algebraMap _ _ b := sub_eq_of_eq_add w
    exact ⟨b, ⟨_, u⟩, w, by rw [← vc, ← e]; exact ((mA _).1 (Subtype.property _)).2.1, by rw [← (hφ _).1 b e, map_sub, map_mul, φs, sub_add_cancel]⟩
  let j := Subring.inclusion (lA.trans (c2_AB (p := p)))
  let ψ : W.A →+* h0R p := (φ.comp j).codRestrict _ fun a => hR0 _ (lA a.2)
  obtain ⟨κ, _, _, ρ, hρ⟩ := c2_rho (p := p)
  have ev : ∀ (P : W.A[X]) (x y : secondAuxiliarySubring p W t), y.1 = P.eval₂ W.A.subtype x.1 → φ y = (P.map ψ).eval₂ (h0R p).subtype (φ x) := fun P x y e => by
    rw [show y = P.eval₂ j x from Subtype.ext (e.trans (hom_eval₂ P j (secondAuxiliarySubring p W t).subtype x).symm), hom_eval₂, eval₂_map]; rfl
  have k1 : ∀ a : W.A, v a < 1 → ρ (ψ a) = 0 := fun a l => (hρ _).2 fun n => by
    obtain ⟨c, a', u, w, q⟩ := c2_sc dk vc a.2
    rw [show (ψ a).1 = φ (ι c * j ⟨a', u⟩) from congrArg φ (Subtype.ext q), map_mul, φc, PowerSeries.coeff_C_mul]
    exact U.M.norm_mul_lt_one_of_lt_one_of_le_one (w.trans_lt l) ((ψ ⟨a', u⟩).2.1 n)
  have k2 : ρ (ψ ⟨s, sA⟩) ≠ 0 := by
    have := ev (Polynomial.X ^ n + R) ⟨t, c2_AB tA⟩ (j ⟨s, sA⟩) (eq.trans (by simp))
    rw [φt, show PowerSeries.X = (h0R p).subtype ⟨_, CurveTowers.T.B.h0_X⟩ from rfl, eval₂_at_apply] at this
    rw [show ψ _ = _ from Subtype.ext this, ← eval_map_apply, Polynomial.map_map, Polynomial.map_add, show R.map (ρ.comp ψ) = 0 from Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (k1 _ (hR i))]
    simpa using fun o => absurd ((hρ _).1 o 1) (by simp)
  have k3 : ∀ n (a : W.A), ‖coeff n (φ₀ a)‖ = 1 → ρ (ψ a) ≠ 0 := fun n => n.strong_induction_on fun n ih a o => by
    obtain ⟨b, a', x, b1, q⟩ := sp a
    rcases b1.eq_or_lt with b2 | b2
    · refine fun o => ((hρ _).1 o 0).ne ?_
      rw [show (ψ a).1 = _ from r b (j a) (⟨y, c2_AB m⟩ * j a') (x.trans (by rw [h, mul_assoc]; rfl))]; simpa using b2
    rcases n with _ | n
    · exact (b2.ne (by simpa [q] using o)).elim
    rw [show a = ⟨_, algebraMap_mem_discRing_of_norm_le_one₂ dk vc b1⟩ + ⟨s, sA⟩ * a' from Subtype.ext x, map_add, map_add, k1 _ ((vc b).trans_lt b2), zero_add, map_mul, map_mul]
    exact mul_ne_zero k2 (ih n n.lt_succ_self a' (by simpa [q, coeff_succ_X_mul, PowerSeries.coeff_C] using o))
  have AL : ∀ a ∈ firstAuxiliarySubring W t, a ∈ L' := fun a o => (Subring.closure_le (t := L'.toSubring)).2 (Set.insert_subset tL fun a o => le ((mA a).1 o).1) o
  refine ⟨AL, fun c o => lA (algebraMap_mem_discRing_of_norm_le_one₂ dk vc o), fun a o => ?_, tA, φ.comp (Subring.inclusion c2_AB), φt, fun a => ⟨fun c e => (congrArg φ (Subtype.ext e)).trans (φc c), ?_, CurveTowers.T.B.h0_adj (hR0 _ a.2)⟩⟩
  · obtain ⟨x, u, b, w, rfl⟩ := Subfield.mem_closure_iff.1 (gen (.closure (insert t W.A)) (fun a o => (fr a o).1.elim fun b u => mul_div_cancel_right₀ a u.2.1 ▸ div_mem (Subfield.subset_closure (.inr u.2.2)) (Subfield.subset_closure (.inr u.1)))
      (Subfield.subset_closure (.inl rfl)) a o)
    exact (eq_or_ne b 0).elim (fun o => ⟨1, one_mem _, one_ne_zero, by simp [o]⟩) fun o => ⟨b, w, o, by rwa [div_mul_cancel₀ _ o]⟩
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  obtain ⟨c, hc⟩ := vl a (AL a a.2)
  have c0 : 0 < ‖c‖ := hc ▸ v.pos (Subtype.coe_ne_coe.2 a0)
  obtain ⟨P, P1, P2, P3⟩ := cp _ (ι c⁻¹ * Subring.inclusion c2_AB a).2 ((map_mul ..).trans (by rw [show v (ι c⁻¹) = _ from vc c⁻¹, norm_inv, hc]; exact inv_mul_cancel₀ (hc ▸ c0).ne'))
  have rt := (ev P (ι c⁻¹ * Subring.inclusion c2_AB a) 0 P2.symm).symm
  rw [map_zero, map_mul, φc] at rt
  exact (c2_gr hρ (P1.map ψ) ((congrArg ρ (Polynomial.coeff_map ψ 0)).trans_ne ((hφ _).2.1.1.elim fun n o => k3 n _ (o.trans P3))) (hR0 _ a.2) c0 rt).imp (Set.mem_of_eq_of_mem hc.symm) (Set.mem_of_eq_of_mem hc.symm)
end ProPGrothendieck.CurveTowers.W
