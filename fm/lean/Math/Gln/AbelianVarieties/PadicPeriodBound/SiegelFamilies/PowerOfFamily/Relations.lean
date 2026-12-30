import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.PowerOfFamily.ShapeAndBase
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelInvertible

open Complex Matrix Function
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.A
variable {K₀ K₁ : IntermediateField ℚ ℂ} {r n g l : ℕ} {Φ : Raw K₀ n g} {d : MP (Fin (r * n)) (IntegersAwayFrom₂ K₁ Φ.b)} {c : Fin r → IntegersAwayFrom₂ K₁ Φ.b}

theorem regroup {J J' : Type} [Fintype J] [Fintype J'] (u : J → Φ.Reg) (π : J → J') :
    ∃ v : J' → Φ.Reg, ∀ y (G : J' → ℂ), ∑ p, (v p).1 y * G p = ∑ q, (u q).1 y * G (π q) := by
  classical
  refine ⟨fun p => ∑ q with π q = p, u q, fun y G => ?_⟩
  rw [← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2]

section
variable {F : Fin r → (Fin g → ℂ) → ℂ} (hF : ∀ a z, AnalyticAt ℂ (F a) z)
include hF
theorem partialDeriv_blockProduct (a k) : pd (fp (a, k)) (BlockProductFunction fp F) = BlockProductFunction fp (update F a (pd k (F a))) :=
  funext fun _ => partialDeriv_blockProduct_of_differentiableAt fp (fun b => (hF b _).differentiableAt) a k
theorem analyticAt_update_partialDeriv (a k b z) : AnalyticAt ℂ (update F a (pd k (F a)) b) z := by
  by_cases h : b = a
  · rw [h, update_self]; exact partialDeriv_analyticAt (hF a z) k
  · rw [update_of_ne h]; exact hF b z
theorem partialDeriv_partialDeriv_blockProduct (a k k') : pd (fp (a, k)) (pd (fp (a, k')) (BlockProductFunction fp F)) = BlockProductFunction fp (update F a (pd k (pd k' (F a)))) := by
  rw [partialDeriv_blockProduct hF, partialDeriv_blockProduct (analyticAt_update_partialDeriv hF a k'), update_idem, update_self]
theorem blockProduct_mul_mixed_partialDeriv {a b} (h : a ≠ b) (k k' z) : BlockProductFunction fp F z * pd (fp (a, k)) (pd (fp (b, k')) (BlockProductFunction fp F)) z =
    pd (fp (a, k)) (BlockProductFunction fp F) z * pd (fp (b, k')) (BlockProductFunction fp F) z := by
  rw [partialDeriv_blockProduct hF, partialDeriv_blockProduct hF, partialDeriv_blockProduct (analyticAt_update_partialDeriv hF b k')]
  simp only [BlockProductFunction, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  by_cases q : s = a
  · subst q; simp [update_of_ne h, mul_comm]
  · simp [update_of_ne q]
end
theorem blockProduct_eq_mul_prod_erase (F : Fin r → (Fin g → ℂ) → ℂ) (a z) : BlockProductFunction fp F z = F a (sl fp a z) * ∏ b ∈ Finset.univ.erase a, F b (sl fp b z) := by
  rw [← blockProduct_update, update_eq_self]
theorem th_up (i : Fin r → Φ.ι) (a p τ z) : (pw Φ d c).θ (update i a p) τ z =
    Φ.θ p (sl fp a τ) (sl fp a z) * ∏ b ∈ Finset.univ.erase a, Φ.θ (i b) (sl fp b τ) (sl fp b z) := by
  refine (blockProduct_eq_mul_prod_erase _ a z).trans ?_
  rw [update_self]
  exact congrArg _ (Finset.prod_congr rfl fun b hb => by rw [update_of_ne (Finset.ne_of_mem_erase hb)])

variable {L : Fin r → Φ.Reg → (pw Φ d c).Reg} (hL : ∀ a f, ∀ τ ∈ (pw Φ d c).T, (L a f).1 τ = f.1 (sl fp a τ))
include hL
theorem prod_L (f : Fin r → Φ.Reg) {τ} (q : τ ∈ (pw Φ d c).T) : (∏ a, L a (f a)).1 τ = ∏ a, (f a).1 (sl fp a τ) := by
  rw [SubmonoidClass.coe_finset_prod, Finset.prod_apply]
  exact Finset.prod_congr rfl fun a _ => hL _ _ _ q

theorem relations_familyPower (H : Φ.Fam l) : Rel (pw Φ d c) (pw Φ d c).Reg := by
  obtain ⟨u, v, z⟩ := H.zero
  choose n1 n2 using H.null
  choose a1 a2 using H.add
  refine ⟨⟨fun i => (∏ a, L a (u (i a)) : (pw Φ d c).Reg), fun i => (∏ a, L a (v (i a)) : (pw Φ d c).Reg), fun τ q => ?_⟩,
    fun i => ⟨fun p => (∏ a, L a (n1 (i a) (p a)) : (pw Φ d c).Reg), fun τ q x => ?_⟩, fun i j => ?_⟩
  · simp only [prod_L hL _ q, ← Finset.prod_mul_distrib]
    exact ⟨fun i => show ∏ a, Φ.θ (i a) (sl fp a τ) 0 = _ from Finset.prod_congr rfl fun a _ => (z _ (q.1 a)).1 (i a),
      (Fintype.prod_sum fun a s => (v s).1 (sl fp a τ) * (u s).1 (sl fp a τ)).symm.trans (Finset.prod_eq_one fun a _ => (z _ (q.1 a)).2)⟩
  · simp only [prod_L hL _ q]
    refine (Finset.prod_pow ..).symm.trans ((Finset.prod_congr rfl fun a _ => n2 _ _ (q.1 a) _).trans ?_)
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.prod_mul_distrib
  · obtain ⟨w, k⟩ := regroup (Φ := pw Φ d c) (J' := (Fin r → Φ.ι) × (Fin r → Φ.ι) × (Fin r → Φ.ι) × (Fin r → Φ.ι))
      (fun p : Fin r → Φ.ι × Φ.ι × Φ.ι × Φ.ι => ∏ a, L a (a1 (i a) (j a) (p a)))
      fun p => (fun a => (p a).1, fun a => (p a).2.1, fun a => (p a).2.2.1, fun a => (p a).2.2.2)
    refine ⟨w, fun τ q x y => Eq.trans ?_ (k τ _).symm⟩
    simp only [prod_L hL _ q]
    refine Finset.prod_mul_distrib.symm.trans ((Finset.prod_congr rfl fun a _ => a2 _ _ _ (q.1 a) (sl fp a x) (sl fp a y)).trans ?_)
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib]
    rfl

theorem isFamily_familyPower (H : Φ.Fam l) (B : Bas (pw Φ d c) l) (hK : Kl (pw Φ d c)) (hA : Ap (pw Φ d c) l) : (pw Φ d c).Fam l := by
  obtain ⟨r1, r2, r3⟩ := relations_familyPower hL H
  have an : ∀ τ ∈ (pw Φ d c).T, ∀ (i : Fin r → Φ.ι) a z, AnalyticAt ℂ (Φ.θ (i a) (sl fp a τ)) z := fun τ q i a z =>
    (H.an.2.2 (i a) (_, z) ⟨q.1 a, trivial⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have th : ∀ i τ, (pw Φ d c).θ i τ = BlockProductFunction fp fun a => Φ.θ (i a) (sl fp a τ) := fun _ _ => rfl
  have two : ∀ a (i j : Fin r → Φ.ι) (u : Φ.ι × Φ.ι → Φ.Reg), ∃ v : (pw Φ d c).ι × (pw Φ d c).ι → (pw Φ d c).Reg, ∀ τ ∈ (pw Φ d c).T, ∀ z,
      ∑ p, (v p).1 τ * ((pw Φ d c).θ p.1 τ z * (pw Φ d c).θ p.2 τ z) =
      (∑ p, (u p).1 (sl fp a τ) * (Φ.θ p.1 (sl fp a τ) (sl fp a z) * Φ.θ p.2 (sl fp a τ) (sl fp a z))) *
        ((∏ b ∈ Finset.univ.erase a, Φ.θ (i b) (sl fp b τ) (sl fp b z)) * ∏ b ∈ Finset.univ.erase a, Φ.θ (j b) (sl fp b τ) (sl fp b z)) :=
    fun a i j u => by
      obtain ⟨v, k⟩ := regroup (Φ := pw Φ d c) (J' := (pw Φ d c).ι × (pw Φ d c).ι) (fun p => L a (u p)) fun p => (update i a p.1, update j a p.2)
      refine ⟨v, fun τ q z => (k τ _).trans ?_⟩
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by rw [th_up, th_up, hL _ _ _ q]; ring
  have sc : ∀ τ ξ a, sl fp a ((pw Φ d c).sec τ ξ) = Φ.sec (sl fp a τ) (sl fp a ξ) := sl_sec
  refine ⟨H.b_dvd, ⟨B.dom.1, B.dom.2.1, fun y q => q.2⟩, B.chart, B.an, B.etale, hK, r1, r2, r3, fun k i j => ?_, fun k k' i => ?_,
    fun ν => ?_, fun ν i => ?_, hA⟩
  · obtain ⟨⟨a, k⟩, rfl⟩ := fp.surjective k
    obtain ⟨u, e⟩ := H.wr k (i a) (j a)
    refine (two a i j u).imp fun v z τ q x => ?_
    rw [z τ q, ← e _ (q.1 a), th, th, partialDeriv_blockProduct (an τ q i), partialDeriv_blockProduct (an τ q j), blockProduct_update, blockProduct_update, blockProduct_eq_mul_prod_erase _ a, blockProduct_eq_mul_prod_erase _ a]
    ring
  · obtain ⟨⟨a, k⟩, rfl⟩ := fp.surjective k
    obtain ⟨⟨b, k'⟩, rfl⟩ := fp.surjective k'
    by_cases h : a = b
    · subst h
      obtain ⟨u, e⟩ := H.hs k k' (i a)
      refine (two a i i u).imp fun v z τ q x => ?_
      rw [z τ q, ← e _ (q.1 a), th, partialDeriv_partialDeriv_blockProduct (an τ q i), partialDeriv_blockProduct (an τ q i), partialDeriv_blockProduct (an τ q i), blockProduct_update, blockProduct_update, blockProduct_update, blockProduct_eq_mul_prod_erase _ a]
      ring
    · exact ⟨0, fun τ q x => by rw [th, blockProduct_mul_mixed_partialDeriv (an τ q i) h]; simp⟩
  · obtain ⟨⟨a, ν⟩, rfl⟩ := fp.surjective ν
    obtain ⟨u, e⟩ := H.conn ν
    refine ⟨bk (ix r g) (ix r g) fun b => if a = b then u.map (L a) else 0, fun τ q i j => ?_⟩
    obtain ⟨⟨b, i⟩, rfl⟩ := (ix r g).surjective i
    obtain ⟨⟨b', j⟩, rfl⟩ := (ix r g).surjective j
    simp only [period_familyPower, sum_sl (ix r g), blockDiagonalMatrix_apply_equiv, sc]
    rw [Finset.sum_eq_single b (fun s _ t => by simp [t.symm]) (by simp)]
    by_cases h : b = b'
    · have k := H.chart.2 _ (q.1 b)
      simp only [if_pos h, if_true]
      rw [partialDeriv_comp_blockSlice fp (f := fun ξ => Φ.per (Φ.sec (sl fp b τ) ξ) i j) (b := b) (z := 0)
        ((H.an.2.1 i j _ (q.1 b)).comp_of_eq k.1 k.2.1).differentiableAt]
      split_ifs with t
      · subst t
        simp only [map_apply, hL _ _ _ q]
        exact e _ (q.1 a) i j
      · simp
    · simp [h, partialDerivAt]
  · obtain ⟨⟨a, ν⟩, rfl⟩ := fp.surjective ν
    obtain ⟨α, u, e⟩ := H.heat ν (i a)
    obtain ⟨v, k⟩ := regroup (Φ := pw Φ d c) (fun s => L a (α s)) fun s => (fp (a, s.1), fp (a, s.2))
    refine ⟨v, L a u, fun τ q x => ?_⟩
    have p : (fun ξ => (pw Φ d c).Ψ i x ((pw Φ d c).sec τ ξ) 0) = BlockProductFunction fp fun b ξ => Φ.Ψ (i b) (sl (ix r g) b x) (Φ.sec (sl fp b τ) ξ) 0 :=
      funext fun ξ => by simp only [psi_familyPower, sc]; rfl
    have z : ∀ m b, sl (fp (r := r) (n := m)) b (0 : Fin _ → ℂ) = 0 := fun _ _ => rfl
    rw [k, p, partialDeriv_blockProduct_of_differentiableAt fp fun b => ((analyticOnNhd_flatTheta_prod H (i b) _ (_, 0) ⟨q.1 b, trivial⟩).comp_of_eq ((H.chart.2 _ (q.1 b)).1.prod analyticAt_const)
      (congrArg (·, _) (H.chart.2 _ (q.1 b)).2.1)).differentiableAt, psi_familyPower]
    simp only [partialDeriv_partialDeriv_blockProduct fun b w => analyticOnNhd_flatTheta_univ H (i b) _ (q.1 b) w trivial, blockProduct_update, hL _ _ _ q]
    rw [blockProduct_eq_mul_prod_erase _ a]
    simp only [z, (H.chart.2 _ (q.1 _)).2.1, e _ (q.1 a), add_mul, Finset.sum_mul, mul_assoc]

end MumfordTateTateForms.LG.LevelRing.A
