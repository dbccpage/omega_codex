import Gln.Functoriality.Statements.Statements.Cuspidality.BasedRings
import Gln.Functoriality.Statements.Statements.Cuspidality.FamilyStatements
import Gln.Functoriality.Statements.AutomorphicForms.TensorCuspidality.SymmetricPowerDecomposition
section
open scoped Classical
namespace TransferCuspidality.BasedRingIcosahedralPartner
variable {R : Type} [CommRing R] (B : Based R)
theorem ip_add_left₃ (x y z : R) : B.ip (x + y) z = B.ip x z + B.ip y z := by
  rw [map_add, AddMonoidHom.add_apply]
theorem ip_add_right₃ (x y z : R) : B.ip x (y + z) = B.ip x y + B.ip x z := map_add _ _ _
theorem notSum (hL : B.Lem) {x y : R} (hx : x ∈ B.C) (hy : y ∈ B.C) : x + y ∉ B.C := by
  intro h
  have h1 : B.ip (x + y) (x + y) = 1 := by rw [B.orth _ h _ h, if_pos rfl]
  rw [ip_add_left₃, ip_add_right₃, ip_add_right₃, B.orth x hx x hx, B.orth y hy y hy, if_pos rfl, if_pos rfl] at h1
  have h2 := hL.nonneg x (hL.ofC x hx) y (hL.ofC y hy)
  have h3 := hL.nonneg y (hL.ofC y hy) x (hL.ofC x hx)
  omega
theorem main (hL : B.Lem) {π ω p A' : R} {S S' : ℕ → R} (hT : B.Tow π ω S) (hTL : B.SymmetricTowerIdentities ω S)
    (hT' : B.Tow p ω S') (hTL' : B.SymmetricTowerIdentities ω S') (h2 : S 2 ∈ B.C) (h3 : S 3 ∈ B.C) (h4 : S 4 ∈ B.C)
    (h5C : S 5 ∈ B.C) (hA' : A' ∈ B.C) (hpA : p * B.θ p = 1 + A') (hpπ : p * π ∈ B.C)
    (h5 : S 5 = ω ^ 2 * (A' * π)) (h6 : S 6 = ω ^ 2 * (p * π) + ω ^ 3 * A') :
    S' 3 = S 3 ∧ (∀ k < 6, S' k ∈ B.C) ∧ S' 6 ∉ B.C ∧ ¬ ∃ c, B.Char c ∧ p = c * π := by
  obtain ⟨hπ, hωC, hrπ, hrω, hθπ, hS0, hS1, hrec, hpos⟩ := hT
  obtain ⟨hp, -, hrp, -, hθp, hS0', hS1', hrec', hpos'⟩ := hT'
  have hω : B.Char ω := ⟨hωC, hrω⟩
  obtain ⟨hωu, hu, hωCm, -, hωpow, -⟩ := hL.chr ω hω
  set u := B.θ ω with hu_def
  have hθu : B.θ u = ω := hL.θθ ω
  have huC := (hL.chr u hu).2.2.1
  have hu2C := (hL.chr _ ((hL.chr u hu).2.2.2.2.1 2)).2.2.1
  have hω2C := (hL.chr _ (hωpow 2)).2.2.1
  have hru : B.rk u = 1 := (hL.rkθ ω).trans hrω
  have hθπ' : B.θ π = u * π := by linear_combination u * hθπ - B.θ π * hωu
  have hθp' : B.θ p = u * p := by linear_combination u * hθp - B.θ p * hωu
  have hpp : π * π = S 2 + ω := by
    have e : π * S 1 = S 2 + ω * S 0 := hrec 0
    rwa [hS1, hS0, mul_one] at e
  have hr1 : π * S 2 = S 3 + ω * π := by
    have e : π * S 2 = S 3 + ω * S 1 := hrec 1
    rwa [hS1] at e
  have hr2 : π * S 3 = S 4 + ω * S 2 := hrec 2
  have hr3 : π * S 4 = S 5 + ω * S 3 := hrec 3
  have hr4 : π * S 5 = S 6 + ω * S 4 := hrec 4
  have hq1 : p * p = S' 2 + ω := by
    have e : p * S' 1 = S' 2 + ω * S' 0 := hrec' 0
    rwa [hS1', hS0', mul_one] at e
  have hq2 : p * S' 2 = S' 3 + ω * p := by
    have e : p * S' 2 = S' 3 + ω * S' 1 := hrec' 1
    rwa [hS1'] at e
  have hq3 : p * S' 3 = S' 4 + ω * S' 2 := hrec' 2
  have hq4 : p * S' 4 = S' 5 + ω * S' 3 := hrec' 3
  have hq5 : p * S' 5 = S' 6 + ω * S' 4 := hrec' 4
  have hS2' : S' 2 = ω * A' := by
    have e := hpA
    rw [hθp'] at e
    linear_combination -hq1 + ω * e - p * p * hωu
  have hθA : B.θ (u * S 2) = u * S 2 := by
    have e1 : π * B.θ π = 1 + u * S 2 := by rw [hθπ']; linear_combination u * hpp + hωu
    have e2 := congrArg B.θ e1
    rw [map_mul, hL.θθ, map_add, map_one, mul_comm (B.θ π) π, e1] at e2
    exact (add_left_cancel e2).symm
  have hθA' : B.θ A' = A' := by
    have e2 := congrArg B.θ hpA
    rw [map_mul, hL.θθ, map_add, map_one, mul_comm (B.θ p) p, hpA] at e2
    exact (add_left_cancel e2).symm
  have hAC : u * S 2 ∈ B.C := huC _ h2
  have hWC : u * (p * π) ∈ B.C := huC _ hpπ
  have hVC : u ^ 2 * S 4 ∈ B.C := hu2C _ h4
  have hcC : π * A' ∈ B.C := by
    have e : π * A' = u ^ 2 * S 5 := by rw [h5]; linear_combination (-(π * A') * (ω * u + 1)) * hωu
    rw [e]
    exact hu2C _ h5C
  have hE : ω ^ 2 * A' * S 2 = ω ^ 2 * (p * π) + ω * S 4 := by
    linear_combination hr4 - π * h5 + h6 - ω ^ 2 * A' * hpp
  have hAA : u * S 2 * A' = u * (p * π) + u ^ 2 * S 4 := by
    linear_combination u ^ 3 * hE + (u ^ 2 * S 4 - (1 + ω * u) * (u * A' * S 2 - u * (p * π))) * hωu
  have hrkA' : B.rk A' = 3 := by
    have e := congrArg B.rk hpA
    rw [map_mul, map_add, map_one, hL.rkθ, hrp] at e
    linarith
  have hrkS2 : B.rk (S 2) = 3 := by
    have e := hTL.rank 2
    push_cast at e
    omega
  have hip1 : 1 ≤ B.ip (p * (u * S 2)) (π * A') := by
    have e1 : B.ip (p * (u * S 2)) (π * A') = B.ip (u * S 2) (u * (p * π) * A') := by
      rw [mul_comm p, B.adj, hθp']
      congr 1
      ring
    have e2 : B.ip (u * S 2) (u * (p * π) * A') = B.ip (u * (p * π)) (u * S 2 * A') := by
      rw [hL.symm (u * S 2), B.adj (u * (p * π)) A' (u * S 2), hθA']
    rw [e1, e2, hAA, ip_add_right₃, B.orth _ hWC _ hWC, if_pos rfl]
    have := hL.nonneg _ (hL.ofC _ hWC) _ (hL.ofC _ hVC)
    omega
  have hPA : p * (u * S 2) = π * A' := by
    have k := hL.rkLe _ hcC _ (hL.posMul _ (hL.ofC _ hp) _ (hL.ofC _ hAC)) (by rw [hL.symm]; omega)
    exact k.2 (by simp [map_mul, hrp, hru, hrkS2, hrπ, hrkA'])
  have hE3 : u ^ 2 * p * S 3 = u ^ 2 * S 4 + A' := by
    linear_combination (-u ^ 2 * p) * hr1 + (u * π) * hPA + (u * A') * hpp + hAA - (u * p * π - A') * hωu
  have hE3' : p * S 3 = S 4 + ω ^ 2 * A' := by
    linear_combination ω ^ 2 * hE3 - (p * S 3 - S 4) * (ω * u + 1) * hωu
  have hip2 : 1 ≤ B.ip (S 3) (ω * p * A') := by
    have e : B.ip (S 3 * (u ^ 2 * p)) A' = B.ip (S 3) (ω * p * A') := by
      rw [B.adj, map_mul B.θ (u ^ 2) p, map_pow B.θ u 2, hθp', hθu]
      congr 1
      linear_combination (ω * p * A') * hωu
    have e' : S 3 * (u ^ 2 * p) = u ^ 2 * S 4 + A' := by linear_combination hE3
    rw [← e, e', ip_add_left₃, B.orth A' hA' A' hA', if_pos rfl]
    have := hL.nonneg _ (hL.ofC _ hVC) _ (hL.ofC _ hA')
    omega
  have hrS3 : B.rk (S 3) = 4 := by
    have e := hTL.rank 3
    push_cast at e
    omega
  have hrS3' : B.rk (S' 3) = 4 := by
    have e := hTL'.rank 3
    push_cast at e
    omega
  have hωp : ω * p ∈ B.C := hωCm _ hp
  have hne : S 3 ≠ ω * p := by
    intro h
    have e := congrArg B.rk h
    rw [map_mul, hrS3, hrω, hrp] at e
    norm_num at e
  have hS3' : S' 3 = S 3 := by
    have e : ω * p * A' = S' 3 + ω * p := by rw [← hq2, hS2']; ring
    rw [e, ip_add_right₃, B.orth _ h3 _ hωp, if_neg hne] at hip2
    exact (hL.rkLe _ h3 _ (hpos' 3) (by omega)).2 (by rw [hrS3, hrS3'])
  have hS4' : S' 4 = S 4 := by
    rw [hS3', hS2'] at hq3
    linear_combination -hq3 + hE3'
  have hS5' : S' 5 = S 5 := by
    rw [hS4', hS3'] at hq4
    linear_combination -hq4 - p * hr2 + π * hE3' + hr3 - ω ^ 2 * hPA + (ω * p * S 2) * hωu
  have hq1' : p * p = ω * A' + ω := by rw [hq1, hS2']
  have hS6' : S' 6 = ω ^ 2 * (p * π) + ω ^ 2 * S 2 := by
    rw [hS5', hS4'] at hq5
    linear_combination -hq5 + p * h5 - ω ^ 2 * p * hPA + ω ^ 2 * u * S 2 * hq1' + ω ^ 3 * hAA +
      (ω * S 4 * (ω * u + 1) + ω ^ 2 * S 2 + ω ^ 2 * (p * π)) * hωu
  refine ⟨hS3', ?_, ?_, ?_⟩
  · intro k hk
    interval_cases k
    · rw [hS0']; exact B.one
    · rw [hS1']; exact hp
    · rw [hS2']; exact hωCm _ hA'
    · rw [hS3']; exact h3
    · rw [hS4']; exact h4
    · rw [hS5']; exact h5C
  · rw [hS6']
    exact notSum B hL (hω2C _ hpπ) (hω2C _ h2)
  · rintro ⟨c, hc, rfl⟩
    have e : c * π * π = c * S 2 + c * ω := by rw [mul_assoc, hpp]; ring
    rw [e] at hpπ
    have hcC := (hL.chr c hc).2.2.1
    exact notSum B hL (hcC _ h2) (hcC _ hωC) hpπ
end TransferCuspidality.BasedRingIcosahedralPartner
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.IcosahedralPartner
theorem topSix {m : ℕ∞} (h5 : ((5 : ℕ) : ℕ∞) < m) (h6 : ¬ ((6 : ℕ) : ℕ∞) < m) : m = 6 := by
  have ht : m ≠ ⊤ := by
    rintro rfl
    exact h6 (ENat.natCast_lt_top 6)
  lift m to ℕ using ht
  norm_cast at h5 h6
  have : m = 6 := by omega
  rw [this]
  rfl
theorem pairOf {F : Type} [Field F] [NumberField F] {α β : Pl F → ℂ} (b : Fam F)
    (hbv : ∀ v, (b v).card = 2 ∧ (b v).prod = α v * β v) :
    ∃ α' β' : Pl F → ℂ, b = two α' β' ∧ α' * β' = α * β := by
  have hex : ∀ v, ∃ x y, b v = {x, y} ∧ x * y = α v * β v := by
    intro v
    obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 (hbv v).1
    refine ⟨x, y, hxy, ?_⟩
    have e := (hbv v).2
    rw [hxy] at e
    simpa using e
  choose α' β' hab hprod using hex
  exact ⟨α', β', funext hab, funext hprod⟩
end TransferCuspidality.IcosahedralPartner
namespace TransferCuspidality
theorem icoPair : CuspidalityInputs → AdmissibleTransfers → MOD → BasedRingDictionaryHolds → BasedRingBasicLemmas → TowerClebschGordanLaws → Core → SymM → SymDec → IcoPair := by
  intro kit trf mod dict k0 k1 _core hsm hsd F _ _ adm f α β hpar hico
  have TR : TransfersOverField F := trf.1 F adm
  obtain ⟨R, _, ⟨M⟩⟩ := mod F TR
  have D : BasedRingDictionary M := dict F TR R M
  have K : DecompositionFacts F := kit.dec F
  have hL : M.B.Lem := k0 R M.B
  have hC : IsCuspidalFamily (two α β) := ⟨f, hpar⟩
  obtain ⟨hw, ht, tow⟩ := D.tow α β hC
  have hTL := k1 R M.B hL _ _ _ tow
  have tena := kit.tena F TR
  have hs : ∀ k, IsTemperedAutomorphic (sym α β k) := fun k => tena.2.2.2.2.2 α β k hC
  obtain ⟨b, hb, hbv, hcad, hct, h5, h6⟩ := (hsd F adm f α β hpar).2.2 hico
  obtain ⟨α', β', rfl, hpr⟩ := IcosahedralPartner.pairOf b hbv
  have hC' : IsCuspidalFamily (two α' β') := hb
  obtain ⟨f', hpar'⟩ := hb
  obtain ⟨-, ht', tow'⟩ := D.tow α' β' hC'
  rw [hpr] at tow'
  have hTL' := k1 R M.B hL _ _ _ tow'
  have hs' : ∀ k, IsTemperedAutomorphic (sym α' β' k) := fun k => tena.2.2.2.2.2 α' β' k hC'
  obtain ⟨tad, hadj⟩ := D.adj _ hC' ht'.2
  have hA' : M.g (ad (two α' β')) ∈ M.B.C := (D.cusp _ tad).2 hcad
  have tpt := (tena.2.1 _ _ ht' ht).1
  have hpπ : M.g (two α' β') * M.g (two α β) ∈ M.B.C := by
    rw [← M.mul _ _ ht' ht]
    exact (D.cusp _ tpt).2 hct
  have hw2 := SymPowerDecompositions.cpow K hw 2
  have hw3 := SymPowerDecompositions.cpow K hw 3
  have tat := (tena.2.1 _ _ tad ht).1
  have g5 : M.g (sym α β 5) = M.g (sing (α * β)) ^ 2 * (M.g (ad (two α' β')) * M.g (two α β)) := by
    rw [(M.inj _ _ (hs 5) (SymPowerDecompositions.isTemperedAutomorphic_twist D hw2 tat)).2 h5, SymPowerDecompositions.class_twistSatakeFamily_eq_mul D hw2 tat, M.mul _ _ tad ht, D.chrP _ 2 hw]
  have g6 : M.g (sym α β 6) = M.g (sing (α * β)) ^ 2 * (M.g (two α' β') * M.g (two α β)) +
      M.g (sing (α * β)) ^ 3 * M.g (ad (two α' β')) := by
    have tz := SymPowerDecompositions.isTemperedAutomorphic_twist D hw2 tpt
    have ty := SymPowerDecompositions.isTemperedAutomorphic_twist D hw3 tad
    rw [(M.inj _ _ (hs 6) (SymPowerDecompositions.temperedAutomorphic_add K (kit.l0 F) tz ty)).2 h6, M.add _ _ tz ty, SymPowerDecompositions.class_twistSatakeFamily_eq_mul D hw2 tpt,
      SymPowerDecompositions.class_twistSatakeFamily_eq_mul D hw3 tad, M.mul _ _ ht' ht, D.chrP _ 2 hw, D.chrP _ 3 hw]
  obtain ⟨m, hm, -, -, -, -, -, hI, -⟩ := hsm F adm f α β hpar
  have hm6 := hI.1 hico
  subst hm6
  have hSC : ∀ k : ℕ, k < 6 → M.g (sym α β k) ∈ M.B.C := fun k hk =>
    (D.cusp _ (hs k)).2 ((hm k).2 (by exact_mod_cast hk))
  obtain ⟨hS3, hlt, hn6, hntw⟩ := BasedRingIcosahedralPartner.main M.B hL tow hTL tow' hTL' (hSC 2 (by norm_num))
    (hSC 3 (by norm_num)) (hSC 4 (by norm_num)) (hSC 5 (by norm_num)) hA' hadj hpπ g5 g6
  refine ⟨α', β', hC', ?_, hpr, (M.inj _ _ (hs' 3) (hs 3)).1 hS3, ?_, h5⟩
  · obtain ⟨m', hm', -, -, -, -, -, hI', -⟩ := hsm F adm f' α' β' hpar'
    refine hI'.2 (IcosahedralPartner.topSix ((hm' 5).1 ((D.cusp _ (hs' 5)).1 (hlt 5 (by norm_num)))) ?_)
    exact fun h => hn6 ((D.cusp _ (hs' 6)).2 ((hm' 6).2 h))
  · rintro ⟨c, hc, hiso⟩
    apply hntw
    refine ⟨M.g (sing c), (D.chr _).2 ⟨c, hc, rfl⟩, ?_⟩
    rw [← SymPowerDecompositions.class_twistSatakeFamily_eq_mul D hc ht]
    exact (M.inj _ _ ht' (SymPowerDecompositions.isTemperedAutomorphic_twist D hc ht)).2 hiso
end TransferCuspidality
end
end
