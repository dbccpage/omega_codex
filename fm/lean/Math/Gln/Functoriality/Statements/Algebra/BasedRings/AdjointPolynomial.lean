import Gln.Functoriality.Statements.Statements.Cuspidality.BasedRings
import Gln.Functoriality.Statements.Statements.Cuspidality.FamilyStatements
section
open scoped Classical
namespace TransferCuspidality.BasedRingAdjointPolynomial
variable {R : Type} [CommRing R] {B : Based R}

theorem o_self {x : R} (hx : x ∈ B.C) : B.ip x x = 1 := by rw [B.orth x hx x hx, if_pos rfl]
theorem o_ne {x y : R} (hx : x ∈ B.C) (hy : y ∈ B.C) (h : x ≠ y) : B.ip x y = 0 := by
  rw [B.orth x hx y hy, if_neg h]
theorem ne_rk {x y : R} (h : B.rk x ≠ B.rk y) : x ≠ y := fun e => h (e ▸ rfl)

theorem split2 (L : B.Lem) {x c d : R} (hx : x ∈ B.Pos) (hc : c ∈ B.C) (hd : d ∈ B.C) (hcd : c ≠ d)
    (i1 : B.ip c x = 1) (i2 : B.ip d x = 1) (hr : B.rk x = B.rk c + B.rk d) : x = c + d := by
  have h1 : x - c ∈ B.Pos := (L.occ c hc x hx).1 (by omega)
  have h2 : x - c - d ∈ B.Pos := (L.occ d hd _ h1).1 (by rw [map_sub, o_ne hd hc hcd.symm]; omega)
  have h3 := (L.rk0 _ h2).2.1 (by rw [map_sub, map_sub]; omega)
  linear_combination h3

theorem split3 (L : B.Lem) {x c d e : R} (hx : x ∈ B.Pos) (hc : c ∈ B.C) (hd : d ∈ B.C) (he : e ∈ B.C)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (i1 : B.ip c x = 1) (i2 : B.ip d x = 1) (i3 : B.ip e x = 1) (hr : B.rk x = B.rk c + B.rk d + B.rk e) :
    x = c + d + e := by
  have h1 : x - c ∈ B.Pos := (L.occ c hc x hx).1 (by omega)
  have h2 : x - c - d ∈ B.Pos := (L.occ d hd _ h1).1 (by rw [map_sub, o_ne hd hc hcd.symm]; omega)
  have h3 : x - c - d - e ∈ B.Pos := (L.occ e he _ h2).1
    (by rw [map_sub, map_sub, o_ne he hc hce.symm, o_ne he hd hde.symm]; omega)
  have h4 := (L.rk0 _ h3).2.1 (by rw [map_sub, map_sub, map_sub]; omega)
  linear_combination h4

section
variable (L : B.Lem) {π ω : R} {S : ℕ → R} (T : B.Tow π ω S) (TL : B.SymmetricTowerIdentities ω S)
include L T TL

theorem facts : B.θ ω * ω = 1 ∧ B.Char (B.θ ω) ∧ B.Char ω ∧ S 2 * S 2 = S 4 + ω * S 2 + ω ^ 2 ∧
    S 4 * S 2 = S 6 + ω * S 4 + ω ^ 2 * S 2 ∧ B.θ (S 2) * ω ^ 2 = S 2 ∧ π * π = S 2 + ω := by
  obtain ⟨hπ, hω, rπ, rω, hθπ, s0, s1, rec, pos⟩ := T
  have hc : B.Char ω := ⟨hω, rω⟩
  obtain ⟨c1, c2, -⟩ := L.chr ω hc
  refine ⟨by rw [mul_comm]; exact c1, c2, hc, ?_, ?_, TL.du 2, ?_⟩
  · have := TL.cg 2 2 le_rfl
    simp [Finset.sum_range_succ, s0] at this
    linear_combination this
  · have := TL.cg 4 2 (by norm_num)
    simp [Finset.sum_range_succ] at this
    linear_combination this
  · have := rec 0
    simp [s0, s1] at this
    linear_combination this

theorem basic {A : R} (hA : A = B.θ ω * S 2) :
    B.θ A = A ∧ B.ip 1 A = 0 ∧ A * A = 1 + A + B.θ ω ^ 2 * S 4 ∧
    A * (B.θ ω ^ 2 * S 4) = A + B.θ ω ^ 2 * S 4 + B.θ ω ^ 3 * S 6 ∧ π * B.θ π = 1 + A ∧ B.rk A = 3 ∧
    (S 2 ∈ B.C → A ∈ B.C) := by
  obtain ⟨huw, hu, hω, h22, h42, hdu, hpp⟩ := facts L T TL
  obtain ⟨hπ, -, rπ, rω, hθπ, s0, s1, rec, pos⟩ := T
  subst hA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => (L.chr _ hu).2.2.1 _ h⟩
  · rw [map_mul, L.θθ]
    linear_combination B.θ ω * hdu - ω * B.θ (S 2) * huw
  · rw [← (L.chr ω hω).2.2.2.2.2 1 (B.θ ω * S 2)]
    have e : ω * (B.θ ω * S 2) = S 2 := by linear_combination S 2 * huw
    rw [mul_one, e, L.symm]
    have := (TL.crit 1).1 (s1 ▸ hπ) 1 (by norm_num) le_rfl
    simpa using this
  · linear_combination (B.θ ω) ^ 2 * h22 + (B.θ ω * S 2 + B.θ ω * ω + 1) * huw
  · linear_combination (B.θ ω) ^ 3 * h42 + ((B.θ ω) ^ 2 * S 4 + B.θ ω * S 2 * (B.θ ω * ω + 1)) * huw
  · linear_combination B.θ ω * π * hθπ + (1 - π * B.θ π) * huw + B.θ ω * hpp
  · rw [map_mul, L.rkθ, rω, TL.rank]
    norm_num

omit L T in
theorem down {k j : ℕ} (h : S k ∈ B.C) (hj : j ≤ k) : S j ∈ B.C :=
  (TL.crit j).2 fun i hi hij => (TL.crit k).1 h i hi (hij.trans hj)

theorem sq1 {A : R} (hA : A = B.θ ω * S 2) (h2 : S 2 ∈ B.C) : B.ip 1 (A * A) = 1 := by
  obtain ⟨hθ, -, -, -, -, -, hC⟩ := basic L T TL hA
  rw [L.symm, B.adj, one_mul, hθ, o_self (hC h2)]

theorem adjoint_cube_eq_tetrahedral {A : R} (hA : A = B.θ ω * S 2) (D : B.TetrahedralDecomposition π ω S) : A * A * A = A * A + A * A + (A + A + A) := by
  obtain ⟨huw, hu, hω, -⟩ := facts L T TL
  obtain ⟨-, -, h2, -⟩ := basic L T TL hA
  obtain ⟨μ, -, -, -, hμS, -, hS4⟩ := D
  have hV : B.θ ω ^ 2 * S 4 = A + μ + μ ^ 2 := by
    rw [hA]
    linear_combination (B.θ ω) ^ 2 * hS4 + (B.θ ω * S 2 + (μ + μ ^ 2) * (B.θ ω * ω + 1)) * huw
  have hμA : μ * A = A := by rw [hA]; linear_combination B.θ ω * hμS
  have h2' : A * A = 1 + A + (A + μ + μ ^ 2) := by linear_combination h2 + hV
  linear_combination A * h2' + (2 + μ) * hμA

theorem adjoint_quartic_relation_octahedral {A : R} (hA : A = B.θ ω * S 2) (D : B.OctahedralDecomposition ω S) (h3 : S 3 ∈ B.C) :
    A * A * A * A + (A + A + A) = A * A * A + A * A * A + A * A * A + A * A ∧ B.ip 1 (A * A * A) = 1 := by
  obtain ⟨huw, hu, hω, -⟩ := facts L T TL
  obtain ⟨hθ, -, h2, -, -, rA, hC⟩ := basic L T TL hA
  have hS2 : S 2 ∈ B.C := down TL h3 (by norm_num)
  have hAC := hC hS2
  have rω : B.rk ω = 1 := hω.2
  have ru : B.rk (B.θ ω) = 1 := hu.2
  obtain ⟨η, σ, hσ, hηc, hη1, hη2, -, hησ, hS4⟩ := D
  have hsC : B.θ ω ^ 2 * σ ∈ B.C := (L.chr _ ((L.chr _ hu).2.2.2.2.1 2)).2.2.1 σ hσ
  have hηA : η * A ∈ B.C := (L.chr η hηc).2.2.1 A hAC
  have rσ : B.rk σ = 2 := by
    have := congrArg B.rk hS4
    simp only [map_add, map_mul, TL.rank, rω, hηc.2] at this
    push_cast at this
    linarith
  have rs : B.rk (B.θ ω ^ 2 * σ) = 2 := by rw [map_mul, map_pow, ru, rσ]; norm_num
  have rηA : B.rk (η * A) = 3 := by rw [map_mul, hηc.2, rA]; norm_num
  have r1 : B.rk (1 : R) = 1 := map_one _
  have hV : B.θ ω ^ 2 * S 4 = η * A + B.θ ω ^ 2 * σ := by
    rw [hA]; linear_combination (B.θ ω) ^ 2 * hS4 + η * B.θ ω * S 2 * huw
  have hηs : η * (B.θ ω ^ 2 * σ) = B.θ ω ^ 2 * σ := by linear_combination (B.θ ω) ^ 2 * hησ
  set s := B.θ ω ^ 2 * σ with hsdef
  have h2' : A * A = 1 + A + η * A + s := by linear_combination h2 + hV
  have hne : A ≠ η * A := by
    intro e
    have hηS2 : η * S 2 = S 2 := by
      rw [hA] at e
      linear_combination -ω * e - (η * S 2 - S 2) * huw
    have g := TL.gram 2 1
    rw [Finset.sum_eq_zero fun j hj => (TL.crit 3).1 h3 j (by simp at hj; omega) (by simp at hj; omega)] at g
    norm_num at g
    rw [hS4, map_add, AddMonoidHom.add_apply, mul_assoc, (L.chr ω hω).2.2.2.2.2, hηS2, o_self hS2] at g
    have := L.nonneg σ (L.ofC σ hσ) (ω * S 2) (L.posMul ω (L.ofC ω hω.1) (S 2) (T.2.2.2.2.2.2.2.2 2))
    omega
  have nsA : s ≠ A := ne_rk (by rw [rs, rA]; norm_num)
  have nsηA : s ≠ η * A := ne_rk (by rw [rs, rηA]; norm_num)
  have ns1 : s ≠ 1 := ne_rk (by rw [rs, r1]; norm_num)
  have nsη : s ≠ η := ne_rk (by rw [rs, hηc.2]; norm_num)
  have n1A : (1 : R) ≠ A := ne_rk (by rw [r1, rA]; norm_num)
  have nηA : η * A ≠ A := fun e => hne e.symm
  have hAs : A * s = A + η * A := by
    refine split2 L (L.posMul _ (L.ofC _ hAC) _ (L.ofC _ hsC)) hAC hηA hne ?_ ?_ ?_
    · rw [L.symm, mul_comm, B.adj, hθ, h2']
      simp only [map_add]
      rw [o_ne hsC B.one ns1, o_ne hsC hAC nsA, o_ne hsC hηA nsηA, o_self hsC]
      norm_num
    · rw [L.symm, mul_comm A s, B.adj, hθ]
      have e : η * A * A = η + η * A + A + s := by linear_combination η * h2' + A * hη2 + hηs
      rw [e]
      simp only [map_add]
      rw [o_ne hsC hηc.1 nsη, o_ne hsC hAC nsA, o_ne hsC hηA nsηA, o_self hsC]
      norm_num
    · rw [map_mul, rA, rs, rηA]; norm_num
  have e3 : A ^ 3 = 1 + η + 4 * A + 3 * (η * A) + 2 * s := by
    linear_combination (A + 1 + η) * h2' + hAs + A * hη2 + hηs
  have e4 : A ^ 4 = 4 + 3 * η + 10 * A + 10 * (η * A) + 7 * s := by
    linear_combination A * e3 + (4 + 3 * η) * h2' + 2 * hAs + 3 * A * hη2 + 3 * hηs
  refine ⟨by linear_combination e4 - 3 * e3 - h2', ?_⟩
  rw [L.symm, B.adj (A * A) A 1, one_mul, hθ, h2']
  simp only [map_add, AddMonoidHom.add_apply]
  rw [o_ne B.one hAC n1A, o_self hAC, o_ne hηA hAC nηA, o_ne hsC hAC nsA]
  norm_num

theorem ico {A : R} (hA : A = B.θ ω * S 2) (D : B.IcosahedralDecomposition π ω S) (h4 : S 4 ∈ B.C) :
    A * A * A * A * A + (A * A + A * A + A * A + A * A + A * A + (A + A + A)) =
      A * A * A * A + A * A * A * A + A * A * A * A + (A * A * A + A * A * A) ∧ B.ip 1 (A * A * A * A) = 3 := by
  obtain ⟨huw, hu, hω, -, -, -, hππ⟩ := facts L T TL
  obtain ⟨hθ, -, h2, hAV, hπθπ, rA, hC⟩ := basic L T TL hA
  have hS2 : S 2 ∈ B.C := down TL h4 (by norm_num)
  have hAC := hC hS2
  obtain ⟨hπ, -, rπ, rω, hθπ, s0, s1, rec, pos⟩ := T
  have ru : B.rk (B.θ ω) = 1 := hu.2
  obtain ⟨p, hp, A', hA'C, rp, hpp', hpπ, hθp, hS5, hS6⟩ := D
  have hVC : B.θ ω ^ 2 * S 4 ∈ B.C := (L.chr _ ((L.chr _ hu).2.2.2.2.1 2)).2.2.1 _ h4
  have hWC : B.θ ω * (p * π) ∈ B.C := (L.chr _ hu).2.2.1 _ hpπ
  have rA' : B.rk A' = 3 := by
    have := congrArg B.rk hpp'
    rw [map_mul, L.rkθ, rp, map_add, map_one] at this
    linarith
  have rV : B.rk (B.θ ω ^ 2 * S 4) = 5 := by rw [map_mul, map_pow, ru, TL.rank]; norm_num
  have rW : B.rk (B.θ ω * (p * π)) = 4 := by rw [map_mul, map_mul, ru, rp, rπ]; norm_num
  have r1 : B.rk (1 : R) = 1 := map_one _
  have hA3 : B.θ ω ^ 3 * S 6 = B.θ ω * (p * π) + A' := by
    rw [hS6]
    linear_combination (B.θ ω * p * π * (B.θ ω * ω + 1) + A' * (B.θ ω ^ 2 * ω ^ 2 + B.θ ω * ω + 1)) * huw
  have r4 : π * S 5 = S 6 + ω * S 4 := rec 4
  have h1 : ω ^ 2 * A' * S 2 = ω ^ 2 * p * π + ω * S 4 := by
    linear_combination r4 - π * hS5 + hS6 - ω ^ 2 * A' * hππ
  have hAA : A * A' = B.θ ω * (p * π) + B.θ ω ^ 2 * S 4 := by
    rw [hA]
    linear_combination (B.θ ω) ^ 3 * h1 -
      ((A' * B.θ ω * S 2 - B.θ ω * p * π) * (B.θ ω * ω + 1) - (B.θ ω) ^ 2 * S 4) * huw
  have hθW : B.θ ω * (p * π) * B.θ (B.θ ω * (p * π)) = (1 + A') * (1 + A) := by
    rw [map_mul, map_mul, L.θθ]
    linear_combination p * B.θ p * π * B.θ π * huw + π * B.θ π * hpp' + (1 + A') * hπθπ
  set V := B.θ ω ^ 2 * S 4 with hVd
  set W := B.θ ω * (p * π) with hWd
  have hAV' : A * V = A + V + (W + A') := by linear_combination hAV + hA3
  have n1A : (1 : R) ≠ A := ne_rk (by rw [r1, rA]; norm_num)
  have n1V : (1 : R) ≠ V := ne_rk (by rw [r1, rV]; norm_num)
  have nA'V : A' ≠ V := ne_rk (by rw [rA', rV]; norm_num)
  have nA'W : A' ≠ W := ne_rk (by rw [rA', rW]; norm_num)
  have nVW : V ≠ W := ne_rk (by rw [rV, rW]; norm_num)
  have nWA : W ≠ A := ne_rk (by rw [rW, rA]; norm_num)
  have nVA : V ≠ A := ne_rk (by rw [rV, rA]; norm_num)
  have hne : A ≠ A' := by
    intro e
    have hW1 : W = 1 + A := by rw [← e] at hAA; linear_combination h2 - hAA
    have := o_self hWC
    rw [hW1] at this
    simp only [map_add, AddMonoidHom.add_apply] at this
    rw [o_self B.one, o_ne B.one hAC n1A, o_ne hAC B.one n1A.symm, o_self hAC] at this
    norm_num at this
  have hAW : A * W = A' + V + W := by
    refine split3 L (L.posMul _ (L.ofC _ hAC) _ (L.ofC _ hWC)) hA'C hVC hWC nA'V nA'W nVW ?_ ?_ ?_ ?_
    · rw [L.symm, mul_comm A W, B.adj, hθ, mul_comm A' A, hAA]
      simp only [map_add]
      rw [o_self hWC, o_ne hWC hVC nVW.symm]
      norm_num
    · rw [L.symm, mul_comm A W, B.adj, hθ, mul_comm V A, hAV']
      simp only [map_add]
      rw [o_ne hWC hAC nWA, o_ne hWC hVC nVW.symm, o_self hWC, o_ne hWC hA'C nA'W.symm]
      norm_num
    · rw [L.symm, B.adj, hθW]
      have e : (1 + A') * (1 + A) = 1 + A + A' + (W + V) := by linear_combination hAA
      rw [e]
      simp only [map_add]
      rw [o_ne hAC B.one n1A.symm, o_self hAC, o_ne hAC hA'C hne, o_ne hAC hWC nWA.symm, o_ne hAC hVC nVA.symm]
      norm_num
    · rw [map_mul, rA, rW, rA', rV]; norm_num
  have e3 : A ^ 3 = 1 + 3 * A + 2 * V + W + A' := by linear_combination (A + 1) * h2 + hAV'
  have e4 : A ^ 4 = 3 + 6 * A + 7 * V + 4 * W + 3 * A' := by
    linear_combination A * e3 + 3 * h2 + 2 * hAV' + hAW + hAA
  refine ⟨by linear_combination A * e4 + 11 * h2 + 7 * hAV' + 4 * hAW + 3 * hAA - 3 * e4 - 2 * e3, ?_⟩
  have e : A * A * A * A = (A * A) * (A * A) := by ring
  rw [L.symm, e, B.adj, one_mul, map_mul B.θ, hθ, h2]
  simp only [map_add, AddMonoidHom.add_apply]
  rw [o_self B.one, o_ne B.one hAC n1A, o_ne B.one hVC n1V, o_ne hAC B.one n1A.symm, o_self hAC,
    o_ne hAC hVC nVA.symm, o_ne hVC B.one n1V.symm, o_ne hVC hAC nVA, o_self hVC]
  norm_num

end
end TransferCuspidality.BasedRingAdjointPolynomial
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.ENatExtensionality

theorem enat_eq {m m' : ℕ∞} (h : ∀ k : ℕ, (k : ℕ∞) < m ↔ (k : ℕ∞) < m') : m = m' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hl)
    exact lt_irrefl _ ((h n).2 hl)
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hl)
    exact lt_irrefl _ ((h n).1 hl)

end TransferCuspidality.ENatExtensionality
namespace TransferCuspidality
open ENatExtensionality BasedRingAdjointPolynomial

theorem poly : CuspidalityInputs → AdmissibleTransfers → MOD → BasedRingDictionaryHolds → BasedRingBasicLemmas → TowerClebschGordanLaws → Core → SymM → AdjointTracePolynomial := by
  intro hk htr hm hd k0 k1 hcore hsym F _ _ adm f α β hf
  have tr : TransfersOverField F := htr.1 F adm
  obtain ⟨R, _, ⟨M⟩⟩ := hm F tr
  have D : BasedRingDictionary M := hd F tr R M
  have hcu : IsCuspidalFamily (two α β) := ⟨f, hf⟩
  obtain ⟨hchr, hta, tow⟩ := D.tow α β hcu
  have L : M.B.Lem := k0 R M.B
  have TL := k1 R M.B L _ _ _ tow
  have hts : ∀ k, IsTemperedAutomorphic (sym α β k) := fun k => (hk.tena F tr).2.2.2.2.2 α β k hcu
  obtain ⟨m, c1, -, -, -, -, -, -, d3, d4, d6, -⟩ := hcore R M.B _ _ _ tow
  obtain ⟨m', s1, -, s3, sDih, sTet, sOct, sIco, -⟩ := hsym F adm f α β hf
  have hmm : m = m' := enat_eq fun k => (c1 k).symm.trans ((D.cusp _ (hts k)).trans (s1 k))
  subst hmm
  have hnz : ∀ᶠ v in cofinite, 0 ∉ two α β v := by
    filter_upwards [(hk.dec F).nz _ ((hk.dec F).ofCusp _ hcu)] with v hv using hv.1
  have hi : IsUnitaryHeckeCharacter₂ (α * β)⁻¹ := ((hk.dec F).chr _ hchr).2.1
  have tA := (D.adj _ hcu hta.2).1
  have ht' := (D.chrT _ hi).2 _ (hts 2)
  have gA : M.g (ad (two α β)) = M.B.θ (M.g (sing (α * β))) * M.g (sym α β 2) := by
    rw [← D.chrI _ hchr, ← ht'.2]
    exact (M.inj _ _ tA ht'.1).2 ((hk.l3 F).adj α β hnz).1
  have tT : ∀ a b, IsTemperedAutomorphic a → IsTemperedAutomorphic b → IsTemperedAutomorphic (tensorSatake a b) := fun a b h h' => ((hk.tena F tr).2.1 a b h h').1
  have gadd : ∀ a b, IsTemperedAutomorphic a → IsTemperedAutomorphic b → IsTemperedAutomorphic (a + b) ∧ M.g (a + b) = M.g a + M.g b := fun a b h h' =>
    ⟨⟨(hk.dec F).add _ _ h.1 h'.1, ((hk.l0 F).tempered_add_iff a b).2 ⟨h.2, h'.2⟩⟩, M.add a b h h'⟩
  have ttriv : IsTemperedAutomorphic (triv : Fam F) := by
    have := (D.chrT _ (hk.ops F).1).1
    rwa [(hk.l0 F).sing1] at this
  have ip1 : ∀ a, IsTemperedAutomorphic a → (homPoleOrder triv a : ℤ) = M.B.ip 1 (M.g a) := fun a h => by
    rw [← M.ip _ _ ttriv h, M.one]
  intro A A2 A3 A4
  have t2 : IsTemperedAutomorphic A2 := tT _ _ tA tA
  have t3 : IsTemperedAutomorphic A3 := tT _ _ t2 tA
  have t4 : IsTemperedAutomorphic A4 := tT _ _ t3 tA
  have g2 : M.g A2 = M.g A * M.g A := M.mul _ _ tA tA
  have g3 : M.g A3 = M.g A * M.g A * M.g A := by rw [M.mul _ _ t2 tA, g2]
  have g4 : M.g A4 = M.g A * M.g A * M.g A * M.g A := by rw [M.mul _ _ t3 tA, g3]
  have hA : M.g A = M.B.θ (M.g (sing (α * β))) * (fun k => M.g (sym α β k)) 2 := gA
  have bas := basic L tow TL hA
  have hS2 : ¬ IsDihedral₂ α β → M.g (sym α β 2) ∈ M.B.C := by
    intro nd
    have n2 : m ≠ 2 := fun h => nd (sDih.2 h)
    refine (c1 2).2 ?_
    rcases s3 with h | h | h | h | h <;> rw [h] at n2 ⊢ <;>
      first | exact absurd rfl n2 | exact_mod_cast ENat.natCast_lt_top 2 | norm_num
  refine ⟨tA, fun nd => ?_, fun ht => ?_, fun ho => ?_, fun hic => ?_⟩
  · have h2 := hS2 nd
    constructor
    · have := ip1 A tA
      rw [bas.2.1] at this
      exact_mod_cast this
    · have := ip1 A2 t2
      rw [g2, sq1 L tow TL hA h2] at this
      exact_mod_cast this
  · have D3 := d3 (sTet.1 ht)
    have q2 := gadd _ _ tA tA
    have q3 := gadd _ _ q2.1 tA
    have q1 := gadd _ _ t2 t2
    have q4 := gadd _ _ q1.1 q3.1
    refine (M.inj _ _ t3 q4.1).1 ?_
    rw [q4.2, q1.2, q3.2, q2.2, g3, g2]
    exact adjoint_cube_eq_tetrahedral L tow TL hA D3
  · have hm4 := sOct.1 ho
    have h3 : M.g (sym α β 3) ∈ M.B.C := (c1 3).2 (by rw [hm4]; norm_num)
    obtain ⟨e, i⟩ := adjoint_quartic_relation_octahedral L tow TL hA (d4 hm4) h3
    constructor
    · have q2 := gadd _ _ tA tA
      have q3 := gadd _ _ q2.1 tA
      have l := gadd _ _ t4 q3.1
      have r1 := gadd _ _ t3 t3
      have r2 := gadd _ _ r1.1 t3
      have r3 := gadd _ _ r2.1 t2
      refine (M.inj _ _ l.1 r3.1).1 ?_
      rw [l.2, q3.2, q2.2, r3.2, r2.2, r1.2, g4, g3, g2]
      exact e
    · have := ip1 A3 t3
      rw [g3, i] at this
      exact_mod_cast this
  · have hm6 := sIco.1 hic
    have h4 : M.g (sym α β 4) ∈ M.B.C := (c1 4).2 (by rw [hm6]; norm_num)
    obtain ⟨e, i⟩ := ico L tow TL hA (d6 hm6) h4
    constructor
    · have t5 : IsTemperedAutomorphic (tensorSatake A4 A) := tT _ _ t4 tA
      have g5 : M.g (tensorSatake A4 A) = M.g A4 * M.g A := M.mul _ _ t4 tA
      have a1 := gadd _ _ t2 t2
      have a2 := gadd _ _ a1.1 t2
      have a3 := gadd _ _ a2.1 t2
      have a4 := gadd _ _ a3.1 t2
      have q2 := gadd _ _ tA tA
      have q3 := gadd _ _ q2.1 tA
      have a5 := gadd _ _ a4.1 q3.1
      have l := gadd _ _ t5 a5.1
      have b1 := gadd _ _ t4 t4
      have b2 := gadd _ _ b1.1 t4
      have b3 := gadd _ _ t3 t3
      have b4 := gadd _ _ b2.1 b3.1
      refine (M.inj _ _ l.1 b4.1).1 ?_
      rw [l.2, g5, a5.2, a4.2, a3.2, a2.2, a1.2, q3.2, q2.2, b4.2, b2.2, b1.2, b3.2, g4, g3, g2]
      exact e
    · have := ip1 A4 t4
      rw [g4, i] at this
      exact_mod_cast this

end TransferCuspidality
end
end
