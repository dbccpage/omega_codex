import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.SkewPairing

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

variable {q : ℕ} {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem nsmul_frobenius_pic0_eq_zero_of_torsion (m : FrobeniusModel q k F) (x : PicardZero k F) (hx : m.N0 • x = 0) :
    m.N0 • m.piP x = 0 := by
  rw [← map_nsmul, hx, map_zero]

theorem tors_move (m : FrobeniusModel q k F) (b c : PicardZero k F) (hc : c ∈ m.G)
    (hb : m.N0 • b = c) : m.N0 • (m.piP b - b) = 0 := by
  have hc' : m.piP c = c := hc
  rw [smul_sub, ← map_nsmul, hb, hc', sub_self]

theorem pairingChar_exists_nsmul_preimage (m : FrobeniusModel q k F) (c : PicardZero k F) (h : ∃ b, m.N0 • b = c) :
    ∃ B, B = (Classical.epsilon fun b => m.N0 • b = c) ∧ m.N0 • B = c :=
  ⟨_, rfl, skewPairing_nsmul_epsilon_eq m c h⟩

theorem pairingChar_eq_weilPairing_of_nsmul_eq [IsAlgClosed k] [CharP k q] (hq : q.Prime) (m : FrobeniusModel q k F)
    (hN : 1 ≤ m.N0) (hp : WeilPairingProperties₂ m.N0 m.eP) (M : PicardZero k F) (hM : M ∈ m.A)
    (c : PicardZero k F) (hc : c ∈ m.G) (b : PicardZero k F) (hb : m.N0 • b = c) :
    m.chP M c = m.eP (m.piP M) (m.piP b - b) := by
  obtain ⟨B, hBeq, hB⟩ := pairingChar_exists_nsmul_preimage m c ⟨b, hb⟩
  have hM1 : m.N0 • M = 0 := hM.1
  have hM2 : m.piP M = m.Q • M := hM.2
  have hT : m.N0 • (B - b) = 0 := by rw [smul_sub, hB, hb, sub_self]
  have hpM := nsmul_frobenius_pic0_eq_zero_of_torsion m M hM1
  have hpT := nsmul_frobenius_pic0_eq_zero_of_torsion m (B - b) hT
  have hnT : m.N0 • (-(B - b)) = 0 := by rw [smul_neg, hT, neg_zero]
  have hTT : m.N0 • (m.piP (B - b) - (B - b)) = 0 := by
    rw [smul_sub, hpT, hT, sub_zero]
  have hsplit : m.piP B - B = (m.piP b - b) + (m.piP (B - b) - (B - b)) := by
    rw [map_sub]; abel
  have h0 : ∀ y : PicardZero k F, m.N0 • y = 0 → m.eP 0 y = 1 := fun y hy =>
    torsion_pairing_zero_left hN hp.1 hp.2.1 y hy
  have key : m.eP (m.piP M) (m.piP (B - b) - (B - b)) = 1 := by
    rw [sub_eq_add_neg, skew_pairing_add_right hp.2.1 hp.2.2.1 _ _ _ hpM hpT hnT,
      skew_pairing_neg_right hN hp.1 hp.2.1 hp.2.2.1 _ _ hpM hT,
      galois_weilPairing_frobenius_eq_pow hq m hp M (B - b) hM1 hT,
      ← torsion_pairing_nsmul_left hp.2.1 h0 M (B - b) hM1 hT m.Q, ← hM2]
    exact mul_inv_cancel₀ (torsion_pairing_ne_zero hN hp.1 _ _ hpM hT)
  unfold FrobeniusModel.chP
  rw [← hBeq, hsplit, skew_pairing_add_right hp.2.1 hp.2.2.1 _ _ _ hpM
    (tors_move m b c hc hb) hTT, key, mul_one]

theorem pairingChar_pow_level_eq_one (m : FrobeniusModel q k F) (hp : WeilPairingProperties₂ m.N0 m.eP) (M : PicardZero k F)
    (hM : m.N0 • M = 0) (c : PicardZero k F) (hc : c ∈ m.G) (h : ∃ b, m.N0 • b = c) :
    m.chP M c ^ m.N0 = 1 := by
  obtain ⟨B, hBeq, hB⟩ := pairingChar_exists_nsmul_preimage m c h
  unfold FrobeniusModel.chP
  rw [← hBeq]
  exact hp.1 _ _ (nsmul_frobenius_pic0_eq_zero_of_torsion m M hM) (tors_move m B c hc hB)

theorem pairingChar_add_left (m : FrobeniusModel q k F) (hp : WeilPairingProperties₂ m.N0 m.eP) (M M' : PicardZero k F)
    (hM : m.N0 • M = 0) (hM' : m.N0 • M' = 0) (c : PicardZero k F) (hc : c ∈ m.G)
    (h : ∃ b, m.N0 • b = c) : m.chP (M + M') c = m.chP M c * m.chP M' c := by
  obtain ⟨B, hBeq, hB⟩ := pairingChar_exists_nsmul_preimage m c h
  unfold FrobeniusModel.chP
  rw [← hBeq, map_add]
  exact hp.2.1 _ _ _ (nsmul_frobenius_pic0_eq_zero_of_torsion m M hM) (nsmul_frobenius_pic0_eq_zero_of_torsion m M' hM')
    (tors_move m B c hc hB)

theorem pairingChar_add_right [IsAlgClosed k] [CharP k q] (hq : q.Prime) (m : FrobeniusModel q k F)
    (hN : 1 ≤ m.N0) (hp : WeilPairingProperties₂ m.N0 m.eP) (M : PicardZero k F) (hM : M ∈ m.A)
    (c c' : PicardZero k F) (hc : c ∈ m.G) (hc' : c' ∈ m.G) (h : ∃ b, m.N0 • b = c)
    (h' : ∃ b, m.N0 • b = c') : m.chP M (c + c') = m.chP M c * m.chP M c' := by
  obtain ⟨B, -, hB⟩ := pairingChar_exists_nsmul_preimage m c h
  obtain ⟨B', -, hB'⟩ := pairingChar_exists_nsmul_preimage m c' h'
  have hcc : c + c' ∈ m.G := by
    change m.piP (c + c') = c + c'
    rw [map_add, show m.piP c = c from hc, show m.piP c' = c' from hc']
  have hBB : m.N0 • (B + B') = c + c' := by rw [smul_add, hB, hB']
  rw [pairingChar_eq_weilPairing_of_nsmul_eq hq m hN hp M hM _ hcc _ hBB, pairingChar_eq_weilPairing_of_nsmul_eq hq m hN hp M hM _ hc _ hB,
    pairingChar_eq_weilPairing_of_nsmul_eq hq m hN hp M hM _ hc' _ hB']
  have hs : m.piP (B + B') - (B + B') = (m.piP B - B) + (m.piP B' - B') := by
    rw [map_add]; abel
  rw [hs]
  exact skew_pairing_add_right hp.2.1 hp.2.2.1 _ _ _ (nsmul_frobenius_pic0_eq_zero_of_torsion m M hM.1)
    (tors_move m B c hc hB) (tors_move m B' c' hc' hB')

end

end O
end PadicSections
