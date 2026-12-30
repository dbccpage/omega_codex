import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HermiteNormalForm.FirstRowReduction

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem hermite_decomposition_cosets (π : Fˣ) (hπ : ‖π.val‖ < 1) {δ : ℝ} (d0 : 0 < δ) (hδ : δ < 1) (j m : ℕ) {Q : ℝ} {T1 : Finset F}
    (h1 : Res π.val 1 Q T1)
    (iwa : ∀ g : GL (Fin (m + 1 + 1)) F, ∃ (l : Fin (m + 1 + 1) → ℤ) (y x : GL (Fin (m + 1 + 1)) F), Uni y ∧ IntegralMatrixGroup x ∧
      g = y * (dg fun i => π ^ l i) * x) :
    ∃ R : Finset (GL (Fin (m + 1 + 1)) F),
      (∀ x, Omg δ (‖π.val‖ ^ j) x → ∃! x₀, x₀ ∈ R ∧ CongruenceMatrixGroup δ (x₀⁻¹ * x)) ∧
      (∀ x₀ ∈ R, Omg δ (‖π.val‖ ^ j) x₀ ∧ ∃ (b : Fin (m + 1) → F) (n : GL (Fin (m + 1)) F) (ν : Fin (m + 1) → ℤ),
        (∀ i, ‖b i‖ ≤ 1) ∧ Uni n ∧ 0 ≤ ν ∧ ∑ i, ν i = j ∧
        x₀ = (col (m + 1) b : GL (Fin (m + 1 + 1)) F) * up (m + 1).le_succ (n * dg fun i => π ^ ν i) ∧
        ((∀ i, i ≠ 0 → ν i = 0) → IntegralMatrixGroup n)) ∧
      ((R.filter fun x₀ => ‖x₀.val 0 0‖ = ‖π.val‖ ^ j).card : ℝ) = Q ^ (j * (m + 1)) := by
  have h0 : 0 < ‖π.val‖ := norm_pos_iff.2 π.ne_zero
  have p0 : 0 < ‖π.val‖ ^ j := pow_pos h0 j
  obtain ⟨T, hT⟩ := res_all π.ne_zero hπ.le h1 j
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (mul_pos p0 d0) hπ
  obtain ⟨Te, hTe⟩ := res_all π.ne_zero hπ.le h1 e
  let R1 : Finset (GL (Fin (m + 1 + 1)) F) := (Fintype.piFinset fun _ : Fin (m + 1) => T).image (E π j)
  let P : GL (Fin (m + 1 + 1)) F → Prop := fun B => (∃ (y : GL (Fin (m + 1 + 1)) F) (l : Fin (m + 1 + 1) → ℤ), Uni y ∧ B = y * dg fun i => π ^ l i) ∧
    Omg δ (‖π.val‖ ^ j) B ∧ (‖B.val 0 0‖ = ‖π.val‖ ^ j → B ∈ R1)
  have hs : ∀ x y : GL (Fin (m + 1 + 1)) F, CongruenceMatrixGroup δ (x⁻¹ * y) → CongruenceMatrixGroup δ (y⁻¹ * x) := fun x y h => by
    have := h.inv; rwa [_root_.mul_inv_rev, inv_inv] at this
  have ht : ∀ x y z : GL (Fin (m + 1 + 1)) F, CongruenceMatrixGroup δ (x⁻¹ * y) → CongruenceMatrixGroup δ (y⁻¹ * z) → CongruenceMatrixGroup δ (x⁻¹ * z) := fun x y z h h' => by
    have := h.mul h'; rwa [show x⁻¹ * y * (y⁻¹ * z) = x⁻¹ * z by group] at this
  have mE : ∀ r : Fin (m + 1) → F, (∀ c, r c ∈ T) → E π j r ∈ R1 := fun r hr =>
    Finset.mem_image.2 ⟨r, Fintype.mem_piFinset.2 hr, rfl⟩
  have oE : ∀ r : Fin (m + 1) → F, (∀ c, r c ∈ T) → Omg δ (‖π.val‖ ^ j) (E π j r) := fun r hr =>
    firstRowRepresentative_bound π hπ.le d0.le j r fun c => hT.2.1 _ (hr c)
  have PE : ∀ r : Fin (m + 1) → F, (∀ c, r c ∈ T) → P (E π j r) := fun r hr =>
    ⟨⟨V r, lj (m + 1) j, V_uni r, rfl⟩, oE r hr, fun _ => mE r hr⟩
  have hP : ∀ x ∈ {x | Omg δ (‖π.val‖ ^ j) x}, ∃ y, P y ∧ CongruenceMatrixGroup δ (y⁻¹ * x) := by
    intro x hx
    obtain ⟨l, y, κ, hy, hκ, ex⟩ := iwa x
    obtain ⟨a1, a2⟩ := p2 π hπ hδ l hy hκ hx ex
    by_cases h00 : ‖(y * dg fun i => π ^ l i).val 0 0‖ = ‖π.val‖ ^ j
    · obtain ⟨r, hr, hk⟩ := E_red π hπ hδ j hy l a1 h00 hT
      exact ⟨E π j r, PE r hr, ht _ _ _ hk a2⟩
    · exact ⟨_, ⟨⟨y, l, hy, rfl⟩, a1, fun h => absurd h h00⟩, a2⟩
  let red : F → F := fun z => if h : ‖z‖ ≤ 1 then (hTe.2.2 z h).exists.choose else 0
  have hred : ∀ z, ‖z‖ ≤ 1 → red z ∈ Te ∧ ‖z - red z‖ ≤ ‖π.val‖ ^ e := fun z h => by
    simp only [red, dif_pos h]; exact (hTe.2.2 z h).exists.choose_spec
  obtain ⟨R, hR1, hR2⟩ := pick {x | Omg δ (‖π.val‖ ^ j) x} (fun x y => CongruenceMatrixGroup δ (x⁻¹ * y)) hs ht P hP
    (fun B a b => red (B.val a b)) (Fintype.piFinset fun _ => Fintype.piFinset fun _ => Te)
    (fun y hy => Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b => (hred _ (hy.2.1.1 a b)).1)
    (fun y y' hy hy' ef => close p0 hδ.le hy.2.1 hy'.2.1 fun a b => by
      have e1 : red (y.val a b) = red (y'.val a b) := congrFun (congrFun ef a) b
      have e2 : (y'.val - y.val) a b = (y'.val a b - red (y'.val a b)) + -(y.val a b - red (y.val a b)) := by
        rw [Matrix.sub_apply, e1]; ring
      rw [e2]
      refine ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hred _ (hy'.2.1.1 a b)).2 ?_)).trans he.le
      rw [norm_neg]; exact (hred _ (hy.2.1.1 a b)).2)
  refine ⟨R, hR2, fun x₀ hx => ⟨(hR1 x₀ hx).2.1, ?_⟩, ?_⟩
  · obtain ⟨⟨y, l, hy, rfl⟩, ho, -⟩ := hR1 x₀ hx
    exact good π hπ hδ j hy l ho
  · have eR : (R.filter fun x₀ => ‖x₀.val 0 0‖ = ‖π.val‖ ^ j) = R1 := by
      ext B
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hB, h00⟩
        exact (hR1 B hB).2.2 h00
      · intro hB
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hB
        rw [Fintype.mem_piFinset] at hr
        obtain ⟨y₀, ⟨hy₀, hk⟩, -⟩ := hR2 _ (oE r hr)
        obtain ⟨⟨y, l, hy, rfl⟩, ho, hm⟩ := hR1 y₀ hy₀
        have k' := hs _ _ hk
        obtain ⟨r', hr', er⟩ := Finset.mem_image.1 (hm (E_00 π j r hy _ k'.1))
        rw [Fintype.mem_piFinset] at hr'
        rw [← er] at k' hy₀
        have : r' = r := funext fun c => by
          have b1 := E_inj π j r r' k'.1 c
          exact (hT.2.2 (r' c) (hT.2.1 _ (hr' c))).unique ⟨hr' c, by rw [sub_self, norm_zero]; exact p0.le⟩ ⟨hr c, b1⟩
        rw [this] at hy₀
        refine ⟨hy₀, ?_⟩
        rw [E_0, if_pos rfl, norm_pow]
    rw [eR, Finset.card_image_of_injective, Fintype.card_piFinset_const, Nat.cast_pow, hT.1, ← pow_mul]
    intro r r' hrr
    funext c
    have := congrArg (fun B : GL (Fin (m + 1 + 1)) F => B.val 0 c.succ) hrr
    simpa [E_s] using this

end GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
