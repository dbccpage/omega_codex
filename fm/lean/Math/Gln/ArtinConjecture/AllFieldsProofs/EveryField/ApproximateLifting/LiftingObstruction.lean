import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.LiftObstruction.MatrixIdeals
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.LiftObstruction.KernelGroup
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.LiftObstruction.LocallyConstant
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.LiftObstruction.GlobalHypotheses
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem lifting_obstruction_central_step {H : LimitField p} (hp : p ≠ 2) (fxH : IsFixedField H.toSubgroup) (hC : TotallyComplex H.toSubgroup)
    {S : Set (Place p)} (hS : ArtinSoluble.IsLevel H.toSubgroup S) (hSf : ∀ w ∈ S, w.IsFixed)
    {n : ℕ} {R : Type} [CommRing R] [Finite R] {𝔫 I I' : Ideal R} (hI : I' ≤ I) (hI𝔫 : I ≤ 𝔫) (h𝔫 : 𝔫 * I ≤ I') (hp𝔫 : (p : R) ∈ 𝔫) {x : 𝔾 p → Mat n R} (res : ∀ g ∈ H, ∀ i k, (x g - 1) i k ∈ 𝔫)
    (cont : IsLocallyConstant fun g : H => x g) (fx : ∀ g ∈ H, toAbsoluteGalois p g = 1 → Cong (I • ⊤) (x g) 1)
    (mul : ∀ g ∈ H, ∀ h ∈ H, Cong (I • ⊤) (x (g * h)) (x g * x h))
    (unr : ∀ w ∉ S, ∀ g ∈ w.I ⊓ H.toSubgroup, Cong (I • ⊤) (x g) 1)
    (loc : ∀ w ∈ S, ∃ ℓ : 𝔾 p → Mat n R, IsLocallyConstant (fun g : (w.D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => ℓ g) ∧
      (∀ g ∈ w.D ⊓ H.toSubgroup, toAbsoluteGalois p g = 1 → Cong (I' • ⊤) (ℓ g) 1) ∧ (∀ g ∈ w.D ⊓ H.toSubgroup, Cong (I • ⊤) (ℓ g) (x g)) ∧
      ∀ g ∈ w.D ⊓ H.toSubgroup, ∀ h ∈ w.D ⊓ H.toSubgroup, Cong (I' • ⊤) (ℓ (g * h)) (ℓ g * ℓ h))
    (X : Finset ℕ) :
    ∃ (x' : 𝔾 p → Mat n R) (Q : Finset ℕ), p ∉ Q ∧ Disjoint Q X ∧ IsLocallyConstant (fun g : H => x' g) ∧
      (∀ g ∈ H, toAbsoluteGalois p g = 1 → Cong (I' • ⊤) (x' g) 1) ∧ (∀ g ∈ H, Cong (I • ⊤) (x' g) (x g)) ∧
      (∀ g ∈ H, ∀ h ∈ H, Cong (I' • ⊤) (x' (g * h)) (x' g * x' h)) ∧
      (∀ w ∉ S, w.IsFixed → w ∉ above p Q → ∀ g ∈ w.I ⊓ H.toSubgroup, Cong (I' • ⊤) (x' g) 1) := by
  classical
  have oH : IsOpen (H.toSubgroup : Set (𝔾 p)) := H.isOpen
  have h𝔫I : 𝔫 * I ≤ I' := h𝔫
  have xres : ∀ g ∈ H, x g - 1 ∈ (𝔫 • ⊤ : Submodule R (Mat n R)) := fun g hg => LiftObstruction.mem_of_entries (res g hg)
  have mulI : ∀ a ∈ H.toSubgroup, ∀ b ∈ H.toSubgroup, x (a * b) - x a * x b ∈ (I • ⊤ : Submodule R (Mat n R)) :=
    fun a ha b hb => LiftObstruction.Cong.sub_mem (mul a ha b hb)
  obtain ⟨K, oK, KH, nK, xK, memK⟩ := LiftObstruction.exists_K (H := H.toSubgroup) oH cont mulI
  have triv : ∀ g ∈ H, Cong (I • ⊤) (x g) 1 → g ∈ K := fun g hg h1 => memK g hg fun a ha => by
    have e : x (a * g) - x a = (x (a * g) - x a * x g) + x a * (x g - 1) := by noncomm_ring
    rw [e]; exact add_mem (mulI a ha g hg) (LiftObstruction.mul_left_mem (LiftObstruction.Cong.sub_mem h1) _)
  have kerK : ∀ g ∈ H, toAbsoluteGalois p g = 1 → g ∈ K := fun g hg h1 => triv g hg (fx g hg h1)
  have unrK : ∀ w ∉ S, w.IsFixed → w.I ⊓ H.toSubgroup ≤ K := fun w hw _ g hg => triv g hg.2 (unr w hw g hg)
  let y : 𝔾 p → Mat n R := LiftObstruction.yOf H.toSubgroup K x
  have yK : ∀ a ∈ H, ∀ k ∈ K, y (a * k) = y a := fun a ha k hk => LiftObstruction.yOf_mul KH x ha hk
  have yx : ∀ a ∈ H, y a - x a ∈ (I • ⊤ : Submodule R (Mat n R)) := fun a ha => by
    obtain ⟨k, hk, -, e⟩ := LiftObstruction.yOf_eq (K := K) x ha
    show LiftObstruction.yOf H.toSubgroup K x a - x a ∈ _
    rw [e]; exact xK a ha k hk
  have y1 : ∀ a ∈ H, y a - 1 ∈ (𝔫 • ⊤ : Submodule R (Mat n R)) := fun a ha => by
    have e : y a - 1 = (y a - x a) + (x a - 1) := by abel
    rw [e]; exact add_mem (LiftObstruction.mono hI𝔫 (yx a ha)) (xres a ha)
  have arithmeticMulAction : ∀ a ∈ H, ∀ b ∈ H, y (a * b) - y a * y b ∈ (I • ⊤ : Submodule R (Mat n R)) := fun a ha b hb => by
    have e : y (a * b) - y a * y b = (y (a * b) - x (a * b)) + (x (a * b) - x a * x b) -
        (x a * (y b - x b) + (y a - x a) * y b) := by noncomm_ring
    rw [e]
    exact sub_mem (add_mem (yx _ (H.mul_mem ha hb)) (mulI a ha b hb))
      (add_mem (LiftObstruction.mul_left_mem (yx b hb) _) (LiftObstruction.mul_right_mem (yx a ha) _))
  have yc : IsLocallyConstant fun g : H => y g := LiftObstruction.isLocallyConstant_of_const oK yK
  let c : 𝔾 p → 𝔾 p → LiftObstruction.IdealMatrixQuotient n I I' := fun a b => LiftObstruction.toA I I' (y (a * b) - y a * y b)
  have tor : ∀ t : LiftObstruction.IdealMatrixQuotient n I I', p • t = 0 := LiftObstruction.torsion_kernelQuotient_nsmul_eq_zero hp𝔫 h𝔫I
  have cK : ∀ a ∈ H, ∀ b ∈ H, ∀ k ∈ K, c (a * k) b = c a b ∧ c a (b * k) = c a b := by
    intro a ha b hb k hk
    have kb : b⁻¹ * k * b ∈ K := by simpa using nK b⁻¹ (H.inv_mem hb) k hk
    have e1 : a * k * b = a * b * (b⁻¹ * k * b) := by group
    refine ⟨?_, ?_⟩
    · show LiftObstruction.toA I I' (y (a * k * b) - y (a * k) * y b) = LiftObstruction.toA I I' (y (a * b) - y a * y b)
      rw [e1, yK _ (H.mul_mem ha hb) _ kb, yK a ha k hk]
    · show LiftObstruction.toA I I' (y (a * (b * k)) - y a * y (b * k)) = LiftObstruction.toA I I' (y (a * b) - y a * y b)
      rw [← mul_assoc, yK _ (H.mul_mem ha hb) k hk, yK b hb k hk]
  have cyc : ∀ a ∈ H, ∀ b ∈ H, ∀ d ∈ H, c (a * b) d + c a b = c a (b * d) + c b d := by
    intro a ha b hb d hd
    have ab := H.mul_mem ha hb
    have bd := H.mul_mem hb hd
    have m1 := arithmeticMulAction _ ab d hd
    have m2 := arithmeticMulAction a ha b hb
    have m3 := arithmeticMulAction a ha _ bd
    have m4 := arithmeticMulAction b hb d hd
    show LiftObstruction.toA I I' _ + LiftObstruction.toA I I' _ = LiftObstruction.toA I I' _ + LiftObstruction.toA I I' _
    rw [← LiftObstruction.toA_add m1 m2, ← LiftObstruction.toA_add m3 m4, LiftObstruction.toA_eq_iff (add_mem m1 m2) (add_mem m3 m4)]
    have n1 := LiftObstruction.near_right h𝔫I (y1 d hd) m2
    have n2 := LiftObstruction.near_left h𝔫I (y1 a ha) m4
    have e : (y (a * b * d) - y (a * b) * y d + (y (a * b) - y a * y b)) -
        (y (a * (b * d)) - y a * y (b * d) + (y (b * d) - y b * y d)) =
        -((y (a * b) - y a * y b) * y d - (y (a * b) - y a * y b)) + (y a * (y (b * d) - y b * y d) - (y (b * d) - y b * y d)) := by
      rw [mul_assoc a b d]; noncomm_ring
    rw [e]; exact add_mem (neg_mem n1) n2
  have loc' : ∀ w ∈ S, ∃ u : 𝔾 p → LiftObstruction.IdealMatrixQuotient n I I', IsLocallyConstant (fun g : (w.D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => u g) ∧
      ∀ a ∈ w.D ⊓ H.toSubgroup, ∀ b ∈ w.D ⊓ H.toSubgroup, c a b = u a + u b - u (a * b) := by
    intro w hw
    obtain ⟨ℓ, ℓc, -, ℓx, ℓmul⟩ := loc w hw
    have yc' : IsLocallyConstant fun g : (w.D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => y g :=
      LiftObstruction.isLocallyConstant_of_const oK fun a ha k hk => yK a ha.2 k hk
    refine ⟨fun g => LiftObstruction.toA I I' (ℓ g - y g), IsLocallyConstant.comp₂ ℓc yc' (fun s t => LiftObstruction.toA I I' (s - t)), ?_⟩
    intro a ha b hb
    have δ : ∀ g ∈ w.D ⊓ H.toSubgroup, ℓ g - y g ∈ (I • ⊤ : Submodule R (Mat n R)) := fun g hg => by
      have e : ℓ g - y g = (ℓ g - x g) - (y g - x g) := by abel
      rw [e]; exact sub_mem (LiftObstruction.Cong.sub_mem (ℓx g hg)) (yx g hg.2)
    have ab : a * b ∈ w.D ⊓ H.toSubgroup := Subgroup.mul_mem _ ha hb
    have mY := arithmeticMulAction a ha.2 b hb.2
    show LiftObstruction.toA I I' _ = LiftObstruction.toA I I' _ + LiftObstruction.toA I I' _ - LiftObstruction.toA I I' _
    rw [← LiftObstruction.toA_add (δ a ha) (δ b hb), ← LiftObstruction.toA_sub (add_mem (δ a ha) (δ b hb)) (δ _ ab),
      LiftObstruction.toA_eq_iff mY (sub_mem (add_mem (δ a ha) (δ b hb)) (δ _ ab))]
    have n1 := LiftObstruction.near_left h𝔫I (y1 a ha.2) (δ b hb)
    have n2 := LiftObstruction.near_right h𝔫I (y1 b hb.2) (δ a ha)
    have n3 := LiftObstruction.sq_small h𝔫I hI𝔫 (δ a ha) (δ b hb)
    have e : y (a * b) - y a * y b - (ℓ a - y a + (ℓ b - y b) - (ℓ (a * b) - y (a * b))) =
        (ℓ (a * b) - ℓ a * ℓ b) + ((y a * (ℓ b - y b) - (ℓ b - y b)) + ((ℓ a - y a) * y b - (ℓ a - y a)) +
          (ℓ a - y a) * (ℓ b - y b)) := by noncomm_ring
    rw [e]; exact add_mem (LiftObstruction.Cong.sub_mem (ℓmul a ha b hb)) (add_mem (add_mem n1 n2) n3)
  obtain ⟨u, K₁, oK₁, K₁H, kerK₁, uK₁, hu⟩ := LiftObstruction.sha_two_trivial_coefficients_eq_zero hp fxH hC hS tor oK KH nK kerK unrK cK cyc loc'
  have unrD : ∀ w ∉ S, w.IsFixed → ∀ a ∈ H, ∀ j ∈ w.I ⊓ H.toSubgroup, u (a * j) = u a + u j - u 1 := by
    intro w hw hf a ha j hj
    have jK := unrK w hw hf hj
    have h1 := hu a ha j hj.2
    have h2 := (cK a ha 1 H.one_mem j jK).2
    have h3 := hu a ha 1 H.one_mem
    rw [one_mul] at h2
    rw [mul_one] at h3
    have := congrArg (fun t => u a + u j - t) (h1.symm.trans (h2.trans h3))
    simp only [sub_sub_cancel] at this
    rw [this]; abel
  have unrDL : ∀ w ∉ S, w.IsFixed → ∀ a ∈ H, ∀ j ∈ w.I ⊓ H.toSubgroup, u (j * a) = u j + u a - u 1 := by
    intro w hw hf a ha j hj
    have jK := unrK w hw hf hj
    have h1 := hu j hj.2 a ha
    have h2 := (cK 1 H.one_mem a ha j jK).1
    have h3 := hu 1 H.one_mem a ha
    rw [one_mul] at h2 h3
    have := congrArg (fun t => u j + u a - t) (h1.symm.trans (h2.trans h3))
    simp only [sub_sub_cancel] at this
    rw [this]; abel
  obtain ⟨u', Q, K₂, hpQ, hQX, oK₂, K₂H, kerK₂, uK₂, hdu, uram⟩ :=
    LiftObstruction.twist_unram hp fxH hC hS tor oK₁ K₁H kerK₁ uK₁ unrD unrDL X
  have hc : ∀ a ∈ H, ∀ b ∈ H, c a b = u' a + u' b - u' (a * b) := fun a ha b hb => by
    rw [hdu a ha b hb]; exact hu a ha b hb
  obtain ⟨ε, hε, ε𝔫, hunit⟩ := LiftObstruction.exists_idem (n := n) 𝔫
  have hεI : ∀ i ∈ I, ε * i ∈ I' := fun i hi => h𝔫I (Ideal.mul_mem_mul ε𝔫 hi)
  have hεI0 : ∀ i ∈ I, ε * i ∈ I := fun i hi => I.mul_mem_left ε hi
  let L : 𝔾 p → Mat n R := fun g => LiftObstruction.idealMatrixQuotientOut (u' g)
  have Lm : ∀ g, L g ∈ (I • ⊤ : Submodule R (Mat n R)) := fun g => LiftObstruction.idealMatrixQuotientOut_mem _
  let z : 𝔾 p → Mat n R := fun g => y g + L g
  have z1 : ∀ a ∈ H, z a - 1 ∈ (𝔫 • ⊤ : Submodule R (Mat n R)) := fun a ha => by
    have e : z a - 1 = (y a - 1) + L a := by simp only [z]; abel
    rw [e]; exact add_mem (y1 a ha) (LiftObstruction.mono hI𝔫 (Lm a))
  have zmul : ∀ a ∈ H, ∀ b ∈ H, z (a * b) - z a * z b ∈ (I' • ⊤ : Submodule R (Mat n R)) := fun a ha b hb => by
    have mY := arithmeticMulAction a ha b hb
    have m0 : y (a * b) - y a * y b + L (a * b) - L a - L b ∈ (I' • ⊤ : Submodule R (Mat n R)) := by
      have mm := sub_mem (sub_mem (add_mem mY (Lm (a * b))) (Lm a)) (Lm b)
      rw [← LiftObstruction.toA_eq_zero_iff mm, LiftObstruction.toA_sub (sub_mem (add_mem mY (Lm (a * b))) (Lm a)) (Lm b),
        LiftObstruction.toA_sub (add_mem mY (Lm (a * b))) (Lm a), LiftObstruction.toA_add mY (Lm (a * b))]
      simp only [L, LiftObstruction.toQuotient_idealMatrixQuotientOut]
      show c a b + _ - _ - _ = 0
      rw [hc a ha b hb]; abel
    have n1 := LiftObstruction.near_left h𝔫I (y1 a ha) (Lm b)
    have n2 := LiftObstruction.near_right h𝔫I (y1 b hb) (Lm a)
    have n3 := LiftObstruction.sq_small h𝔫I hI𝔫 (Lm a) (Lm b)
    have e : z (a * b) - z a * z b = (y (a * b) - y a * y b + L (a * b) - L a - L b) -
        ((y a * L b - L b) + (L a * y b - L a) + L a * L b) := by simp only [z]; noncomm_ring
    rw [e]; exact sub_mem m0 (add_mem (add_mem n1 n2) n3)
  have zone : (1 - ε) • (z 1 - 1) ∈ (I' • ⊤ : Submodule R (Mat n R)) := by
    have h := zmul 1 H.one_mem 1 H.one_mem
    rw [mul_one] at h
    exact LiftObstruction.idem_part hε hunit (z1 1 H.one_mem) h
  have zfix : ∀ g ∈ K, g ∈ K₂ → z g = z 1 := fun g hgK hgK₂ => by
    have e1 := yK 1 H.one_mem g hgK
    have e2 := uK₂ 1 H.one_mem g hgK₂
    rw [one_mul] at e1 e2
    simp only [z, L, e1, e2]
  have uc : IsLocallyConstant fun g : H => u' g := LiftObstruction.isLocallyConstant_of_const oK₂ uK₂
  have zc : IsLocallyConstant fun g : H => z g :=
    IsLocallyConstant.comp₂ yc uc (fun s t => s + LiftObstruction.idealMatrixQuotientOut t)
  let x' : 𝔾 p → Mat n R := fun g => ε • x g + (1 - ε) • z g
  have xε : ∀ g, ε • x' g = ε • x g := fun g => LiftObstruction.eps_part hε _ _
  have xP : ∀ g (B : Mat n R), (1 - ε) • (x' g - B) = (1 - ε) • (z g - B) := fun g B => by
    rw [smul_sub, smul_sub, LiftObstruction.P_part hε]
  have x'1 : ∀ g ∈ H, x' g - 1 ∈ (𝔫 • ⊤ : Submodule R (Mat n R)) := fun g hg => LiftObstruction.split_near hε (xres g hg) (z1 g hg)
  have one𝔫 : (1 : Mat n R) - 1 ∈ (𝔫 • ⊤ : Submodule R (Mat n R)) := by rw [sub_self]; exact zero_mem _
  have fixed1 : ∀ g ∈ H, Cong (I • ⊤) (x g) 1 → z g = z 1 → Cong (I' • ⊤) (x' g) 1 := fun g hg h0 hz =>
    LiftObstruction.cong_split hε hεI hunit h0 (xε g) rfl (by rw [xP, hz]; exact zone) one𝔫
  refine ⟨x', Q, hpQ, hQX, IsLocallyConstant.comp₂ cont zc (fun s t => ε • s + (1 - ε) • t), ?_, ?_, ?_, ?_⟩
  · intro g hg h1
    exact fixed1 g hg (fx g hg h1) (zfix g (kerK g hg h1) (kerK₂ g hg h1))
  · intro g hg
    refine LiftObstruction.cong_split hε hεI0 hunit (LiftObstruction.cong_refl I (x g)) (xε g) rfl ?_ (xres g hg)
    rw [xP]
    have e : z g - x g = (y g - x g) + L g := by simp only [z]; abel
    rw [e]; exact LiftObstruction.scal_mem (fun i hi => I.mul_mem_left _ hi) (add_mem (yx g hg) (Lm g))
  · intro g hg h hh
    refine LiftObstruction.cong_split hε hεI hunit (mul g hg h hh) (xε _) ?_ ?_ (LiftObstruction.one_near (x'1 g hg) (x'1 h hh))
    · show ε • ((ε • x g + (1 - ε) • z g) * (ε • x h + (1 - ε) • z h)) = ε • (x g * x h)
      rw [LiftObstruction.mul_split hε, LiftObstruction.eps_part hε]
    · rw [xP]
      show (1 - ε) • (z (g * h) - (ε • x g + (1 - ε) • z g) * (ε • x h + (1 - ε) • z h)) ∈ _
      rw [LiftObstruction.mul_split hε, smul_sub, LiftObstruction.P_part hε, ← smul_sub]
      exact LiftObstruction.scal_mem (fun i hi => I'.mul_mem_left _ hi) (zmul g hg h hh)
  · intro w hw hf hQ g hg
    have e2 := uram w hw hf hQ 1 H.one_mem g hg
    have e1 := yK 1 H.one_mem g (unrK w hw hf hg)
    rw [one_mul] at e1 e2
    exact fixed1 g hg.2 (unr w hw g hg) (by simp only [z, L, e1, e2])

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
