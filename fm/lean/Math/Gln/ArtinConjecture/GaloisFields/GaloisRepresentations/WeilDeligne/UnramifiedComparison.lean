import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.ConjugateRestrictions
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilGroupInducedCharacters
open ArtinGalois.Par ArtinGalois.EL
open LocalCorrespondence (WD)
open scoped Matrix

theorem comm_of_conj {W : Type} {m : ℕ} (A B : W → Matrix (Fin m) (Fin m) ℂ) (G : GL (Fin m) ℂ)
    (h : ∀ w, A w * G.val = G.val * B w) (hB : ∀ a b, B a * B b = B b * B a) : ∀ a b, A a * A b = A b * A a := by
  have hc : G.val * G⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hc' : G⁻¹.val * G.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hA : ∀ w, A w = G.val * B w * G⁻¹.val := fun w => by
    rw [← h, Matrix.mul_assoc, hc, Matrix.mul_one]
  intro a b
  rw [hA, hA]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G⁻¹.val G.val, hc', Matrix.one_mul, ← Matrix.mul_assoc G⁻¹.val G.val, hc', Matrix.one_mul,
    ← Matrix.mul_assoc (B _) (B _), hB, Matrix.mul_assoc]

theorem ind_comm (hL : LocalCorrespondence.LLC) {x : LocalCorrespondence.LF} {n k d : ℕ} {y : Fin k → LocalCorrespondence.LF} {e : ∀ i, LocalCorrespondence.Ext x (y i)}
    {U : ∀ i, WD (y i) d} {V : WD x n} (hind : WD.IsInd e U V) (hab : ∀ i, Abel (U i) ∧ ArtinGalois.AbelianUnramifiedComparison.Unram (e i))
    {N : ℕ} (hN : ∀ i, (e i).deg ∣ N) (w₁ w₂ : x.W) (h₁ : w₁ ∈ DegreeDivisibleSubgroup₂ x N) (h₂ : w₂ ∈ DegreeDivisibleSubgroup₂ x N) :
    V.ρ w₁ * V.ρ w₂ = V.ρ w₂ * V.ρ w₁ := by
  obtain ⟨-, j, hspan, hj⟩ := hind
  have key : ∀ i (g : x.W), (V.ρ w₁ * V.ρ w₂ - V.ρ w₂ * V.ρ w₁) * (V.ρ g * j i) = 0 := by
    intro i g
    have hm : ∀ w ∈ DegreeDivisibleSubgroup₂ x N, ∃ u, V.ρ (g⁻¹ * w * g) * j i = j i * (U i).ρ u := by
      intro w hw
      have hw0 : g⁻¹ * w * g ∈ DegreeDivisibleSubgroup₂ x N := by
        simpa using (inferInstance : (DegreeDivisibleSubgroup₂ x N).Normal).conj_mem w hw g⁻¹
      obtain ⟨u, hu⟩ := Wf_le hL (hab i).2 (Wf_mono (hN i) hw0)
      exact ⟨u, (hj i).2 u _ (hu ▸ im_iota hL (e i) u)⟩
    have e1 : ∀ a b : x.W, V.ρ a * V.ρ b * V.ρ g = V.ρ g * (V.ρ (g⁻¹ * a * g) * V.ρ (g⁻¹ * b * g)) := by
      intro a b
      simp only [← map_mul]
      congr 1
      group
    have e2 : ∀ a b : x.W, ∀ ua ub, V.ρ (g⁻¹ * a * g) * j i = j i * (U i).ρ ua →
        V.ρ (g⁻¹ * b * g) * j i = j i * (U i).ρ ub →
        V.ρ a * V.ρ b * (V.ρ g * j i) = V.ρ g * (j i * ((U i).ρ ua * (U i).ρ ub)) := by
      intro a b ua ub ha hb
      calc V.ρ a * V.ρ b * (V.ρ g * j i) = (V.ρ a * V.ρ b * V.ρ g) * j i := by
            simp only [Matrix.mul_assoc]
        _ = V.ρ g * (V.ρ (g⁻¹ * a * g) * V.ρ (g⁻¹ * b * g)) * j i := by rw [e1]
        _ = V.ρ g * (V.ρ (g⁻¹ * a * g) * (V.ρ (g⁻¹ * b * g) * j i)) := by simp only [Matrix.mul_assoc]
        _ = V.ρ g * (j i * ((U i).ρ ua * (U i).ρ ub)) := by
            rw [hb, ← Matrix.mul_assoc (V.ρ (g⁻¹ * a * g)), ha, Matrix.mul_assoc]
    obtain ⟨u₁, hu₁⟩ := hm w₁ h₁
    obtain ⟨u₂, hu₂⟩ := hm w₂ h₂
    rw [Matrix.sub_mul, e2 w₁ w₂ u₁ u₂ hu₁ hu₂, e2 w₂ w₁ u₂ u₁ hu₂ hu₁, (hab i).1 u₁ u₂, sub_self]
  have htop : ⊤ ≤ LinearMap.ker (V.ρ w₁ * V.ρ w₂ - V.ρ w₂ * V.ρ w₁).mulVecLin := by
    rw [← hspan]
    refine iSup_le fun i => iSup_le fun g => ?_
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, key i g,
      Matrix.zero_mulVec]
  refine mat_ext fun v => ?_
  have := htop (Submodule.mem_top (x := v))
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at this
  exact this

theorem mem_W_deg (hL : LocalCorrespondence.LLC) {x z : LocalCorrespondence.LF} {e : LocalCorrespondence.Ext x z} (hu : ArtinGalois.AbelianUnramifiedComparison.Unram e) (a : z.W) :
    iota hL e a ∈ DegreeDivisibleSubgroup₂ x e.deg := by
  rw [mem_Wf, deg_im hu (im_iota hL e a)]
  exact Dvd.intro _ rfl

theorem ind_comm' (hL : LocalCorrespondence.LLC) (hA : WDa) (hB : WDb) {x : LocalCorrespondence.LF} {n N : ℕ} {V V' : WD x n}
    (hV : ∀ w₁ w₂ : x.W, w₁ ∈ DegreeDivisibleSubgroup₂ x N → w₂ ∈ DegreeDivisibleSubgroup₂ x N → V.ρ w₁ * V.ρ w₂ = V.ρ w₂ * V.ρ w₁)
    (hres : ∃ (z : LocalCorrespondence.LF) (e' : LocalCorrespondence.Ext x z), ArtinGalois.AbelianUnramifiedComparison.Unram e' ∧ e'.deg = N ∧ ∀ R R' : WD z n, WD.IsRes e' V R →
      WD.IsRes e' V' R' → ∀ μ : z.W →* ℂˣ, IsOpen {w | μ w = 1} → mult R μ = mult R' μ)
    (w₁ w₂ : x.W) (h₁ : w₁ ∈ DegreeDivisibleSubgroup₂ x N) (h₂ : w₂ ∈ DegreeDivisibleSubgroup₂ x N) : V'.ρ w₁ * V'.ρ w₂ = V'.ρ w₂ * V'.ρ w₁ := by
  obtain ⟨z, e', hu, hd, hm⟩ := hres
  obtain ⟨R, hR⟩ := res_ex e' V
  obtain ⟨R', hR'⟩ := res_ex e' V'
  have hRc : ∀ a b, R.ρ a * R.ρ b = R.ρ b * R.ρ a := fun a b =>
    res_comm hL hR a b (hV _ _ (hd ▸ mem_W_deg hL hu a) (hd ▸ mem_W_deg hL hu b))
  have htr := ab_eq hA hB R R' hRc (hm R R' hR hR')
  obtain ⟨h, G, hG⟩ := (hA z).1 n n R' R htr.symm
  have hG' : ∀ w, R'.ρ w * G.val = G.val * R.ρ w := hG
  have hR'c := comm_of_conj (fun w => R'.ρ w) (fun w => R.ρ w) G hG' hRc
  obtain ⟨u₁, rfl⟩ := Wf_le hL hu (hd ▸ h₁)
  obtain ⟨u₂, rfl⟩ := Wf_le hL hu (hd ▸ h₂)
  exact res_comm' hL hR' u₁ u₂ (hR'c u₁ u₂)

end ArtinGaloisProofs.WeilGroupInducedCharacters

open ArtinGalois.Par ArtinGalois.EL ArtinGaloisProofs.WeilGroupInducedCharacters in
theorem ArtinGalois.AbelianUnramifiedComparison.weilRepFifthReduction_holds : ArtinGalois.AbelianUnramifiedComparison.WeilRepFifthReduction := by
  intro hL hA hB _ x n V V' k y e d U hind hab hres
  set N := ∏ i, (e i).deg with hNdef
  have hN0 : 0 < N := Finset.prod_pos fun i _ => deg_pos (hab i).2
  have hN : ∀ i, (e i).deg ∣ N := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hV := ind_comm hL hind hab hN
  have hV' := ind_comm' hL hA hB hV (hres N hN0)
  funext w
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd (LocalCorrespondence.LF.deg w).natAbs N := ⟨_, rfl⟩
  have hg0 : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_right _ hN0
  obtain ⟨z, e', hu, hd, hm⟩ := hres g hg0
  obtain ⟨R, hR⟩ := res_ex e' V
  obtain ⟨R', hR'⟩ := res_ex e' V'
  have hwg : w ∈ DegreeDivisibleSubgroup₂ x e'.deg := by
    rw [mem_Wf, hd, Int.natCast_dvd, hgdef]
    exact Nat.gcd_dvd_left _ _
  obtain ⟨w', rfl⟩ := Wf_le hL hu hwg
  rw [← res_tr hL hR, ← res_tr hL hR']
  set H := (DegreeDivisibleSubgroup₂ x N).comap (iota hL e') with hH
  refine tr_eq_at hA hB R R' H (fun a ha b hb => res_comm hL hR a b (hV _ _ ha hb))
    (fun a ha b hb => res_comm hL hR' a b (hV' _ _ ha hb)) w' ?_ ?_ (hm R R' hR hR')
  · intro h hh
    show iota hL e' (w'⁻¹ * h * w') ∈ DegreeDivisibleSubgroup₂ x N
    rw [map_mul, map_mul, map_inv]
    simpa using (inferInstance : (DegreeDivisibleSubgroup₂ x N).Normal).conj_mem _ hh (iota hL e' w')⁻¹
  · intro u
    have hdw : LocalCorrespondence.LF.deg (iota hL e' w') = g * LocalCorrespondence.LF.deg w' := by rw [deg_im hu (im_iota hL e' w'), hd]
    obtain ⟨N', hN'⟩ : g ∣ N := hgdef ▸ Nat.gcd_dvd_right _ _
    have hN'0 : 0 < N' := by
      rcases Nat.eq_zero_or_pos N' with h0 | h0
      · rw [h0, mul_zero] at hN'; omega
      · exact h0
    have hcop : Int.gcd (LocalCorrespondence.LF.deg w') N' = 1 := by
      have h1 : g = g * Nat.gcd (LocalCorrespondence.LF.deg w').natAbs N' := by
        conv_lhs => rw [hgdef, hdw, hN', Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
      have h2 : g * 1 = g * Nat.gcd (LocalCorrespondence.LF.deg w').natAbs N' := by rw [mul_one]; exact h1
      have h3 := (Nat.eq_of_mul_eq_mul_left hg0 h2).symm
      rw [Int.gcd, Int.natAbs_natCast]
      exact h3
    obtain ⟨a, ha⟩ := solve (c := LocalCorrespondence.LF.deg u) hN'0 hcop
    refine ⟨a, (w' ^ a)⁻¹ * u, ?_, (mul_inv_cancel_left _ _).symm⟩
    show iota hL e' ((w' ^ a)⁻¹ * u) ∈ DegreeDivisibleSubgroup₂ x N
    rw [mem_Wf, deg_im hu (im_iota hL e' _), hd, deg_mul, deg_inv, deg_pow, hN', Nat.cast_mul]
    refine mul_dvd_mul_left _ ?_
    have : -(↑a * LocalCorrespondence.LF.deg w') + LocalCorrespondence.LF.deg u = LocalCorrespondence.LF.deg u - ↑a * LocalCorrespondence.LF.deg w' := by ring
    rw [this]
    exact ha
