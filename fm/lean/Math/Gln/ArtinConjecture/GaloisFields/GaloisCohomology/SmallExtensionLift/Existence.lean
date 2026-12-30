import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SmallExtensionLift.LocalData
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements ArtinGalois.Data
open scoped Matrix Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.QuadraticCharacterAdjoint
section
variable {p : ℕ} [hp : Fact p.Prime] {δ s : Qb} {F : Fld} {A : Type} [CommRing A] {J : Ideal A} {T : Finset ℕ}
  {F₀ : Fld} {V : Finset (Ideal Zb)} {D : Type} [CommRing D] {ρl : Ideal Zb → G → GL (Fin p) D} {f : D →+* A}
  {r : G → GL (Fin p) (A ⧸ J)}

theorem main (h : Hyp p δ s F A J T F₀ V D ρl f r) (hC : CharactersWithLocalConditions.Chebotarev) (hL : LemmaB1_1) (hOE : ObstructionCocycleExists)
    (hOK : LiftOfCoboundaryDefect) (hDC : LiftsDifferByCocycle) (hLU : LocUnr) :
    ∃ (r' : G → GL (Fin p) A) (B : Finset ℕ), (∀ l ∈ B, l.Prime) ∧ Disjoint B T ∧ IsLift δ s F r' ∧
      Over (Gal F) J r' r ∧ Std δ F₀ F V ρl f r' ∧
      UnrOff δ F (fun P => (p : Zb) ∈ P ∨ ∃ l ∈ B, (l : Zb) ∈ P) r' ∧
      ∀ x : Matrix (Fin p) (Fin p) J, ∃ g ∈ Gal (kF δ F), (r' g).val = op J x := by
  obtain ⟨ρ₁, h1, h3⟩ := exists_lift_over_of_unobstructed h hL hOE hOK hLU
  let _ : Module (ZMod p) (Matrix (Fin p) (Fin p) J) := AddCommGroup.zmodModule (hpx h)
  haveI := h.fin
  haveI : Fintype (Matrix (Fin p) (Fin p) J) := Fintype.ofFinite _
  have fF : FiniteDimensional ℚ F := h.ok.tr.1
  have hact : Act p (actAddMonoidHom (J := J) (n := p) δ s) F :=
    act_Act p h.p7 (sqδ h.ok) (δ0 h.ok) (sqs h.ok) (s0 h.ok) fF
  have hpT := h.pT
  obtain ⟨Zq, Bq, xq, ψ, hBq, hZq, hdq, hSq⟩ := aux_family hC fF (Kf_fd (p := p) (δ := δ) (s := s) fF) le_Kf cyc_le_Kf
    (insert p T) (fun l hl => by rcases Finset.mem_insert.1 hl with rfl | hl; exacts [hp.out, h.Tp l hl])
    (Finset.mem_insert_self _ _) (Finset.univ : Finset (Matrix (Fin p) (Fin p) J))
  obtain ⟨ZP, hZP1, hZP2, hZP3⟩ := reps fF (fun P => P.IsMaximal ∧ (p : Zb) ∈ P ∧
    ∃ P₀ ∈ V, ∃ g ∈ Gal (kF δ F₀), P = g • P₀) {p} (fun P hP => ⟨hP.1, fun h' => h' p (by simp) hp.out hP.2.1⟩)
  obtain ⟨ZT, hZT1, hZT2, hZT3⟩ := reps fF (fun P => P.IsMaximal ∧ ∃ l ∈ T, (l : Zb) ∈ P) T (fun P hP =>
    ⟨hP.1, fun h' => by obtain ⟨l, hl, hlP⟩ := hP.2; exact h' l hl (h.Tp l hl) hlP⟩)
  have pT_not : ∀ P ∈ ZT, (p : Zb) ∉ P := fun P hP hpP => by
    obtain ⟨hm, l, hl, hlP⟩ := hZT1 P hP
    exact hpT (prime_unique hm.ne_top hp.out (h.Tp l hl) hpP hlP ▸ hl)
  have pQ_not : ∀ Q ∈ Zq, (p : Zb) ∉ Q := fun Q hQ => (hZq Q hQ).2.2.1 p (Finset.mem_insert_self _ _)
  have TQ_not : ∀ Q ∈ Zq, ∀ l ∈ T, (l : Zb) ∉ Q := fun Q hQ l hl =>
    (hZq Q hQ).2.2.1 l (Finset.mem_insert_of_mem hl)
  have nTP : ∀ P ∈ ZT, P ∉ ZP := fun P hP h' => pT_not P hP (hZP1 P h').2.1
  have nQP : ∀ Q ∈ Zq, Q ∉ ZP := fun Q hQ h' => pQ_not Q hQ (hZP1 Q h').2.1
  have nQT : ∀ Q ∈ Zq, Q ∉ ZT := fun Q hQ h' => by
    obtain ⟨-, l, hl, hlQ⟩ := hZT1 Q h'; exact TQ_not Q hQ l hl hlQ
  have dP := fun P (hP : P ∈ ZP) => exists_localData_above_p h hDC h1 h3 (hZP1 P hP).2.2
  have dT := fun P (hP : P ∈ ZT) => exists_localData_away_from_p h hDC hLU h1 h3 (hZT1 P hP).1 (pT_not P hP)
  have dQ := fun Q (hQ : Q ∈ Zq) => exists_localData_away_from_p h hDC hLU h1 h3 (hZq Q hQ).1 (pQ_not Q hQ)
  choose! σP zP hσP using dP
  choose! σT zT hσT using dT
  choose! σQ zQ hσQ using dQ
  let cv : Ideal Zb → G → Matrix (Fin p) (Fin p) J := fun P =>
    if P ∈ ZP then zP P else if P ∈ ZT then zT P else fun g => zQ P g + ψ P g • xq P
  have trivQ : ∀ Q ∈ Zq, ∀ g ∈ AutomorphyLiftingStatement.loc F Q, ∀ x, actAddMonoidHom (J := J) (n := p) δ s g x = x := fun Q hQ g hg x => by
    obtain ⟨-, e1, e2⟩ := mem_Kf ((hZq Q hQ).2.2.2.1 hg)
    exact act_triv e1 e2 x
  have cvZ : ∀ P ∈ ZP ∪ ZT ∪ Zq, Z1 (AutomorphyLiftingStatement.loc F P) (fun g => actAddMonoidHom δ s g) (cv P) ∧ IsLocallyConstantOnSubgroup (AutomorphyLiftingStatement.loc F P) (cv P) := by
    intro P hP
    by_cases h1P : P ∈ ZP
    · simp only [cv, if_pos h1P]; exact ⟨(hσP P h1P).2.2.1, (hσP P h1P).2.2.2.1⟩
    by_cases h2P : P ∈ ZT
    · simp only [cv, if_neg h1P, if_pos h2P]; exact ⟨(hσT P h2P).2.2.1, (hσT P h2P).2.2.2.1⟩
    have hQ : P ∈ Zq := by simpa [Finset.mem_union, h1P, h2P] using hP
    simp only [cv, if_neg h1P, if_neg h2P]
    obtain ⟨-, -, -, -, hψh, ⟨N2, fN2, hN2⟩, -⟩ := hZq P hQ
    obtain ⟨-, -, hz, ⟨N1, fN1, hN1⟩, -⟩ := hσQ P hQ
    refine ⟨fun g hg k hk => ?_, N1 ⊔ N2, fd_sup fN1 fN2, fun g hg u hu => ?_⟩
    · dsimp only
      rw [hz g hg k hk, hψh g hg k hk, map_add, trivQ P hQ g hg (ψ P k • xq P), add_smul]; abel
    · have hu' := (mem_Gal_sup (k := N1) (k' := N2)).1 hu.2
      dsimp only; rw [hN1 g hg u ⟨hu.1, hu'.1⟩, hN2 g hg u ⟨hu.1, hu'.2⟩]
  have cls : ∀ P ∈ ZP ∪ ZT ∪ Zq, P ∈ ZP ∨ P ∈ ZT ∨ P ∈ Zq := fun P hP => by
    simpa [Finset.mem_union, or_assoc] using hP
  have mx : ∀ P ∈ ZP ∪ ZT ∪ Zq, P.IsMaximal := fun P hP => by
    rcases cls P hP with h' | h' | h'
    exacts [(hZP1 P h').1, (hZT1 P h').1, (hZq P h').1]
  have hZd : ∀ P ∈ ZP ∪ ZT ∪ Zq, ∀ P' ∈ ZP ∪ ZT ∪ Zq, LieOverSamePlace F P P' → P = P' := by
    intro P hP P' hP' hs
    have hs' := samePl_same (mx P hP) (mx P' hP') hs
    rcases cls P hP with a | a | a <;> rcases cls P' hP' with b | b | b
    · exact hZP2 P a P' b hs'
    · exact absurd ((same_iff hs' p).1 (hZP1 P a).2.1) (pT_not P' b)
    · exact absurd ((same_iff hs' p).1 (hZP1 P a).2.1) (pQ_not P' b)
    · exact absurd ((same_iff hs' p).2 (hZP1 P' b).2.1) (pT_not P a)
    · exact hZT2 P a P' b hs'
    · obtain ⟨-, l, hl, hlP⟩ := hZT1 P a
      exact absurd ((same_iff hs' l).1 hlP) (TQ_not P' b l hl)
    · exact absurd ((same_iff hs' p).2 (hZP1 P' b).2.1) (pQ_not P a)
    · obtain ⟨-, l, hl, hlP⟩ := hZT1 P' b
      exact absurd ((same_iff hs' l).2 hlP) (TQ_not P a l hl)
    · exact hdq P a P' b hs'
  obtain ⟨w, hw, hws, hwloc⟩ := exists_global_cocycle_of_local_cocycles (actAddMonoidHom δ s) hL hact (ZP ∪ ZT ∪ Zq) mx hZd cv cvZ
  obtain ⟨hr'1, hr'2⟩ := combinedRelationPoly_lift h h1 h3 hw hws
  obtain ⟨j, hj⟩ := krull_J h.complete₅ J h.fin
  obtain ⟨m0, hm0⟩ := unr_ae hj hr'1.cont
  refine ⟨fun g => opU J h.jj (w g) * ρ₁ g, ((Finset.range (m0 + 1)).filter fun l => l.Prime ∧ l ∉ T) ∪ Bq,
    fun l hl => ?_, Finset.disjoint_left.2 fun l hl hlT => ?_, hr'1, hr'2, ?_, ?_, ?_⟩
  · rcases Finset.mem_union.1 hl with h' | h'
    exacts [(Finset.mem_filter.1 h').2.1, (hBq l h').1]
  · rcases Finset.mem_union.1 hl with h' | h'
    exacts [(Finset.mem_filter.1 h').2.2 hlT, (hBq l h').2 (Finset.mem_insert_of_mem hlT)]
  ·
    intro P₀ hP₀ g hg
    have hg0 := (mem_gal_adjoin_iff.1 hg)
    have hmax : (g • P₀).IsMaximal := smulMax g (h.pl.max P₀ hP₀).1
    have hpg : (p : Zb) ∈ g • P₀ := (show Same F₀ P₀ (g • P₀) from ⟨g, hg0.1, rfl⟩).nat (h.pl.max P₀ hP₀).2
    obtain ⟨P', hP', u, hu, hPu⟩ := hZP3 (g • P₀) ⟨hmax, hpg, P₀, hP₀, g, hg, rfl⟩
    obtain ⟨hl', ho, -, -, hrel, P₀', hP₀', g', hg', hP'eq, R, hR⟩ := hσP P' hP'
    obtain ⟨m, hm⟩ := hwloc P' (Finset.mem_union_left _ (Finset.mem_union_left _ hP'))
    simp only [cv, if_pos hP'] at hm
    obtain ⟨X, hX⟩ := conj_data h hDC inf_le_right hl' ho hrel hm
    have hg'0 := mem_gal_adjoin_iff.1 hg'
    have eP : P₀ = (g⁻¹ * u * g') • P₀' := by rw [mul_smul, mul_smul, ← hP'eq, ← hPu, inv_smul_smul]
    have hdF₀ : g⁻¹ * u * g' ∈ Gal F₀ :=
      (Gal F₀).mul_mem ((Gal F₀).mul_mem ((Gal F₀).inv_mem hg0.1) (Gal_anti h.le hu)) hg'0.1
    have e0 : P₀' = P₀ := h.pl.inj P₀' hP₀' P₀ hP₀ ⟨_, hdF₀, eP⟩
    rw [e0] at hR eP
    set d := g⁻¹ * u * g' with hd
    have hdD : d ∈ AutomorphyLiftingStatement.loc F₀ P₀ := ⟨eP.symm, hdF₀⟩
    have hdk : d ∈ Gal (kF δ F₀) := Gal_anti (show kF δ F₀ ≤ compositumField δ s F₀ from
      sup_le le_sup_left (le_sup_right.trans' (IntermediateField.adjoin.mono _ _ _ (by simp)))) (h.pl.spl P₀ hP₀ hdD)
    have hdl : d ∈ AutomorphyLiftingStatement.loc (kF δ F₀) P₀ := ⟨hdD.1, hdk⟩
    have huδ : u δ = δ := by
      have : u = g * d * g'⁻¹ := by rw [hd]; group
      rw [this, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      have e3 : g'⁻¹ δ = δ := by
        conv_lhs => rw [← hg'0.2]
        simp
      rw [e3, (mem_gal_adjoin_iff.1 hdk).2, hg0.2]
    have hτ : ∀ a ∈ AutomorphyLiftingStatement.loc (kF δ F₀) P₀, ∀ b ∈ AutomorphyLiftingStatement.loc (kF δ F₀) P₀, push f (ρl P₀) (a * b) = push f (ρl P₀) a * push f (ρl P₀) b := fun a ha b hb => by
      rw [(h.lc P₀ hP₀).1 a ha b hb, chi_eq_one_of_fixed (mem_gal_adjoin_iff.1 ha.2).2, th1]
    have hτ1 : push f (ρl P₀) 1 = 1 := by
      have := hτ 1 (one_mem _) 1 (one_mem _); rw [mul_one] at this
      exact (mul_eq_left.1 this.symm)
    have hτi : push f (ρl P₀) d⁻¹ = (push f (ρl P₀) d)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← hτ _ (inv_mem hdl) _ hdl, inv_mul_cancel, hτ1])
    refine ⟨(opU J h.jj (w u) * ρ₁ u) * X * R * (push f (ρl P₀) d)⁻¹, fun x hx => ?_⟩
    have hx0 := mem_gal_adjoin_iff.1 hx.2
    have hxl : x ∈ AutomorphyLiftingStatement.loc F (g • P₀) := ⟨hx.1, hx0.1⟩
    have hy := (conj_mem_loc_adjoin h hP₀ hg hxl).1
    rw [hPu] at hxl
    have hk := conj_loc hu hxl
    have hkδ : (u⁻¹ * x * u) δ = δ := by
      have e3 : u⁻¹ δ = δ := by conv_lhs => rw [← huδ]
                                simp
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, huδ, hx0.2, e3]
    have e := conj_id (r' := fun g => opU J h.jj (w g) * ρ₁ g) hr'1.hom hu hx0.1 hx0.2
    have e1 := hX _ hk
    rw [chi_eq_one_of_fixed hkδ, th1, hR _ hk] at e1
    rw [chi_eq_one_of_fixed huδ, th1] at e
    have e2 : g'⁻¹ * (u⁻¹ * x * u) * g' = d⁻¹ * (g⁻¹ * x * g) * d := by rw [hd]; group
    rw [e2, hτ _ ((AutomorphyLiftingStatement.loc (kF δ F₀) P₀).mul_mem (inv_mem hdl) hy) _ hdl, hτ _ (inv_mem hdl) _ hy, hτi] at e1
    dsimp only; rw [e, e1]; group
  ·
    intro P hP hS x hx
    have hpP : (p : Zb) ∉ P := fun e => hS (Or.inl e)
    have hxu := h.unr P hP hpP x hx
    refine ⟨?_, hxu.2⟩
    have := hP
    obtain ⟨l, hl, hlP⟩ := exists_prime_under P
    by_cases hlT : l ∈ T
    · obtain ⟨P', hP', u, hu, rfl⟩ := hZT3 P ⟨hP, l, hlT, hlP⟩
      obtain ⟨hl', ho, -, -, hrel, hunr⟩ := hσT P' hP'
      obtain ⟨m, hm⟩ := hwloc P' (Finset.mem_union_left _ (Finset.mem_union_right _ hP'))
      simp only [cv, if_neg (nTP P' hP'), if_pos hP'] at hm
      obtain ⟨X, hX⟩ := conj_data h hDC inf_le_right hl' ho hrel hm
      have hk : u⁻¹ * x * u ∈ Ine P' ⊓ Gal F :=
        ⟨mem_Ine_smul.1 hx.1, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hu) hx.2) hu⟩
      have hkδ := (h.unr P' (hZT1 P' hP').1 (pT_not P' hP') _ hk).2
      have e1 := hX _ ⟨Ine_le_Dec P' hk.1, hk.2⟩
      rw [hunr _ hk, mul_one, chi_eq_one_of_fixed hkδ, th1, mul_inv_cancel] at e1
      have e := conj_id (r' := fun g => opU J h.jj (w g) * ρ₁ g) hr'1.hom hu hx.2 hxu.2
      dsimp only; rw [e, e1, th_one', mul_one, mul_inv_cancel]
    · have hlt : m0 < l := by
        by_contra hle; push Not at hle
        exact hS (Or.inr ⟨l, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hl, hlT⟩),
          hlP⟩)
      exact hm0 P hP l hl hlt hlP x hx (by rw [hr'2 x hx.2]; exact hxu.1)
  ·
    intro x0
    obtain ⟨Q, hQ, hxq⟩ := hSq x0 (Finset.mem_univ _)
    obtain ⟨-, -, -, hQK, -, -, τ, hτ, hτ1⟩ := hZq Q hQ
    obtain ⟨-, -, -, -, hrel, hunr⟩ := hσQ Q hQ
    have hτl : τ ∈ AutomorphyLiftingStatement.loc F Q := ⟨Ine_le_Dec Q hτ.1, hτ.2⟩
    obtain ⟨m, hm⟩ := hwloc Q (Finset.mem_union_right _ hQ)
    have e := hm τ hτl
    simp only [cv, if_neg (nQP Q hQ), if_neg (nQT Q hQ), trivQ Q hQ τ hτl, sub_self, hτ1, one_smul, hxq] at e
    obtain ⟨-, hτδ, -⟩ := mem_Kf (hQK hτl)
    refine ⟨τ, mem_gal_adjoin_iff.2 ⟨hτ.2, hτδ⟩, ?_⟩
    have ew : w τ = x0 + zQ Q τ := by rw [sub_eq_zero.1 e, add_comm]
    show (opU J h.jj (w τ) * ρ₁ τ).val = op J x0
    rw [ew, oneAddUnit_add, mul_assoc, ← hrel τ hτl, hunr τ hτ, mul_one, oneAddUnit_val]
end
end ArtinGaloisProofs.QuadraticCharacterAdjoint
