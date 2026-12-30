import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.TypeEquationsFromCongruences
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.LiftingTheoremA
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.UnitaryFormTowers
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting
namespace UnitaryLevelSystem

theorem step1 (hU : AutomorphyLifting.UnitaryFormsExistOddRank) (hA : AutomorphyLifting.T.AutOf0) (hI : AutomorphyLifting.LR.T.InterpolationModPower) (hAt : PolarisedDeformation.K.At) (hLo : PolarisedDeformation.K.Lo)
    (hGl : BaseChangeAndInduction.Glob) {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {R : Rep n (Ol l)} {P : Ideal Zb} (hP : P.IsMaximal) (β : SymplecticTransfer.Blocks n) (k : ℕ)
    (hRg : PolarisedDeformation.Rg π) (hW : π.Wt 0) (hAtt : PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) R) (hln : n < l) (hB : IsDefiniteUnitaryBaseField l n K)
    (hIrr : Irr (Gal K) (red R)) (hlP : (l : Zb) ∉ P) (hsP : PolarisedDeformation.Spl K P)
    (hfix : AutomorphicRepresentationsGL.Fixes (π.loc (PolarisedDeformation.pt K P hP).v) (AutomorphicTensorProduct.Par _ β))
    (hq : Ideal.absNorm (PolarisedDeformation.pt K P hP).v.asIdeal ≡ 1 [MOD l ^ k]) :
    ∀ g ∈ Ine P ⊓ Gal K, tyI (fun j : Fin n => (Finset.univ.filter fun i => (β.blk i : ℕ) = j).card)
      (fun _ => (1 : Ol l)) (R g).val ≤ Ideal.span {(l : Ol l) ^ (k - 1)} := by
  have hn0 : 0 < n := lt_trans zero_lt_one hRg.one
  have hunit : π.Unitary := hRg.conjSelfDual₂.1
  have hfd : FiniteDimensional ℚ K := inferInstance
  obtain ⟨B, hB'⟩ := (hLo n K π P hn0 hRg.fd hunit).2.2.1
  obtain ⟨S⟩ := setup0_ex (l := l) hP hlP hsP B
  obtain ⟨wP, hwP⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P hP).v = w := ⟨_, rfl⟩
  have hapP : ∀ w ∈ S.Q, Apart (PolarisedDeformation.kp K) w wP := fun w hw => hwP ▸ S.apP w hw
  have hgdP : Gd (PolarisedDeformation.kp K) S.T wP := hwP ▸ S.gdP
  have hgdP0 : Gd (PolarisedDeformation.kp K) ∅ wP := hwP ▸ S.good_basePlace
  have hsph : ∀ w'' : Pl K, Gd (PolarisedDeformation.kp K) ∅ w'' → Apart (PolarisedDeformation.kp K) w'' wP →
      (∀ q ∈ S.Q, Apart (PolarisedDeformation.kp K) w'' q) → ∀ P'', Ov w'' P'' → Off B P'' := hwP ▸ S.sph
  have hfix' : AutomorphicRepresentationsGL.Fixes (π.loc wP) (AutomorphicTensorProduct.Par wP β) := hwP ▸ hfix
  have hovP : Ov wP P := hwP ▸ liesOver_place₂ hP
  have hq' : Ideal.absNorm wP.asIdeal ≡ 1 [MOD l ^ k] := hwP ▸ hq
  obtain ⟨𝒢, -, -, h𝒢⟩ := hU l n K ι hRg.odd hRg.one hB
  obtain ⟨𝒟⟩ := h𝒢 0 isDominantConjSelfDualWeight_zero
  have hm : ∀ w : Pl K, ∃ m, ∀ m', m ≤ m' → ∀ ψ : Gv w n → ℂ, (∀ g, ψ g = 1) →
      Iso (π.loc w).π (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m') ψ ≠ ⊥ := fun w => iso_deep (hGl K n π w hn0).1
  choose mf hmf using hm
  set M := 1 + S.Q.sup mf
  have hM1 : 1 ≤ M := Nat.le_add_right 1 _
  have hMw : ∀ w ∈ S.Q, mf w ≤ M := fun w hw => (Finset.le_sup hw).trans (Nat.le_add_left _ _)
  set J : ∀ w : Pl K, Subgroup (Gv w n) := fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) M
  obtain ⟨E₁, hE₁, hρ₁⟩ := 𝒢.int
  obtain ⟨E, hE₁E, hE, hOver⟩ := exists_over K hfd hAtt.1 E₁ hE₁
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 (hρ₁ g i j)
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE₁E this.1, this.2⟩
  have hsm := small 𝒢 E S.Q S.gd hM1 S.w₀Q S.l₀
  obtain ⟨D', hDi, hDp, hη⟩ := hA l n K ι S.T 𝒢 𝒟 S.Q J E hRg.odd hRg.one hRg.fd S.out S.maxT hE hρE hsm S.gd
  have hAdm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ S.Q J (fun w g => (((fun _ _ => (1 : OE E)) : ∀ w : Pl K, Gv w n → OE E) w g : Ql l)) := by
    refine ⟨fun w hw => ⟨S.gd w hw, principalCongruenceSubgroupGL_le_Kx M, by simp, fun _ _ _ _ => by simp, M, principalCongruence_le_principalCongruenceGL M, fun _ _ => by simp⟩,
      S.pw⟩
  obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη (fun _ _ => 1) hAdm
  obtain ⟨x₀, hgd₀, hx₀⟩ := 𝒟.desc π ⟨hRg.conjSelfDual₂, hW, fun P' hP' hs => (hRg.gd P' hP').resolve_left hs⟩
  set x := e.symm x₀
  have hex : e x = x₀ := e.apply_symm_apply x₀
  have hwQ : wP ∉ S.Q := fun h => not_apart_self wP (hapP wP h)
  set blk : Fin n → ℕ := fun i => (β.blk i : ℕ)
  set J' := Function.update J wP (Par wP blk)
  have hAdm' : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ (insert wP S.Q) J' (1 : ∀ w : Pl K, Gv w n → Ql l) := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
    · rcases Finset.mem_insert.1 hw with e1 | hw
      · subst e1
        refine ⟨hgdP0, ?_, rfl, fun _ _ _ _ => by simp, 1, ?_, fun _ _ => rfl⟩
        · simp only [J', Function.update_self]; exact parahoric_le_integral _
        · simp only [J', Function.update_self]; exact principalCongruence_le_parahoric le_rfl _
      · have hne : w ≠ wP := fun e => hwQ (e ▸ hw)
        refine ⟨S.gd w hw, ?_, rfl, fun _ _ _ _ => by simp, M, ?_, fun _ _ => rfl⟩
        · simp only [J', Function.update_of_ne hne]; exact principalCongruenceSubgroupGL_le_Kx M
        · simp only [J', Function.update_of_ne hne]; exact principalCongruence_le_principalCongruenceGL M
    · rcases Finset.mem_insert.1 hw with e1 | hw <;> rcases Finset.mem_insert.1 hw' with e2 | hw'
      · exact absurd (e1.trans e2.symm) hne
      · rw [e1]; exact apart_symm (hapP w' hw')
      · rw [e2]; exact hapP w hw
      · exact S.pw w hw w' hw' hne
  have hglob := 𝒟.glob x₀ (insert wP S.Q) J' (1 : ∀ w : Pl K, Gv w n → Ql l) hgd₀ hAdm' (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [hx₀]
    rcases Finset.mem_insert.1 hw with e1 | hw
    · subst e1
      simp only [J', Function.update_self]
      exact iso_par β hfix' _ fun _ => by simp
    · have hne : w ≠ wP := fun e => hwQ (e ▸ hw)
      simp only [J', Function.update_of_ne hne]
      exact hmf w M (hMw w hw) _ fun _ => by simp
  · rw [hx₀]
    obtain ⟨P'', hP'', e''⟩ := WeilDeligneTheory.exists_over K w
    have hov : Ov w P'' := ⟨hP'', e''⟩
    have hoff := hsph w hgd (hap wP (Finset.mem_insert_self _ _))
      (fun q hq => hap q (Finset.mem_insert_of_mem hq)) P'' hov
    obtain ⟨hP''', hsph⟩ := hB' P'' hP'' hoff
    rwa [(liesOver_iff_place_eq w hP''').1 hov] at hsph
  have hτ' : ∀ g i j, (τ g i j : Ql l) = 𝒢.τ 𝒟.ξ g i j := fun g i j => by rw [hτ]; simp
  have hocc := occ_of_inf_parahoric_ne_bot 𝒢 𝒟 S.Q J hwQ blk D' hDp 𝒜 e hτ' (fun y => (hx y).1) x (by rwa [hex])
  have hAx : PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) (𝒜.r x) := by
    have h := 𝒟.att x₀ hgd₀
    rw [hx₀] at h
    rw [(hx x).2, hex]; exact h
  have hIso : AutomorphyLiftingStatement.Iso (Gal K) (gen R) (gen (𝒜.r x)) :=
    (((hAt l n K ι π (PolarisedDeformation.hf n) R hn0 hunit hAtt).2.2.2.1 _ hAx).2.1 (TensorProductLifting.irr_gen hIrr))
  have hAdmI : Adm (PolarisedDeformation.kp K) S.T {wP} (fun _ => blk) (1 : ∀ w : Pl K, Fin n → Fv w → Ql l) := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
    · rw [Finset.mem_singleton] at hw; subst hw
      exact ⟨hgdP, fun i j h => β.mono h, blk_lt β, fun _ => isTameChar_one⟩
    · rw [Finset.mem_singleton] at hw hw'; exact absurd (hw.trans hw'.symm) hne
  intro g hg
  have := hI l n E (PolarisedDeformation.kp K) K S.T (red R) 𝒢.Γ (𝒢.D.levelAtPlaces S.Q J) 𝒢.Δ D' _ τ 𝒜 wP P (fun _ => blk) k 1 x R
    hRg.fd.1 hE (fun P' hP' hout => (S.out P' hP' hout).1) hOver hIrr hAdmI hovP hq'
    (by simpa using hln.le) hocc ⟨hAtt.1, fun _ _ => rfl⟩ hIso g hg
  exact this

end UnitaryLevelSystem

theorem cuspFormLocalPropertyOddRank_of_baseChange_exists (hU : AutomorphyLifting.UnitaryFormsExistOddRank) (hA : AutomorphyLifting.T.AutOf0) (hI : AutomorphyLifting.LR.T.InterpolationModPower) (hB : AutomorphyLifting.T.BfF) (hAt : PolarisedDeformation.K.At)
    (hLo : PolarisedDeformation.K.Lo) (hG : BaseChangeAndInduction.Glob) (hFl : PolarisedDeformation.K.Fl) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (hUp : PolarisedDeformation.K.Up) : AutomorphyLifting.CuspFormLocalPropertyOddRank := by
  intro n
  refine ⟨n, fun l _ K _ ι π R P s b τ hRg hW hAtt hBf hLrg hIrr _ hlP hsP hcyc _ hLG hPar => ?_⟩
  have hln : n < l := hLrg.1
  have hn0 : 0 < n := lt_trans zero_lt_one hRg.one
  have hunit : π.Unitary := hRg.conjSelfDual₂.1
  have hfd : FiniteDimensional ℚ K := inferInstance
  obtain ⟨hP, β, hr, hsz, hfix⟩ := hPar
  subst hr
  have hIwa : PolarisedDeformation.HasIwahoriFixedVector π P := (hLo n K π P hn0 hRg.fd hunit).2.2.2.2.2.1 β.r b ⟨hP, β, rfl, hsz, hfix⟩
  have hq1 : GaloisComparison.qq K P ≡ 1 [MOD l] := UnitaryFormTowers.q_mod hfd hP hlP hcyc
  show JordanTypeEquations b (fun _ => (1 : Ql l)) ((R τ).val.map (algebraMap (Ol l) (Ql l)))
  refine UnitaryFormTowers.jordanTypeEquations_of β (R τ).val (fun j => ?_) b hsz
  have hD0 : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K (∅ : Set (Ideal Zb)) :=
    ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, ⟨∅, fun _ h => h.elim⟩, fun _ h => h.elim⟩
  obtain ⟨K', htw, hFd', hfd', hle, himg, -, hIne, hsplP, hqq⟩ :=
    UnitaryFormTowers.tower hFl hRg.fd hAtt.1 hD0 hP (Set.notMem_empty P) (l ^ j) (pow_pos (Fact.out : l.Prime).pos j)
  haveI : NumberField K' := CharactersWithLocalConditions.nf K'
  have hIrr' : Irr (Gal K') (red R) := hIrr.of_im fun g hg => himg g hg
  have hBf' : IsDefiniteUnitaryBaseField l n K' := (hB l n K (Fact.out : l.Prime)).1 K' hBf htw
  obtain ⟨π', hπ'u, hBC⟩ := hBc l n K K' ι π (PolarisedDeformation.hf n) R hn0 htw hunit hAtt (TensorProductLifting.irr_gen hIrr')
  have hU' := hUp n K K' π π' hRg.fd htw hunit hπ'u hBC
  have hRg' : PolarisedDeformation.Rg π' := hU'.2.2.2.2.1 hRg
  have hW' : π'.Wt 0 := by
    have hW0 : PolarisedDeformation.W0 π := ⟨hRg.conjSelfDual₂, hW⟩
    have hAP := ((hLo n K π P hn0 hRg.fd hunit).1.1 hW0).2
    have hAP' := (hU'.2.2.2.2.2.1 1).1 hAP
    exact ((hLo n K' π' P hn0 hU'.1 hπ'u).1.2 ⟨hRg'.conjSelfDual₂, hAP'⟩).2
  have hAtt' : PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf n) R := ((hAt l n K ι π (PolarisedDeformation.hf n) R hn0 hunit hAtt).1 K' π' hle).1 hBC
  obtain ⟨hP', β', hr', hsz', hfix'⟩ :=
    (((hU'.2.2.2.2.2.2 P).2.2.2.2.1 hIwa).1 β.r b).1 ⟨hP, β, rfl, hsz, hfix⟩
  have hq' : Ideal.absNorm (PolarisedDeformation.pt K' P hP').v.asIdeal ≡ 1 [MOD l ^ (j + 1)] := by
    rw [UnitaryFormTowers.absNorm_pt, hqq]; exact UnitaryFormTowers.pow_mod hq1 j
  have key := UnitaryLevelSystem.step1 hU hA hI hAt hLo hG hP' β' (j + 1) hRg' hW' hAtt' hln hBf' hIrr' hlP
    hsplP hfix' hq' τ ⟨hLG.1.1, hIne hLG.1⟩
  rw [Nat.add_sub_cancel] at key
  have e : (fun j : Fin n => (Finset.univ.filter fun i => (β'.blk i : ℕ) = j).card) =
      (fun j : Fin n => (Finset.univ.filter fun i => (β.blk i : ℕ) = j).card) := by
    funext m
    exact UnitaryFormTowers.sz_eq β β' hr' (fun m => (hsz' m).trans (hsz m).symm) m
  rw [e] at key
  exact key

end AutomorphyLifting

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
namespace LiftingInductionStage
open PolarisedDeformation PolarisedDeformation.mh1 LiftingFieldLattice
variable {l n : ℕ} [Fact l.Prime]

theorem stage (N : ℕ) (hB : AutomorphyLifting.T.BfF) (hIm : PolarisedDeformation.H.ImUp) {K : Fld} {R : Rep n (Ol l)} (hK : Fd K)
    (rep : IsRep (Gal K) R) (big : Big K (red R)) :
    ∃ K₁, FieldTower₃ K K₁ ∧ IsDefiniteUnitaryBaseField l N K₁ ∧ Big K₁ (red R) := by
  have lp : l.Prime := Fact.out
  obtain ⟨X, fX, gX, KX, -, cX, hX⟩ := hIm l n K R hK rep
  obtain ⟨K₁, t1, -, dj, bf, -⟩ := (hB l N K lp).2.2 X hK fX
    ⟨hK.1.le.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨e, -, i⟩ := hX X K₁ le_rfl (le_of_fieldTower₃ t1) dj
  exact ⟨K₁, t1, bf, i big.1, e ▸ big.2.1, fun h z hz => le_of_fieldTower₃ t1 (big.2.2 h z hz)⟩

theorem _root_.AutomorphyLifting.liftG_of_baseChange_exists (hW : AutomorphyLifting.JacobiSumWeightsMetabelianRigidity) (hH : AutomorphyLifting.T.HsG) (hD : AutomorphyLifting.TowerDescentOddRank) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : AutomorphyLifting.T.BfF)
    (hT : AutomorphyLifting.T.Tow) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (hK : PolarisedDeformation.K.Kill)
    (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) : AutomorphyLifting.LiftG := by
  intro l n u _ K _ ι π r R on n1 ou hln fK cπ ra att lf hI hl
  have lp : l.Prime := Fact.out
  have n0 : 0 < n := on.pos
  have u0 : 0 < u := ou.pos
  have uπ : π.Unitary := cπ.1
  have fdK : FiniteDimensional ℚ K := fK.1.fd
  obtain ⟨K₁, t1, bf1, big1⟩ := stage (n * (n * u)) hB hIm fK lf.rep lf.big
  obtain ⟨B₀, hB₀⟩ := (hLo n K π ⊥ n0 fK uπ).2.2.1
  obtain ⟨B₁, hB₁⟩ := lf.ae
  obtain ⟨N₁, f1, hN₁⟩ := hIw n K π n0 fK uπ
  obtain ⟨N, fN, nN, KN, XN, hUn, hCr⟩ := field_ex (n := n) (l := l) hFl fdK
    (fd_sup f1 (fd_cyc (pow_pos lp.pos n))) lf.rep (insert l (B₀ ∪ B₁)) (by simp) hI fun P m h => (hl P m h).1
  generalize hBdef : insert l (B₀ ∪ B₁) = B at hUn
  have lB : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B P := fun P h o => o l (by simp [← hBdef]) lp h
  have oB : ∀ {P : Ideal Zb}, Off B P → Off B₀ P ∧ Off B₁ P := fun o => off_of (hBdef ▸ o)
  obtain ⟨K₂, t2, f2, tb, -, bg2, -⟩ := hT l n K₁ N R B ∅ bf1.fd
    (lf.rep.mono (Gal_anti (le_of_fieldTower₃ t1))) fN (Finset.disjoint_empty_right _)
  have big2 := bg2 big1
  have t12 : FieldTower₃ K K₂ := t1.trans t2
  have : FiniteDimensional ℚ K₂ := f2.1.fd
  have : FiniteDimensional ℚ N := fN
  have : NumberField K₂ := { to_charZero := inferInstance, to_finiteDimensional := f2.1.fd }
  have irr2 : Irr (Gal K₂) (red r) :=
    (Irr.mono big2.1 inf_le_left).iso (lf.iso.mono (Gal_anti (le_of_fieldTower₃ t12)))
  obtain ⟨π₂, u2, bc2⟩ := hBc l n K K₂ ι π (hf n) r n0 t12 uπ att (TensorProductLifting.irr_gen irr2)
  have att2 : IsAttachedIntegerExponent π₂ ι (hf n) r := ((hAt l n K ι π (hf n) r n0 uπ att).1 K₂ π₂ (le_of_fieldTower₃ t12)).1 bc2
  have up2 := hUp n K K₂ π π₂ fK t12 uπ u2 bc2
  have sph2 : ∀ P : Ideal Zb, Off B P → P.IsMaximal → Sph π₂ P := fun P o m =>
    (up2.2.2.2.2.2.2 P).2.1 (hB₀ P m (oB o).1)
  have rg : Rg π₂ := ⟨on, n1, f2, up2.2.1 cπ, regularAlgebraic_baseChange_of_tower hUp fK t12 uπ u2 bc2 ra, fun P m => by
    by_cases o : Off B P
    · exact .inr (sph2 P o m)
    · exact .inl (tb P m o).1⟩
  have bf2 : IsDefiniteUnitaryBaseField l (n * (n * u)) K₂ := (hB l (n * (n * u)) K₁ lp).1 K₂ bf1 t2
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P}
  have dv : IsSplitPlaceSetAwayFromEll l K₂ U := ⟨fun _ h => h.1, fun P h => (tb P h.1 h.2.1).1, fun P h => h.2.2,
    ⟨B, fun P h => h.2.1⟩, fun P h g _ => ⟨max_smul h.1 g, by rw [off_smul]; exact h.2.1,
      by rw [nat_smul_mem]; exact h.2.2⟩⟩
  obtain ⟨π₃, r₃, c3, ap3, at3, iso3, loc3⟩ := hW l n (n * u) K₂ ι π₂ r U rg
    ((hB l (n * (n * u)) K₂ lp).2.1 n (Nat.le_mul_of_pos_right n (Nat.mul_pos n0 u0)) bf2) (Nat.mul_pos n0 u0) att2 irr2 dv
    (fun P h => ⟨hN₁ K₂ π₂ t12 u2 bc2 P h.1 (((tb P h.1 h.2.1).2).trans (Gal_anti (le_sup_left.trans XN))),
      ((tb P h.1 h.2.1).2).trans (Gal_anti (le_sup_right.trans XN))⟩)
    (fun P m h => by
      have := m
      exact (hCr P m h).2.trans (qq_le_of_local_galois_fixes (tb P m (lB P h)).2))
    (fun P m hU h => sph2 P (by
      by_contra o
      exact hU ⟨m, o, h⟩) m)
  have sm : ∀ P : Ideal Zb, Off B P → (l : Zb) ∉ P := fun P o h => lB P h o
  obtain ⟨N₃, f3, -, hk⟩ := hK n K₂ π₃ {P | P.IsMaximal ∧ ¬ Off B P} B f2 c3.1 fun P h => h.2
  obtain ⟨K₃, t3, f3', tb3, -, bg3, -⟩ := hT l n K₂ N₃ R B ∅ f2
    (lf.rep.mono (Gal_anti (le_of_fieldTower₃ t12))) f3 (Finset.disjoint_empty_right _)
  have big3 := bg3 big2
  have t13 : FieldTower₃ K K₃ := t12.trans t3
  have : FiniteDimensional ℚ K₃ := f3'.1.fd
  have : NumberField K₃ := { to_charZero := inferInstance, to_finiteDimensional := f3'.1.fd }
  have le23 : K₂ ≤ K₃ := le_of_fieldTower₃ t3
  have le13 : K ≤ K₃ := le_of_fieldTower₃ t13
  have isoR : AutomorphyLiftingStatement.Iso (Gal K₃) (red R) (red r₃) :=
    (lf.iso.mono (Gal_anti le13)).trans (iso3.mono (Gal_anti le23)).symm
  obtain ⟨π₄, u4, bc4⟩ := hBc l n K₂ K₃ ι π₃ (hf n) r₃ n0 t3 c3.1 at3
    (TensorProductLifting.irr_gen ((Irr.mono big3.1 inf_le_left).iso isoR))
  have at4 : IsAttachedIntegerExponent π₄ ι (hf n) r₃ := ((hAt l n K₂ ι π₃ (hf n) r₃ n0 c3.1 at3).1 K₃ π₄ le23).1 bc4
  have up4 := hUp n K₂ K₃ π₃ π₄ f2 t3 c3.1 u4 bc4
  have sph4 : ∀ P : Ideal Zb, P.IsMaximal → Sph π₄ P := fun P m => by
    by_cases o : Off B P
    · exact (up4.2.2.2.2.2.2 P).2.1 ((loc3 P m).2 (fun h => h.2.1 o) (sm P o))
    · refine (hk K₃ π₄ t3 u4 bc4 P ⟨m, o⟩ (tb3 P m o).2).1 ((loc3 P m).1 ?_)
      by_cases h : (l : Zb) ∈ P
      · exact .inr h
      · exact .inl ⟨m, o, h⟩
  have bf3 : IsDefiniteUnitaryBaseField l (n * (n * u)) K₃ := (hB l (n * (n * u)) K₂ lp).1 K₃ bf2 t3
  have he : 2 * ((n - 1) / 2) = n - 1 := by
    obtain ⟨k, rfl⟩ := on
    omega
  have pol3 : Pol (kp K₃) K₃ (eps l) (gen R) := by
    have := polarisedExponent_of_le fK.1 f3'.1 le13 lf.pol he
    rw [he] at this
    exact this
  have tg : Tgt K₃ R r₃ ∅ := ⟨lf.rep.mono (Gal_anti le13), pol3, isoR, fun P m _ h g hg => by
    by_cases o : Off B P
    · exact hB₁ P m (oB o).2 g ⟨hg.1, Gal_anti le13 hg.2⟩
    · exact hUn P m o h g ⟨⟨hg.1, Gal_anti le13 hg.2⟩,
        (tb P m o).2 ⟨Ine_le_Dec P hg.1, Gal_anti le23 hg.2⟩⟩⟩
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  have cr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K₃ P R ∧ PadicHodge.D.dR n l K₃ P R (hodgeTateArithProgression l n u) :=
    fun P m h => by
      have r3 : IsRep (loc K₃ P) R := lf.rep.mono (loc_le.trans (Gal_anti le13))
      refine ⟨(Lw.res n l N K₃ P R R ⟨fN, m, h⟩ ⟨f3'.1.fd, m, h⟩
        (fun x hx => ⟨hx.1, (tb P m (lB P h)).2 (loc_mono le23 hx)⟩)
        (lf.rep.mono (loc_le.trans (Gal_anti KN))) r3 (.refl _ _)).1 (hCr P m h).1, ?_⟩
      exact (Lw.res n l K K₃ P R R ⟨fdK, m, h⟩ ⟨f3'.1.fd, m, h⟩ (loc_mono le13)
        (lf.rep.mono loc_le) r3 (.refl _ _)).2 _ (hl P m h).2
  obtain ⟨M, _, A, t4, irrM, cA, apA, attA⟩ := hH l n u K₃ ι π₄ r₃ R on n1 ou hln bf3 (up4.2.1 c3)
    ((up4.2.2.2.2.2.1 (n * u)).1 ap3) sph4 at4 tg big3 cr
  have t14 : FieldTower₃ K M := t13.trans t4
  have fM : Fd M := fd_of_fd_of_twr fK t14
  have raA : A.IsRegularAlgebraic := (hLo n M A ⊥ n0 fM cA.1).2.1 u u0 on apA
  obtain ⟨π', cs, -, bc', at', -⟩ := hD l n ((n - 1) / 2) K M ι A R on n1 fK t14 cA raA
    lf.rep lf.ae (by rw [he]; exact lf.pol) (TensorProductLifting.irr_gen irrM) attA
  exact ⟨π', cs, ((hUp n K M π' A fK t14 cs.1 cA.1 bc').2.2.2.2.2.1 u).2 apA, at'⟩
end LiftingInductionStage
end AutomorphyLifting
end
end
