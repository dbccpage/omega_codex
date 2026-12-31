import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.UnlinkedSupports
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.ReductionFieldOfDefinition
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.FixedVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems TameTaylorWilesSystems.HeckeEigensystems
set_option linter.unusedSectionVars false

namespace RankTwoModularityLifting
namespace PairOfPatchingSystems
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem q_mod {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (hov : Ov w P) (hl : (l : Zb) ∉ P)
    (h : loc K P ≤ Gal (cyc (l ^ 2))) : Ideal.absNorm w.asIdeal ≡ 1 [MOD l ^ 2] := by
  have := hov.1
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob K P
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have : NeZero ((l ^ 2 : ℕ) : Qb) := ⟨by exact_mod_cast pow_ne_zero 2 (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ 2)
  have h1 : φ z = z ^ TameTaylorWilesSystems.residueFieldCard₃ K P :=
    LocalLiftingRing.B.pow_fix hov.1 hp hpP ((LocalLiftingRing.B.cop_l hl hp hpP).pow_left 2) hz.pow_eq_one hφ.2
  have h2 : φ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1
    (h (LocalLiftingRing.B.frob_loc inferInstance hov.1 hφ)) z (IntermediateField.subset_adjoin _ _ hz.pow_eq_one)
  rw [residueCard_eq_absNorm₆ hov, h2] at h1
  have hq : 1 ≤ Ideal.absNorm w.asIdeal :=
    Nat.pos_of_ne_zero fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  refine ((Nat.modEq_iff_dvd' hq).2 (hz.dvd_of_pow_eq_one _ ?_)).symm
  refine mul_right_cancel₀ (hz.ne_zero (pow_ne_zero 2 (Fact.out : l.Prime).ne_zero)) ?_
  rw [← pow_succ, Nat.sub_add_cancel hq, ← h1, one_mul]

theorem cb_apply_of_mem₂ {ι : Type} {β : ι → Type} {Q : Finset ι} (f f' : ∀ i, β i) {i : ι} (h : i ∈ Q) :
    cb Q f f' i = f i := if_pos h

section
variable {F : Fld} {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} {D : Fac F K T a Γ U}
  {n : Type} [Fintype n] [DecidableEq n] {E₀ : Cf l} {τ : Γ → Matrix n n (OE E₀)} (𝒜 : Aut D Δ E₀ τ)
  {Q : Finset (TameTaylorWilesSystems.Pl K)} {b b' : TameTaylorWilesSystems.Pl K → Fin a → ℕ} {χ χ' : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → Ql l}

theorem occurs_congr (h : ∀ w ∈ Q, b w = b' w ∧ χ w = χ' w) (x : 𝒜.X) :
    𝒜.OccursAtLevel₂ Q b χ x ↔ 𝒜.OccursAtLevel₂ Q b' χ' x := by
  have e1 : D.lev Q b = D.lev Q b' := congrArg (U ⊓ ·) (biInf_congr fun w hw => by rw [(h w hw).1])
  have e2 : ∀ g, ∏ w ∈ Q, chB w (b w) (χ w) (D.p w g) = ∏ w ∈ Q, chB w (b' w) (χ' w) (D.p w g) := fun g =>
    Finset.prod_congr rfl fun w hw => by rw [(h w hw).1, (h w hw).2]
  simp only [Aut.OccursAtLevel₂, Fac.S, e1, e2]

theorem g4 (hU : RankTwoModularityLifting.T.Up) (h4 : RankTwoModularityLifting.T.G4) {E : Cf l} (hE : E₀ ≤ E) {ρb : Rep a (kl l)} {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb}
    {x : 𝒜.X} {σ : Rep a (Ol l)} (hc : _root_.PolarisedDeformation.CM F K) (fd : FiniteDimensional ℚ_[l] E) (hl : a + 1 < l)
    (hT : ∀ P : Ideal Zb, P.IsMaximal → _root_.PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P) (ho : Over E (Gal K) ρb)
    (hi : Irr (Gal K) ρb) (hA : Adm F T Q b χ) (hw : w ∈ Q) (hov : Ov w P) (hb : b w = fun i => i.val)
    (hχ : ∀ j y, χ w j y = 1) (hq : Ideal.absNorm w.asIdeal ≡ 1 [MOD l ^ 2]) (h1 : ∀ g ∈ loc K P, ρb g = 1)
    (hx : 𝒜.OccursAtLevel₂ Q b χ x) (hσ : σ ∈ Lifts (Gal K) ρb) (hs : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (𝒜.r x))) :
    ∀ g ∈ Ine P ⊓ Gal K, ((gen σ g).val - 1) ^ a = 0 := by
  obtain ⟨D', h⟩ := hU l a E₀ F K T T Γ U Δ D n τ 𝒜 ∅ 0 hc.le (by simp) fun P _ h => ⟨h, by simp⟩
  obtain ⟨τ', 𝒜', e, -, hr, h⟩ := h E 1 hE ⟨by simp, by simp⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  refine h4 l a E F K T ρb Γ _ Δ D' n τ' 𝒜' Q b χ w P x σ hc fd hl hT ho hi hA hw hov hb hχ hq h1
    (((h Q b χ hA).2.2 x).2 ?_) hσ (by rwa [hr])
  rw [Finset.empty_union]
  exact (occurs_congr 𝒜 (fun w _ => by simp [cb]) _).1 hx
end

theorem χk_mem {E : Cf l} {χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → Ql l} {w : TameTaylorWilesSystems.Pl K} (hm : ∀ j y, χ w j y ∈ OE E)
    (k : Bool) (j : Fin a) (y : Fv w) : (cO E (χk χ k w j y) : Ql l) = χk χ k w j y := by
  cases k
  exacts [coe_toIntegers₃ (hm j y), coe_toIntegers₃ (one_mem _)]

theorem isTameChar_of_coe_eq {E : Cf l} {w : TameTaylorWilesSystems.Pl K} {χ : Fv w → Ql l} {η : Fv w → OE E} (h : IsTameChar w χ)
    (e : ∀ y, (η y : Ql l) = χ y) : IsTameChar w η :=
  ⟨Subtype.ext (by rw [e, h.1]; rfl), fun x y hx hy => Subtype.ext (by
    rw [Subring.coe_mul, e, e, e, h.2.1 x y hx hy]), fun x hx => Subtype.ext (by rw [e, h.2.2 x hx]; rfl)⟩

theorem near {E : Cf l} {Q : Finset (TameTaylorWilesSystems.Pl K)} {b : TameTaylorWilesSystems.Pl K → Fin a → ℕ} {χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → Ql l}
    {η : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → OE E} (e : ∀ w ∈ Q, ∀ j y, (η w j y : Ql l) = χ w j y)
    (ht : ∀ w j, IsTameChar w (χ w j)) (hn : ∀ w j y, ‖χ w j y - 1‖ < 1) {g : ∀ w : TameTaylorWilesSystems.Pl K, Gv w a}
    (hg : ∀ w ∈ Q, g w ∈ Par w (b w)) : ∏ w ∈ Q, chB w (b w) (η w) (g w) - 1 ∈ maximalIdeal (OE E) := by
  have e' : ((∏ w ∈ Q, chB w (b w) (η w) (g w) - 1 : OE E) : Ql l) =
      ∏ w ∈ Q, chB w (b w) (χ w) (g w) - ∏ _w ∈ Q, 1 := by
    simp only [chB]
    push_cast
    rw [Finset.prod_const_one, Finset.prod_congr rfl fun w hw => Finset.prod_congr rfl fun j _ => e w hw j _]
  rw [mem_lam, e']
  exact (CgF.prod_congr_norm Q _ _ fun w hw => ⟨(CgF.norm_blockChar_eq_one (ht w) (hg w hw)).le, by simp,
    ReductionIsomorphism.norm_blockChar_sub_one_lt_one (ht w) (fun j y _ => hn w j y) (hg w hw)⟩).2.2
end PairOfPatchingSystems

open PairOfPatchingSystems in
theorem pair_of_taylorWiles_systems (hS : RankTwoModularityLifting.LR.T.TaylorWilesSystemsExist₃) (hU : T.Up) (h0 : T.IwahoriInertiaDiagonal) (h4 : T.G4) (hN : T.Nil) : T.PatchingSystemsWithoutDivisionPlace := by
  intro l a _ E₀ K _ T₀ T ρb Γ _ U Δ D n _ _ τ 𝒜 Q Y x₀ fd₀ hl hC₀ hC hYT hOk hYQ hTr hBox hocc hCg
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨E₀, fd₀, fun E _ hR _ => absurd hR.pos (lt_irrefl 0)⟩
  choose β χ ζ N hζ ht hv hb using fun w : TameTaylorWilesSystems.Pl K => loc_data ha hOk w
  obtain ⟨E₁, h01, fd₁, hζE, hE₁⟩ := exists_field K inferInstance (𝒜.cont x₀) E₀ fd₀ (Q.image ζ) (2 ^ a)
  refine ⟨E₁, fd₁, fun E hE hRes hAdq => ?_⟩
  have hpw : ∀ w j y, (χ w j y) ^ l ^ N w = 1 := fun w j y => by
    obtain ⟨n, e⟩ := hv w j y
    rw [e, ← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E := fun w hw j y => by
    obtain ⟨n, e⟩ := hv w j y
    refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, (RootOfUnityCharacter₂.norm_root (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) (hpw w j y)).le⟩
    rw [e]
    exact pow_mem (hE (hζE _ (Finset.mem_image_of_mem _ hw))) n
  have hgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T₀ w := fun w hw P hov =>
    ⟨(hC₀ P hov.1).2 ⟨Set.notMem_empty _, hTr.ne w hw P hov⟩, (hTr.gd w hw P hov).2⟩
  obtain ⟨D', hD'⟩ := hU l a E₀ (PolarisedDeformation.kp K) K T₀ T Γ U Δ D n τ 𝒜 Q (iwahoriLevelType K a) (UnitaryFormTowers.subfield_le_self K) hgd fun P hP ho => by
    obtain ⟨h1, h2⟩ := (hC P hP).1 ho
    refine ⟨(hC₀ P hP).2 ⟨Set.notMem_empty _, h2⟩, fun w hw hov => h1 fun o => ?_⟩
    obtain ⟨P₁, hP₁, hov₁⟩ := hYQ.qo w hw
    exact o P₁ hP₁ (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov₁ hov))
  have htk : ∀ k w j, IsTameChar w (χk χ k w j) := fun k w j => by
    cases k
    exacts [ht w j, UnitaryFormTowers.isTameChar_one]
  have hnk : ∀ k w j y, ‖χk χ k w j y - 1‖ < 1 := fun k w j y => by
    cases k
    exacts [RootOfUnityCharacter₂.close_one (hpw w j y), by simp [χk]]
  have hη := fun k w hw => χk_mem (hm w hw) k
  choose τ' 𝒜' e hτ hr hO using fun k => hD' E (fun w j y => cO E (χk χ k w j y)) (h01.trans hE)
    ⟨fun w hw => ⟨hgd w hw, fun _ _ h => h, fun i => i.2, fun j => isTameChar_of_coe_eq (htk k w j) (hη k w hw j)⟩, hTr.ap⟩
  have hnil : ∀ x, (𝒜' true).OccursAtLevel₂ ∅ 0 1 x ↔ 𝒜.OccursAtLevel₂ Q (iwahoriLevelType K a) 1 (e true x) := fun x => by
    rw [(hO true ∅ 0 1 adm_nil).2.2 x, Finset.union_empty]
    exact occurs_congr 𝒜 (fun w hw => ⟨cb_apply_of_mem₂ _ _ hw, (cb_apply_of_mem₂ _ _ hw).trans
      (funext fun j => funext fun y => hη true w hw j y)⟩) _
  refine (hS l a E (PolarisedDeformation.kp K) K T ρb Γ _ Δ D' n Bool τ' 𝒜' (Y.S K) hRes hAdq.eig
    (hE₁ E hE hRes.fd).2 (fun k k' u hu i j => ?_) (fun k x Q' b' χ' hB hx σ hσ hi P hP => ?_)
    ⟨true, (e true).symm x₀, (hnil _).2 (by rwa [Equiv.apply_symm_apply]), by rwa [hr, Equiv.apply_symm_apply]⟩).imp
    fun d ⟨M₀, hSys, hM⟩ => ⟨M₀, hSys, fun z => ((hM true).1 z).elim fun x h =>
      ⟨_, (hnil x).1 h.1, hr true x ▸ h.2⟩⟩
  · have hg : ∀ w ∈ Q, D.p w u⁻¹ ∈ Par w (iwahoriLevelType K a w) := fun w hw =>
      Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (inv_mem hu).2 w) hw
    have := sub_mem (near (hη k) (htk k) (hnk k) hg) (near (hη k') (htk k') (hnk k') hg)
    rw [sub_sub_sub_cancel_right, mem_lam, AddSubgroupClass.coe_sub] at this
    rw [mem_lam, AddSubgroupClass.coe_sub, hτ, hτ, ← sub_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (nle _)) this
  obtain ⟨-, hA, hx'⟩ := hO k Q' b' χ' hB
  have hx' := (hx' x).1 hx
  rw [hr] at hi
  refine ⟨hBox _ _ _ _ hA hx' σ hσ hi P (hRes.reps.1 P hP), fun hY => ?_⟩
  obtain ⟨w, hw, hov⟩ := hYQ.qm P hY
  have hq := q_mod hov (hTr.ne w hw P hov) (hTr.q w hw P hov)
  have hτP := (hOk.gen P hY).1
  have hc : cb Q (fun w j y => (cO E (χk χ k w j y) : Ql l)) χ' w = χk χ k w :=
    (cb_apply_of_mem₂ _ _ hw).trans (funext fun j => funext fun y => hη k w hw j y)
  cases k
  · have hs : a = Y.s P := by simpa [hYQ.one P hY] using (hOk.sum P hY).symm
    have hval : ∀ i : Fin a, χ w i (rc w P (Y.τ P)) = Y.c P (i.cast hs) := fun i =>
      (hb w P hY hov).2.2 (i.cast hs) i.2
    obtain ⟨X, hX⟩ := h0 l a E₀ _ K T₀ Γ U Δ D n τ 𝒜 _ _ _ w P _ hA (Finset.mem_union_left _ hw) hov
      (cb_apply_of_mem₂ _ _ hw) (fun i j hij => ⟨_, (_root_.TameTaylorWilesSystems.T.rc K w P hov).1 _ hτP, fun e' => hij (by
        rw [hc] at e'
        exact Fin.cast_injective hs (hOk.inj P hY ((hval i).symm.trans (e'.trans (hval j)))))⟩)
      (fun j y _ => by rw [hc]; exact hnk _ w j y) (hq.of_dvd (dvd_pow_self l two_ne_zero)) hx'
    obtain ⟨Z, hZ⟩ := hi
    refine jordanTypeEquations_conj₃ (Fin.cast hs) (Y.c P) (Y.n P) (fun j => ?_) _ (X * Z) ?_
    · rw [hYQ.one P hY, eq_comm, Finset.card_eq_one]
      exact ⟨j.cast hs.symm, by ext; simp [Fin.ext_iff]⟩
    have e' : cj X (gen (𝒜.r (e false x))) (Y.τ P) = (X * Z) * gen σ (Y.τ P) * (X * Z)⁻¹ := by
      simp only [cj, hZ _ hτP.2]; group
    have hd := hX _ hτP
    rw [e', hc] at hd
    exact hd.trans (congrArg _ (funext hval))
  · exact ((hN l a _ (Y.n P) _ (hYQ.one P hY) (hOk.sum P hY)).1 (g4 𝒜 hU h4 (h01.trans hE) hRes.cm hRes.fd hl
      (fun P hP o => ((hC₀ P hP).1 o).2) hRes.ovr (hRes.irr.mono inf_le_left) hA (Finset.mem_union_left _ hw) hov
      (cb_apply_of_mem₂ _ _ hw) (fun j y => by rw [hc]; rfl) hq (hOk.triv P hY) hx' hσ hi _ hτP)).1
end RankTwoModularityLifting
