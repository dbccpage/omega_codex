import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.NormalFormFiniteSum

noncomputable section

open Classical Finset

namespace PadicSections.G.EigenSectionExistence

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.CharacterUnitNsmul PadicSections.G.CharacterMembership PadicSections.G.EigenSymmetricSections PadicSections.G.BicharacterTranslation PadicSections.G.TranslationProjectors
  PadicSections.G.ThetaNormalForm PadicSections.G.TranslationPreservesSections PadicSections.G.TranslationCommutation

theorem eigenSectionWithThetaNormalForm_of (hC0 : C0) (hS0c : S0c) (hS0d : S0d) (hS2 : S2) (hDv : Dv) : EigenSectionWithThetaNormalForm := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l m W hl hlp hm hW
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  haveI : CharP K p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  haveI : IsAlgClosed Ω := hU.2.2.1
  haveI : IsAlgClosed (k0 K k Ω) := hL.1
  set a := l ^ m with ha
  have eν : l ^ (2 * m) = a ^ 2 := by rw [ha, ← pow_mul, mul_comm]
  rw [eν] at hW ⊢
  have hpl : ¬ p ∣ l := fun hd => hlp ((Nat.prime_dvd_prime_iff_eq hp hl).mp hd).symm
  have hpa : ¬ p ∣ a := fun hd => hpl (hp.dvd_of_dvd_pow hd)
  have hpν : ¬ p ∣ a ^ 2 := fun hd => hpa (hp.dvd_of_dvd_pow hd)
  have ha2 : 2 ≤ a := le_trans hl.two_le (Nat.le_self_pow (by omega) l)
  have hν2 : 2 ≤ a ^ 2 := le_trans ha2 (Nat.le_self_pow (by norm_num) a)
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hWT : ∀ w ∈ W, (a ^ 2) • w ∈ T.Λ := fun w hw => ((hW.1 w).1 hw).1
  have hWee : ∀ A ∈ W, ∀ B ∈ W, T.χx ((a ^ 2) • A) B = T.χx ((a ^ 2) • B) A := by
    intro A hA B hB
    have := ((hW.1 A).1 hA).2 B hB
    unfold ThetaVarietyData.ee at this
    exact (div_eq_one_iff_eq (χx_ne T _ _)).mp this
  have hΛW : ∀ y ∈ T.Λ, y ∈ W := by
    intro y hy
    have hS2b := (hS2 p K k Ω hp hU h T hT (a ^ 2) hpν).2.1
    refine (hW.1 y).2 ⟨?_, fun B hB => (hS2b B y ((hW.1 B).1 hB).1 hy).2⟩
    show (a ^ 2) • y ∈ T.Λ
    exact T.Λ.nsmul_mem hy _
  have hDvν := hDv p K k Ω hp hU h T hT (a ^ 2) hpν
  haveI : Finite (T.TorsionQuotient (a ^ 2)) := hDvν.2.1
  haveI : Fintype (T.TorsionQuotient (a ^ 2)) := Fintype.ofFinite _
  have hrep : ∀ w ∈ W, ∃ w', w' ∈ W ∧ T.IsFixedOverSubfield (k0 K k Ω) w' ∧ w - w' ∈ T.Λ := by
    intro w hw
    obtain ⟨y, hy, hF⟩ := hT.o6b _ hL w (hDvν.2.2 w ((hW.1 w).1 hw).1)
    refine ⟨w + y, W.add_mem hw (hΛW y hy), hF, ?_⟩
    rw [sub_add_cancel_left]; exact T.Λ.neg_mem hy
  let Good : T.TorsionQuotient (a ^ 2) → T.M → Prop := fun x w => w ∈ W ∧ T.IsFixedOverSubfield (k0 K k Ω) w ∧
    ∃ hw : w ∈ T.TorsionPreimageSubgroup (a ^ 2), (QuotientAddGroup.mk (⟨w, hw⟩ : T.TorsionPreimageSubgroup (a ^ 2)) : T.TorsionQuotient (a ^ 2)) = x
  let ch : T.TorsionQuotient (a ^ 2) → T.M := fun x => if hx : ∃ w, Good x w then Classical.choose hx else 0
  have hch : ∀ x, ch x ∈ W ∧ T.IsFixedOverSubfield (k0 K k Ω) (ch x) := by
    intro x
    by_cases hx : ∃ w, Good x w
    · simp only [ch, dif_pos hx]
      exact ⟨(Classical.choose_spec hx).1, (Classical.choose_spec hx).2.1⟩
    · simp only [ch, dif_neg hx]
      exact ⟨W.zero_mem, hF0⟩
  have hcover : ∀ w ∈ W, ∃ x, w - ch x ∈ T.Λ := by
    intro w hw
    obtain ⟨w', hw'W, hw'F, hww'⟩ := hrep w hw
    have hw'T : w' ∈ T.TorsionPreimageSubgroup (a ^ 2) := ((hW.1 w').1 hw'W).1
    have hx : ∃ u, Good (QuotientAddGroup.mk ⟨w', hw'T⟩) u := ⟨w', hw'W, hw'F, hw'T, rfl⟩
    refine ⟨QuotientAddGroup.mk ⟨w', hw'T⟩, ?_⟩
    obtain ⟨-, -, hu, hux⟩ := Classical.choose_spec hx
    have e : ch (QuotientAddGroup.mk ⟨w', hw'T⟩) = Classical.choose hx := by
      simp only [ch, dif_pos hx]
    rw [e]
    have h1 := QuotientAddGroup.eq.mp hux
    rw [AddSubgroup.mem_addSubgroupOf] at h1
    have h2 : -Classical.choose hx + w' ∈ T.Λ := by simpa using h1
    have e2 : w - Classical.choose hx = (w - w') + (-Classical.choose hx + w') := by abel
    rw [e2]; exact T.Λ.add_mem hww' h2
  have hpos : 0 < (a ^ 2) ^ 2 := by positivity
  let qf : T.M → Ω := fun w =>
    Classical.choose (IsAlgClosed.exists_pow_nat_eq (T.cx ((a ^ 2) • w)) hpos)
  have hqf : ∀ w, qf w ^ ((a ^ 2) ^ 2) = T.cx ((a ^ 2) • w) := fun w =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (T.cx ((a ^ 2) • w)) hpos)
  have hqf0 : ∀ w, qf w ≠ 0 := by
    intro w h0
    have := hqf w
    rw [h0, zero_pow hpos.ne'] at this
    exact thetaMultiplier_ne_zero₂ T _ this.symm
  have hqk : ∀ w ∈ W, T.IsFixedOverSubfield (k0 K k Ω) w → qf w ∈ k0 K k Ω := by
    intro w hw hF
    apply mem_of_pow_mem _ hpos
    rw [hqf]
    exact cx_mem_k0 hT hp hL (hWT w hw) (galoisFixed_nsmul hF _)
  have hqn : ∀ w ∈ W, IsNormalisingRoot p T w (qf w) := fun w hw => ⟨a ^ 2, hpν, hWT w hw, hqf w⟩
  have hSd := hS0d p K k Ω hp hU h T hT _ hL (a ^ 2) 0 hν2 hF0
  have hsecpow : ∀ w ∈ W, T.IsFixedOverSubfield (k0 K k Ω) w → ∀ v ∈ T.Sec (k0 K k Ω) (a ^ 2) 0, ∀ j,
      (NormalisedTranslation T (a ^ 2) w (qf w) ^ j) v ∈ T.Sec (k0 K k Ω) (a ^ 2) 0 := by
    intro w hw hF v hv j
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      rw [pow_succ' (NormalisedTranslation T (a ^ 2) w (qf w)) j, Module.End.mul_apply]
      exact sec_Tw hT hp hU hS0c hS0d hL hν2 hF (hWT w hw) (hqk w hw hF) ih
  have main : ∀ Ls : List T.M, (∀ w ∈ Ls, w ∈ W ∧ T.IsFixedOverSubfield (k0 K k Ω) w) →
      ∃ v : T.M → Ω, v ∈ T.Sec (k0 K k Ω) (a ^ 2) 0 ∧ v ≠ 0 ∧ IsSumOfNormalisedTranslates p T a v ∧
        ∀ w ∈ Ls, ∃ ζ : Ω, NormalisedTranslation T (a ^ 2) w (qf w) v = ζ • v := by
    intro Ls
    induction Ls with
    | nil =>
      intro _
      refine ⟨fun X => T.ϑ (a • X), ?_, ?_, NF_base hT hp a, by simp⟩
      · have := (hS0c p K k Ω hp hU h T hT _ hL).2 a 0 ha2 hpa hF0
        simpa using this
      · intro h0
        obtain ⟨X0, hX0⟩ := th_ne hT
        obtain ⟨Y, hY⟩ := (hDv p K k Ω hp hU h T hT a hpa).1 X0
        have h1 := congrFun h0 Y
        have e : a • Y = X0 + (a • Y - X0) := by abel
        simp only [Pi.zero_apply] at h1
        rw [e, hT.o1 X0 ⟨_, hY⟩] at h1
        simp [ThetaVarietyData.χv, hX0] at h1
    | cons w Ls ih =>
      intro hLs
      obtain ⟨v, hvS, hv0, hvN, hvE⟩ := ih fun w' hw' => hLs w' (List.mem_cons_of_mem _ hw')
      obtain ⟨hwW, hwF⟩ := hLs w List.mem_cons_self
      obtain ⟨N, hNpos, hpN, hord⟩ := Tw_order hT hp hpν (hWT w hwW) (hqf w)
      have hN0 : (N : Ω) ≠ 0 := by
        intro h0; exact hpN ((CharP.cast_eq_zero_iff Ω p N).mp h0)
      haveI : NeZero (N : Ω) := ⟨hN0⟩
      obtain ⟨ξ, hξr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic N Ω)
        (ne_of_gt (Polynomial.degree_cyclotomic_pos N Ω hNpos))
      have hξ : IsPrimitiveRoot ξ N := (Polynomial.isRoot_cyclotomic_iff).mp hξr
      obtain ⟨i, -, hi⟩ := exists_Pj_pow_ne_zero (NormalisedTranslation T (a ^ 2) w (qf w)) hNpos hξ hN0 hv0
      have hζN : (ξ ^ i) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
      have hζk : ξ ^ i ∈ k0 K k Ω := mem_of_pow_mem _ hNpos (by rw [hζN]; exact one_mem _)
      have hTP := TP_of_mem_Sec hT hp hU hS0c hL hν2 hvS
      refine ⟨EigenspaceProjector₃ (NormalisedTranslation T (a ^ 2) w (qf w)) N (ξ ^ i) v, ?_, hi,
        isSumOfNormalisedTranslates_eigenProjection hT hp (hWT w hwW) (hqn w hwW) hvN hpN hζN, ?_⟩
      · unfold EigenspaceProjector₃
        refine Finset.sum_induction _ (· ∈ T.Sec (k0 K k Ω) (a ^ 2) 0) (fun f g hf hg => hSd.2.1 f g hf hg)
          hSd.1 fun j _ => ?_
        exact hSd.2.2 _ (pow_mem (inv_mem hζk) j) _ (hsecpow w hwW hwF v hvS j)
      · intro w' hw'
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact ⟨ξ ^ i, apply_eigenProjection_eq_smul _ hNpos (hord v hTP) hζN⟩
        · obtain ⟨ζ', hζ'⟩ := hvE w' hw'
          obtain ⟨hw'W, -⟩ := hLs w' (List.mem_cons_of_mem _ hw')
          refine ⟨ζ', ?_⟩
          rw [normalisedTranslation_eigenProjection_comm T (a ^ 2) (hWT w' hw'W) (hWT w hwW) (hWee w' hw'W w hwW), hζ', eigenProjection_smul]
  obtain ⟨f₀, hf₀S, hf₀0, hf₀N, hf₀E⟩ := main (Finset.univ.image ch).toList (by
    intro w hw
    rw [Finset.mem_toList, Finset.mem_image] at hw
    obtain ⟨x, -, rfl⟩ := hw
    exact hch x)
  obtain ⟨r, N, ζ, d, q, hpN, hζ, hq, hd, hrepr⟩ := fin_of_NF hp hf₀N
  refine ⟨f₀, r, N, ζ, d, q, hf₀S, hf₀0, fun w hw => ?_, hpN, hζ, hq, hd, hrepr⟩
  obtain ⟨x, hx⟩ := hcover w hw
  obtain ⟨ζ', hζ'⟩ := hf₀E (ch x) (by
    rw [Finset.mem_toList, Finset.mem_image]; exact ⟨x, Finset.mem_univ _, rfl⟩)
  have hTP := TP_of_mem_Sec hT hp hU hS0c hL hν2 hf₀S
  have e : w = ch x + (w - ch x) := by abel
  rw [e, Tr_add_lam T (hWT _ (hch x).1) hx hTP, Tr_eq_Tw T _ _ (hqf0 (ch x)), hζ', smul_smul,
    smul_smul]
  exact ⟨_, rfl⟩

end PadicSections.G.EigenSectionExistence
