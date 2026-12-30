import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.WeightZero
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassicalPointWeights.Zero
open ArtinSoluble ArtinSoluble.P Filter Topology
open DworkFamily.St (AbsGaloisRat Ql Fld Gal)
open PadicHodge (Γ Qp epsL Deg)
variable {p N : ℕ} [Fact p.Prime] {K : Fld} [NumberField K]

def HasInertiaRootWeights (B : ArtinSoluble.Z.Base p) (K : Fld) (M : AbsGaloisRat → Matrix (Fin N) (Fin N) (Ql p)) (g : GQ) (κ : Fin N → ℤ) : Prop :=
  ∃ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) ∧ (∀ s ∈ H, B.loc g s ∈ Gal K) ∧
    ∀ s ∈ H, Deg s 0 0 → ∃ r : Fin N → Qp p, (M (B.loc g s)).charpoly.roots = Finset.univ.val.map r ∧
      ∀ i, ‖r i‖ = 1 ∧ padicLogarithm (r i) = (κ i : Qp p) * logOf epsL s

theorem padicLog_prod₅ (T : Finset (Fin N)) (r : Fin N → Qp p) (h : ∀ i, ‖r i‖ = 1) :
    ‖∏ i ∈ T, r i‖ = 1 ∧ padicLogarithm (∏ i ∈ T, r i) = ∑ i ∈ T, padicLogarithm (r i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    have := P.padicLogarithm_mul₂ (p := p) (x := 1) (y := 1) (by simp) (by simp)
    rw [mul_one] at this
    simpa using this
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨by rw [norm_mul, h, ih.1, one_mul], by rw [P.padicLogarithm_mul₂ (h i) ih.1, ih.2]⟩

theorem exists_le_map {α β : Type} (t : Multiset α) (f : α → β) :
    ∀ s : Multiset β, s ≤ t.map f → ∃ u ≤ t, u.map f = s := by
  induction t using Multiset.induction_on with
  | empty => exact fun s h => ⟨0, le_rfl, (Multiset.le_zero.1 (by simpa using h)).symm ▸ rfl⟩
  | cons x t ih =>
    intro s h
    classical
    rw [Multiset.map_cons] at h
    obtain ⟨u, hu, e⟩ := ih (s.erase (f x)) (Multiset.erase_le_iff_le_cons.2 h)
    by_cases hm : f x ∈ s
    · exact ⟨x ::ₘ u, Multiset.cons_le_cons x hu, by rw [Multiset.map_cons, e, Multiset.cons_erase hm]⟩
    · exact ⟨u, hu.trans (Multiset.le_cons_self _ _), by rw [e, Multiset.erase_of_notMem hm]⟩

theorem eq_map_sub (r : Fin N → Qp p) (S : Multiset (Qp p)) (h : S ≤ Finset.univ.val.map r) :
    ∃ T : Finset (Fin N), T.card = S.card ∧ ∏ i ∈ T, r i = S.prod := by
  obtain ⟨U, hU, e⟩ := exists_le_map _ r S h
  exact ⟨⟨U, Multiset.nodup_of_le hU Finset.univ.nodup⟩, by simp [← e], by rw [← e]; rfl⟩

theorem wt_at {B : ArtinSoluble.Z.Base p} {M : AbsGaloisRat → Matrix (Fin N) (Fin N) (Ql p)} {ν : AbsGaloisRat → Qp p} {k : GQ → ℤ} {a : ℕ}
    (hν : ArtinSoluble.Z.IsChar (ArtinSoluble.C.Zeta.grp K) .univ ν) (hE : ∀ g ∈ Gal K, IsProdOfCharpolyRoots M ν a g)
    (W : ArtinSoluble.Z.PadicHeckeCharacter.HasSenWeights B ν k) {g : GQ} {κ : Fin N → ℤ} (h : HasInertiaRootWeights B K M g κ) :
    ∃ T : Finset (Fin N), T.card = a ∧ k g = ∑ i ∈ T, κ i := by
  classical
  obtain ⟨H, o, mem, hr⟩ := h
  have hl : P.IsHom H fun s => padicLogarithm (ν (B.loc g s)) := by
    refine ⟨fun x hx y hy => ?_, ?_⟩
    · dsimp only
      rw [show B.loc g (x * y) = B.loc g x * B.loc g y from map_mul (B.locHom g) x y, hν.mul _ (mem x hx) _ (mem y hy)]
      exact P.padicLogarithm_mul₂ (ArtinSoluble.Z.PadicHeckeCharacter.char_norm ArtinSoluble.Z.PadicHeckeCharacter.open_grp hν (mem x hx)) (ArtinSoluble.Z.PadicHeckeCharacter.char_norm ArtinSoluble.Z.PadicHeckeCharacter.open_grp hν (mem y hy))
    · intro x hx
      exact (P.continuousAt_padicLogarithm (ArtinSoluble.Z.PadicHeckeCharacter.char_norm ArtinSoluble.Z.PadicHeckeCharacter.open_grp hν (mem x hx))).comp_continuousWithinAt (g := padicLogarithm) (f := fun s => ν (B.loc g s))
        ((hν.cont _ (mem x hx)).comp (B.locHom g).continuous.continuousWithinAt fun y hy => mem y hy)
  have cov : ∀ s ∈ H, Deg s 0 0 → ∃ T : {T : Finset (Fin N) // T.card = a},
      padicLogarithm (ν (B.loc g s)) = ((∑ i ∈ T.1, κ i : ℤ) : Qp p) * logOf epsL s := fun s hs d => by
    obtain ⟨r, hr, hi⟩ := hr s hs d
    obtain ⟨S, hS, hc, hp⟩ := hE _ (mem s hs)
    obtain ⟨T, hT, eT⟩ := eq_map_sub r S (hr ▸ hS)
    refine ⟨⟨T, hT.trans hc⟩, ?_⟩
    rw [← hp, ← eT, (padicLog_prod₅ T r fun i => (hi i).1).2]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (hi i).2
  obtain ⟨T, hw⟩ := wt_of_cover o hl ((B.inducedPlace g).I.comap (B.locHom g).toMonoidHom) (fun s => B.loc_mem_I g s) _ cov
  exact ⟨T.1, T.2, Int.cast_injective ((W g).unique hw)⟩

theorem weight_zero {B : ArtinSoluble.Z.Base p} {M : AbsGaloisRat → Matrix (Fin N) (Fin N) (Ql p)} {ν : AbsGaloisRat → Qp p} {k : GQ → ℤ}
    {a c m : ℕ} {w : ℤ} (hν : ArtinSoluble.Z.IsChar (ArtinSoluble.C.Zeta.grp K) .univ ν) (hE : ∀ g ∈ Gal K, IsProdOfCharpolyRoots M ν a g)
    (W : ArtinSoluble.Z.PadicHeckeCharacter.HasSenWeights B ν k) (κ : GQ → Fin N → ℤ) (hκ : ∀ g, HasInertiaRootWeights B K M g (κ g)) (hw : ∀ g, k g + k (Qb.conj * g) = w)
    (hc : ∃ g, ∀ i, |κ g i| ≤ c ∧ |κ (Qb.conj * g) i| ≤ c)
    (hm : ∃ g, ∀ i, (m : ℤ) ∣ κ g i ∧ (m : ℤ) ∣ κ (Qb.conj * g) i) (lt : 2 * a * c < m) : w = 0 := by
  have bd : ∀ g, (∀ i, |κ g i| ≤ c) → |k g| ≤ a * c := fun g h => by
    obtain ⟨T, hT, e⟩ := wt_at hν hE W (hκ g)
    rw [e, ← hT]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_)
    simp
  have dv : ∀ g, (∀ i, (m : ℤ) ∣ κ g i) → (m : ℤ) ∣ k g := fun g h => by
    obtain ⟨T, -, e⟩ := wt_at hν hE W (hκ g)
    exact e ▸ Finset.dvd_sum fun i _ => h i
  obtain ⟨g, hg⟩ := hc
  obtain ⟨h, hh⟩ := hm
  have d : (m : ℤ) ∣ w := hw h ▸ dvd_add (dv h fun i => (hh i).1) (dv _ fun i => (hh i).2)
  refine Int.eq_zero_of_abs_lt_dvd d ?_
  calc |w| ≤ |k g| + |k (Qb.conj * g)| := hw g ▸ abs_add_le _ _
    _ ≤ a * c + a * c := add_le_add (bd g fun i => (hg i).1) (bd _ fun i => (hg i).2)
    _ < m := by exact_mod_cast (by rw [← two_mul, ← mul_assoc]; exact lt : a * c + a * c < m)

end ArtinAllFieldsProofs.ClassicalPointWeights.Zero
