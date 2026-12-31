import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
theorem secondTripodClaim_of_lemmas (tu : RatioOftenRootOfUnity) (nm : LocalGroupNonscalarOnTripod) : SecondTripodClaim := by
  intro p hp g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 g2 ι Y h O l R a fr e c θ 𝓖 t cf
  obtain ⟨χ, u⟩ : ∃ χ, IsUniversalCharacter₃ (p := p) (h := 2) χ := by unfold IsUniversalCharacter₃; convert VirtuallySolubleAction.exists_character_single_eq_one_add_X (p := p) (I := Fin 2)
  obtain ⟨l₀, F, c₀, h₀, mF, F0, F1, H⟩ := exists_universal_ratio_tripod Y.T u id
  obtain ⟨z, ⟨mz, z0, d, j, z1, nd⟩, he⟩ := ((nm p g n K Ω P E X p2 g2 ι Y χ l₀ u c₀ h₀ F mF F0 F1).and_eventually (continuous_snd.continuousAt.eventually (eventually_all.2 fun k => (fr.pc k).2.2.2))).exists
  choose ε he using he
  obtain ⟨oO, cl, iO, la⟩ := fr.op
  let i : Y.D →* O := Y.i.toMonoidHom.codRestrict _ fun d => iO ⟨d, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin 2 → Fin h → ℤ_[p], ∀ k i, (a k i : ℤ_[p]) = α k i := ⟨_, fun _ _ => rfl⟩
  replace la : ∀ k, l (i (kc Y.T k)) = ofAdd (α k) := fun k => (la k _ rfl).trans (congrArg _ (funext (hα k)))
  have cψ : ∀ ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p (PadicCoordinateGroup p h), Continuous ((ω.comp l).comp i) := fun ω o => ((IsLocallyConstant.continuous o).comp cl).comp (Y.i.continuous.subtype_mk _)
  let L : (Fin 3 → Fin h → ℤ_[p]) → PadicCoordinateGroup p 3 →* PadicCoordinateGroup p h := fun b => AddMonoidHom.toMultiplicative (Fintype.linearCombination ℤ_[p] b).toAddMonoidHom
  have La : ∀ b y, (L b y).toAdd = ∑ k, y.toAdd k • b k := fun _ _ => rfl
  have Lc : ∀ b, Continuous (L b) := fun b => show Continuous fun y : Fin 3 → ℤ_[p] => ∑ k, y k • b k by fun_prop
  have L1 : ∀ b k, L b (ofAdd (Pi.single k 1)) = ofAdd (b k) := fun b k => toAdd.injective (by simp [La, Pi.single_apply])
  have k1 := k2_wall (R := fun ω => ∀ k, ω (ofAdd (α k)) ≠ 1) ⟨Finset.univ.image fun k => ofAdd (α k), by
    simp only [Finset.forall_mem_image]; exact fun k _ o => fr.li.ne_zero k (funext fun i => Int.cast_injective ((hα k i).trans (congrFun o i) : _ = ((0 : ℤ) : ℤ_[p]))), fun ω _ _ o k => o _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩ e c θ 𝓖 t cf
  have k2 : ∀ k, ∀ᶠ z in 𝓖, ∀ ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _, (∀ i, ω (ofAdd (Pi.single i 1)) = θ z.1 ^ (e i + p ^ c * z.2 i)) → (∀ k, ω (ofAdd (α k)) ≠ 1) → ∀ v, IsCrossedMapValue Y.T d ((ω.comp l).comp i) v →
      ∀ m ≠ 0, ∀ f ∈ ContinuousTwistedCocycles (ω.comp l), (∃ y : O, y.1 ∈ R k ∧ ω.comp l y = 1 ∧ f y ≠ 0) → ¬ Bd X (ω.comp l) (ε k ^ m) (R k) f (v ^ m) := fun k => by
    obtain ⟨le, ⟨S, hS⟩, ⟨r, ar, lr⟩, -⟩ := fr.pc k
    obtain ⟨κ, κ', κ0, κ1, κ2⟩ : ∃ κ κ', α κ r ≠ 0 ∧ α κ' r = 0 ∧ (κ = 0 ∧ κ' = 1 ∨ κ = 1 ∧ κ' = 0) := by
      simp only [← hα, Int.cast_eq_zero, ne_eq]
      by_cases o : a 0 r = 0
      · exact ⟨1, 0, fun q => by simp [o, q] at ar, o, by simp⟩
      · exact ⟨0, 1, o, abs_eq_zero.1 (by have := abs_pos.2 o; have := abs_nonneg (a 1 r); omega), by simp⟩
    obtain ⟨W, w1, w2⟩ := two_points_of_line_of_tu tu j u nd (fun e ω ψ => H e ω ψ d) κ
    refine cf.2 _ r (W.card * S.card) fun τ A big => ?_
    obtain ⟨B, hB⟩ : ∃ B : ℕ → (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], ∀ s x, ∑ j, ((e j + p ^ c * update τ r s j : ℕ) : ℤ_[p]) * x j = B s x := ⟨fun s => Fintype.linearCombination _ _, fun s x => Finset.sum_congr rfl fun _ _ => mul_comm ..⟩
    have B1 : ∀ s s' x, B s x = B s' x ↔ s = s' ∨ x r = 0 := fun s s' x => by simp only [← hB, k2_lin]; simp [hp.1.ne_zero]
    let G : PadicCoordinateGroup p 3 → ℕ × ℕ → ℤ_[p] := fun y s => y.toAdd κ'.castSucc * B s.1 (α κ') + y.toAdd κ.castSucc * B s.1 (α κ) + y.toAdd 2 * B s.2 (α κ)
    filter_upwards [(eventually_all_finset (W ×ˢ A ×ˢ A)).2 fun y _ => show ∀ᶠ m in atTop, (p : ℤ_[p]) ^ (m + 1) ∣ G y.1 y.2 → G y.1 y.2 = 0 from (eq_or_ne (G y.1 y.2) 0).elim (fun o => .of_forall fun _ _ => o) fun o => (eventually_not_prime_pow_succ_dvd o).mono fun _ q r => (q r).elim] with m hm
    by_contra! q
    choose! ω c1 c2 c3 v c4 μ c5 f c6 c7 c8 using q
    have vl : ∀ s ∈ A, ∀ x, ω s x = θ m ^ (B s x.toAdd).appr (m + 1) := fun s o x => hB s _ ▸ k2_val (t m) (c1 s o) (c2 s o) x
    have ag : ∀ s ∈ A, ∀ s' ∈ A, ∀ x, x.toAdd r = 0 → ω s x = ω s' x := fun s o s' o' x q => by rw [vl s o, vl s' o', (B1 s s' _).2 (.inr q)]
    have o1 : ∀ x : ℤ_[p], θ m ^ x.appr (m + 1) = 1 ↔ (p : ℤ_[p]) ^ (m + 1) ∣ x := fun x => by simpa using k2_tw (t m) x 0
    refine big.not_ge ((Finset.card_le_mul_card_image (f := fun s => v s ^ ∏ s ∈ A, μ s) A W.card fun x _ => ?_).trans (Nat.mul_le_mul_left _ ?_))
    · generalize eC : A.filter (fun s => v s ^ ∏ s ∈ A, μ s = x) = C
      have mC : ∀ s ∈ C, s ∈ A ∧ v s ^ ∏ s ∈ A, μ s = x := fun s o => Finset.mem_filter.1 (eC ▸ o)
      choose! y y1 y2 using fun s (o : s ∈ C ×ˢ C) => show ∃ y ∈ W, G y s = 0 by
        obtain ⟨o, o'⟩ := (Finset.mem_product.1 o).imp (mC _) (mC _)
        have lc : IsLocallyConstant ((ω s.1).comp (L ![α 0, α 1, 0]) * (ω s.2).comp (L ![0, 0, α κ]) :) := (IsLocallyConstant.comp_continuous (g := ω s.1) (c1 _ o.1) (Lc _)).mul (IsLocallyConstant.comp_continuous (g := ω s.2) (c1 _ o'.1) (Lc _))
        by_contra! q
        refine w2 _ lc (by simp) (fun y b w => q y b (hm (y, s) (by simp [b, o.1, o'.1]) ?_)) lc.continuous _ _ _ _ (cψ _ (c1 _ o.1)) (cψ _ (c1 _ o'.1)) (fun k => ?_) (fun k => ?_) (c4 _ o.1) (c4 _ o'.1) _ (Finset.prod_ne_zero_iff.2 c5) (o.2.trans o'.2.symm)
        · rw [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, vl _ o.1, vl _ o'.1, ← k2_add (t m), o1] at w
          convert w using 1
          rcases κ2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [G, La, Fin.sum_univ_three, add_comm]
        · simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, L1, la]; fin_cases k <;> simp
        · have := ag _ o'.1 _ o.1 (ofAdd (α κ')) κ1
          simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, L1, la]
          rcases κ2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp [this]
      rcases C.card.eq_zero_or_pos with o | o
      · omega
      refine Nat.le_of_mul_le_mul_left ((Finset.card_product C C).ge.trans (Finset.card_le_mul_card_image_of_maps_to y1 _ fun w b => ?_)) o
      have k : ∀ s ∈ (C ×ˢ C).filter (y · = w), (s.1 ∈ C ∧ s.2 ∈ C) ∧ G w s = 0 := fun s q => ⟨Finset.mem_product.1 (Finset.mem_filter.1 q).1, (Finset.mem_filter.1 q).2 ▸ y2 s (Finset.mem_filter.1 q).1⟩
      by_cases u : w.toAdd 2 = 0
      · refine Finset.card_le_card_of_injOn Prod.snd (fun s q => (k s q).1.2) fun s q s' q' x => Prod.ext (((B1 _ _ _).1 (mul_left_cancel₀ (a := w.toAdd κ.castSucc) (fun o => w1 w b (toAdd.injective (funext fun i => ?_))) ?_)).resolve_right κ0) x
        · have n : B s.1 (α κ') ≠ 0 := fun z => c3 _ (mC _ (k s q).1.1).1 κ' (by rw [vl _ (mC _ (k s q).1.1).1, o1, toAdd_ofAdd, z]; exact dvd_zero _)
          have : w.toAdd κ'.castSucc = 0 := by simpa [G, o, u, n] using (k s q).2
          rcases κ2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> assumption
        · simpa only [G, u, zero_mul, add_zero, (B1 s.1 s'.1 _).2 (.inr κ1), add_right_inj] using (k s q).2.trans (k s' q').2.symm
      · exact Finset.card_le_card_of_injOn Prod.fst (fun s q => (k s q).1.1) fun s q s' q' x => Prod.ext x (((B1 _ _ _).1 (mul_left_cancel₀ u (by simpa only [G, x, add_right_inj] using (k s q).2.trans (k s' q').2.symm))).resolve_right κ0)
    choose s s1 s2 using fun x : A.image fun s => v s ^ ∏ s ∈ A, μ s => Finset.mem_image.1 x.2
    refine (Fintype.card_coe _).ge.trans (card_eigenvalues_le_card le (O.isClosed_of_isOpen oO) hS (nm_pow₂ (he k).2.2.2 (∏ s ∈ A, μ s)) (fun x => (ω (s x)).comp l) (f ∘ s) _ Subtype.val_injective (fun x x' y o => ag _ (s1 x) _ (s1 x') _ (lr y o)) fun x => ⟨c6 _ (s1 x), c7 _ (s1 x), ?_⟩)
    obtain ⟨b, eb⟩ := Finset.dvd_prod_of_mem μ (s1 x)
    have := (c8 _ (s1 x)).pw (nm_pow₂ (he k).2.2.2 _) le b
    rwa [← pow_mul, ← pow_mul, ← eb, s2] at this
  filter_upwards [k1, eventually_all.2 k2, k2_wall fr.sp e c θ 𝓖 t cf] with w b1 b2 b3 ω o q
  let π : PadicCoordinateGroup p 2 →* PadicCoordinateGroup p h := AddMonoidHom.toMultiplicative (Fintype.linearCombination ℤ_[p] α).toAddMonoidHom
  obtain ⟨ev, ce, hv⟩ := exists_ringHom_comp_universal_character u (ω := ω.comp π) ((IsLocallyConstant.continuous o).comp (show Continuous fun y : Fin 2 → ℤ_[p] => ∑ k, y k • α k by fun_prop))
  have ph := H ev _ _ d ce hv (cψ ω o) fun k => congrArg ω ((la k).trans (toAdd.injective (by simp [π])))
  by_contra n
  obtain ⟨k, m, m0, f, f1, f2, f3⟩ := exists_crossedHom_of_not_lineGermUnique Y oO (IsLocallyConstant.comp_continuous (g := ω) o cl) (i := i) (fun _ => rfl) (fun k => (fr.pc k).1) mz j z0 z1 he (b3 ω o q).1 ((congrArg ω (la 0)).trans_ne (b1 ω o q 0)) ph n
  exact b2 k ω o q (b1 ω o q) _ ph m m0 f f1 f2 f3
end ProPGrothendieck.MotivicMarkedExtensions.G
