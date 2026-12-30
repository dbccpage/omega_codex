import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.PowerAdjustment

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev ArtinAllFields.BaseChange₃

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S S₁ T T' : F.Lev}

theorem comm_cl {h : F.G} (hh : h ∈ comm₂ S) : S.toCl h = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.commutator_le_left _ _ hh)

theorem le_add (S : F.Lev) (w : Place p) : S ≤ S.add w := fun _ h => .inl h

theorem add_le {w : Place p} (h : S ≤ T) (hw : w ∈ T) : S.add w ≤ T := by
  rintro v (hv | ⟨g, hg, rfl⟩)
  · exact h hv
  · exact (T.smul_mem_iff hg).2 hw

theorem mem_add₂ {q q' : Place p} {w : Place p} (hw : w ∈ (S.add q).add q') (hn : w ∉ S) :
    (∃ g ∈ F.G, g • q = w) ∨ ∃ g ∈ F.G, g • q' = w := by
  rcases hw with (hw | hw) | hw
  exacts [absurd hw hn, .inl hw, .inr hw]

theorem new_of_mem {q : Place p} {w : Place p} (hw : w ∈ S.add q) (hn : w ∉ S) : ∃ g ∈ F.G, g • q = w :=
  hw.resolve_left hn

theorem IsNew.mono {q : Marked p} (h : IsNew T q) (hS : S ≤ T) : IsNew S q := ⟨h.deep, h.one, h.tame, fun m => h.notMem (hS m)⟩

theorem toCl_congr_of_le {g x : F.G} (hS : S ≤ T) (h : (g : 𝔾 p)⁻¹ * x ∈ ramKer F.G T.set) : S.toCl x = S.toCl g :=
  toCl_congr (ramKer_mono le_rfl hS h)

theorem collides_smul {𝔭 : Ideal S.Λ} {g : 𝔾 p} (hg : g ∈ F.G) {w : Place p} (h : S.Collides 𝔭 (g • w)) : S.Collides 𝔭 w := by
  intro x hx
  let g' : F.G := ⟨g, hg⟩
  have := h (g' * x * g'⁻¹) (by simpa [g'] using hx)
  rwa [show S.toCl (g' * x * g'⁻¹) = S.toCl x by rw [map_mul, map_mul, map_inv, mul_comm (S.toCl g'), mul_inv_cancel_right]] at this

def OntoAt (ψ ξ : F.G → ℤ_[p]) (w : Place p) : Prop := ∀ a b, ∃ g : F.G, (g : 𝔾 p) ∈ w.D ∧ ψ g = a ∧ ξ g = b

theorem OntoAt.smul {ψ ξ : F.G → ℤ_[p]} (hψ : ∀ a b, ψ (a * b) = ψ a + ψ b) (hξ : ∀ a b, ξ (a * b) = ξ a + ξ b) {g : 𝔾 p} (hg : g ∈ F.G)
    {w : Place p} (h : OntoAt ψ ξ w) : OntoAt ψ ξ (g • w) := fun a b => by
  obtain ⟨x, hx, ha, hb⟩ := h a b
  let g' : F.G := ⟨g, hg⟩
  exact ⟨g' * x * g'⁻¹, by simpa [g'] using hx, by rw [hom_conj hψ, ha], by rw [hom_conj hξ, hb]⟩

theorem OntoAt.not_van {ψ ξ : F.G → ℤ_[p]} {w : Place p} (h : OntoAt ψ ξ w) : ¬ Van (bar ψ) w := fun v => by
  obtain ⟨g, hg, ha, -⟩ := h 1 0
  have := v g hg
  simp [bar, ha] at this

theorem continuous_bar {η : F.G → ℤ_[p]} (h : η ∈ T.homs ℤ_[p]) : Continuous (bar η) :=
  (T.mem_homs_zmod.1 (show bar η ∈ T.homs (ZMod p) from ⟨bar_add h, fun g hg => by simp [bar, h.2 g hg]⟩)).2.1

theorem bar_mem {η : F.G → ℤ_[p]} (h : η ∈ T.homs ℤ_[p]) : bar η ∈ T.homs (ZMod p) := ⟨bar_add h, fun g hg => by simp [bar, h.2 g hg]⟩

theorem isUnit_phi {ψ : F.G → ℤ_[p]} (hψ : ψ ∈ T.homs ℤ_[p]) {q : Marked p} (hd : q.IsDeep F.G) (hq : q.w ∉ T)
    (hn : bar ψ (deepPrimeFrobenius hd) ≠ 0) : ψ (deepPrimeTameGenerator hd) = 0 ∧ IsUnit (ψ (deepPrimeFrobenius hd)) :=
  ⟨tau_eq_zero hψ hd hq, isUnit_of_toZMod hn⟩

theorem exists_new_inert (T₁ : F.Lev) {ψ : F.G → ℤ_[p]} (hψ : ψ ∈ T₁.homs ℤ_[p]) {𝒬 : Set (Place p)} (h𝒬 : 𝒬 ∈ fresh F)
    (Φ : Finset (F.G → ZMod p)) (hΦ : ∀ η ∈ Φ, η ∈ T₁.homs (ZMod p) ∧ ∃ g : F.G, F.ε g = 1 ∧ η g ≠ 0 ∧ bar ψ g ≠ 0) :
    ∃ T : F.Lev, T₁ ≤ T ∧ (∀ w ∈ T, w ∉ T₁ → w ∈ 𝒬 ∧ w.IsDeep F.G ∧ ¬ Van (bar ψ) w) ∧ (∀ η ∈ Φ, ∃ w ∈ T, w ∉ T₁ ∧ ¬ Van η w) ∧
      ∀ (T' : F.Lev), T ≤ T' → ∀ ξ ∈ T'.homs ℤ_[p], ∃ δ ∈ T.homs ℤ_[p], (∀ w ∈ T₁, Van δ w) ∧
        ∀ w ∈ T, w ∉ T₁ → OntoAt ψ (ξ + δ) w := by
  classical
  induction Φ using Finset.induction with
  | empty => exact ⟨T₁, le_rfl, fun w h h' => absurd h h', by simp, fun T' _ ξ _ => ⟨0, zero_mem _, fun w _ g _ => rfl, fun w h h' => absurd h h'⟩⟩
  | insert η Φ _ ih =>
    obtain ⟨T, le, hnew, hcov, hfix⟩ := ih fun η hη => hΦ η (Finset.mem_insert_of_mem hη)
    obtain ⟨hη, g₀, he, hg₀, hg₀'⟩ := hΦ η (Finset.mem_insert_self _ _)
    have hηT : η ∈ T.homs (ZMod p) := homs_mono _ le hη
    have hψT : ψ ∈ T.homs ℤ_[p] := homs_mono _ le hψ
    let 𝒰 : Set T.LevelClassGroup := T.toCl '' {g | η g ≠ 0 ∧ bar ψ g ≠ 0}
    have h𝒰 : IsOpen 𝒰 := QuotientGroup.isOpenMap_coe _
      ((isOpen_compl_singleton.preimage (T.mem_homs_zmod.1 hηT).2.1).inter (isOpen_compl_singleton.preimage (continuous_bar hψT)))
    obtain ⟨q, q', δ₀, pr, hq𝒰, hq𝒬, hq'𝒬⟩ := exists_fresh_pair (S := T) (h := 1) (one_mem _) h𝒬 h𝒰 ⟨g₀, he, g₀, ⟨hg₀, hg₀'⟩, rfl⟩
    have hd := pr.fst.deep
    have hd' := pr.snd.deep
    have hnq' : q'.w ∉ T := fun m => pr.snd.notMem (le_add _ _ m)
    have e1 : T.toCl (deepPrimeFrobenius hd') = T.toCl (deepPrimeFrobenius hd) := toCl_congr (by simpa [deepPrimeFrobenius] using pr.frob)
    obtain ⟨x, ⟨hx, hx'⟩, ex⟩ := hq𝒰
    have ex' : T.toCl (deepPrimeFrobenius hd) = T.toCl x := by rw [ex]; exact (cl_coe (K := F.G) (deepPrimeFrobenius hd)).symm
    have nη : η (deepPrimeFrobenius hd) ≠ 0 := by rwa [homs_toCl hηT ex']
    have nψ : bar ψ (deepPrimeFrobenius hd) ≠ 0 := by rwa [homs_toCl (bar_mem hψT) ex']
    have nψ' : bar ψ (deepPrimeFrobenius hd') ≠ 0 := by rwa [homs_toCl (bar_mem hψT) e1]
    set U := (T.add q.w).add q'.w with hU
    have leU : T ≤ U := (le_add _ _).trans (le_add _ _)
    refine ⟨U, le.trans leU, ?_, ?_, ?_⟩
    · intro w hw hn
      by_cases hwT : w ∈ T
      · exact hnew w hwT hn
      rcases mem_add₂ hw hwT with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
      · exact ⟨hq𝒬 ⟨g, hg, rfl⟩, hd.deep.smul hg, fun v => nψ ((van_smul_iff (bar_add hψT) hg).1 v _ (deepPrimeFrobenius_mem_decomposition hd))⟩
      · exact ⟨hq'𝒬 ⟨g, hg, rfl⟩, hd'.deep.smul hg, fun v => nψ' ((van_smul_iff (bar_add hψT) hg).1 v _ (deepPrimeFrobenius_mem_decomposition hd'))⟩
    · intro η' hη'
      rcases Finset.mem_insert.1 hη' with rfl | hη'
      · exact ⟨q.w, le_add _ _ (mem_add_self _ _), fun m => pr.fst.notMem (le m), fun v => nη (v _ (deepPrimeFrobenius_mem_decomposition hd))⟩
      · obtain ⟨w, hw, h1, h2⟩ := hcov η' hη'
        exact ⟨w, leU hw, h1, h2⟩
    · intro T' hT' ξ hξ
      obtain ⟨δ, hδ, hδv, hon⟩ := hfix T' (leU.trans hT') ξ hξ
      obtain ⟨c, hc, hc'⟩ := exists_two F (-bar ξ (deepPrimeTameGenerator hd)) (bar ξ (deepPrimeTameGenerator hd'))
      let k : ℤ_[p] := (c.val : ℕ)
      have hk : PadicInt.toZMod k = c := by simp [k]
      refine ⟨δ + k • δ₀, add_mem (homs_mono _ leU hδ) (Submodule.smul_mem _ _ pr.hom), fun w hw y hy => ?_, fun w hw hn => ?_⟩
      · simp [hδv w hw y hy, pr.van w (le hw) y hy]
      have hξ' : ξ + (δ + k • δ₀) ∈ T'.homs ℤ_[p] :=
        add_mem hξ (add_mem (homs_mono _ (leU.trans hT') hδ) (Submodule.smul_mem _ _ (homs_mono _ hT' pr.hom)))
      by_cases hwT : w ∈ T
      · intro a b
        obtain ⟨y, hy, ha, hb⟩ := hon w hwT hn a b
        refine ⟨y, hy, ha, ?_⟩
        simpa [pr.van w hwT y hy] using hb
      rcases mem_add₂ hw hwT with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
      · refine OntoAt.smul hψ.1 hξ'.1 hg fun a b => onto_of_two (homs_mono _ (leU.trans hT') hψT) hξ' hd
          (tau_eq_zero hψT hd pr.fst.notMem) (isUnit_of_toZMod nψ) (isUnit_of_toZMod ?_) a b
        simp [tau_eq_zero hδ hd pr.fst.notMem, pr.tau _ (rfl : (deepPrimeTameGenerator hd : 𝔾 p) = q.τ), hk]
        intro e
        exact hc (eq_neg_of_add_eq_zero_right e)
      · refine OntoAt.smul hψ.1 hξ'.1 hg fun a b => onto_of_two (homs_mono _ (leU.trans hT') hψT) hξ' hd'
          (tau_eq_zero hψT hd' hnq') (isUnit_of_toZMod nψ') (isUnit_of_toZMod ?_) a b
        simp [tau_eq_zero hδ hd' hnq', pr.tau' _ (rfl : (deepPrimeTameGenerator hd' : 𝔾 p) = q'.τ), hk]
        intro e
        exact hc' (sub_eq_zero.1 (by simpa [sub_eq_add_neg, bar] using e)).symm

structure GoodSplit (S : F.Lev) (ψ ξ φ₀ : F.G → ℤ_[p]) (𝓝 : Set (Ideal S.Λ)) (w : Place p) : Prop where
  deep : w.IsDeep F.G
  van : Van ψ w
  van' : Van ξ w
  move : ¬ Van (bar φ₀) w
  free : ∀ 𝔭 ∈ 𝓝, ¬ S.Collides 𝔭 w

theorem goodSplit {ψ ξ φ₀ : F.G → ℤ_[p]} {𝓝 : Set (Ideal S.Λ)} (hψ : ψ ∈ T.homs ℤ_[p]) (hξ : ξ ∈ T.homs ℤ_[p]) (hφ : φ₀ ∈ T.homs ℤ_[p])
    (hS : S ≤ T) {q : Marked p} (hd : q.IsDeep F.G) (hq : q.w ∉ T) {x : F.G} (e : T.toCl (deepPrimeFrobenius hd) = T.toCl x) (h1 : ψ x = 0) (h2 : ξ x = 0)
    (h3 : bar φ₀ x ≠ 0) (h4 : ∀ 𝔭 ∈ 𝓝, of ℤ_[p] (S.toCl x) - 1 ∉ 𝔭) {g : 𝔾 p} (hg : g ∈ F.G) : GoodSplit S ψ ξ φ₀ 𝓝 (g • q.w) where
  deep := hd.deep.smul hg
  van := van_smul hψ.1 hg (van_marked hψ.1 (T.mem_homs_padic.1 hψ).2.1 hd (tau_eq_zero hψ hd hq) ((homs_toCl hψ e).trans h1))
  van' := van_smul hξ.1 hg (van_marked hξ.1 (T.mem_homs_padic.1 hξ).2.1 hd (tau_eq_zero hξ hd hq) ((homs_toCl hξ e).trans h2))
  move v := h3 (by rw [← homs_toCl (bar_mem hφ) e]; exact (van_smul_iff (bar_add hφ) hg).1 v _ (deepPrimeFrobenius_mem_decomposition hd))
  free 𝔭 h𝔭 c := h4 𝔭 h𝔭 (by
    have := collides_smul hg c _ (deepPrimeFrobenius_mem_decomposition hd)
    rwa [show S.toCl (deepPrimeFrobenius hd) = S.toCl x by
      exact (congrArg S.toCl (Subtype.ext (by simp) : _ = deepPrimeFrobenius hd)).symm.trans ((congrArg (Lev.lower hS) e).trans (congrArg S.toCl (Subtype.ext (by simp) : _ = x)))] at this)

theorem exists_splits (S T : F.Lev) (hS : S ≤ T) {ψ ξ φ₀ : F.G → ℤ_[p]} (hψ : ψ ∈ T.homs ℤ_[p]) (hξ : ξ ∈ T.homs ℤ_[p])
    (hφ : φ₀ ∈ T.homs ℤ_[p]) (𝓝 : Set (Ideal S.Λ)) (s : Finset F.G)
    (hs : ∀ x ∈ s, F.ε x = 1 ∧ ψ x = 0 ∧ ξ x = 0 ∧ bar φ₀ x ≠ 0 ∧ ∀ 𝔭 ∈ 𝓝, of ℤ_[p] (S.toCl x) - 1 ∉ 𝔭) :
    ∃ U : F.Lev, T ≤ U ∧ (∀ w ∈ U, w ∉ T → GoodSplit S ψ ξ φ₀ 𝓝 w) ∧
      ∀ x ∈ s, ∃ q : Marked p, IsNew T q ∧ q.w ∈ U ∧ (x : 𝔾 p)⁻¹ * q.φ ∈ ramKer F.G T.set := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨T, le_rfl, fun w h h' => absurd h h', by simp⟩
  | insert x s _ ih =>
    obtain ⟨U, le, hnew, hcov⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    obtain ⟨he, h1, h2, h3, h4⟩ := hs x (Finset.mem_insert_self _ _)
    obtain ⟨q, hq, hφq, -, -⟩ := exists_new U (g := x) he Filter.univ_mem (X := ∅) (by simp)
    have hq' := IsNew.mono hq le
    have hr : (x : 𝔾 p)⁻¹ * q.φ ∈ ramKer F.G T.set := ramKer_mono le_rfl le hφq
    refine ⟨U.add q.w, le.trans (le_add _ _), fun w hw hn => ?_, fun y hy => ?_⟩
    · by_cases hwU : w ∈ U
      · exact hnew w hwU hn
      obtain ⟨g, hg, rfl⟩ := new_of_mem hw hwU
      exact goodSplit hψ hξ hφ hS hq.deep hq'.notMem (toCl_congr (by simpa [deepPrimeFrobenius] using hr)) h1 h2 h3 h4 hg
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨q, hq', mem_add_self _ _, hr⟩
      · obtain ⟨q₁, a, b, c⟩ := hcov y hy
        exact ⟨q₁, a, le_add _ _ b, c⟩

theorem exists_pairs (S T : F.Lev) (hS : S ≤ T) {ψ ξ φ₀ : F.G → ℤ_[p]} (hψ : ψ ∈ T.homs ℤ_[p]) (hξ : ξ ∈ T.homs ℤ_[p])
    (hφ : φ₀ ∈ T.homs ℤ_[p]) (𝓝 : Set (Ideal S.Λ)) {g : F.G}
    (hg : F.ε g = 1 ∧ ψ g = 0 ∧ ξ g = 0 ∧ bar φ₀ g ≠ 0 ∧ ∀ 𝔭 ∈ 𝓝, of ℤ_[p] (S.toCl g) - 1 ∉ 𝔭) (s : Finset F.G) (hs : ∀ h ∈ s, h ∈ comm₂ T) :
    ∃ U : F.Lev, T ≤ U ∧ (∀ w ∈ U, w ∉ T → GoodSplit S ψ ξ φ₀ 𝓝 w) ∧
      ∀ h ∈ s, ∃ q q' η, IsPair T h q q' η ∧ q.w ∈ U ∧ q'.w ∈ U := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨T, le_rfl, fun w h h' => absurd h h', by simp⟩
  | insert h s _ ih =>
    obtain ⟨U, le, hnew, hcov⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    obtain ⟨he, h1, h2, h3, h4⟩ := hg
    obtain ⟨q, q', η, pr, hφq, -⟩ := exists_pair (hs h (Finset.mem_insert_self _ _)) he (X := ∅) (by simp)
    have hnq' : q'.w ∉ T := fun m => pr.snd.notMem (le_add _ _ m)
    have e : T.toCl (deepPrimeFrobenius pr.fst.deep) = T.toCl g := toCl_congr (by simpa [deepPrimeFrobenius] using hφq)
    have e' : T.toCl (deepPrimeFrobenius pr.snd.deep) = T.toCl g := by
      rw [toCl_congr (g := deepPrimeFrobenius pr.fst.deep * h) (x := deepPrimeFrobenius pr.snd.deep) (by simpa [deepPrimeFrobenius] using pr.frob), map_mul, comm_cl pr.mem, mul_one, e]
    refine ⟨(U.add q.w).add q'.w, le.trans ((le_add _ _).trans (le_add _ _)), fun w hw hn => ?_, fun y hy => ?_⟩
    · by_cases hwU : w ∈ U
      · exact hnew w hwU hn
      rcases mem_add₂ hw hwU with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact goodSplit hψ hξ hφ hS pr.fst.deep pr.fst.notMem e h1 h2 h3 h4 ha
      · exact goodSplit hψ hξ hφ hS pr.snd.deep hnq' e' h1 h2 h3 h4 ha
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨q, q', η, pr, le_add _ _ (mem_add_self _ _), mem_add_self _ _⟩
      · obtain ⟨q₁, q₂, η₁, a, b, c⟩ := hcov y hy
        exact ⟨q₁, q₂, η₁, a, (le_add _ _).trans (le_add _ _) b, (le_add _ _).trans (le_add _ _) c⟩

end ArtinAllFieldsProofs.TowerMarkedPrimes
