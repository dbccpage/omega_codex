import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.MarkedSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupCusps.TransferDoubleCosets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem alpha_free {g m : ℕ} (α β : Fin g → F) (x : Fin (m + 1) → F) (h : MarkSys p α β x) :
    ∃ a : Fin (2 * g + m) → (⊤ : Subgroup F), FreeSys p ⊤ (2 * g + m) a := by
  classical
  obtain ⟨_, _, hrel, huniv⟩ := h
  let T := Fin g ⊕ Fin g ⊕ Fin m
  have hc : Fintype.card T = 2 * g + m := by
    simp only [T, Fintype.card_sum, Fintype.card_fin]; ring
  let e : T ≃ Fin (2 * g + m) := Fintype.equivFinOfCardEq hc
  let gen : T → F := Sum.elim α (Sum.elim β fun c => x c.castSucc)
  refine ⟨fun i => ⟨gen (e.symm i), Subgroup.mem_top _⟩, ?_⟩
  intro P _ _ hP v
  set a : Fin g → P := fun j => v (e (Sum.inl j)) with ha
  set b : Fin g → P := fun j => v (e (Sum.inr (Sum.inl j))) with hb
  set ξ' : Fin m → P := fun c => v (e (Sum.inr (Sum.inr c))) with hξ'
  set C : P := (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod with hC
  set z : P := (C * (List.ofFn ξ').prod)⁻¹ with hz
  set ξ : Fin (m + 1) → P := Fin.snoc (α := fun _ => P) ξ' z with hξ
  have hξc : ∀ c : Fin m, ξ c.castSucc = ξ' c := fun c => by rw [hξ, Fin.snoc_castSucc]
  have hξl : ξ (Fin.last m) = z := by rw [hξ, Fin.snoc_last]
  have hr : rel a b ξ = 1 := by
    rw [rel, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_prod_last, hξl, ← hC]
    simp only [hξc]
    rw [← mul_assoc, hz, mul_inv_cancel]
  obtain ⟨t, ⟨ht0, hta, htb, htx⟩, htu⟩ := huniv P hP a b ξ hr
  refine ⟨t.comp (Subgroup.subtype ⊤), ⟨ht0.comp_continuous continuous_subtype_val, ?_⟩, ?_⟩
  · intro i
    show t (gen (e.symm i)) = v i
    rcases hi : e.symm i with j | j | c
    · show t (α j) = v i
      rw [hta, ha]
      simp only [← hi, Equiv.apply_symm_apply]
    · show t (β j) = v i
      rw [htb, hb]
      simp only [← hi, Equiv.apply_symm_apply]
    · show t (x c.castSucc) = v i
      rw [htx, hξc, hξ']
      simp only [← hi, Equiv.apply_symm_apply]
  · rintro t1 ⟨h10, h1v⟩
    let t2 : F →* P := t1.comp (Subgroup.topEquiv (G := F)).symm.toMonoidHom
    have ht2 : ∀ y : F, t2 y = t1 ⟨y, Subgroup.mem_top _⟩ := fun y => rfl
    have h2a : ∀ j, t2 (α j) = a j := by
      intro j
      have := h1v (e (Sum.inl j))
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have h2b : ∀ j, t2 (β j) = b j := by
      intro j
      have := h1v (e (Sum.inr (Sum.inl j)))
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have h2c : ∀ c : Fin m, t2 (x c.castSucc) = ξ' c := by
      intro c
      have := h1v (e (Sum.inr (Sum.inr c)))
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have h2l : t2 (x (Fin.last m)) = z := by
      have h3 := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_rel_map t2 α β x
      rw [hrel, map_one, rel, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_prod_last] at h3
      simp only [h2a, h2b, h2c] at h3
      rw [← hC, ← mul_assoc] at h3
      rw [hz]
      exact eq_inv_of_mul_eq_one_right h3.symm
    have h2 : t2 = t := by
      apply htu
      refine ⟨h10.comp_continuous (continuous_id.subtype_mk _), h2a, h2b, fun c => ?_⟩
      refine Fin.lastCases ?_ (fun c => ?_) c
      · rw [h2l, hξl]
      · rw [h2c, hξc]
    ext y
    rw [← h2]
    rfl


theorem alpha_sum {g n m : ℕ} (α β : Fin g → F) (x : Fin n → F) (hrel : rel α β x = 1)
    (V : Subgroup F) [V.FiniteIndex]
    (cu : Fin (m + 1) → Fin n) (τ : Fin (m + 1) → F) (μ : Fin (m + 1) → ℕ) (y : Fin (m + 1) → V)
    (hC : CuspData x V cu τ μ y) (l : V → ZMod p) (hl : l ∈ locallyConstantHomsZMod p V) : ∑ e, l (y e) = 0 := by
  classical
  let ϕ : V →* Multiplicative (ZMod p) := basis_toHom p l hl.2
  have hT : ∀ c, MonoidHom.transfer ϕ (x c) = ∏ e : {e // cu e = c}, ϕ (y e) := by
    intro c
    refine AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct.transfer_eq_prod_double_coset_reps V ϕ (x c) (fun e : {e // cu e = c} => τ e) (fun e => μ e)
      (fun e => y e) ?_ ?_ ?_ ?_
    · rintro ⟨e, rfl⟩; exact (hC.1 e).1
    · rintro ⟨e, rfl⟩; exact (hC.1 e).2.1
    · rintro ⟨e, rfl⟩; exact (hC.1 e).2.2
    · intro t
      obtain ⟨e, ⟨he, h⟩, hu⟩ := hC.2.2 c t
      refine ⟨⟨e, he⟩, h, ?_⟩
      rintro ⟨e', he'⟩ h'
      exact Subtype.ext (hu e' ⟨he', h'⟩)
  have h1 : MonoidHom.transfer ϕ (rel α β x) = ∏ c, MonoidHom.transfer ϕ (x c) := by
    unfold rel
    rw [map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, List.prod_ofFn,
      List.prod_ofFn]
    have : ∀ i, ((MonoidHom.transfer ϕ) ∘ fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹) i = 1 := by
      intro i
      simp only [Function.comp, map_mul, map_inv]
      rw [mul_comm (MonoidHom.transfer ϕ (α i)), mul_inv_cancel_right, mul_inv_cancel]
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_const_one, one_mul]
    rfl
  rw [hrel, map_one] at h1
  have h2 : ∏ c, MonoidHom.transfer ϕ (x c) = ∏ e, ϕ (y e) := by
    rw [Finset.prod_congr rfl (fun c _ => hT c)]
    exact Fintype.prod_fiberwise cu (fun e => ϕ (y e))
  rw [h2] at h1
  have h3 : ∏ e, ϕ (y e) = Multiplicative.ofAdd (∑ e, l (y e)) := (ofAdd_sum _ _).symm
  rw [h3] at h1
  exact ofAdd_eq_one.1 h1.symm

theorem alpha_surf_zero (W : Subgroup F) {h : ℕ} (a b : Fin h → W) (hS : SurfSys p W h a b)
    (l : W → ZMod p) (hl : l ∈ locallyConstantHomsZMod p W) (h0 : ∀ j, l (Sum.elim a b j) = 0) : l = 0 := by
  obtain ⟨-, -, hU⟩ := hS
  obtain ⟨t0, -, hu⟩ := hU _ (multiplicative_zmod_isPGroup₂ p) (fun _ => 1) (fun _ => 1) (by simp)
  have h1 := hu (basis_toHom p l hl.2) ⟨basis_toHom_lc p l hl, fun i => by
    rw [basis_toHom_apply, show l (a i) = 0 from h0 (Sum.inl i)]; rfl, fun i => by
    rw [basis_toHom_apply, show l (b i) = 0 from h0 (Sum.inr i)]; rfl⟩
  have h2 := hu 1 ⟨IsLocallyConstant.const 1, fun i => rfl, fun i => rfl⟩
  funext x
  have := congrArg (fun f : W →* Multiplicative (ZMod p) => Multiplicative.toAdd (f x))
    (h1.trans h2.symm)
  exact this

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem alpha_genus (hP : ProP p F) {g : ℕ} (a b : Fin g → (⊤ : Subgroup F))
    (hS : SurfSys p ⊤ g a b) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ (h : ℕ) (a' b' : Fin h → V), SurfSys p V h a' b' ∧ h + V.index = 1 + V.index * g := by
  refine AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (p := p) F hP (fun V => ∃ (h : ℕ) (a' b' : Fin h → V),
    SurfSys p V h a' b' ∧ h + V.index = 1 + V.index * g)
    ⟨g, a, b, hS, by rw [Subgroup.index_top]; ring⟩ ?_ V hV
  rintro U U' - ⟨h, a1, b1, hS1, he⟩ hI
  have hh := hS1.1
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  obtain ⟨a2, b2, hS2⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_of_index_p p U U' m a1 b1 hI hS1
  refine ⟨p * m + 1, a2, b2, hS2, ?_⟩
  rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.index_eq_mul_of_idxP p U U' hI]
  have e : m + U.index = U.index * g := by
    have he' := he
    generalize U.index * g = t at he' ⊢
    omega
  calc p * m + 1 + p * U.index = 1 + p * (m + U.index) := by ring
    _ = 1 + p * U.index * g := by rw [e]; ring

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D]

theorem alpha_retr (hP : ProP p F) {n G : ℕ} {x : Fin n → F} {A B : Fin G → (⊤ : Subgroup D)}
    {i i' : F →* D} {r : D →* F} {t : Fin n → D} {c0 : Fin n} (hD : Dbl p x A B i i' r t c0) :
    ∃ r' : D →* F, Dbl p x A B i i' r' t c0 ∧ ∀ c, r' (t c) = 1 := by
  obtain ⟨hPD, hS, hi, hi', -, -, -, ht0, hconj, hU, hform⟩ := hD
  obtain ⟨r', ⟨hc, h1, h2, h3⟩, -⟩ := hU F hP (MonoidHom.id F) (MonoidHom.id F) (fun _ => 1)
    continuous_id continuous_id rfl (fun c => by simp)
  exact ⟨r', ⟨hPD, hS, hi, hi', hc, h1, h2, ht0, hconj, hU, hform⟩, h3⟩

theorem alpha_count (hUPW : WreathExtensionOfMaps p) (hP : ProP p F) {g n G m : ℕ} {α β : Fin g → F}
    {x : Fin n → F} (hM : MarkSys p α β x) {A B : Fin G → (⊤ : Subgroup D)}
    {i i' : F →* D} {r : D →* F} {t : Fin n → D} {c0 : Fin n} (hD : Dbl p x A B i i' r t c0)
    (hG : G + 1 = 2 * g + n) (hr : ∀ c, r (t c) = 1) (V : Subgroup F) (hV : IsOpen (V : Set F))
    {cu : Fin (m + 1) → Fin n} {τ : Fin (m + 1) → F} {μ : Fin (m + 1) → ℕ} {y : Fin (m + 1) → V}
    (hC : CuspData x V cu τ μ y) :
    (∀ ξ : Fin (m + 1) → ZMod p, ∑ e, ξ e = 0 → ∃ l ∈ locallyConstantHomsZMod p V, ∀ e, l (y e) = ξ e) ∧
    (∀ L ∈ locallyConstantHomsZMod p (V.comap r), (∀ (v : V) hv, L ⟨i v, hv⟩ = 0) →
      (∀ (v : V) hv, L ⟨i' v, hv⟩ = 0) →
      (∀ e hv, L ⟨i (τ e) * t (cu e) * (i' (τ e))⁻¹, hv⟩ = 0) → L = 0) ∧
    ∃ (R : ℕ) (aV : Fin R → V) (aW bW : Fin R → V.comap r),
      FreeSys p V R aV ∧ SurfSys p (V.comap r) R aW bW := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hM.1; omega⟩
  obtain rfl : G = 2 * g + n' := by omega
  have hD' := hD
  obtain ⟨hPD, hS, hic, hic', hrc, hri, hri', -, -, -, -⟩ := hD'
  have hfin : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨aF, hF⟩ := alpha_free p α β x hM
  obtain ⟨R, aV, hFV, eV⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p hP aF hF V hV
  have hWo : IsOpen ((V.comap r : Subgroup D) : Set D) := hV.preimage hrc
  obtain ⟨R', aW, bW, hSW, eW⟩ := alpha_genus p hPD A B hS (V.comap r) hWo
  have hidx : (V.comap r).index = V.index :=
    Subgroup.index_comap_of_surjective V (fun z => ⟨i z, hri z⟩)
  rw [hidx] at eW
  obtain rfl : R = R' := Nat.add_right_cancel (eV.trans eW.symm)
  have hmi : ∀ v : V, i v ∈ V.comap r := fun v => by
    rw [Subgroup.mem_comap, hri]; exact v.2
  have hmi' : ∀ v : V, i' v ∈ V.comap r := fun v => by
    rw [Subgroup.mem_comap, hri']; exact v.2
  have hms : ∀ e, i (τ e) * t (cu e) * (i' (τ e))⁻¹ ∈ V.comap r := fun e => by
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, hri, hri', hr, mul_one, mul_inv_cancel]
    exact V.one_mem
  let iV : V → V.comap r := fun v => ⟨i v, hmi v⟩
  let iV' : V → V.comap r := fun v => ⟨i' v, hmi' v⟩
  let s : Fin (m + 1) → V.comap r := fun e => ⟨_, hms e⟩
  have hiVc : Continuous iV := (hic.comp continuous_subtype_val).subtype_mk _
  have hiVc' : Continuous iV' := (hic'.comp continuous_subtype_val).subtype_mk _
  have hiVm : ∀ a b, iV (a * b) = iV a * iV b := fun a b => Subtype.ext (map_mul i _ _)
  have hiVm' : ∀ a b, iV' (a * b) = iV' a * iV' b := fun a b => Subtype.ext (map_mul i' _ _)
  let Ψ1 : locallyConstantHomsZMod p (V.comap r) →ₗ[ZMod p] locallyConstantHomsZMod p V :=
    (LinearMap.funLeft (ZMod p) (ZMod p) iV).restrict (fun L hL =>
      ⟨hL.1.comp_continuous hiVc, fun a b => by
        show L (iV (a * b)) = L (iV a) + L (iV b)
        rw [hiVm, hL.2]⟩)
  let Ψ2 : locallyConstantHomsZMod p (V.comap r) →ₗ[ZMod p] locallyConstantHomsZMod p V :=
    (LinearMap.funLeft (ZMod p) (ZMod p) iV').restrict (fun L hL =>
      ⟨hL.1.comp_continuous hiVc', fun a b => by
        show L (iV' (a * b)) = L (iV' a) + L (iV' b)
        rw [hiVm', hL.2]⟩)
  have hfdV : FiniteDimensional (ZMod p) (locallyConstantHomsZMod p V) := basis_free_fin p hFV
  have hW2 := basis_fin_le p (locallyConstantHomsZMod p (V.comap r)) (Sum.elim aW bW)
    (alpha_surf_zero p (V.comap r) aW bW hSW)
  have hfdW : FiniteDimensional (ZMod p) (locallyConstantHomsZMod p (V.comap r)) := hW2.1
  have hWle : Module.finrank (ZMod p) (locallyConstantHomsZMod p (V.comap r)) ≤ 2 * R := by
    have := hW2.2
    rw [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have key := alpha_lin p R m (basis_free_finrank p hFV) hWle (basis_ev p (locallyConstantHomsZMod p V) y) Ψ1 Ψ2
    (basis_ev p (locallyConstantHomsZMod p (V.comap r)) s)
    (fun l => alpha_sum p α β x hM.2.2.1 V cu τ μ y hC l l.2) (by
      intro l1 l2 κ hev
      obtain ⟨h, κ0, hlc, -, h1, h2, h3⟩ := hUPW F g (n' + 1) α β x hP hM D (2 * g + n') A B i i' r t
        c0 hD hr V hV m cu τ μ y hC (Multiplicative (ZMod p)) (multiplicative_zmod_isPGroup₂ p)
        (basis_toHom p (l1 : V → ZMod p) l1.2.2) (basis_toHom p (l2 : V → ZMod p) l2.2.2) (fun e => Multiplicative.ofAdd (κ e))
        (basis_toHom_lc p (l1 : V → ZMod p) l1.2) (basis_toHom_lc p (l2 : V → ZMod p) l2.2) (fun e => by
          rw [mul_inv_cancel_comm, basis_toHom_apply, basis_toHom_apply]
          exact congrArg Multiplicative.ofAdd (congrFun hev e))
      refine ⟨⟨_, basis_ofHom_mem p h hlc⟩, Multiplicative.toAdd κ0, ?_, ?_, ?_⟩
      · refine Subtype.ext (funext fun v => ?_)
        show Multiplicative.toAdd (h ⟨i v, hmi v⟩) = (l1 : V → ZMod p) v
        rw [h1]; rfl
      · refine Subtype.ext (funext fun v => ?_)
        show Multiplicative.toAdd (h ⟨i' v, hmi' v⟩) = (l2 : V → ZMod p) v
        rw [h2, mul_inv_cancel_comm]; rfl
      · intro e
        show Multiplicative.toAdd (h ⟨_, hms e⟩) = κ e - Multiplicative.toAdd κ0
        rw [h3, sub_eq_add_neg]; rfl)
  refine ⟨?_, ?_, R, aV, aW, bW, hFV, hSW⟩
  · intro ξ hξ
    obtain ⟨l, hl⟩ := key.1 ξ hξ
    exact ⟨l, l.2, fun e => congrFun hl e⟩
  · intro L hL h1 h2 h3
    have := key.2 ⟨L, hL⟩ (Subtype.ext (funext fun v => h1 v _)) (Subtype.ext (funext fun v => h2 v _))
      (funext fun e => h3 e _)
    exact congrArg Subtype.val this
end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis
