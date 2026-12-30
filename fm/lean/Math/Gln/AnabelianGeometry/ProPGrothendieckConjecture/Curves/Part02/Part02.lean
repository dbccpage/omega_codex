import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ Multiplicative ProPGrothendieck.CurveTowers.F PadicInt
theorem transfer_eq_prod_conjNormal {G A ι : Type} [Group G] [CommGroup A] [Fintype ι] (N : Subgroup G) [hN : N.Normal] [N.FiniteIndex] (g : ι → G) (b : Function.Bijective fun i => (g i : G ⧸ N)) (φ : N →* A) (s : N) :
    φ.transfer s = ∏ i, φ (MulAut.conjNormal (g i)⁻¹ s) := by
  let T : N.LeftTransversal := default
  let _ := N.fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_def φ T]
  refine (Fintype.prod_bijective _ b _ _ fun i => ?_).symm
  have e : (s : G)⁻¹ • (g i : G ⧸ N) = g i := by rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (inv_mem s.2), one_mul]
  have m := QuotientGroup.eq.1 (T.2.quotientGroupMk_leftQuotientEquiv (g i))
  refine Eq.trans (by simp) (congrArg φ (a₁ := ⟨_, m⟩ * MulAut.conjNormal (g i)⁻¹ s * (⟨_, m⟩ : N)⁻¹) (Subtype.ext ?_))
  simp [Subgroup.smul_apply_eq_smul_apply_inv_smul, e, mul_assoc]
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
theorem c1_sym {g : ℕ} (W : Submodule (ZMod p) (Fin g ⊕ Fin g → ZMod p)) {y} (n : y ∉ W) (h : ∀ x ∈ W, ∀ z, z = y ∨ z ∈ W → ∑ i, (x (.inl i) * z (.inr i) - x (.inr i) * z (.inl i)) = 0) :
    Module.finrank (ZMod p) W < g := by
  classical
  let β : LinearMap.BilinForm (ZMod p) (Fin g ⊕ Fin g → ZMod p) := .mk₂ _ (fun x y => ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)))
    (fun _ _ _ => by simp [← Finset.sum_add_distrib, -Finset.sum_sub_distrib, add_mul, add_sub_add_comm]) (fun _ _ _ => by simp [Finset.mul_sum, mul_sub, mul_assoc])
    (fun _ _ _ => by simp [← Finset.sum_add_distrib, -Finset.sum_sub_distrib, mul_add, add_sub_add_comm]) (fun _ _ _ => by simp [Finset.mul_sum, mul_sub, mul_left_comm])
  have nd : β.Nondegenerate := ⟨fun x h => funext fun j => by cases j with
    | inl i => simpa [β, Pi.single_apply] using h (Pi.single (.inr i) 1)
    | inr i => simpa [β, Pi.single_apply] using h (Pi.single (.inl i) 1), fun x h => funext fun j => by cases j with
    | inl i => simpa [β, Pi.single_apply] using h (Pi.single (.inr i) 1)
    | inr i => simpa [β, Pi.single_apply] using h (Pi.single (.inl i) 1)⟩
  have k := Submodule.finrank_lt_finrank_of_lt (s := W) (t := β.orthogonal W) (SetLike.lt_iff_le_and_exists.2 ⟨fun z a x b => h x b z (.inr a), y, fun x b => h x b y (.inl rfl), n⟩)
  rw [LinearMap.BilinForm.finrank_orthogonal nd, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at k
  omega
theorem eqOn_of_pairing_eq {O : Subgroup G} {h : ℕ} {a b : Fin h → O} (S : SurfSys p O h a b) {l l' : G → ℤ_[p]} (hl : IsHom p O l) (hl' : IsHom p O l')
    (k : ∀ m, IsHom p O m → SecondMomentModules.om p a b l m = SecondMomentModules.om p a b l' m) : ∀ d ∈ O, l d = l' d := by
  obtain ⟨π, hπ, he⟩ := u0_h2_dual p S
  refine isHom_ext_of_isAbelianPPowerBasis p (gen_of_surf p S) hl hl' fun j => ?_
  have k := k _ (hπ j.swap)
  have h1 : ∀ j i, π j (a i) = if .inl i = j then 1 else 0 := fun j i => he j (.inl i)
  have h2 : ∀ j i, π j (b i) = if .inr i = j then 1 else 0 := fun j i => he j (.inr i)
  cases j <;> simpa [SecondMomentModules.om, h1, h2] using k
theorem c1_lin {O : Subgroup G} {l m : G → ℤ_[p]} (hl : IsHom p O l) (hm : IsHom p O m) (c : ℤ_[p]) : IsHom p O fun d => l d + c * m d :=
  ⟨hl.1.add (continuousOn_const.mul hm.1), fun x a y b => by simp only [hl.2 x a y b, hm.2 x a y b]; ring⟩
theorem isHom_comp_continuous₂ {l : G → ℤ_[p]} (hl : IsHom p ⊤ l) {t : G →* G} (c : Continuous t) : IsHom p ⊤ fun d => l (t d) :=
  ⟨((continuousOn_univ.1 hl.1).comp c).continuousOn, fun x _ y _ => by simp only [map_mul, hl.2 _ trivial _ trivial]⟩
def c1M {O : Subgroup G} {l : G → ℤ_[p]} (hl : IsHom p O l) : O →* Multiplicative ℤ_[p] := .mk' (fun d => ofAdd (l d)) fun x y => congrArg ofAdd (hl.2 _ x.2 _ y.2)
variable [IsTopologicalGroup G]
theorem c1_lc {A : Type} [Group A] (φ : G →* A) (o : IsOpen (φ.ker : Set G)) : IsLocallyConstant φ := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
  Filter.mem_of_superset ((o.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)) fun y (e : φ (x⁻¹ * y) = 1) => by
    rw [map_mul, map_inv, inv_mul_eq_one] at e
    exact e.symm
variable {g : ℕ} {A B : Fin g → (⊤ : Subgroup G)} (S : SurfSys p ⊤ g A B)
include S
omit [IsTopologicalGroup G] in
theorem eq_of_isLocallyConstant_of_eq_on_generators {c c' : (⊤ : Subgroup G) →* Multiplicative (ZMod p)} (h : IsLocallyConstant c) (h' : IsLocallyConstant c') (e : ∀ j, c (Sum.elim A B j) = c' (Sum.elim A B j)) : c = c' :=
  (S.2.2 _ (IsPGroup.of_card (n := 1) (by simp)) (c' ∘ A) (c' ∘ B) (by simp)).unique ⟨h, fun i => e (.inl i), fun i => e (.inr i)⟩ ⟨h', fun _ => rfl, fun _ => rfl⟩
theorem c1_lift (c : (⊤ : Subgroup G) →* Multiplicative (ZMod p)) (h : IsLocallyConstant c) : ∃ l : G → ℤ_[p], IsHom p ⊤ l ∧ ∀ d : (⊤ : Subgroup G), toZMod (l d) = toAdd (c d) := by
  obtain ⟨l, hl, e⟩ := exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p S) fun j => ((toAdd (c (Sum.elim A B j))).val : ℤ_[p])
  refine ⟨l, hl, DFunLike.congr_fun (eq_of_isLocallyConstant_of_eq_on_generators S (c := (toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp (c1M hl)) (c1_lc _ ?_) h fun j => ?_)⟩
  · exact Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (((FreeQuotientUniqueCurveFinGen.a2_op 1).preimage hl.1.domRestrict).mem_nhds (show _ ∣ l 1 from isHom_map_one₂ p hl ▸ dvd_zero _))
      fun d m => (FreeQuotientUniqueCurveFinGen.a2_z (l d)).2 ((dvd_pow_self _ one_ne_zero).trans m))
  · change toZMod (l _) = toAdd _
    simp [e]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
theorem exists_isHom_isUnit_om_comp {t : G →* G} (tc : Continuous t) (tt : ∀ y, t (t y) = t y) (n : Nat.card {l : (⊤ : Subgroup G) →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d, t d.1 = 1 → l d = 1} = p ^ g)
    {τ : G → ℤ_[p]} (hτ : IsHom p ⊤ τ) (t0 : ∀ d, τ (t d) = 0) {T : G} (T1 : t T = 1) (T2 : τ T = 1) : ∃ m, IsHom p ⊤ m ∧ IsUnit (SecondMomentModules.om p A B (fun d => m (t d)) τ) := by
  classical
  by_contra! nu
  let t' : (⊤ : Subgroup G) →* (⊤ : Subgroup G) := (t.comp (Subgroup.subtype _)).codRestrict _ fun _ => trivial
  obtain ⟨z, hz⟩ := surfaceForm_proportional p G ⊤ _ _ A B (t' ∘ A) (t' ∘ B) S (by
    have := congrArg t' S.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at this
    simpa only [Function.comp_def, map_mul, map_inv] using this)
  replace hz : ∀ l m, IsHom p ⊤ l → IsHom p ⊤ m → SecondMomentModules.om p A B (fun d => l (t d)) (fun d => m (t d)) = z * SecondMomentModules.om p A B l m := hz
  obtain ⟨l, hl, kl⟩ := u0_h2_orthExists p S (y := T) trivial
  obtain rfl : z = 0 := by simpa [kl _ hτ, T2, t0, SecondMomentModules.om] using ((hz l τ hl hτ).trans (by rw [kl _ hτ, T2, mul_one])).symm
  let r : (G → ℤ_[p]) → Fin g ⊕ Fin g → ZMod p := fun l j => toZMod (l (Sum.elim A B j :))
  have b : ∀ l m, ∑ i, (r l (.inl i) * r m (.inr i) - r l (.inr i) * r m (.inl i)) = toZMod (SecondMomentModules.om p A B l m) := fun l m => by simp [r, SecondMomentModules.om]
  have z : IsHom p ⊤ fun _ : G => (0 : ℤ_[p]) := ⟨continuousOn_const, by simp⟩
  let W : Submodule (ZMod p) (Fin g ⊕ Fin g → ZMod p) :=
    { carrier := {x | ∃ l, IsHom p ⊤ l ∧ x = r fun d => l (t d)}
      zero_mem' := ⟨_, z, funext fun _ => (map_zero _).symm⟩
      add_mem' := by
        rintro _ _ ⟨l, a, rfl⟩ ⟨m, b, rfl⟩
        exact ⟨_, c1_lin a b 1, funext fun _ => by simp [r]⟩
      smul_mem' := by
        rintro c _ ⟨l, a, rfl⟩
        exact ⟨_, c1_lin z a c.val, funext fun _ => by simp [r]⟩ }
  have k := c1_sym W (y := r τ) (by
    rintro ⟨l, a, e⟩
    obtain ⟨π, hπ, he⟩ := u0_h2_dual p S
    have := congrArg toZMod (u0_h2_rep p S hπ he (c1_lin hτ (isHom_comp_continuous₂ a tc) (-1)) T trivial)
    have e : ∀ j, toZMod (τ _) = toZMod (l _) := congrFun e
    simp [T1, T2, isHom_map_one₂ p a, e, -Fintype.sum_sum_type] at this) (by
    rintro _ ⟨m, c, rfl⟩ _ (rfl | ⟨l, a, rfl⟩)
    · exact (b (fun d => m (t d)) τ).trans (ker_toZMod.ge (nu m c))
    · exact (b (fun d => m (t d)) fun d => l (t d)).trans (by rw [hz _ _ c a, zero_mul, map_zero]))
  have := Nat.card_le_card_of_injective (β := W) (fun c : {l : (⊤ : Subgroup G) →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d, t d.1 = 1 → l d = 1} => ⟨fun j => toAdd (c.1 (Sum.elim A B j)), by
    obtain ⟨l, a, e⟩ := c1_lift S c.1 ((IsLocallyConstant.iff_continuous _).2 c.2.1)
    refine ⟨l, a, funext fun j => Eq.trans (congrArg toAdd ?_) (e (t' _)).symm⟩
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact c.2.2 _ (show t (_⁻¹ * t _) = 1 by simp [tt])⟩) fun c c' e => Subtype.ext (eq_of_isLocallyConstant_of_eq_on_generators S ((IsLocallyConstant.iff_continuous _).2 c.2.1) ((IsLocallyConstant.iff_continuous _).2 c'.2.1) (congrFun (congrArg Subtype.val e)))
  rw [n, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, Nat.pow_le_pow_iff_right hp.out.one_lt] at this
  omega
theorem c1_step {O N : Subgroup G} [N.Normal] [N.FiniteIndex] (le : N ≤ O) (oN : IsOpen (N : Set G)) {h h' : ℕ} {a b : Fin h → O} {a' b' : Fin h' → N} (S₁ : SurfSys p O h a b) (S₂ : SurfSys p N h' a' b')
    (e₁ : ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → SecondMomentModules.om p a b l l' = O.index * SecondMomentModules.om p A B l l') (e₂ : ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → SecondMomentModules.om p a' b' l l' = N.index * SecondMomentModules.om p A B l l')
    (u : Fin p → O) (bj : Function.Bijective fun i => (u i : O ⧸ N.subgroupOf O)) {s : G} {l l' : G → ℤ_[p]} (hl : IsHom p O l) (hl' : IsHom p N l')
    (k : ∀ m, IsHom p O m → SecondMomentModules.om p a b l m = m s) (k' : ∀ m, IsHom p N m → SecondMomentModules.om p a' b' l' m = m s) : ∀ d ∈ N, l d = ∑ i, l' ((u i).1⁻¹ * d * u i) := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : O →* Multiplicative ℤ_[p], ∀ d (m : d ∈ N), toAdd (L ⟨d, le m⟩) = ∑ i, l' ((u i).1⁻¹ * d * u i) := ⟨_, fun d m => by
    refine (congrArg toAdd (transfer_eq_prod_conjNormal _ u bj ((c1M hl').comp (Subgroup.subgroupOfEquivOfLe le).toMonoidHom) ⟨⟨d, le m⟩, m⟩)).trans ((toAdd_prod ..).trans (Finset.sum_congr rfl fun i _ => congrArg l' ?_))
    simp⟩
  let n : G → ℤ_[p] := fun d => if m : d ∈ O then toAdd (L ⟨d, m⟩) else 0
  have f : ∀ d ∈ N, n d = ∑ i, l' ((u i).1⁻¹ * d * u i) := fun d m => (dif_pos (le m)).trans (hL d m)
  have hn : IsHom p O n := ⟨by
    have c : ContinuousOn n N := (continuousOn_finsetSum _ fun i _ => hl'.1.comp (by fun_prop) fun d m => ‹N.Normal›.conj_mem' d m _).congr f
    have e : (fun d : O => n d) = L := funext fun d => dif_pos d.2
    have : Continuous L := continuous_of_continuousAt_one L (by
      rw [← e]
      exact ContinuousAt.comp (f := fun d : O => d.1) (x := 1) (g := n) (c.continuousAt (oN.mem_nhds N.one_mem)) continuousAt_subtype_val)
    exact continuousOn_iff_continuous_domRestrict.2 (e ▸ this : Continuous fun d : O => n d), fun x u y v => by
    simp only [n, dif_pos u, dif_pos v, dif_pos (mul_mem u v)]
    exact congrArg toAdd (map_mul L ⟨x, u⟩ ⟨y, v⟩)⟩
  clear_value n
  have rs : ∀ {m}, IsHom p O m → IsHom p N m := fun h => ⟨h.1.mono le, fun x u y v => h.2 x (le u) y (le v)⟩
  obtain ⟨z, hz⟩ := surfaceForm_proportional p G O _ _ a b (Subgroup.inclusion le ∘ a') (Subgroup.inclusion le ∘ b') S₁ (by
    have := congrArg (Subgroup.inclusion le) S₂.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at this
    simpa only [Function.comp_def, map_mul, map_inv] using this)
  replace hz : ∀ l m, IsHom p O l → IsHom p O m → SecondMomentModules.om p a' b' l m = z * SecondMomentModules.om p a b l m := hz
  obtain ⟨l0, m0, hl0, hm0, h1⟩ := h2_dual_pair p S
  have q := hz _ _ (h2_hom_restrict p hl0) (h2_hom_restrict p hm0)
  have := Subgroup.finiteIndex_of_le le
  rw [e₁ _ _ hl0 hm0, e₂ _ _ hl0 hm0, h1, mul_one, mul_one, ← Subgroup.relIndex_mul_index le, show N.relIndex O = p from (Nat.card_eq_of_bijective _ bj).symm.trans (by simp), Nat.cast_mul,
    mul_left_inj' (Nat.cast_ne_zero.2 this.index_ne_zero)] at q
  subst q
  refine fun d m => (eqOn_of_pairing_eq S₁ hl hn (fun m hm => mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero) ?_) d (le m)).trans (f d m)
  have w : SecondMomentModules.om p a' b' n m = ∑ i, SecondMomentModules.om p (MulAut.conjNormal (u i).1⁻¹ ∘ a') (MulAut.conjNormal (u i).1⁻¹ ∘ b') l' m := by
    have c : ∀ i (x : N), m ((u i).1⁻¹ * x * u i) = m x := fun i x => by simpa using IR.additive_on_subgroup_conj_eq hm.2 (inv_mem (u i).2) (le x.2)
    simp only [SecondMomentModules.om, f _ (Subtype.prop _), Finset.sum_mul, ← Finset.sum_sub_distrib, Function.comp, MulAut.conjNormal_apply, inv_inv, c]
    exact Finset.sum_comm
  rw [← hz _ _ hn hm, w, k m hm]
  simp [form_conjNormal_comp_eq S S₂ e₂ _ hl' (rs hm), k' m (rs hm), -map_inv]
end ProPGrothendieck.CurveTowers.C
