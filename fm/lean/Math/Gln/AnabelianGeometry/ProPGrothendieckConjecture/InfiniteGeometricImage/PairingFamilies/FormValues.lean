import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.WreathProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CoreTransfer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CommutingElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CentralizerNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.TransferSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.NormVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocalToGlobal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.SO.C ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q}
theorem continuous_padicInt_toZMod₂ : Continuous (PadicInt.toZMod (p := p)) := V.isLocallyConstant_toZMod₄.continuous
theorem exists_padicInt_lift_of_zmod_character₂ (o : IsOpen (U : Set Y.Q)) (χ : U →* Multiplicative (ZMod p)) (c : Continuous χ) : ∃ L : Y.Q → ℤ_[p], IsZeroExtendedHom U L ∧ ∀ y : U, PadicInt.toZMod (L y) = (χ y).toAdd := by
  classical
  obtain ⟨h, x, l, s, b⟩ := exists_surface_generators_dual_basis Y o
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  have a : IsZeroExtendedHom U (∑ i, ((χ (x i)).toAdd.val : ℤ_[p]) • l i) := Ho_of_mem_span (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (b.1 i).1))
  obtain ⟨F, e⟩ := exists_monoidHom_eq_form a
  refine ⟨_, a, fun y => ?_⟩
  rw [e]
  refine congrArg toAdd (SurfaceGroupOuterActions.M.mk_dense (fun N n _ => ?_) s (((PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp F).eqLocus χ)
    (isClosed_eq (f := fun y : U => PadicInt.toZMod (F y).toAdd) (g := fun y : U => (χ y).toAdd) ((continuous_padicInt_toZMod₂.comp (a.1.comp continuous_subtype_val)).congr fun y => congrArg PadicInt.toZMod (e y)) c) (fun j => ?_) y)
  · obtain ⟨j, w⟩ := Y.pro ⟨N.map U.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right
  · rw [Sum.elim_comp_inl_inr]
    change PadicInt.toZMod (F (x j)).toAdd = (χ (x j)).toAdd
    rw [← e]
    simp [show ∀ i, l i (x j) = _ from fun i => (b.1 i).2.2 j]
theorem exists_zmod_hom_eq_one_ne_one_of_closure_pair {P : Type} [Group P] [Finite P] (h : IsPGroup p P) {a b : P} (n : ¬ Commute a b) {A : Subgroup P} (e : A = .closure {a, b}) (u : a ∈ A) (v : b ∈ A) :
    ∃ f : A →* Multiplicative (ZMod p), f ⟨a, u⟩ = 1 ∧ f ⟨b, v⟩ ≠ 1 := by
  obtain ⟨f, s, l⟩ := exists_surjective_zmod_le_ker_of_isPGroup (h.to_subgroup A) (H := (Subgroup.zpowers a).subgroupOf A) fun o => by
    obtain ⟨i, w⟩ := o.ge (Subgroup.mem_top ⟨b, v⟩)
    exact n ((show a ^ i = b from w) ▸ (Commute.refl a).zpow_right i)
  have a1 : f ⟨a, u⟩ = 1 := l (Subgroup.mem_zpowers a)
  refine ⟨f, a1, fun o => ?_⟩
  obtain ⟨w, i⟩ := s (ofAdd 1)
  obtain ⟨z, z1, z2⟩ := (e.trans_le ((Subgroup.closure_le (f.ker.map A.subtype)).2 (Set.pair_subset ⟨_, a1, rfl⟩ ⟨_, o, rfl⟩))) w.2
  rw [← Subtype.ext z2, show f z = 1 from z1] at i
  exact zero_ne_one (α := ZMod p) i
theorem exists_open_subgroup_independent_forms_of_not_commute {a b : Y.Q} (n : ¬ Commute a b) : ∃ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) ∧ a ∈ U ∧ b ∈ U ∧ ∃ f g : Y.Q → ℤ_[p], IsZeroExtendedHom U f ∧ IsZeroExtendedHom U g ∧ f a * g b ≠ f b * g a := by
  obtain ⟨N, cr, l⟩ := exists_Cr_subset_of_isOpen Y (isOpen_compl_singleton (x := (a * b)⁻¹ * (b * a))) fun o => n (inv_mul_eq_one.1 o.symm)
  have := normal_of_Cr cr
  have := N.quotient_finite_of_isOpen cr.1
  have := QuotientGroup.discreteTopology cr.1
  have g : IsPGroup p (Y.Q ⧸ N) := (proP_surfaceGroup Y N cr.1 ‹_›).elim fun _ => .of_card
  have n' : ¬ Commute (a : Y.Q ⧸ N) b := fun o => l (QuotientGroup.eq.1 o) rfl
  obtain ⟨A, e⟩ : ∃ A : Subgroup (Y.Q ⧸ N), A = .closure {↑a, ↑b} := ⟨_, rfl⟩
  have u : ↑a ∈ A := e ▸ Subgroup.subset_closure (by simp)
  have v : ↑b ∈ A := e ▸ Subgroup.subset_closure (by simp)
  obtain ⟨f, f1, f2⟩ := exists_zmod_hom_eq_one_ne_one_of_closure_pair g n' e u v
  obtain ⟨f', f3, f4⟩ := exists_zmod_hom_eq_one_ne_one_of_closure_pair g (mt Commute.symm n') (e.trans (by rw [Set.pair_comm])) v u
  have o : IsOpen (A.comap (QuotientGroup.mk' N) : Set Y.Q) := (isOpen_discrete (A : Set (Y.Q ⧸ N))).preimage QuotientGroup.continuous_mk
  have L := fun f : A →* Multiplicative (ZMod p) => exists_padicInt_lift_of_zmod_character₂ o (f.comp ((QuotientGroup.mk' N).subgroupComap A)) ((continuous_of_discreteTopology (f := f)).comp ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _))
  obtain ⟨l, l1, l2⟩ := L f
  obtain ⟨m, m1, m2⟩ := L f'
  refine ⟨_, o, u, v, l, m, l1, m1, fun q => ?_⟩
  replace q := congrArg PadicInt.toZMod q
  rw [map_mul, map_mul, show PadicInt.toZMod (l a) = 0 from (l2 ⟨a, u⟩).trans (congrArg toAdd f1), zero_mul] at q
  exact mul_ne_zero (fun o => f2 ((l2 ⟨b, v⟩).symm.trans o)) (fun o => f4 ((m2 ⟨a, u⟩).symm.trans o)) q.symm
theorem exists_not_commute_conj {x : Y.Q} (n : x ≠ 1) : ∃ g, ¬ Commute x (g * x * g⁻¹) := by
  by_contra! H
  obtain ⟨m1, m2, m3, m4⟩ := AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)
  obtain ⟨d, d1, d2⟩ := m1 x n
  obtain ⟨e, -, -, r, -⟩ := m3 d
  have : ∀ g, g ∈ e.range := fun g => r.ge (m2 d g x d1 n d2 (m2 d _ x d1 n d2 (by rwa [(H g).symm.mul_inv_cancel])))
  refine d1.1 (m4 d fun s => ?_)
  obtain ⟨a, rfl⟩ := this s
  obtain ⟨b, rfl⟩ := this d
  rw [← map_mul, mul_comm, map_mul]
def formPreimageSubgroup {g : Y.Q → ℤ_[p]} (h : IsZeroExtendedHom U g) (J : Ideal ℤ_[p]) : Subgroup Y.Q := ⟨⟨⟨U ∩ g ⁻¹' J, fun a b => ⟨mul_mem a.1 b.1, by rw [Set.mem_preimage, h.2.2 _ a.1 _ b.1]; exact add_mem a.2 b.2⟩⟩,
  ⟨U.one_mem, by rw [Set.mem_preimage, show g 1 = 0 by simpa using Ho_apply_pow h U.one_mem 0]; exact J.zero_mem⟩⟩, fun {y} a => ⟨inv_mem a.1, by
    have := (h.2.2 _ a.1 _ (inv_mem a.1)).symm.trans ((congrArg g (mul_inv_cancel y)).trans (by simpa using Ho_apply_pow h U.one_mem 0))
    rw [Set.mem_preimage, eq_neg_of_add_eq_zero_right this]; exact neg_mem a.2⟩⟩
theorem isOfFinOrder_exponent_of_hasMultiplier_one (pa : IntersectionNumbers) (fq : CanonicalFreeQuotient) (w1 : W1) {σ : MulAut Y.Q} {a : ℤ_[p]ˣ} {c : Multiplicative ℤ_[p] →* Y.Q} (hσ : HasMultiplier₂ σ 1) (cc : Continuous c) (c1 : c (ofAdd 1) ≠ 1) (e : ∀ (j : ℕ) t, (σ ^ j) (c (ofAdd t)) = c (ofAdd (a ^ j * t))) :
    IsOfFinOrder a := by
  by_contra na
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily pa Y
  obtain ⟨g, n⟩ := exists_not_commute_conj c1
  obtain ⟨U, oU, u1, u2, f, f', f1, f2, f3⟩ := exists_open_subgroup_independent_forms_of_not_commute n
  obtain ⟨O, cr, lO⟩ := exists_Cr_subset_of_isOpen Y oU U.one_mem
  have := normal_of_Cr cr
  have ix : ∀ {N : Subgroup Y.Q}, IsOpenCharacteristicSubgroup N → (N.index : ℤ_[p]) ≠ 0 := fun c => index_cast_padicInt_ne_zero c.1
  obtain ⟨S, hS⟩ : ∃ S : Set Y.Q, ∀ w, w ∈ S ↔ ∃ q t, w = q * c (ofAdd (O.index * t)) * q⁻¹ := ⟨_, fun _ => .rfl⟩
  have pw : ∀ t, c (ofAdd (O.index * t)) = c (ofAdd t) ^ O.index := fun t => by rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]
  obtain ⟨H, cH, SH, mH⟩ : ∃ H : Subgroup Y.Q, IsClosed (H : Set Y.Q) ∧ (∀ w ∈ S, w ∈ H) ∧ ∀ D : Subgroup Y.Q, IsClosed (D : Set Y.Q) → (∀ w ∈ S, w ∈ D) → H ≤ D :=
    ⟨_, Subgroup.isClosed_topologicalClosure _, fun w m => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure m), fun D d m => Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le D).2 m) d⟩
  have st : ∀ τ : MulAut Y.Q, Continuous τ → (∀ t, ∃ q s, τ (c (ofAdd t)) = q * c (ofAdd s) * q⁻¹) → ∀ y ∈ H, τ y ∈ H := fun τ d h => mH (H.comap τ.toMonoidHom) (cH.preimage d) fun w m => by
    obtain ⟨q, t, rfl⟩ := (hS w).1 m
    obtain ⟨r, s, k⟩ := h t
    exact SH _ ((hS _).2 ⟨τ q * r, s, by rw [pw, pw, MulEquiv.coe_toMonoidHom, map_mul, map_mul, map_pow, k, conj_pow, map_inv]; group⟩)
  have s1 := st σ hσ.1 fun t => ⟨1, a * t, by simpa using e 1 t⟩
  have s2 := st σ⁻¹ (continuous_inv_mulAut_of_t2 hσ.1) fun t => ⟨1, a⁻¹ * t, σ.injective (by simpa using (e 1 (a⁻¹ * t)).symm)⟩
  have s3 : ∀ y, σ y ∈ H ↔ y ∈ H := fun y => ⟨fun m => by simpa using s2 _ m, s1 y⟩
  have HO : H ≤ O := mH O (O.isClosed_of_isOpen cr.1) fun w m => by
    obtain ⟨q, t, rfl⟩ := (hS w).1 m
    exact Subgroup.Normal.conj_mem ‹_› _ (pw t ▸ O.pow_index_mem _) q
  have A : ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → H ≤ U → ∃ N ≠ 0, IsOpenInvariant (σ ^ (N : ℕ)) U ∧ ∀ f : Y.Q → ℤ_[p], IsZeroExtendedHom U f → ∀ y ∈ H, f ((σ ^ N) y) = a.1 ^ N * f y := fun U o l => by
    obtain ⟨M, cM, lM⟩ := exists_Cr_subset_of_isOpen Y o U.one_mem
    have := normal_of_Cr cM
    obtain ⟨N, N0, w, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cM hσ.1)
    have k : IsOpenInvariant (σ ^ N) U := ⟨o, fun y => by rw [← mul_inv_cancel_left y ((σ ^ N) y), U.mul_mem_cancel_right (lM (w y))]⟩
    refine ⟨N, N0, k, fun f h y m => ?_⟩
    have := (mH (formPreimageSubgroup (isForm_smul_sub_smul (isForm_comp_of_isOpenInvariant h (continuous_coe_pow hσ.1 N) k) h 1 (a ^ N)) ⊥) ((U.isClosed_of_isOpen o).inter (isClosed_singleton.preimage (isForm_smul_sub_smul (isForm_comp_of_isOpenInvariant h (continuous_coe_pow hσ.1 N) k) h 1 (a ^ N)).1)) (fun z m => ⟨l (SH z m), ?_⟩) m).2
    · simpa [sub_eq_zero] using this
    obtain ⟨q, t, rfl⟩ := (hS z).1 m
    have i : ∀ t, q * c (ofAdd (O.index * t)) * q⁻¹ ∈ U := fun t => l (SH _ ((hS _).2 ⟨q, t, rfl⟩))
    have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
    have := VirtuallySolubleAction.map_ofAdd_mul_eq_of_eq (f := .mk' (fun t : Multiplicative ℤ_[p] => ofAdd (f (q * c (ofAdd (O.index * t.toAdd)) * q⁻¹))) fun s t => by rw [← ofAdd_add, ← h.2.2 _ (i _) _ (i _)]; simp [mul_add, mul_assoc]) (g := .id _)
      (show Continuous fun t : Multiplicative ℤ_[p] => f (q * c (ofAdd (O.index * t.toAdd)) * q⁻¹) from h.1.comp (by fun_prop)) continuous_id (a := t) rfl (a.1 ^ N)
    have z := congrFun (form_comp_conj h (lM (Subgroup.Normal.conj_mem ‹_› _ (w q) q))) (q * c (ofAdd (O.index * (a ^ N * t))) * q⁻¹)
    change 1 * f ((σ ^ N) _) - a ^ N * _ = 0
    rw [one_mul, sub_eq_zero, map_mul, map_mul, map_inv, e, mul_left_comm]
    exact Eq.trans (congrArg f (by simp [mul_assoc])) (z.trans this)
  have B : ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → H ≤ U → ∀ y ∈ H, ∀ z ∈ H, I U y z = 0 := fun U o l y m z n => by
    obtain ⟨N, N0, k, h⟩ := A U o l
    have := (hI U o).2.2.1 _ _ (hasMultiplier_pow hσ N) k y z
    rw [h _ (u_ho hI o ((k.2 y).2 (l m))) z n, (hI U o).2.1, h _ (u_ho hI o (l n)) y m, (hI U o).2.1 z] at this
    refine (mul_eq_zero.1 (show ((a ^ (N + N) : ℤ_[p]ˣ) - 1 : ℤ_[p]) * I U y z = 0 by simpa [sub_mul, pow_add, mul_assoc, sub_eq_zero] using this)).resolve_left fun o => na (isOfFinOrder_iff_pow_eq_one.2 ⟨N + N, by omega, Units.ext (sub_eq_zero.1 o)⟩)
  have C : ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → H ≤ U → ∃ N ≠ 0, ∀ g, IsZeroExtendedHom U g → IsUniversalNormForm H U g → aeval (pz (σ ^ (N : ℕ))) ((X - C ((a⁻¹ ^ N : ℤ_[p]ˣ) : ℤ_[p])) ^ 1) g = 0 := fun U o l => by
    obtain ⟨N, N0, k, h⟩ := A U o l
    refine ⟨N, N0, fun g hg nm => funext fun z => ?_⟩
    suffices g z = a ^ N * g ((σ ^ N) z) by
      rw [pow_one, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply]
      change g ((σ ^ N) z) - _ * g z = 0
      rw [this, inv_pow, ← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_left, sub_self]
    by_cases m : z ∈ U
    swap
    · rw [hg.2.1 z m, hg.2.1 _ (mt (k.2 z).1 m), mul_zero]
    refine sub_eq_zero.1 (padicInt_eq_zero_of_forall_pow_dvd₅ fun j => ?_)
    have φ := u_ho hI o ((k.2 z).2 m)
    have ψ := isForm_smul_sub_smul (isForm_comp_of_isOpenInvariant φ (continuous_coe_pow hσ.1 N) k) φ 1 (a ^ N)
    have o' : IsOpen (formPreimageSubgroup ψ (Ideal.span {(p : ℤ_[p]) ^ j}) : Set Y.Q) := o.inter (IsOpen.preimage ψ.1 (by
      convert IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (zpow_ne_zero (-(j : ℤ)) (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℝ) ≠ 0)) using 1
      exact Set.ext fun z => by rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow]; rfl))
    have le : formPreimageSubgroup ψ (Ideal.span {(p : ℤ_[p]) ^ j}) ≤ U := fun _ => And.left
    obtain ⟨g', d1, -⟩ := nm _ le o' fun y n => ⟨l n, by simp [h _ φ y n]⟩
    obtain ⟨y, my, rfl⟩ := ((hI _ o').1 _).1 d1.2.1
    have d2 := (hI U o).2.2.2.1 _ le o' y my
    obtain ⟨M, cM, lM⟩ := exists_Cr_subset_of_isOpen Y o' (one_mem _)
    have := form_eq_zero_of_eq_zero_on_open (isForm_smul_sub_smul hg d2.1 1 1) cM.1 (fun _ n => le (lM n)) fun z m => by
      have := fun v (_ : v ∈ U) => lM ((normal_of_Cr cM).conj_mem' z m v)
      simp [d1.2.2 z this, d2.2.2 z this]
    rw [show g = I U y by simpa [sub_eq_zero] using this, (hI U o).2.1 y ((σ ^ N) z), ← one_mul (I U y z), ← Units.val_one, ← one_pow N, ← (hI U o).2.2.1 _ _ (hasMultiplier_pow hσ N) k, (hI U o).2.1]
    convert (Ideal.mem_span_singleton.1 my.2).neg_right using 1
    simp; ring
  obtain ⟨K, hK⟩ := fq p Y H O cH cr.1 ⟨HO, fun q _ y => ⟨st (conj q) (hasMultiplier_conj_one q).1 (fun t => ⟨q, t, rfl⟩) y, fun m => by simpa [mul_assoc] using st (conj q⁻¹) (hasMultiplier_conj_one _).1 (fun t => ⟨q⁻¹, t, rfl⟩) _ m⟩⟩
  have D : ∀ y ∈ H, ∃ O' ≤ O, IsOpen (O' : Set Y.Q) ∧ H ≤ O' ∧ ∀ z ∈ K O', I O y z = 0 := fun y m => ((hK O le_rfl cr.1 HO).2.2.2.2 _ (u_ho hI cr.1 (HO m))).1.resolve_right
    (not_not.2 fun O' l o h => ⟨_, (hI O cr.1).2.2.2.1 O' l o y (h m), B O' o h y m⟩)
  have y1 : c (ofAdd 1) ^ O.index ∈ H := SH _ ((hS _).2 ⟨1, 1, by rw [pw]; simp⟩)
  have y2 : (g * c (ofAdd 1) * g⁻¹) ^ O.index ∈ H := SH _ ((hS _).2 ⟨g, 1, by rw [pw, conj_pow]⟩)
  obtain ⟨O₁, a1, a2, a3, a4⟩ := D _ y1
  obtain ⟨O₂, b1, b2, b3, b4⟩ := D _ y2
  obtain ⟨M, cM, lM⟩ := exists_Cr_subset_of_isOpen Y (a2.inter b2) ⟨one_mem _, one_mem _⟩
  have := normal_of_Cr cM
  have o' : IsOpen (↑(H ⊔ M) : Set Y.Q) := Subgroup.isOpen_mono le_sup_right cM.1
  have l1 : H ⊔ M ≤ O₁ := sup_le a3 fun _ m => (lM m).1
  have l2 : H ⊔ M ≤ O₂ := sup_le b3 fun _ m => (lM m).2
  have l3 := l1.trans a1
  have k : IsOpenInvariant σ (H ⊔ M) := by
    have : ∀ τ : MulAut Y.Q, Continuous τ → (∀ y ∈ H, τ y ∈ H) → H ⊔ M ≤ (H ⊔ M).comap τ.toMonoidHom := fun τ d h => sup_le (fun y m => Subgroup.mem_sup_left (h y m)) fun y m => Subgroup.mem_sup_right (cM.2 τ d y m)
    exact ⟨o', fun y => ⟨fun m => by simpa using this _ (continuous_inv_mulAut_of_t2 hσ.1) s2 m, fun m => this σ hσ.1 s1 m⟩⟩
  obtain ⟨HK, ⟨F, _, _, _, _, _, π, Q, KO, fr⟩, K3, K4, -⟩ := hK _ l3 o' le_sup_left
  obtain ⟨g1, g2, g3⟩ := exists_form_restrict_open (u_ho hI cr.1 (HO y1)) l3 o'
  obtain ⟨g4, g5, g6⟩ := exists_form_restrict_open (u_ho hI cr.1 (HO y2)) l3 o'
  obtain ⟨r, r1, r2⟩ := exists_form_restrict_open f1 lO cr.1
  obtain ⟨r', r3, r4⟩ := exists_form_restrict_open f2 lO cr.1
  obtain ⟨z, mz, rfl⟩ := ((hI O cr.1).1 _).1 r1
  obtain ⟨z', mz', rfl⟩ := ((hI O cr.1).1 _).1 r3
  have v : ∀ y, y ^ M.index ∈ H ⊔ M := fun y => Subgroup.mem_sup_right (M.pow_index_mem y)
  have q := forms_proportional_on_free_quotient w1 Q KO fr hσ.1 k (fun y => ⟨fun w => by simpa using K3 _ (continuous_inv_mulAut_of_t2 hσ.1) k.inv (fun y => ⟨fun m => by simpa using s1 _ m, s2 y⟩) _ w, K3 _ hσ.1 k s3 y⟩) (a := a⁻¹) (mt isOfFinOrder_inv_iff.1 na)
    (fun W le KW kW => (C W kW.1 (HK.trans KW)).imp fun N h => ⟨h.1, 1, fun g hg kg => h.2 g hg (((hK W (le.trans l3) kW.1 (HK.trans KW)).2.2.2.2 g hg).2 fun y m => kg y (K4 W le kW.1 (HK.trans KW) m))⟩) g2 g5
    (fun y m => (g3 y (KO m)).symm.trans (a4 y ((hK O₁ a1 a2 a3).2.2.2.1 _ l1 o' le_sup_left m))) (fun y m => (g6 y (KO m)).symm.trans (b4 y ((hK O₂ b1 b2 b3).2.2.2.1 _ l2 o' le_sup_left m))) (v z) (v z')
  rw [← g3 _ (v _), ← g3 _ (v _), ← g6 _ (v _), ← g6 _ (v _), Ho_apply_pow (u_ho hI cr.1 (HO y1)) mz, Ho_apply_pow (u_ho hI cr.1 (HO y1)) mz', Ho_apply_pow (u_ho hI cr.1 (HO y2)) mz, Ho_apply_pow (u_ho hI cr.1 (HO y2)) mz',
    (hI O cr.1).2.1 _ z, (hI O cr.1).2.1 _ z, (hI O cr.1).2.1 _ z', (hI O cr.1).2.1 _ z', ← r2 _ (HO y1), ← r2 _ (HO y2), ← r4 _ (HO y1), ← r4 _ (HO y2), Ho_apply_pow f1 u1, Ho_apply_pow f1 u2, Ho_apply_pow f2 u1, Ho_apply_pow f2 u2] at q
  exact f3 (mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (ix cM) (ix cr))) (by linear_combination q))
theorem exponentFiniteWithMultiplier_holds : ExponentFiniteWithMultiplier := by
  intro p _ Y k u v c hk cc c1 e fu
  obtain ⟨n, n0, fu⟩ := isOfFinOrder_iff_pow_eq_one.1 fu
  have e1 : ∀ t, k (c (ofAdd t)) = c (ofAdd (v * t)) := fun t => by simpa [mul_comm] using VirtuallySolubleAction.map_ofAdd_mul_eq_of_eq (f := k.toMonoidHom.comp c) (hk.1.comp cc) cc (a := 1) e t
  have e2 : ∀ (j : ℕ) t, (k ^ j) (c (ofAdd t)) = c (ofAdd (v ^ j * t)) := fun j => j.rec (by simp) fun j i t => by rw [pow_succ, MulAut.mul_apply, e1, i, pow_succ, mul_assoc]
  have su := V.localToGlobal_statement_of V.fz_holds (V.localToGlobal_input_of_productOfTrees (V.productOfTrees_of V.fz_holds))
  exact (isOfFinOrder_exponent_of_hasMultiplier_one intersection_numbers_exist (V.c.freeGroupTowers_of V.q1_holds V.q2_holds (V.q3_of (V.c3_of (V.d1_of su (V.freeProPCentralizers_holds V.fz_holds) (V.stabilizerDetection_of su))))) (w1_of dp_of) (a := v ^ n) (fu ▸ hasMultiplier_pow hk n) cc
    (fun o => c1 (MonoidHom.ext fun t => by simpa using VirtuallySolubleAction.map_ofAdd_mul_eq_of_eq (g := 1) cc continuous_const (a := 1) (b := 1) o t.toAdd)) fun j t => by rw [← pow_mul, e2, pow_mul, Units.val_pow_eq_pow_val]).of_pow n0.ne'
end ProPGrothendieck.SO.U
